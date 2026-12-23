/* Single-pair recursion for diagonal.py --targeted.
   This file is included after rank_grid.c in round_grid.c.
   SPDX-License-Identifier: MIT */
typedef struct {
    U c, key;
} Node;
typedef struct {
    U mask, tests, misses;
    I u, v;
    Node nodes[];
} Memo;

API U focus_bytes(I power) { return sizeof(Memo) + ((U)1 << power) * sizeof(Node); }
API void prepare(Memo *s, I power) { s->mask = ((U)1 << power) - 1; }

/* Remaining capacities sorted decreasingly. With k more chosen positions,
   the new contribution to a triple is bounded by their capacities and r. */
static inline int hopeless(U c, I r, I a, I u) {
    if (mass(a) >= u)
        return 0;
    I p = c & 15, q = (c >> 4) & 15, t = (c >> 8) & 15;
    I b = a & 15, d = (a >> 4) & 15;
    return b + d + mn(r, p) < u && b + mn(r, p + q) < u && mn(r, p + q + t) < u;
}
static inline I val(I a, I b, I t, I u, I v, I r) {
    return mass(top(a, r)) >= u && mass(top(b, t - r)) >= v;
}
static inline I flags(Memo *s, U c, I n, I total, I r, I x, I y) {
    if (n == 1)
        return 1 << val(x, y, total, s->u, s->v, r);
    I flags_seen = 0;
    I w = c & 15, t = total - w;
    for (I a = mx(r, t) - t; a <= mn(r, w); a++) {
        flags_seen |= flags(s, c >> 4, n - 1, t, r - a, top(x, a), top(y, w - a));
        if (flags_seen == 3)
            break;
    }
    return flags_seen;
}
static int refute(Memo *, U, I, I, I, I, I, I);
static int branch(Memo *s, U c, I n, I total, I r, I x, I y, I w, I weak) {
    I t = total - w, lo = mx(r, t) - t, hi = mn(r, w);
    for (I k = 0; k <= hi - lo; k++) {
        I a = k % 2 ? hi - k / 2 : lo + k / 2;
        if (refute(s, c, n - 1, t, r - a, top(x, a), top(y, w - a), weak))
            return 1;
    }
    return 0;
}
/* Branch tests use full local memo keys. Strong means even sequential
   queries fail. Weak means losing one round suffices for the adversary. */
static int assess(Memo *s, U c, I n, I total, I r, I x, I y, I weak) {
    /* With n-2 queries left, weak allows only n-3 rounds. The
       base test is therefore ambiguity at n=3 or n=2, respectively. */
    if (n <= 2 + weak)
        return flags(s, c, n, total, r, x, y) == 3;
    I winners = 0, prev = 0, good = 0;
    for (I i = 0; i < n; i++) {
        I w = (c >> (4 * i)) & 15;
        if (w != prev) {
            U rem = drop(c, i);
            good = !branch(s, rem, n, total, r, x, y, w, 0);
            if (good && (!weak || !branch(s, rem, n, total, r, x, y, w, 1)))
                return 0;
            prev = w;
        }
        if (good)
            winners |= 1U << i;
    }
    if (!weak || !winners)
        return 1;
    /* A successful initial pair gives successful sequential strategies
       starting with either member. Only pairs of winning singles remain. */
    for (I i = 0; i < n; i++)
        if (winners & (1U << i)) {
            I w = (c >> (4 * i)) & 15, t = total - w;
            for (I j = i + 1; j < n; j++)
                if (winners & (1U << j)) {
                    I z = (c >> (4 * j)) & 15;
                    U rem = drop(drop(c, j), i);
                    int block = 0;
                    for (I a = mx(r, t) - t; a <= mn(r, w); a++) {
                        if (branch(s, rem, n - 1, t, r - a, top(x, a), top(y, w - a), z, 0)) {
                            block = 1;
                            break;
                        }
                    }
                    if (!block)
                        return 0;
                }
        }
    return 1;
}
static int refute(Memo *s, U c, I n, I total, I r, I x, I y, I weak) {
    s->tests++;
    if (r == 0 || r == total)
        return 0;
    if (hopeless(c, r, x, s->u) || hopeless(c, total - r, y, s->v))
        return 0;
    if (mass(x) >= s->u && mass(y) >= s->v)
        return 0;
    /* The two triples take 12 bits each, r takes 7, cutoffs 6 each
       and the round mode one. The remaining capacities are a second
       exact key. Their sum and length are determined by that word. */
    U key = ((((((((U)x << 12) | y) << 7) | r) << 6 | s->u) << 6 | s->v) << 1) | weak;
    U hash = (key * 0x9e3779b97f4a7c15ULL) ^ (c * 0x632be59bd9b4e019ULL);
    Node *entry = s->nodes + ((hash ^ (hash >> 28) ^ (hash >> 45)) & s->mask);
    if (entry->c == c && (entry->key >> 1) == key)
        return entry->key & 1;
    s->misses++;
    I lost = assess(s, c, n, total, r, x, y, weak);
    entry->c = c;
    entry->key = (key << 1) | lost;
    return lost;
}
/* Return 2 for sequential loss, 1 for loss only under the round
   restriction, 0 when the round constraint can be met. */
API I focus(Memo *s, U c, I n, I total, I r, I u, I v, U *stats) {
    s->tests = 0;
    s->misses = 0;
    s->u = u;
    s->v = v;
    I strong = refute(s, c, n, total, r, 0, 0, 0);
    I score = strong ? 2 : refute(s, c, n, total, r, 0, 0, 1);
    stats[0] = s->tests;
    stats[1] = s->misses;
    return score;
}

/* A winning fixed prefix would settle this with just one round.
   Resolve only those threshold pairs for which that prefix fails. */
API void mixed_scan(Scan *s, Memo *m, U c, I n, I total, I r, Bits *out, U *stats) {
    Bits live = loss(s, c, n, total, r, 0, 0, 2, 1);
    *out = (Bits){{0}};
    stats[0] = 0;
    stats[1] = 0;
    stats[2] = 0;
    stats[3] = 0;
    for (I wi = 0; wi < WORDS; wi++) {
        U word = live.a[wi];
        while (word) {
            I j = __builtin_ctzll(word);
            word &= word - 1;
            I index = wi * 64 + j, u = index / WIDTH + 1, v = index % WIDTH + 1;
            U effort[2];
            I score = focus(m, c, n, total, r, u, v, effort);
            stats[0] += effort[0];
            stats[1] += effort[1];
            stats[2]++;
            stats[3] += (score != 2);
            if (score == 1)
                out->a[wi] |= 1ULL << j;
        }
    }
}
