/* Finite rank-three grid for three search modes. Each bit represents
   one pair of inclusive thresholds. See EIGHT.md and LEADER.md.
   No runtime allocation. The caller supplies zeroed storage.
   SPDX-License-Identifier: MIT */
#if defined(_WIN32) && !__STDC_HOSTED__
/* The Windows build has no C runtime. Clang can lower copies and
   initialization of the wider masks to these two operations. */
void *memcpy(void *dst, const void *src, __SIZE_TYPE__ count) {
    unsigned char *p = dst;
    const unsigned char *q = src;
    for (__SIZE_TYPE__ i = 0; i < count; ++i) p[i] = q[i];
    return dst;
}
void *memset(void *dst, int value, __SIZE_TYPE__ count) {
    unsigned char *p = dst;
    for (__SIZE_TYPE__ i = 0; i < count; ++i) p[i] = (unsigned char)value;
    return dst;
}
#endif

#ifndef CAP
#define CAP 8
#endif
#ifndef TOTAL
#define TOTAL 0
#endif

#ifndef TAIL
#define TAIL 0
#endif

#if TAIL
/* Thresholds measured down from the two respective row totals. */
_Static_assert(TAIL <= 40 && TOTAL == 0, "tail bound out of range");
#define HEIGHT (TAIL+1)
#define WIDTH (TAIL+1)
#define CELL 7
#elif TOTAL
/* Fixed total R. U starts at min(R,3), V at T_3(c)-R. */
_Static_assert(TOTAL >= 1 && TOTAL <= 15, "total out of range");
#define LOW (TOTAL < 3 ? TOTAL : 3)
#define HEIGHT (TOTAL - LOW + 1)
#define WIDTH (TOTAL + 1)
#define CELL 6
#else
/* Bounded capacities. Both thresholds start at one. */
_Static_assert(CAP >= 6 && CAP <= 15, "capacity out of range");
#define HEIGHT (3 * CAP)
#define WIDTH (3 * CAP)
#define CELL 4
#endif

#define MASK ((1U << CELL) - 1)
#define WORDS ((HEIGHT * WIDTH + 63) / 64)
#define LOOP for (int l = 0; l < WORDS; ++l)

typedef unsigned long long U;
typedef unsigned int I;
typedef struct { U a[WORDS]; } Bits;
typedef struct {
    U key;
#if TOTAL || TAIL
    U caps;
#endif
    Bits bits;
} Slot;
typedef struct {
    Slot *table;
    U size;
    I peak;
#if TAIL
    I first, second;
#endif
    Bits rect[HEIGHT+1][WIDTH+1];
#ifdef WF_TERMINAL
    Bits tri[6 * CAP + 1];
#endif
} Scan;

_Static_assert(sizeof(U) == 8 && sizeof(I) == 4, "expected 64 and 32 bits");

static inline int nonempty(Bits a) {
    U v = 0;
    LOOP v |= a.a[l];
    return v != 0;
}
static inline void join(Bits *a, Bits b) { LOOP a->a[l] |= b.a[l]; }
static inline void meet(Bits *a, Bits b) { LOOP a->a[l] &= b.a[l]; }
static inline I mx(I a, I b) { return a > b ? a : b; }
static inline I mn(I a, I b) { return a < b ? a : b; }

/* Keep the three largest replies. The lowest field holds the largest. */
static inline I top(I x, I v) {
    I a = x & MASK, b = (x >> CELL) & MASK, c = x >> (2*CELL);
    if (v <= c) return x;
    if (v <= b) return a + (b << CELL) + (v << (2*CELL));
    if (v <= a) return a + (v << CELL) + (b << (2*CELL));
    return v + (a << CELL) + (b << (2*CELL));
}
static inline I mass(I x) { return (x & MASK) + ((x >> CELL) & MASK) + (x >> (2*CELL)); }
static inline U drop(U c, I j) {
    U lo = (1ULL << (CELL*j)) - 1;
    return (c & lo) | ((c >> CELL) & ~lo);
}
static inline Slot *at(Scan *s, U key) {
    U mixed = (key ^ (key >> 27)) * 0x9e3779b97f4a7c15ULL;
    return s->table + ((mixed ^ (mixed >> 31)) & (s->size - 1));
}

#if TAIL
#ifndef PLAIN_KEYS
/* Clipping the three largest already observed values at the largest
   remaining capacity subtracts a constant from every final top sum.
   Record the mass outside the observed top three separately. */
static inline I smaller(I top3, I u) {
    return mn(top3 & MASK,u) | (mn((top3 >> CELL) & MASK,u) << CELL) |
           (mn(top3 >> (2*CELL),u) << (2*CELL));
}
#endif
static inline Slot *lookup(Scan *s, U c, I total, I r, I x, I y, I mode, U *key, U *caps) {
    /* Each of dx, dy fits in seven bits. The remaining capacities
       use at most eight fields of seven bits each, plus r. */
    I dx = s->first - r - mass(x), dy = s->second - (total-r) - mass(y);
#ifndef PLAIN_KEYS
    I a = 0, b = 0, index = 0;
    for (I j = 0; j < 8 && c >> (CELL*j); ++j) {
        I w = (c >> (CELL*j)) & MASK;
        if (w > a) { b = a; a = w; index = j; }
        else if (w > b) b = w;
    }
    /* Even if all other hidden positions are full in one row, the
       largest position may still have forced mass above the third
       largest of all other positions. Remove only that forced excess. */
    I rest = total-a;
    I first = mn(r, rest + mx(b, x >> (2*CELL)));
    I second = mn(total-r, rest + mx(b, y >> (2*CELL)));
    I cut = total - first - second;
    c -= (U)cut << (CELL*index);
    r = first;
    x = smaller(x,a-cut);
    y = smaller(y,a-cut);
#endif
    *caps = (c << 7) | r;
    *key = (((((U)dx << 7) | dy) << 21 | x) << 21 | y) << 4 | mode;
    return at(s, *key ^ (*caps * 0x632be59bd9b4e019ULL));
}
#elif TOTAL
#ifndef PLAIN_KEYS
/* In a partial state the current second-row maximum uses observed
   complements and all hidden capacities. Store its deficit against
   the original maximum. Only r units remain to be allocated.
   Each hidden capacity can be clipped using r and the current third
   largest value b. Observed values at or above b may be tied at b.
   Observed values below b-r cannot improve any future maximum. */
static inline I clip_capacity(I b, I r, I w) {
    I boundary = mn(b, 2*r), shift = b-boundary;
    return mx(mn(w,r), mn(boundary+r, mx(w,shift)-shift));
}
static inline I clip_observed(I b, I r, I w) {
    I boundary = mn(b, 2*r);
    return boundary - mn(boundary, mn(r,b-mn(w,b)));
}
#endif
static inline Slot *lookup(Scan *s, U c, I r, I x, I y, I mode, U *key, U *caps) {
    I gap = s->peak;
    *caps = c;
#ifndef PLAIN_KEYS
    I best = y;
    for (U tmp = c; tmp; tmp >>= CELL) best = top(best, tmp & MASK);
    I b = best >> (2*CELL);
    gap -= mass(best);
    y = clip_observed(b,r,y & MASK) |
        (clip_observed(b,r,(y >> CELL) & MASK) << CELL) |
        (clip_observed(b,r,y >> (2*CELL)) << (2*CELL));
    *caps = 0;
    for (I j = 0; c; ++j, c >>= CELL)
        *caps |= (U)clip_capacity(b,r,c & MASK) << (CELL*j);
#endif
    /* The key has room for both 18-bit triples, the peak or its
       deficit, the residual total and the four-bit mode. */
    *key = (((((U)gap << 18) | x) << 18 | y) << 12) | ((U)r << 4) | mode;
    return at(s, *key ^ (*caps * 0x632be59bd9b4e019ULL));
}
#else
/* Cache at most seven hidden capacities (28 bits), two triples (24),
   residual total (7) and mode (4). A positive capacity uses one nibble,
   so the length and capacity sum follow from c. The complete 63-bit
   key is compared on every hit. Mode 0 tests ambiguity, 1..7 encode
   adaptive choices leaving h hidden and 7+h encodes a fixed order. */
static inline U encode(U c, I r, I x, I y, I mode) {
    return (((c << 24) | ((U)x << 12) | y) << 11) | ((U)r << 4) | mode;
}

#endif

/* Label mask of one feasible completion. */
static inline Bits example(Scan *s, U c, I r, I x, I y) {
    while (c) {
        I w = c & MASK, v = mn(w, r);
        x = top(x, v);
        y = top(y, w-v);
        r -= v;
        c >>= CELL;
    }
#if TAIL
    return s->rect[HEIGHT + mass(x) - s->first][WIDTH + mass(y) - s->second];
#elif TOTAL
    return s->rect[mass(x)+1-LOW][mass(y)+1+TOTAL-s->peak];
#else
    return s->rect[mass(x)][mass(y)];
#endif
}

#ifdef WF_TERMINAL
#include "terminal.h"
#endif

/* Return the mask on which the requested strategy fails. The budget is
   n-h. A fixed list queries the first n-h positions in the given order.
   At zero budget take the union of mixed bits within each child and
   differences between each child's representative and a common sample. */
static Bits loss(Scan *s, U c, I n, I total, I r, I x, I y, I h, int fixed) {
    Bits out = {{0}};
    if (n < 2 || !r || r == total) return out;
    int leaf = n == h;
#ifdef WF_TERMINAL
    if (leaf && n == 2) return two(s, c, total, r, x, y);
    if (leaf && n == 3) return triple(s, c, total, r, x, y);
#endif
    int single = leaf || fixed;
    I mode = leaf ? 0 : (fixed ? 7+h : h);
#if TOTAL || TAIL
    U key = 0, caps = 0;
#if TAIL
    /* A nine-column control fits in c, but its root does not fit in
       the key with the residual total. Cache only its subproblems. */
    Slot *slot = n <= 8 ? lookup(s, c, total, r, x, y, mode, &key, &caps) : 0;
#else
    Slot *slot = lookup(s, c, r, x, y, mode, &key, &caps);
#endif
    if (slot && slot->key == key && slot->caps == caps) return slot->bits;
#else
    U key = n <= 7 ? encode(c, r, x, y, mode) : 0;
    Slot *slot = key ? at(s, key) : 0;
    if (slot && slot->key == key) return slot->bits;
#endif
    Bits rep = {{0}};
    if (leaf) rep = example(s, c, r, x, y);
    for (I j = 0; j < (single ? 1 : n); ++j) {
        I pos = j;
#ifdef WF_TERMINAL
        /* A terminal enumeration may start at either end. */
        if (leaf) pos = n-1;
#endif
        I w = (c >> (pos*CELL)) & MASK;
        if (j && w == ((c >> ((j-1)*CELL)) & MASK)) continue;
        U rest = drop(c, pos);
        I t = total-w;
        Bits group = {{0}};
        for (I v = mx(r,t)-t; v <= mn(w,r); ++v) {
            I xx = top(x,v), yy = top(y,w-v);
            if (leaf) {
                Bits sample = example(s, rest, r-v, xx, yy);
                LOOP group.a[l] |= rep.a[l] ^ sample.a[l];
            }
            if (n > 2)
                join(&group, loss(s, rest, n-1, t, r-v, xx, yy, leaf ? h-1 : h, fixed));
        }
        if (!j) out = group;
        else meet(&out, group);
        if (!nonempty(out)) break;
    }
    if (slot) {
        slot->bits = out;
        slot->key = key;
#if TOTAL || TAIL
        slot->caps = caps;
#endif
    }
    return out;
}

/* Both lists start from a sorted set of hidden positions. Within each
   block of equal capacities take an initial segment. Keep the selected
   and remaining subsequences in order, with the selected one first. */
static inline U reorder(U c, I n, I select, I count) {
    U z = 0;
    I prev = 0, a = 0, b = count;
    for (I i = 0; i < n; ++i, c >>= CELL) {
        I w = c & MASK;
        if (select & (1U << i)) {
            if (w == prev) return 0;
            z |= (U)w << (CELL*a++);
        } else {
            prev = w;
            z |= (U)w << (CELL*b++);
        }
    }
    return z;
}

static inline I pop(I a) {
    I k = 0;
    while (a) { a &= a-1; ++k; }
    return k;
}

/* Test every fixed list possible on one reply branch. Shorter lists
   can be padded. Each step need only consider bits still in live. */
static Bits fixed_loss(Scan *s, U c, I n, I total, I r, I x, I y, I h, Bits live) {
    for (I set = 0; set < (1U << n); ++set) {
        if (pop(set) != n-h) continue;
        U ordered = reorder(c, n, set, n-h);
        if (!ordered) continue;
        meet(&live, loss(s, ordered, n, total, r, x, y, h, 1));
        if (!nonempty(live)) break;
    }
    return live;
}

/* Enumerate all first replies. One defeating reply suffices per bit. */
static Bits first_loss(Scan *s, U c, I n, I total, I r, I x, I y, I h, I first, Bits live) {
    Bits out = {{0}};
    if (!r || r == total) return out;
    if (!first) return fixed_loss(s, c, n, total, r, x, y, h, live);
    I w = c & MASK, t = total-w;
    for (I v = mx(r,t)-t; v <= mn(r,w); ++v) {
        Bits bad = first_loss(s, c >> CELL, n-1, t, r-v, top(x,v), top(y,w-v), h, first-1, live);
        join(&out, bad);
        LOOP live.a[l] &= ~bad.a[l];
        if (!nonempty(live)) break;
    }
    return out;
}

static Bits batches(Scan *s, U c, I n, I total, I r, I h, Bits live) {
    /* The empty first set already tested every one-list strategy. */
    for (I size = 1; size < n-h; ++size) {
        for (I set = 1; set < (1U << n); ++set) {
            if (pop(set) != size) continue;
            U ordered = reorder(c, n, set, size);
            if (!ordered) continue;
            live = first_loss(s, ordered, n, total, r, 0, 0, h, size, live);
            if (!nonempty(live)) return live;
        }
    }
    return live;
}

#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

API U storage(I slots) { return sizeof(Scan) + (U)slots * sizeof(Slot); }

API void init(Scan *s, I slots) {
    s->table = (Slot *)(s+1);
    s->size = slots;
#ifdef WF_TERMINAL
    for (I i = 0; i <= 6*CAP; ++i)
        for (I a = 0; a < HEIGHT; ++a)
            for (I b = 0; b < WIDTH && a+b+2 <= i; ++b) {
                I k = a*WIDTH+b;
                s->tri[i].a[k/64] |= 1ULL << (k%64);
            }
#endif
    for (I i = 0; i <= HEIGHT; ++i)
        for (I j = 0; j <= WIDTH; ++j)
            for (I u = 0; u < i; ++u)
                for (I v = 0; v < j; ++v) {
                    I b = u*WIDTH + v;
                    s->rect[i][j].a[b/64] |= 1ULL << (b%64);
                }
}

/* For 3 <= d <= n-3 require P >= d+2 and exact depth d. Then test
   every fixed set and every pair of lists with total budget d+1. */
API void test(Scan *s, U c, I n, I total, I r, I d, Bits *result) {
#if TAIL
    /* If the entire suffix of length n-d-1 is unit capacities,
       both hidden multisets are known from their sums. */
    if (((c >> ((d+1)*CELL)) & MASK) == 1) {
        Bits zero = {{0}};
        result[0] = result[1] = result[2] = zero;
        return;
    }
    s->first = r;
    s->second = total-r;
#elif TOTAL
    s->peak = mass(c & ((1U << (3*CELL))-1));
#endif
    I h = n-d;
    Bits live = loss(s, c, n, total, r, 0, 0, h-1, 1);
    if (nonempty(live)) {
        Bits defeated = loss(s, c, n, total, r, 0, 0, h, 0);
        LOOP live.a[l] &= ~defeated.a[l];
        if (nonempty(live)) meet(&live, loss(s, c, n, total, r, 0, 0, h+1, 0));
    }
    result[0] = live;
    if (nonempty(live)) live = fixed_loss(s, c, n, total, r, 0, 0, h-1, live);
    result[1] = live;
    if (nonempty(live)) live = batches(s, c, n, total, r, h-1, live);
    result[2] = live;
}

#if !TOTAL && !TAIL
/* For a partially read eight-column ledger, return the failure mask of
   each possible first question at total budget n-2.  All n capacities
   are still hidden. The queried values so far are summarized in x,y.
   The caller supplies n output masks. */
API void first_masks(Scan *s, U c, I n, I total, I r, I x, I y, Bits *result) {
    for (I i = 0; i < n; ++i) {
        I w = (c >> (i*CELL)) & MASK, left = total-w;
        U rest = drop(c, i);
        Bits bad = {{0}};
        for (I a = mx(r,left)-left; a <= mn(r,w); ++a) {
            join(&bad, loss(s, rest, n-1, left, r-a, top(x,a), top(y,w-a), 2, 0));
        }
        result[i] = bad;
    }
}
#endif
