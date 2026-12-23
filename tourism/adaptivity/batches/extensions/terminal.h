/* Mixed threshold pairs at zero budget, in descending hidden-capacity order.
   See TERMINAL.md. Used only in the bounded-capacity build.
   SPDX-License-Identifier: MIT */
#ifndef WF_TERMINAL_H
#define WF_TERMINAL_H

_Static_assert(!TAIL && !TOTAL && CELL == 4, "positive bounded-capacity thresholds required");

static inline Bits two(Scan *s, U c, I total, I r, I x, I y) {
    I u = c & MASK, v = c >> CELL;
    I t = total - r;
    I xx = mass(x) - (x >> (2 * CELL)), yy = mass(y) - (y >> (2 * CELL));
    I a = mx(mass(x), (x & MASK) + r), b = mx(mass(y), (y & MASK) + t);
    I lowx = mx(a, xx + mx((r + 1) / 2, r - mn(v, r)));
    I lowy = mx(b, yy + mx((t + 1) / 2, t - mn(v, t)));
    I highx = mx(a, xx + mn(u, r)), highy = mx(b, yy + mn(u, t));
    Bits out = {{0}};
    if (lowx == highx && lowy == highy) return out;
    const Bits *all = &s->rect[lowx][lowy], *bbox = &s->rect[highx][highy];
    I ax = mx(a, xx + mx(r - mn(v, r), mn(v, r))), by = mx(b, yy + mx(t - mn(v, t), mn(v, t)));
    if (ax == highx || by == highy) {
        LOOP out.a[l] = bbox->a[l] ^ all->a[l];
    } else {
        const Bits *A = &s->rect[ax][highy], *B = &s->rect[highx][by], *T = &s->tri[xx + yy + u];
        LOOP out.a[l] = (A->a[l] | B->a[l] | (bbox->a[l] & T->a[l])) ^ all->a[l];
    }
    return out;
}

/* One row on three hidden columns, residual sum r. */
typedef struct {
    I min, max, base, a, b, one, two;
} Band;
static inline Band band(I x, I u, I v, I w, I r) {
    I a = mass(x) - (x >> (2 * CELL)), b = x & MASK;
    I base = mx(mass(x), r);
    I g = mx(r, w) - w;
    I low1 = mx((r + 2) / 3, mx((g + 1) / 2, mx(g, v) - v));
    I low2 = r - mn(w, r / 3);
    I low = mx(base, mx(a + low1, b + low2));
    I one = a + mn(r, u), two = b + mn(r, u + v);
    Band out = {low, mx(base, mx(one, two)), base, a, b, one, two};
    return out;
}
static inline int done(Band x, Band y, I u, I v, I w) {
    if (x.base == x.max || y.base == y.max || (x.two == x.max && y.two == y.max)) return 1;
    if (x.one == x.max && y.one == y.max) {
        I f = x.one - x.a, g = y.one - y.a;
        if (f <= v || g <= v || f + g <= u) return 1;
    }
    for (int phase = 0; phase < 2; phase++) {
        if (x.one == x.max && y.two == y.max) {
            I f = x.one - x.a, g = y.two - y.b;
            if (f <= w || g <= v + w || (f <= v && g <= u + w) || f + g <= u + v) return 1;
        }
        Band k = x;
        x = y;
        y = k;
    }
    return 0;
}
static inline Bits triple(Scan *s, U c, I total, I r, I x, I y) {
    I u = c & MASK, v = (c >> CELL) & MASK, w = c >> (2 * CELL);
    Band X = band(x, u, v, w, r), Y = band(y, u, v, w, total - r);
    Bits out = {{0}};
    if (X.min == X.max && Y.min == Y.max) return out;
    const Bits *all = &s->rect[X.min][Y.min];
    if (done(X, Y, u, v, w)) {
        const Bits *full = &s->rect[X.max][Y.max];
        LOOP out.a[l] = full->a[l] ^ all->a[l];
        return out;
    }
    /* Options using zero or three hidden entries in one row, or two
       hidden positions on both sides. */
    const Bits *a = &s->rect[X.max][Y.base], *b = &s->rect[X.base][Y.max],
               *d = &s->rect[X.two][Y.two];
    LOOP out.a[l] = a->a[l] | b->a[l] | d->a[l];
    if (X.one > X.base && Y.one > Y.base) {
        a = &s->rect[X.one][mn(Y.one, Y.a + v)];
        b = &s->rect[mn(X.one, X.a + v)][Y.one];
        const Bits *ab = &s->rect[X.one][Y.one], *t = &s->tri[X.a + Y.a + u];
        LOOP out.a[l] |= a->a[l] | b->a[l] | (ab->a[l] & t->a[l]);
    }
    if (X.one > X.base && Y.two > Y.base) {
        a = &s->rect[X.one][mn(Y.two, Y.b + v + w)];
        b = &s->rect[mn(X.one, X.a + w)][Y.two];
        d = &s->rect[mn(X.one, X.a + v)][mn(Y.two, Y.b + u + w)];
        const Bits *ab = &s->rect[X.one][Y.two], *t = &s->tri[X.a + Y.b + u + v];
        LOOP out.a[l] |= a->a[l] | b->a[l] | d->a[l] | (ab->a[l] & t->a[l]);
    }
    if (X.two > X.base && Y.one > Y.base) {
        a = &s->rect[mn(X.two, X.b + v + w)][Y.one];
        b = &s->rect[X.two][mn(Y.one, Y.a + w)];
        d = &s->rect[mn(X.two, X.b + u + w)][mn(Y.one, Y.a + v)];
        const Bits *ab = &s->rect[X.two][Y.one], *t = &s->tri[X.b + Y.a + u + v];
        LOOP out.a[l] |= a->a[l] | b->a[l] | d->a[l] | (ab->a[l] & t->a[l]);
    }
    LOOP out.a[l] ^= all->a[l];
    return out;
}

#endif
