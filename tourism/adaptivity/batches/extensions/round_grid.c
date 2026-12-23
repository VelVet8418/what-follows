/* Synthetic rank-three search. Reuse the exact threshold masks and cache.
   The separate entry point returns nested obstruction sets, one for each
   number of batches. Only the bounded-capacity key is used here.
   SPDX-License-Identifier: MIT */
#include "rank_grid.c"
_Static_assert(!TAIL && !TOTAL, "round search requires the bounded-capacity key");

static Bits lists_loss(Scan *, U, I, I, I, I, I, I, I, Bits);

/* Read a prescribed initial segment without changing it in response to
   individual replies. At its end a fresh choice of list becomes available. */
static Bits replies_loss(Scan *s, U c, I n, I total, I r, I x, I y, I h,
                         I rounds, I left, Bits live) {
    Bits out = {{0}};
    if (!r || r == total) return out;
    if (!left) return lists_loss(s, c, n, total, r, x, y, h, rounds, live);
    I w = c & MASK, t = total-w;
    for (I v = mx(r,t)-t; v <= mn(r,w); ++v) {
        Bits bad = replies_loss(s, c >> CELL, n-1, t, r-v, top(x,v), top(y,w-v),
                                h, rounds, left-1, live);
        join(&out, bad);
        LOOP live.a[l] &= ~bad.a[l];
        if (!nonempty(live)) break;
    }
    return out;
}

/* Within each branch pad with fresh queries to use the entire remaining
   budget. Split a long first list into shorter ones as necessary. Thus
   when rounds <= budget we may insist on exactly that many nonempty lists.
   The incoming c is sorted and all masks returned are subsets of live. */
static Bits lists_loss(Scan *s, U c, I n, I total, I r, I x, I y, I h,
                       I rounds, Bits live) {
    I budget = n-h;
    if (rounds >= budget) {
        meet(&live, loss(s, c, n, total, r, x, y, h, 0));
        return live;
    }
    if (rounds == 1) return fixed_loss(s, c, n, total, r, x, y, h, live);
    Bits forced = loss(s, c, n, total, r, x, y, h, 0);
    meet(&forced, live);
    LOOP live.a[l] &= ~forced.a[l];
    for (I z = 1; z <= budget-rounds+1 && nonempty(live); ++z) {
        I size = (rounds+1 == budget ? 3-z : z);
        for (I set = 1; set < (1U << n); ++set) {
            if (pop(set) != size) continue;
            U ordered = reorder(c, n, set, size);
            if (!ordered) continue;
            live = replies_loss(s, ordered, n, total, r, x, y, h, rounds-1, size, live);
            if (!nonempty(live)) break;
        }
    }
    join(&live, forced);
    return live;
}

/* d in [4,n-2], n in [6,9]. Return thresholds with D=d and,
   successively, P>d, F>d, B_2>d, ..., B_6>d. */
API void rounds_test(Scan *s, U c, I n, I total, I r, I d, Bits *out) {
    Bits live = {{0}};
    I h = n-d;
    if (((c >> (d*CELL)) & MASK) > 1) {
        live = loss(s, c, n, total, r, 0, 0, h, 1);
        if (nonempty(live)) {
            Bits defeated = loss(s, c, n, total, r, 0, 0, h, 0);
            LOOP live.a[l] &= ~defeated.a[l];
            if (nonempty(live)) meet(&live, loss(s, c, n, total, r, 0, 0, h+1, 0));
        }
    }
    out[0] = live;
    for (I a = 1; a <= 6; ++a) {
        if (nonempty(live)) live = lists_loss(s, c, n, total, r, 0, 0, h, a, live);
        out[a] = live;
    }
}

/* Extreme case. Can even two reads share a list on every hardest path?
   A depth-n-2 win with n-3 lists permits the first pair either now or
   after one more answer. Test only that diagonal of the full grid. */
API void diagonal(Scan *s, U c, I n, I total, I r, Bits *out) {
    Bits live = {{0}};
    if (((c >> ((n-2)*CELL)) & MASK) > 1) {
        live = loss(s, c, n, total, r, 0, 0, 2, 1);
        if (nonempty(live)) {
            Bits bad = loss(s, c, n, total, r, 0, 0, 2, 0);
            LOOP live.a[l] &= ~bad.a[l];
            if (nonempty(live)) live = lists_loss(s, c, n, total, r, 0, 0, 2, n-3, live);
        }
    }
    *out = live;
}

#include "focus_grid.h"
