/* Independently list every feasible split of two or three hidden columns.
   Assumes sorted hidden capacities and positive thresholds starting at 1.
   SPDX-License-Identifier: MIT */

#define WF_TERMINAL
#include "rank_grid.c"

static inline I direct_peak(I top3, I a, I b, I c) {
    I v[6] = {top3 & 15, (top3 >> 4) & 15, top3 >> 8, a, b, c};
    I sum = 0;
    for (I i = 0; i < 3; ++i) {
        I j = i;
        for (I k = i + 1; k < 6; k++)
            if (v[k] > v[j]) j = k;
        sum += v[j];
        v[j] = v[i];
    }
    return sum;
}
static int compare_one(Scan *s, I u, I v, I w, I r, I x, I y, U *stats) {
    Bits some = {{0}}, every = s->rect[HEIGHT][WIDTH];
    for (I a = 0; a <= u && a <= r; ++a) {
        for (I b = 0; b <= v && a + b <= r; ++b) {
            I d = r - a - b;
            if (d > w) continue;
            I sx = direct_peak(x, a, b, d);
            I sy = direct_peak(y, u - a, v - b, w - d);
            join(&some, s->rect[sx][sy]);
            meet(&every, s->rect[sx][sy]);
            stats[2]++;
        }
    }
    I c = u + (v << 4) + (w << 8), total = u + v + w;
    Bits got = w ? triple(s, c, total, r, x, y) : two(s, c, total, r, x, y);
    LOOP if ((some.a[l] ^ every.a[l]) != got.a[l]) {
        stats[3] = c;
        stats[4] = r;
        stats[5] = x;
        stats[6] = y;
        stats[7] = l;
        stats[8] = some.a[l] ^ every.a[l];
        stats[9] = got.a[l];
        return 0;
    }
    stats[w > 0]++;
    return 1;
}
static I draw(I *state, I size) {
    I x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    return x % size;
}
/* The direct comparison uses the precomputed rectangles. Check their
   membership against the threshold definition once per worker. */
API int rectangles(Scan *s) {
    for (I x = 0; x <= HEIGHT; ++x)
        for (I y = 0; y <= WIDTH; ++y)
            for (I k = 0; k < WORDS * 64; ++k) {
                I bit = (s->rect[x][y].a[k / 64] >> (k % 64)) & 1;
                if (bit != (k / WIDTH < x && k % WIDTH < y)) return 0;
            }
    return 1;
}

API int compare_all(Scan *s, I limit, I sample, I start, I step, U *stats) {
    if (limit < 1 || limit > CAP || step == 0 || start >= step) return 0;
    I seen[816], count = 0;
    for (I x = 0; x <= limit; x++)
        for (I y = 0; y <= x; y++)
            for (I z = 0; z <= y; z++)
                seen[count++] = x + (y << 4) + (z << 8);
    if (sample) {
        I seed = 41752;
        for (I i = 0; i < sample; i++) {
            I u = 1 + draw(&seed, limit);
            I v = 1 + draw(&seed, limit);
            I w = 1 + draw(&seed, limit);
            I t;
            if (u < v) {
                t = u;
                u = v;
                v = t;
            }
            if (u < w) {
                t = u;
                u = w;
                w = t;
            }
            if (v < w) {
                t = v;
                v = w;
                w = t;
            }
            if (!(i % 2)) w = 0;
            I r = draw(&seed, u + v + w + 1);
            I x = seen[draw(&seed, count)];
            I y = seen[draw(&seed, count)];
            if (!compare_one(s, u, v, w, r, x, y, stats)) return 0;
        }
    } else {
        for (I u = 1; u <= limit; u++)
            for (I v = 1; v <= u; v++)
                for (I w = 0; w <= v; w++)
                    for (I r = 0; r <= u + v + w; r++)
                        for (I i = start; i < count; i += step)
                            for (I j = 0; j < count; j++) {
                                if (!compare_one(s, u, v, w, r, seen[i], seen[j], stats))
                                    return 0;
                            }
    }
    return 1;
}
