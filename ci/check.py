#!/usr/bin/env python3
"""Check the block systems and arithmetic in the fifteen-vertex article.

Only the Python standard library is needed. The design and arithmetic
checks are exhaustive in their stated domains. Hypergraph examples are
regression tests for the identities, not a search for a proof.
"""

from collections import Counter
from itertools import combinations as choose, product
from math import comb as C
from random import Random


def require(condition, note="check failed"):
    if not condition:
        raise ValueError(note)


def packing(blocks, n, k, size):
    require(len(blocks) == size, "block count")
    faces = set()
    for block in blocks:
        require(len(block) == k and len(set(block)) == k, "block size")
        require(all(0 <= x < n for x in block), "point outside ground")
        for f in choose(sorted(block), k - 1):
            require(f not in faces, "repeated face")
            faces.add(f)
    require(len(faces) == size * k, "face count")


def systems():
    bases = [(0, 1, 2, 6), (0, 2, 4, 10), (0, 1, 3, 4), (0, 1, 5, 10),
             (0, 3, 7, 10), (0, 1, 7, 8), (0, 1, 9, 13), (0, 1, 11, 12),
             (0, 5, 6, 11), (0, 2, 5, 7), (0, 2, 9, 11), (0, 3, 6, 9),
             (1, 3, 5, 9)]
    b14 = [tuple(sorted((x + i) % 14 for x in b))
           for b in bases for i in range(0, 14, 2)]
    b13 = [tuple(x - 1 for x in b) for b in b14 if 0 not in b]
    t14 = [(a - 1, b - 1, c - 1) for a, b, c in choose(range(1, 15), 3)
           if a ^ b ^ c == 0]
    colors = [[(i, 5), ((i + 1) % 5, (i - 1) % 5),
               ((i + 2) % 5, (i - 2) % 5)] for i in range(5)]
    b12 = [(a, b, c + 6, d + 6) for matching in colors
           for (a, b), (c, d) in product(matching, repeat=2)]
    b12 += [tuple(x + offset for x in range(6) if x not in pair)
            for pair in colors[0] for offset in (0, 6)]
    for blocks, n, k, count in [(b12, 12, 4, 51), (b13, 13, 4, 65),
                                (b14, 14, 4, 91), (t14, 14, 3, 28)]:
        packing(blocks, n, k, count)
        print(f"order {n}, block size {k}, {count} blocks, {k * count} distinct faces")
    require(13 * len(t14) == C(14, 3) and 11 * len(b14) == C(14, 4))
    return t14, b14


def moment_constants(linear=2816, constant=891835, factor=4290):
    # The correction for a four-set is read in two ways.
    for j in range(5):
        require(2 * max(j - 1, 0) == C(j, 2) + int(j in (2, 3)))
        require((4 - j) * max(j - 1, 0) == 2 * int(j in (2, 3)))
    for a in range(14):
        require((8 - 3*a)**2 == 9*(a - 2)*(a - 3) - 3*a + 10)
        require((a - 2)*(a - 3) >= 0)
    # All local inputs to the square bound, including unrealizable ones.
    for x, y, z in product(range(13), repeat=3):
        for c in range(13):
            b = c - 12 + x + y + z
            if b >= 0:
                require(3*(c - 4)**2 <=
                        sum((8 - 3*a)**2 for a in (x, y, z)) + 48*b)
    # Test the affine identity on its origin and basis vectors, and on
    # every possible number of missing triples.
    require(13*15*11 == 2145 and 4*12 + 13*11 == 191)
    for d, e, z, m in product(range(456), range(2), range(2), range(2)):
        h = 455 - d
        twice_n = 2*(C(15, 4) - 12*d) + 6*d - 3*C(15, 2) + e + z
        variance = 13*(18*e - 9*d + 1050)//3 + 32*z
        discrepancy = 191*twice_n - (2*variance + 32*twice_n - 32*h) - 2*2145*m
        require(discrepancy == linear*h - constant - factor*m + 3*e + 95*z)
    require(linear*360 > constant + factor*28)
    print("Multiplicities, local squares, double average and coefficient identity verified.")


def arithmetic(degree=72, floors=(27, 45, 71)):
    # Increment by cloning and the degree sum.
    for t in range(C(14, 3) + 1):
        if t <= 224:
            require(275 - t >= 51)
        else:
            minimum_max = (3*t + 13)//14
            require(minimum_max >= 49)
            require(minimum_max >= 50 or minimum_max < C(13, 2))
    require(degree == 51 + 1 + 2*10)
    require(C(5, 2)*2 == 20)
    # A packing uses 4m distinct triples.
    for m in range(456//4 + 1):
        for h in range(276 + 3*m, 456):
            if 2816*h <= 891835 + 4290*m:
                require(m <= 27 and h <= 357 and 3*h < 15*degree)
    for a, blocks, k, floor in zip((12, 13, 14), (51, 65, 91), (1, 1, 2), floors):
        inactive = 15 - a
        pairs = C(a, 2)
        twice = lambda z: (2*C(a, 4) - (2*(a - 3) - 3*k)*z - C(k + 1, 2)*pairs)
        allowed = [z for z in range(C(a, 3) + 1)
                   if twice(z)*blocks <= 54*C(a, 4)]
        require(min(allowed) == floor)
        for z in allowed:
            # Use the original quadratic graph bound instead of the
            # article's linear relaxations. Each r_i is integral.
            cap = max(i for i in range(pairs + 1) if 4*i*i <= a*a*i + 3*a*z)
            for r in range(inactive*cap + 1):
                # Any admissible y is at least this large.
                y = max(0, a*degree - 3*(C(a, 3) - z) - 2*r)
                if y > a*C(inactive, 2):
                    continue
                require((inactive - 1)*r + 9*y > (2*pairs + 45)*C(inactive, 2),
                        f"unexcluded counts {a} {z} {r} {y}")
        print(f"active points {a}, z >= {floor}, all integral cases excluded")


def sample_tests(t14):
    rng = Random(71915)
    pts = list(range(15))
    triples = list(choose(pts, 3))
    fours = [(q, list(choose(q, 3))) for q in choose(pts, 4)]
    cyclic = {f for f in triples if len({x//5 for x in f}) == 3 or
              any(sum(x//5 == i for x in f) == 2 and
                  sum(x//5 == (i+1) % 3 for x in f) == 1 for i in range(3))}
    require(len(cyclic) == 275 and not any(set(fs) <= cyclic for _, fs in fours))
    examples = [set(), set(triples), cyclic, cyclic | set(triples[::4])]
    examples += [set(rng.sample(triples, h))
                 for h in (1, 149, 275, 339, 348, 354, 357, 359, 360, 361, 454)]
    for present in examples:
        missing = set(triples) - present
        full = [(q, fs) for q, fs in fours if set(fs) <= present]
        co = Counter(f for _, fs in full for f in fs)
        mult = Counter(i for f in missing for i in choose(f, 2))
        d, n = len(missing), len(full)
        e = sum((mult[i]-2)*(mult[i]-3)//2 for i in choose(pts, 2))
        z = sum(len(set(fs) & missing) in (2, 3) for _, fs in fours)
        require(2*n == 2415 - 18*d + e + z)
        corrections = Counter()
        for _, fs in fours:
            j = len(set(fs) & missing)
            for f in set(fs) & present:
                corrections[f] += max(0, j - 1)
        require(sum(corrections.values()) == 2*z)
        for f in present:
            require(co[f] == 12 - sum(mult[i] for i in choose(f, 2)) + corrections[f])
        variance = sum((co[f] - 4)**2 for f in present)
        require(variance <= 78*e - 39*d + 4550 + 32*z)
        for v in pts:
            link = {tuple(x for x in q if x != v) for q, _ in full if v in q}
            perm = [x for x in pts if x != v]
            rng.shuffle(perm)
            p = link & {tuple(sorted(perm[i] for i in t)) for t in t14}
            survivors = sum(v not in q and not p.intersection(fs) for q, fs in full)
            require(survivors == n - len(link) - sum(co[f] - 1 for f in p))
    print(f"Cyclic construction and identities checked on {len(examples)} test families.")


def negative(t14, b14):
    bad = [lambda: packing(b14[:-1], 14, 4, 91),
           lambda: packing(b14[:-1] + [b14[0]], 14, 4, 91),
           lambda: packing(t14[:-1] + [(0, 0, 1)], 14, 3, 28),
           lambda: packing(t14[:-1] + [(0, 7, 14)], 14, 3, 28),
           lambda: moment_constants(linear=2817),
           lambda: moment_constants(constant=891834),
           lambda: moment_constants(factor=4289),
           lambda: arithmetic(degree=71),
           lambda: arithmetic(floors=(28, 45, 71))]
    for test in bad:
        try:
            test()
        except ValueError:
            continue
        raise RuntimeError("negative control unexpectedly passed")
    print(f"All {len(bad)} altered inputs rejected.")


if __name__ == "__main__":
    triples, quads = systems()
    moment_constants()
    arithmetic()
    sample_tests(triples)
    negative(triples, quads)
