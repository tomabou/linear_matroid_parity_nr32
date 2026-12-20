"""Check the width estimates and exhaustively test four examples over GF(2).
Usage: python3 tests/check_paper.py  (Python 3.10+, standard library).
Each column is encoded as an integer, bit i indicating row i.
This checks the examples only. It does not run the general algorithm.
"""
from itertools import chain


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def instance(pairs, r):
    assert rank(chain.from_iterable(pairs)) == r

    def independent(mask):
        cols = (x for j, pair in enumerate(pairs) if mask >> j & 1 for x in pair)
        return rank(cols) == 2 * mask.bit_count()

    valid = {mask for mask in range(1 << len(pairs)) if independent(mask)}
    greedy = 0
    for i in range(len(pairs)):
        if greedy | (1 << i) in valid:
            greedy |= 1 << i
    size = max(mask.bit_count() for mask in valid)
    optima = {mask for mask in valid if mask.bit_count() == size}

    def nearest(mask):
        return min((mask ^ m).bit_count() for m in valid
                   if m.bit_count() == mask.bit_count() + 1)

    return valid, greedy, optima, nearest


def check():
    # Boundaries of the width parameter, including very wide matrices.
    for r in (1, 2, 3, 5, 20, 127):
        for c in (0, 1, 2, 5, 33):
            boundary = 1 << (c * r)
            for n in (max(1, boundary - 1), boundary, boundary + 1):
                h = (n.bit_length() - 1) // r
                assert (1 << (h*r)) <= n < (1 << ((h+1)*r))
                assert 32*n <= 1 << ((6+2*h)*r)
                if n <= boundary:
                    assert h <= c
    print("Width estimates at powers of 2^r and their neighbors passed.")

    valid, start, opt, _ = instance([(1, 2), (0, 0), (1, 2)], 2)
    assert valid == {0, 1, 4} and start == 1 and opt == {1, 4}
    print("Repeated pair, either copy is optimal.")

    for name, pairs in (
        ("Disjoint singular union", [(5, 2), (7, 8), (1, 4)]),
        ("Length three", [(1, 2), (1, 4), (2, 8)]),
    ):
        valid, start, opt, nearest = instance(pairs, 4)
        assert start == 1 and opt == {6} and nearest(start) == 3
        assert 1 in valid and 2 in valid and 3 not in valid
        print(name, "greedy 1, optimum 2, distance 3")

    path = [(1, 2), (3, 4), (0, 1), (2, 3), (4, 5)]
    edges = [(i + a, i + b) for i in (0, 6) for a, b in path]
    edges += [(i, i + 1) for i in range(12, 26, 2)]
    pairs = [(1 << a, 1 << b) for a, b in edges]
    valid, start, opt, nearest = instance(pairs, 26)
    assert len(edges) == 17 and start.bit_count() == 11 and nearest(start) == 5
    assert start & 1023 == 3 | (3 << 5)
    for part in (31, 31 << 5):
        mid = start ^ part
        assert mid in valid and mid.bit_count() == 12 and nearest(mid) == 5
    end = start ^ 1023
    assert opt == {end} and end.bit_count() == 13
    print("Two paths", "greedy 11, optimum 13, distances 5 and 5 in either order")


if __name__ == "__main__":
    check()
