"""Two small, independent exhaustive searches. Python 3.9+, standard library."""
from functools import lru_cache
from itertools import combinations
from math import prod


def grid_minimum(points):
    """Least length on the unit lattice, by choosing every optional vertex set."""
    required = set(points) | {(0, 0)}
    xmax, ymax = map(max, zip(*required))
    if min(map(min, required)) < 0 or (xmax + 1) * (ymax + 1) > 20:
        raise ValueError("Use a nonnegative integer grid of at most 20 vertices")
    optional = [(x, y) for x in range(xmax + 1) for y in range(ymax + 1)
                if (x, y) not in required]
    for count in range(len(optional) + 1):
        for choice in combinations(optional, count):
            live = required.union(choice)
            # Any one predecessor per nonroot vertex works. The coordinate
            # sum decreases strictly on tracing these choices backwards.
            if all((x - 1, y) in live or (x, y - 1) in live
                   for x, y in live if x or y):
                return len(live) - 1
    raise AssertionError("The full grid must connect")


def all_costs(tetrahedra, keep):
    """Enumerate all trees. Also score each tree restricted to the kept leaves.

    Return triples (volume, half surface area, restricted all-node volume).
    No branch of the enumeration depends on the scores or on the restriction.
    """
    n = len(tetrahedra)
    if not 1 <= n <= 8 or not 0 < keep < 1 << n:
        raise ValueError("Use one through eight tetrahedra")
    full = (1 << n) - 1

    @lru_cache(None)
    def charges(mask):
        # Use the actual corners, never a formula from a reduction.
        vertices = [p for i, tet in enumerate(tetrahedra)
                    if mask & (1 << i) for p in tet]
        x, y, z = (max(axis) - min(axis) for axis in zip(*vertices))
        return x*y*z, x*y + x*z + y*z

    @lru_cache(None)
    def totals(mask):
        volume, area = charges(mask)
        first = mask & -mask
        if mask == first:
            return ((volume, area, volume if mask & keep else 0),)
        # The child avoiding the first leaf uniquely identifies the split.
        # Keep all Cartesian products, even when their sums coincide.
        out = []
        rest = mask ^ first
        child = rest
        while child:
            left = totals(child)
            right = totals(mask ^ child)
            # A projected branch remains only if both children survive.
            survives = (child & keep) and ((mask ^ child) & keep)
            extra = charges(mask & keep)[0] if survives else 0
            out.extend((volume + a + b, area + c + d, extra + e + f)
                       for a, c, e in left for b, d, f in right)
            child = (child - 1) & rest
        return tuple(out)

    ans = totals(full)
    totals.cache_clear()
    charges.cache_clear()
    if len(ans) != prod(range(1, 2*n - 2, 2)):
        raise AssertionError("Wrong number of labeled trees")
    return ans
