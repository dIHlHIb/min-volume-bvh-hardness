"""Check both thresholds using integer vertices and two exhaustive searches."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from exhaustive import all_costs, grid_minimum


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def mesh(points, m):
    """Return the integer tetrahedra in sector order."""
    scale = 2*m
    tips = sorted(((m - 2*x, m - 1 - 2*y) for x, y in points),
                  key=lambda xy: Fraction(xy[1], xy[0]))
    chain = [(scale, 0, 0)]
    for i, (x, y) in enumerate(tips):
        if i:
            a, b = tips[i-1]
            chain.append((x+a, y+b, 0))
        chain.append((scale*x, scale*y, 0))
    chain.append((0, scale, 0))
    o, z = (0, 0, 0), (0, 0, scale)
    cells = []
    for p, q in zip(chain, chain[1:]):
        # Strict first-quadrant ray order gives disjoint sector interiors.
        require(min(p + q) >= 0 and p[0]*q[1] > p[1]*q[0], (p, q))
        cells.append((o, z, p, q))
    for i, j in combinations(range(len(cells)), 2):
        shared = set(cells[i]) & set(cells[j])
        require(len(shared) == 2 + (j == i+1), (i, j, shared))
    boxes = Counter(tuple(map(max, zip(*t))) for t in cells)
    wanted = Counter({(scale*x, scale*y, scale): 2 for x, y in tips})
    require(boxes == wanted and len(set(chain)) == len(chain), points)
    return cells


def check(points):
    n = len(points)
    u = max(map(max, points))
    m = (n + 1)*(2*u + 1)**2 + 4
    f = 2*m
    s = sum(x+y for x, y in points)
    d = (n-1)*2*u*(2*u+1)
    cells = mesh(points, m)
    scores = all_costs(cells, sum(1 << i for i in range(0, 2*n, 2)))
    length = grid_minimum(points)
    pairs = [(m - 2*x, m - 1 - 2*y) for x, y in points]
    leaves = sum(x*y for x, y in pairs)
    # For every tree, including trees that split several pairs at the root.
    require(all(v - r >= 2*f**3*leaves for v, _, r in scores), points)
    best = []
    for column, unit in enumerate((f**3, f**2)):
        h = m + column
        one_each = sum(x*y + column*(x+y) for x, y in pairs)
        c = 3*one_each + (n-1)*(h*(h-1) - column) - 2*h*s
        optimum = min(t[column] for t in scores)
        quotient, remainder = divmod(optimum, unit)
        require(remainder == 0, points)
        decoded, residual = divmod(quotient - c, 2*h)
        require(decoded == length and residual <= d < 2*h, points)
        for budget in (length - 1, length):
            threshold = unit*(c + 2*h*budget + d)
            require((optimum <= threshold) == (length <= budget),
                    (points, column, budget, threshold, optimum))
        best.append(quotient)
    ties = sum(v == best[0]*f**3 for v, _, _ in scores)
    base = 3*leaves + (n-1)*m*(m-1) - 2*m*s
    yes = base + 2*m*length + d
    return (length, len(scores), best[0], ties, best[1], yes-2*m, yes,
            best[0]*f**3)


def main():
    grid = tuple(product(range(3), repeat=2))
    small = [p for size in (1, 2, 3) for p in combinations(grid, size)]
    small += [((0, 0), (1, 1), (2, 2), (3, 3)),
              ((0, 3), (1, 2), (2, 1), (3, 0)),
              ((0, 0), (1, 0), (0, 1), (1, 1))]
    total = sum(check(p)[1] for p in small)
    example = check(((0, 0), (1, 1), (2, 0), (2, 2)))
    length, count, volume, ties, area, no, yes, scaled = example
    require((length, count, volume, ties, area, scaled) ==
            (5, 135135, 240810, 9, 244611, 4135553424720), example)
    print(f"PASS   {1+len(small)} instances, {total+count} labeled trees")
    print(f"Example   L={length}, trees={count}, volume={volume}, ties={ties}")
    print(f"K=4   {volume} > {no}   NO")
    print(f"K=5   {volume} <= {yes}   YES")
    print(f"Integer volume={scaled}, unscaled half surface area={area}")


if __name__ == "__main__":
    main()
