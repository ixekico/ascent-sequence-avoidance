"""Compare the 0122 continued fraction, rank recurrence, and four-index definition."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb, factorial


def rank_counts(limit: int) -> list[int]:
    """The state (m,-1) ends in zero. Other states remember a high-letter rank."""
    if limit == 0:
        return [1]
    states = {(0, -1): 1}
    counts = [1, 1]
    for _ in range(2, limit + 1):
        children = Counter()
        for (m, i), ways in states.items():
            children[m, -1] += ways
            children[m + int(i == -1), 0] += ways
            for rank in range(m):
                children[m - int(rank < i), rank] += ways
        states = children
        counts.append(sum(states.values()))
    return counts


def continued_fraction(limit: int, depth: int) -> list[int]:
    """Expand the depth-N fraction using exact integer power-series arithmetic."""
    tail = [0] * (limit + 1)
    for j in range(depth, 0, -1):
        diagonal = [0] * (limit + 1)
        for k in range(min(j, limit) + 1):
            diagonal[k] = (-1) ** k * comb(j, k)
        if limit >= 1:
            diagonal[1] -= 2
        # Subtract x²(1-(1-x)^j) times the tail.
        for k in range(1, min(j, limit - 2) + 1):
            weight = (-1) ** k * comb(j, k)
            for n in range(k + 2, limit + 1):
                diagonal[n] += weight * tail[n - k - 2]
        inverse = [1]
        for n in range(1, limit + 1):
            inverse.append(-sum(diagonal[k] * inverse[n - k] for k in range(1, n + 1)))
        tail = inverse

    answer = [1] * (limit + 1)
    for n in range(2, limit + 1):
        answer[n] = answer[n - 1] + tail[n - 2]
    return answer


def direct_counts(limit: int) -> list[int]:
    counts = [1] + [0] * limit

    def visit(w: tuple[int, ...], rises: int) -> None:
        n = len(w)
        counts[n] += 1
        if n == limit:
            return
        forbidden = {c for a, b, c in combinations(w, 3) if a < b < c}
        for z in range(rises + 2):
            if z not in forbidden:
                visit(w + (z,), rises + int(w[-1] < z))

    if limit:
        visit((0,), 0)
    return counts


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=80)
    parser.add_argument("--brute-through", type=int, default=13)
    args = parser.parse_args()
    if min(args.through, args.brute_through) < 0:
        parser.error("lengths must be nonnegative")
    n = args.through
    rank = rank_counts(n)
    cf = continued_fraction(n, n // 3 + 1)
    if rank != cf:
        raise AssertionError("continued fraction and rank recurrence disagree")
    direct_limit = min(n, args.brute_through)
    if direct_counts(direct_limit) != rank[:direct_limit + 1]:
        raise AssertionError("four-index check disagrees")
    published = [1, 1, 2, 5, 14, 42, 133, 442, 1536, 5564, 20948]
    end = min(n + 1, len(published))
    if rank[:end] != published[:end]:
        raise AssertionError("Mansour and Shabani's published coefficients disagree")
    for depth in range((n - 2) // 3 + 1):
        first_error = 3 * depth + 2
        approx = continued_fraction(first_error, depth)
        if approx[:-1] != rank[:first_error] or rank[first_error] - approx[-1] != factorial(depth):
            raise AssertionError(f"first truncation error disagrees at depth {depth}")
    for k in sorted({0, 8, 10, 11, 12, 13, 16, 20, 24, n}):
        if k <= n:
            print(f"a({k}) = {rank[k]}")
    print(f"Continued fraction and rank recurrence agree through n={n}.")
    print(f"Four-index enumeration agrees through n={direct_limit}.")
    print(f"Published coefficients agree through n={end - 1}.")
    if n >= 2:
        print(f"First omitted coefficient agrees through depth {(n - 2) // 3}.")


if __name__ == "__main__":
    main()
