"""Exact counts for 0120-avoiding ascent sequences, using only Python 3.10+.

Run: python verify_0120.py --through 24 --brute-through 13 --reverse-through 16 --slices 3
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb


UNUSED = -2
CLEAR = -1
State = tuple[int, tuple[int, ...]]
INITIAL: State = (0, (CLEAR, UNUSED))


@cache
def transitions(state: State) -> tuple[tuple[bool, State], ...]:
    """One transition per available value, listed in increasing value order."""
    last, witnesses = state
    choices = []
    for chosen in range(len(witnesses)):
        survivors = [i for i, w in enumerate(witnesses) if w < 0 or w >= chosen]
        rank = {old: new for new, old in enumerate(survivors)}
        result = []
        for i in survivors:
            w = witnesses[i]
            if i < chosen and w != UNUSED:
                result.append(rank[chosen])
            elif i == chosen and w == UNUSED:
                result.append(CLEAR)
            else:
                result.append(rank[w] if w >= 0 else w)
        rise = last < chosen
        if rise:
            result.append(UNUSED)
        choices.append((rise, (rank[chosen], tuple(result))))
    return tuple(choices)


def rank_counts(limit: int) -> list[int]:
    counts = [1]
    if limit == 0:
        return counts
    states = {INITIAL: 1}
    counts.append(1)
    for _ in range(2, limit + 1):
        children = Counter()
        for state, ways in states.items():
            for _, child in transitions(state):
                children[child] += ways
        states = children
        counts.append(sum(states.values()))
    return counts


def four_index_counts(limit: int) -> list[Counter[int]]:
    """Literal pattern test, refined by the number of adjacent nonrises."""
    counts = [Counter() for _ in range(limit + 1)]
    counts[0][0] = 1

    def visit(word: tuple[int, ...], rises: int) -> None:
        n = len(word)
        counts[n][n - 1 - rises] += 1
        if n == limit:
            return
        forbidden = {a for a, b, c in combinations(word, 3) if a < b < c}
        for value in range(rises + 2):
            if value not in forbidden:
                visit(word + (value,), rises + int(word[-1] < value))

    if limit:
        visit((0,), 0)
    return counts


def reverse_counts(limit: int) -> list[int]:
    """Prepend actual integers while counting the ascents still needed on the left."""
    blocked = -3
    counts = [1] + [0] * limit
    for total_rises in range(limit):
        states = Counter()
        for last in range(total_rises + 1):
            marks = [UNUSED] * (total_rises + 1)
            marks[last] = CLEAR
            states[total_rises, last, tuple(marks)] = 1
        for length in range(1, limit + 1):
            children = Counter()
            steps_left = limit - length
            for (r, first, marks), ways in states.items():
                if r == 0:
                    # The only remaining prefix consists of zeros.
                    for n in range(length, limit + 1):
                        counts[n] += ways
                    continue
                # If every remaining prepend must drop, the drops start at r.
                if r == steps_left and first != r:
                    continue
                for x in range(r + 1):
                    remaining = r - int(x < first)
                    if x > remaining or remaining >= steps_left or marks[x] == blocked:
                        continue
                    if remaining == steps_left - 1 and x != remaining:
                        continue
                    updated = list(marks[:remaining + 1])
                    for a, witness in enumerate(updated):
                        if a < x and witness not in (UNUSED, blocked):
                            # x starts a forbidden smaller--larger pair before a
                            # later a exactly when its old larger witness exceeds x.
                            updated[a] = blocked if witness > x else x
                        elif witness > remaining:
                            updated[a] = remaining + 1
                    if updated[x] == UNUSED:
                        updated[x] = CLEAR
                    children[remaining, x, tuple(updated)] += ways
            states = children
    return counts


def slice_fraction(nonrises: int) -> tuple[list[int], int]:
    """Return P(x), h for the complete (all-length) slice P(x)/(1-x)^h."""
    @cache
    def tails(state: State, left: int) -> dict[int, int]:
        # Laurent polynomials in q = 1-x. Only a rise self-loop divides by q.
        value = Counter({0: 1}) if left == 0 else Counter()
        loop = False
        for rise, target in transitions(state):
            if rise and target == state:
                loop = True
                continue
            if not rise and left == 0:
                continue
            for exponent, weight in tails(target, left - int(not rise)).items():
                value[exponent] += weight
                value[exponent + 1] -= weight
        return {e - int(loop): c for e, c in value.items() if c}

    tail = tails(INITIAL, nonrises)
    order = -min(tail)
    numerator = [0] * (max(tail) + order + 2)
    for e, weight in tail.items():
        power = e + order
        for i in range(power + 1):
            # The initial zero contributes x.
            numerator[i + 1] += weight * (-1) ** i * comb(power, i)
    while numerator and not numerator[-1]:
        numerator.pop()
    tails.cache_clear()
    return numerator, order


def coefficients(numerator: list[int], order: int, limit: int) -> list[int]:
    return [
        sum(p * comb(n - j + order - 1, order - 1)
            for j, p in enumerate(numerator[:n + 1]))
        for n in range(limit + 1)
    ]


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=24)
    parser.add_argument("--brute-through", type=int, default=13)
    parser.add_argument("--reverse-through", type=int, default=16)
    parser.add_argument("--slices", type=int, default=3)
    args = parser.parse_args()
    if min(args.through, args.brute_through, args.reverse_through, args.slices) < 0:
        parser.error("all limits must be nonnegative")

    counts = rank_counts(args.through)
    transitions.cache_clear()
    brute_limit = min(args.brute_through, args.through)
    direct = four_index_counts(brute_limit)
    for n, row in enumerate(direct):
        if sum(row.values()) != counts[n]:
            raise AssertionError(f"four-index enumeration disagrees at n={n}")
    published = [1, 1, 2, 5, 14, 42, 133, 443, 1552, 5721, 22178, 90259]
    end = min(len(counts), len(published))
    if counts[:end] != published[:end]:
        raise AssertionError("the published coefficients disagree")
    reverse_limit = min(args.reverse_through, args.through)
    if counts[:reverse_limit + 1] != reverse_counts(reverse_limit):
        raise AssertionError("right-to-left enumeration disagrees")

    print("n\tavoiding_0120")
    for n, count in enumerate(counts):
        print(f"{n}\t{count}")
    print(f"Published counts agree through n={end - 1}.")
    print(f"Literal four-index enumeration agrees through n={brute_limit}.")
    print(f"Right-to-left enumeration agrees through n={reverse_limit}.")
    for d in range(args.slices + 1):
        numerator, order = slice_fraction(d)
        if order != comb(d + 2, 2) or sum(numerator) != 1:
            raise AssertionError(f"pole order or leading coefficient disagrees at d={d}")
        predicted = coefficients(numerator, order, brute_limit)
        if any(predicted[n] != direct[n][d] for n in range(1, len(direct))):
            raise AssertionError(f"fixed-nonrise slice disagrees at d={d}")
        print(f"d={d}, power of (1-x)={order}, numerator (constant first)={numerator}")


if __name__ == "__main__":
    main()
