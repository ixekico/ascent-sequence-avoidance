"""Count ascent sequences avoiding 0121, with or without also forbidding 0120.

Run with Python 3.10+ using only the standard library.
Example: python verify_ascent.py --through 24 --brute-through 13
"""

from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb


@cache
def positive_blocks(smaller: int, length: int, rises: int) -> int:
    """Words on a fixed alphabet, starting at its maximum and using every letter."""
    if length <= smaller or rises < 0 or rises > smaller:
        return 0
    if smaller == 0:
        return 1
    old_length = length - 1
    return (
        positive_blocks(smaller, old_length, rises)
        + (rises + 1) * positive_blocks(smaller - 1, old_length, rises)
        + (old_length - rises) * positive_blocks(smaller - 1, old_length, rises - 1)
    )


def record_counts(limit: int, *, allow_zeros: bool) -> list[int]:
    @cache
    def block_weights(smaller: int, length: int) -> tuple[tuple[int, int], ...]:
        weights = [0] * length
        if allow_zeros:
            for positives in range(smaller + 1, length + 1):
                zeros = length - positives
                for rises in range(smaller + 1):
                    bare = positive_blocks(smaller, positives, rises)
                    nonrises = positives - 1 - rises
                    for extra in range(min(zeros, nonrises) + 1):
                        ascents = rises + extra
                        ways = comb(nonrises, extra) * comb(zeros + rises, ascents)
                        weights[ascents] += bare * ways
        else:
            for rises in range(smaller + 1):
                weights[rises] = positive_blocks(smaller, length, rises)
        return tuple((ascents, ways) for ascents, ways in enumerate(weights) if ways)

    @cache
    def next_records(length: int, stock: int, first_lower: int) -> int:
        if length == 0:
            return 1
        return sum(suffix(length, stock, lower) for lower in range(first_lower, stock))

    @cache
    def suffix(length: int, stock: int, lower: int) -> int:
        total = 0
        for used in range(min(lower, length - 1) + 1):
            label_choices = comb(lower, used)
            for size in range(used + 1, length + 1):
                for ascents, ways in block_weights(used, size):
                    total += label_choices * ways * next_records(
                        length - size, stock - used + ascents, lower - used
                    )
        return total

    counts = [1]
    for n in range(1, limit + 1):
        if allow_zeros:
            # Removing one leading zero accounts for all words starting with 00.
            count = counts[-1] + (suffix(n - 1, 1, 0) if n >= 2 else 0)
        else:
            count = 2 ** (n - 1)
            for prefix_length in range(2, n):
                for rises in range(1, prefix_length // 2 + 1):
                    count += comb(prefix_length, 2 * rises) * next_records(
                        n - prefix_length, rises, 0
                    )
        counts.append(count)
    return counts


def direct_counts(limit: int) -> tuple[list[int], list[int]]:
    """Test the four-index definition. No record decomposition is used."""
    pair = [1] + [0] * limit
    single = [1] + [0] * limit

    def visit(word: tuple[int, ...], rises: int, avoids_both: bool) -> None:
        n = len(word)
        single[n] += 1
        pair[n] += int(avoids_both)
        if n == limit:
            return
        ends_0120 = set()
        ends_0121 = set()
        for low, middle, high in combinations(word, 3):
            if low < middle < high:
                ends_0120.add(low)
                ends_0121.add(middle)
        for letter in range(rises + 2):
            if letter not in ends_0121:
                visit(word + (letter,), rises + int(word[-1] < letter),
                      avoids_both and letter not in ends_0120)

    if limit:
        visit((0,), 0, True)
    return pair, single


def counts_by_rank(limit: int, *, forbid_0120: bool) -> list[int]:
    """Extend one letter at a time, retaining the order of the available values."""
    if limit == 0:
        return [1]
    # For the prefix 0, only the positive value 1 is available and it is unused.
    states = {((False,), True, False): 1}
    counts = [1, 1]
    for _ in range(2, limit + 1):
        children = defaultdict(int)
        for (marked, last_zero, saw_high), multiplicity in states.items():
            if not forbid_0120 or not saw_high:
                children[marked, True, saw_high] += multiplicity
            for rank in range(len(marked)):
                lower = marked[:rank]
                # The last positive value is the least marked one.
                rise = last_zero or any(lower)
                # Used lower values become forbidden. Unused ones survive.
                updated = (False,) * lower.count(False) + (True,) + marked[rank + 1:]
                if rise:
                    updated += (False,)
                children[updated, False, saw_high or rank > 0] += multiplicity
        states = children
        counts.append(sum(states.values()))
    return counts


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=24)
    parser.add_argument("--brute-through", type=int, default=13)
    args = parser.parse_args()
    if not 0 <= args.brute_through <= args.through:
        parser.error("require 0 <= --brute-through <= --through")

    pair = record_counts(args.through, allow_zeros=False)
    single = record_counts(args.through, allow_zeros=True)
    direct_pair, direct_single = direct_counts(args.brute_through)
    for n in range(args.brute_through + 1):
        if (pair[n], single[n]) != (direct_pair[n], direct_single[n]):
            raise AssertionError(f"independent enumeration disagrees at n={n}")

    # Table 1 of Liu, Kitaev and Zhang (2026), with the empty word added.
    published_pair = [1, 1, 2, 5, 13, 34, 90, 244, 683, 1980, 5945, 18470]
    published_single = [1, 1, 2, 5, 14, 42, 133, 443, 1551, 5701, 21947, 88211]
    end = min(args.through + 1, len(published_pair))
    if pair[:end] != published_pair[:end] or single[:end] != published_single[:end]:
        raise AssertionError("enumeration disagrees with the published table")

    # This independent state space grows exponentially. Use it as a cross-check.
    rank_limit = min(args.through, 24)
    if pair[:rank_limit + 1] != counts_by_rank(rank_limit, forbid_0120=True):
        raise AssertionError("pair enumeration disagrees with the rank calculation")
    if single[:rank_limit + 1] != counts_by_rank(rank_limit, forbid_0120=False):
        raise AssertionError("single enumeration disagrees with the rank calculation")

    print("n\tpair_0120_0121\tsingle_0121")
    for n in range(args.through + 1):
        print(f"{n}\t{pair[n]}\t{single[n]}")
    print(f"Four-index enumeration agrees through n={args.brute_through}.")
    print(f"Published values agree through n={end - 1}.")
    print(f"Letter-by-letter rank calculation agrees through n={rank_limit}.")


if __name__ == "__main__":
    main()
