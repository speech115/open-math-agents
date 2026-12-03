"""Packing witnesses for the seven-singleton, isolated-five case of Erdős 23.

Labels 0,1,2,3 are the deficient vertices. The unique deficient edge is 1--2;
vertex 0 has degree five. The other three singletons have degree eight.
See SevenRows85.seven_row_frontier_85 and SevenRows85.pair_witness_bound.
Run with Python 3.10+; no external packages.
"""
from collections import Counter
from itertools import combinations, product


VERTICES = frozenset(range(7))
FULL = (4, 5, 6)
DEGREES = (5, 7, 7, 7, 8, 8, 8)


def witnesses(contacts, path):
    neighbors = [set() for _ in VERTICES]
    edges = [(1, 2)]
    edges.extend((v, w) for v, pair in zip(FULL, contacts) for w in pair)
    if path:
        edges.extend([(4, 5), (5, 6)])
    for v, w in edges:
        neighbors[v].add(w)
        neighbors[w].add(v)

    def independent(subset):
        return all(subset.isdisjoint(neighbors[v]) for v in subset)

    if any(not independent(row) for row in neighbors):
        return "triangle", None
    # Each pair class contributes either zero or two to a singleton's degree.
    # The triple contributes zero or three, so parity determines its trace Q.
    triple = {v for v in VERTICES if (DEGREES[v] - len(neighbors[v])) % 2}
    if not independent(triple) or len(triple) not in (0, 2, 4):
        return "triple trace", None
    # e(B)+35 = 4e(D)+6d_D(q), where 2d_D(q)=8-|Q|.
    if (len(edges) - 1 - len(triple)) % 4:
        return "edge congruence", None
    capacity = [(DEGREES[v] - len(neighbors[v]) - 3 * (v in triple)) // 2
                for v in range(7)]
    if min(capacity) < 0:
        return "negative degree budget", None

    # A pair representative has degree 8. If its trace on B is odd it is
    # adjacent to the triple, so triangle-freeness makes the two traces disjoint.
    traces = [trace for size in range(8) for vertices in combinations(sorted(VERTICES), size)
              if independent(trace := frozenset(vertices))
              and (size % 2 == 0 or trace.isdisjoint(triple))]
    for v in sorted(VERTICES):
        # Saturation forces a common neighbour of v and w. If neither a
        # singleton nor the triple supplies one, it must be in a pair class.
        targets = [w for w in sorted(VERTICES - neighbors[v] - {v})
                   if neighbors[v].isdisjoint(neighbors[w])
                   and not (v in triple and w in triple)]
        for group in combinations(targets, capacity[v] + 1):
            if all(len(trace.intersection(group)) <= 1 for trace in traces if v in trace):
                return "packing", (v, group)
    raise ValueError(f"Unexcluded configuration: {contacts=}, {path=}")


def main():
    # The two endpoints of the low edge cannot both neighbour a full singleton.
    options = [p for p in combinations(range(4), 2) if p != (1, 2)]
    counts = Counter()
    sizes = Counter()
    for path in (False, True):
        for contacts in product(options, repeat=3):
            reason, certificate = witnesses(contacts, path)
            counts[reason] += 1
            if certificate is not None:
                sizes[len(certificate[1])] += 1
    if sum(counts.values()) != 250 or counts["packing"] != 88:
        raise ValueError(f"Unexpected enumeration counts: {counts}")
    print("Labelled cores:", sum(counts.values()))
    print("Exclusions:", dict(sorted(counts.items())))
    print("Packing witnesses by target count:", dict(sorted(sizes.items())))


if __name__ == "__main__":
    main()
