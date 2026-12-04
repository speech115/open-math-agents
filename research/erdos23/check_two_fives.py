"""Explore the 22-edge exterior after check_full_triple_two_fives (Python 3.10+).

Vertices 0..10 are B; centres 9 and 10 have degree five. Vertices 11..18
are A, and 19..21 form the degree-eight triple adjacent to every vertex of A.
This finite search is independent of the Lean proof checker.
"""

from itertools import combinations, combinations_with_replacement, product


def add_edge(graph, i, j):
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent(graph, mask):
    return all(graph[i] & mask == 0 for i in members(mask))


def exteriors(common_size):
    # Common neighbours only see the centres and vertices outside the union.
    shared = range(common_size)
    exclusive_size = 5 - common_size
    left = range(common_size, 5)
    right = range(5, 5 + exclusive_size)
    outside = range(5 + exclusive_size, 9)
    fixed = [0] * 11
    for i in (*shared, *left):
        add_edge(fixed, 9, i)
    for i in (*shared, *right):
        add_edge(fixed, 10, i)

    # No edge can lie inside either neighbourhood of a centre.
    optional = [*product(left, right), *product(left, outside),
                *product(right, outside), *combinations(outside, 2)]
    for count in range(min(12, len(optional)) + 1):
        for edges in combinations(optional, count):
            graph = fixed.copy()
            for i, j in edges:
                if graph[i] & graph[j]:
                    break
                add_edge(graph, i, j)
            else:
                if any(not 2 <= graph[i].bit_count() <= 4 for i in (*left, *right)):
                    continue
                # Each shared vertex already sees both centres and can see
                # zero, one or two additional vertices, all in "outside".
                options = [sum(1 << j for j in choice) for n in range(3)
                           for choice in combinations(outside, n)]
                options = [mask for mask in options if independent(graph, mask)]
                # Relabel only the shared vertices to sort these masks.
                for pattern in combinations_with_replacement(options, common_size):
                    if 10 + count + sum(m.bit_count() for m in pattern) != 22:
                        continue
                    completed = graph.copy()
                    for i, mask in zip(shared, pattern):
                        for j in members(mask):
                            add_edge(completed, i, j)
                    if all(2 <= completed[i].bit_count() <= 4 for i in outside):
                        yield completed


def maximal_rows(graph, size):
    result = []
    for vertices in combinations(range(11), size):
        row = sum(1 << i for i in vertices)
        if not independent(graph, row):
            continue
        covered = row
        for i in vertices:
            covered |= graph[i]
        if covered == (1 << 11) - 1:
            result.append(row)
    return result


def extend_graph(exterior, rows):
    graph = exterior + [0] * 11
    for w, row in enumerate(rows, 11):
        for v in members(row):
            add_edge(graph, w, v)
        for t in range(19, 22):
            add_edge(graph, w, t)
    return graph


def check(common_size):
    layouts = compatible = unclosed = 0
    for exterior in exteriors(common_size):
        layouts += 1
        full = maximal_rows(exterior, 5)
        short = maximal_rows(exterior, 4)
        # The A-degrees sum to 63 and are at most eight. Thus exactly
        # seven rows have size five and one row has size four.
        for seven in combinations_with_replacement(full, 7):
            for eighth in short:
                graph = extend_graph(exterior, (*seven, eighth))
                if len(set(graph)) < 14:
                    continue
                if any(not 6 <= hood.bit_count() <= 8 for hood in graph):
                    continue
                if any(graph[v].bit_count() != 8 for v in (9, 10)):
                    continue
                compatible += 1
                # A second class of exactly three degree-eight twins gives
                # a cut by TwoFullTriples85.cut.
                if all(hood.bit_count() != 8 or graph.count(hood) != 3
                       for hood in set(graph) if hood != graph[19]):
                    unclosed += 1
    return layouts, compatible, unclosed


if __name__ == '__main__':
    print('common  exterior layouts  compatible extensions  without second triple')
    for common_size in (3, 4, 5):
        print(common_size, *check(common_size), flush=True)
