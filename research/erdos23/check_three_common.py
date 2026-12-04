"""Direct check of the c=3 inequality in TwoFivesTypeCount22, without symmetry reduction.

Numbers 9 and 10 are the degree-five centres. A counterexample would need at
least twelve distinct exterior neighbourhoods and independent five-sets in total.
Run with Python 3.8 or newer. This computation is separate from the Lean proof.
"""

from collections import Counter
from itertools import combinations
from math import comb

verts = range(11)
left = set(range(5))
right = {0, 1, 2, 5, 6}
fixed = {(i, 9) for i in left} | {(i, 10) for i in right}
slots = [(i, j) for i, j in combinations(range(9), 2)
         if not ({i, j} <= left or {i, j} <= right)]
assert len(slots) == 19
freq = Counter()
choices = 0
for edges in combinations(slots, 12):
    choices += 1
    graph = [set() for _ in verts]
    for i, j in (*fixed, *edges):
        graph[i].add(j)
        graph[j].add(i)
    if any(not 2 <= len(graph[i]) <= 4 for i in range(9)):
        continue
    if any(graph[i] & graph[j] for i, j in (*fixed, *edges)):
        continue
    distinct = len({frozenset(n) for n in graph})
    independent = sum(all(j not in graph[i] for i, j in combinations(X, 2))
                      for X in combinations(verts,5))
    freq[distinct, independent] += 1
assert choices == comb(19, 12)
print("Labelled twelve-edge choices:", choices)
print("Admissible exteriors:", sum(freq.values()))
print("Neighbourhood types, independent five-sets, multiplicity:")
for (types, fives), count in sorted(freq.items()):
    print(types, fives, count)
print("Maximum combined count:", max(a + b for a, b in freq))
