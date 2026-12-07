"""Certify the two smallest odd-cycle counts and all equality cases in finite hosts.

Run with Python 3.10 or later. The search starts from the empty graph.
A graph is the tuple of bit masks of the red neighbours of its vertices.
"""

from functools import lru_cache
from itertools import product
from math import comb, factorial, perm


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def complement(graph):
    full = (1 << len(graph)) - 1
    return tuple(full ^ (1 << i) ^ row for i, row in enumerate(graph))


def twins(graph):
    """Each transposition within one class fixes the graph."""
    groups = []
    for i, row in enumerate(graph):
        for group in groups:
            j = group[0]
            if (row ^ graph[j]) & ~((1 << i) | (1 << j)) == 0:
                group.append(i)
                break
        else:
            groups.append([i])
    return groups


def canonical(graph):
    """Refine ordered cells by neighbor counts and individualize when needed."""
    twin_masks = [sum(1 << i for i in group) for group in twins(graph)]

    def search(cells):
        while True:
            refined = []
            for cell in cells:
                buckets = {}
                for i in vertices(cell):
                    key = tuple((graph[i] & x).bit_count() for x in cells)
                    buckets[key] = buckets.get(key, 0) | (1 << i)
                refined.extend(buckets[key] for key in sorted(buckets))
            if len(refined) == len(cells):
                break
            cells = refined

        for index, cell in enumerate(cells):
            choices = [cell & mask for mask in twin_masks if cell & mask]
            if len(choices) > 1:
                children = []
                for mask in choices:
                    bit = mask & -mask
                    partition = cells[:index] + [bit, cell ^ bit] + cells[index + 1:]
                    children.append(search(partition))
                return min(children)
        order = [i for cell in cells for i in vertices(cell)]
        return tuple(sum(1 << j for j, v in enumerate(order) if graph[u] >> v & 1)
                     for u in order)

    return search([(1 << len(graph)) - 1]) if graph else ()


def colour_key(graph):
    blue = complement(graph)
    red_degree_sum = sum(row.bit_count() for row in graph)
    blue_degree_sum = sum(row.bit_count() for row in blue)
    if red_degree_sum < blue_degree_sum:
        return canonical(graph)
    if blue_degree_sum < red_degree_sum:
        return canonical(blue)
    return min(canonical(graph), canonical(blue))


def path_weights(graph, groups, length):
    """Numbers of simple paths between fixed endpoints of each pair of types."""
    weights = {}
    if len(graph) <= length:
        return weights
    full = (1 << len(graph)) - 1
    for j, group in enumerate(groups):
        target = group[-1]

        @lru_cache(None)
        def count(last, unused, steps):
            if steps == 2:
                return (graph[last] & unused & graph[target]).bit_count()
            total = 0
            for v in vertices(graph[last] & unused):
                total += count(v, unused ^ (1 << v), steps - 1)
            return total

        for i in range(j + 1):
            start = groups[i][0]
            if start != target:
                unused = full ^ (1 << start) ^ (1 << target)
                weights[i, j] = count(start, unused, length)
        count.cache_clear()
    return weights


def extensions(graph, old_count, k, cap):
    groups = twins(graph)
    sizes = [len(group) for group in groups]
    red = path_weights(graph, groups, k - 2)
    blue = path_weights(complement(graph), groups, k - 2)
    pairs = [(i, j, wr, blue[i, j]) for (i, j), wr in red.items() if wr or blue[i, j]]
    new_bit = 1 << len(graph)

    for counts in product(*(range(size + 1) for size in sizes)):
        score = old_count
        for i, j, wr, wb in pairs:
            a, b = counts[i], sizes[i] - counts[i]
            if i == j:
                score += wr * comb(a, 2) + wb * comb(b, 2)
            else:
                score += wr * a * counts[j] + wb * b * (sizes[j] - counts[j])
            if score > cap:
                break
        if score <= cap:
            mask = sum(1 << v for group, r in zip(groups, counts) for v in group[:r])
            child = tuple(row | (new_bit if mask >> i & 1 else 0)
                          for i, row in enumerate(graph)) + (mask,)
            yield colour_key(child), score


def split_graph(a, b, kind):
    """Red cliques with zero, one, two adjacent, or two disjoint red cut edges."""
    extra = {
        'split': [],
        'bridge': [(0, a)],
        'star': [(0, a), (0, a + 1)],
        'matching': [(0, a), (1, a + 1)],
    }[kind]
    graph = []
    for i in range(a + b):
        part = range(a) if i < a else range(a, a + b)
        graph.append(sum(1 << j for j in part if i != j))
    for u, v in extra:
        graph[u] |= 1 << v
        graph[v] |= 1 << u
    return tuple(graph)


def cycle_count(graph, k):
    """Independent witness count. Start at the smallest vertex, in both directions."""
    total = 0
    for first, row in enumerate(graph):
        def walk(last, available, remaining):
            if remaining == 1:
                return (graph[last] & available & row).bit_count()
            return sum(walk(v, available ^ (1 << v), remaining - 1)
                       for v in vertices(graph[last] & available))

        larger = (1 << len(graph)) - (1 << (first + 1))
        total += walk(first, larger, k - 1)
    assert total % 2 == 0
    return total // 2


def witnesses(k, n):
    a, b = (n + 1) // 2, n // 2
    base = (comb(a, k) + comb(b, k)) * (factorial(k - 1) // 2)
    star_gap = perm(b - 2, k - 3)
    matching_gap = sum(perm(a - 2, j - 1) * perm(b - 2, k - 3 - j)
                       for j in range(1, k - 2))
    return {'split': base, 'bridge': base, 'star': base + star_gap,
            'matching': base + matching_gap}


def verify_window(k, last):
    first = 2 * k - 1
    targets = {n: witnesses(k, n) for n in range(first, last + 1)}
    caps = [0] * (last + 1)
    for n, values in targets.items():
        caps[n] = min(values['star'], values['matching'])
    for n in range(last, 0, -1):
        deletion_bound = caps[n] * max(0, n - k) // n
        caps[n - 1] = max(caps[n - 1], deletion_bound)

    level = {(): 0}
    census = []
    print(f'C{k} on K{first} through K{last}')
    for n in range(1, last + 1):
        children = {}
        for graph, score in level.items():
            for child, count in extensions(graph, score, k, caps[n]):
                if child in children:
                    assert children[child] == count
                children[child] = count
        level = children
        census.append(f'{n}/{caps[n]}/{len(level)}')
        if n < first:
            continue

        values = targets[n]
        second = min(values['star'], values['matching'])
        actual = {g: score for g, score in level.items() if score <= second}
        expected = {}
        kinds = []
        for kind, score in values.items():
            if score <= second:
                graph = split_graph((n + 1) // 2, n // 2, kind)
                assert cycle_count(graph, k) + cycle_count(complement(graph), k) == score
                key = colour_key(graph)
                assert key not in expected
                expected[key] = score
                if score == second:
                    kinds.append(kind)
        assert actual == expected
        print(f'  N={n}  min={min(actual.values())} [split,bridge]'
              f'  second={second} [{",".join(kinds)}]')
    print('  n/cap/classes  ' + ' '.join(census))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all certificate checks are active.')
    for cycle_length, maximum_order in [(5, 18), (7, 16), (9, 18)]:
        verify_window(cycle_length, maximum_order)
