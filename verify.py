"""Exact finite checks for Equivalence of Weighted One-Counter Automata.

Run with python3 -I -B -W error verify.py (Python 3.9 or newer).
No input files or third-party libraries are used. Sections and equation
numbers refer to the manuscript. The checks exercise finite instances.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, lcm


def check(condition, msg="failed check"):
    if not condition:
        raise AssertionError(msg)


def words(alphabet, limit):
    return [
        "".join(letters)
        for size in range(limit + 1)
        for letters in product(alphabet, repeat=size)
    ]


def add_entry(d, k, v):
    if v:
        d[k] = d.get(k, 0) + v
        if not d[k]:
            del d[k]


def scale_add(d, a, e):
    for key, val in e.items():
        add_entry(d, key, a * val)
    return d


def sparse_basis(rows):
    """Relations and pivot columns in greedy scan order over Q."""
    pivots, kept, deps = {}, [], {}
    for name, vals in rows:
        residual, rel = dict(vals), {name: F(1)}
        while residual:
            index = min(residual)
            val = F(residual[index])
            if index not in pivots:
                pivots[index] = (scale_add({}, 1 / val, residual), scale_add({}, 1 / val, rel))
                kept.append(name)
                break
            base, expr = pivots[index]
            scale_add(residual, -val, base)
            scale_add(rel, -val, expr)
        if not residual:
            deps[name] = rel
    return kept, deps


def rank(rows):
    return len(sparse_basis(enumerate(rows))[0])


def parameters(p, silent):
    b = p if silent else 1
    L = 4 * b * p * p + 2
    H = p * (2 * b * L + 1)
    J = (H + 1) * L
    q = 11 * (p + 1) ** 2
    h = q * L * L
    K = 4 * J
    return L, H, J, q, h, K


def length_bound(p, silent):
    _, _, _, _, h, K = parameters(p, silent)
    return h * (K + 1) ** 2 << (h - 2)


def gap_bound(h, k):
    if not k:
        return 1 << (h - 1)
    return k + ((h * comb(k + 1, 2) - (2 * k - 1)) << (h - 1))


def test_bounds():
    for p in range(1, 101):
        for silent in [False, True]:
            L, H, J, q, h, K = parameters(p, silent)
            b = p if silent else 1
            check(2 * (comb(L + 1, 2) - p * p * (2 * b * L + 1)) == 3 * L - 2 * p * p > 0)
            check(H * p == p * p * (2 * b * L + 1) and K == 4 * (H + 1) * L)
            check(h == q * L**2 and (3 * H + 2) * L < 3 * J)
            if h <= 5000000:
                N = length_bound(p, silent)
                check(N == h * 2 ** (h - 2) * (K + 1) ** 2 and gap_bound(h, K) <= N)
                check(4 * q * (1 << q) * (N + 1) > N + q * (2 * N - 1) * (1 << q))
    for h0 in range(2, 50):
        for k0 in range(80):
            check(gap_bound(h0, k0) <= h0 * 2 ** (h0 - 2) * (k0 + 1) ** 2)
    for r in range(1, 200):
        check(lcm(*range(1, 2 * r + 1)) % comb(2 * r, r) == 0 and comb(2 * r, r) >= 2**r)
    print("bounds: parameters, interval cutoff, time and modular bounds OK")


# Graph of allowed factors. Description entries are (literal,0) or (period,exponent).
def graph_description(piece, ell, allowed):
    if len(piece) < ell:
        return [(piece, 0)]
    edges = [piece[j : j + ell] for j in range(len(piece) - ell + 1)]
    check(set(edges) <= set(allowed))
    out = [(piece[: ell - 1], 0)]
    # Locate the first repeated vertex of each remaining walk.
    cur = 0
    vertices = [item[:-1] for item in edges] + [edges[-1][1:]]
    while cur < len(edges):
        seen = {}
        end = cur
        while end <= len(edges) and vertices[end] not in seen:
            seen[vertices[end]] = end
            end += 1
        start = len(edges) if end > len(edges) else seen[vertices[end]]
        out.append(("".join(arc[-1] for arc in edges[cur:start]), 0))
        if start == len(edges):
            break
        cycle = edges[start:end]
        length = len(cycle)
        copies = 1
        while edges[start + copies * length : start + (copies + 1) * length] == cycle:
            copies += 1
        out.append(("".join(arc[-1] for arc in cycle), copies))
        cur = start + copies * length
    check(sum(len(st) for st, power in out if power) <= ell)
    check(sum(len(st) for st, power in out if not power) < 2 * ell)
    check(expand(out) == piece)
    return out


def expand(desc):
    return "".join(st * max(1, power) for st, power in desc)


def template(w, ell, allowed, H):
    bad = [j for j in range(len(w) - ell + 1) if w[j : j + ell] not in allowed]
    check(len(bad) <= H)
    pos, descr = 0, []
    for i in bad:
        if i >= pos:
            descr.extend(graph_description(w[pos:i], ell, allowed))
            descr.append((w[i : i + ell], 0))
            pos = i + ell
    descr.extend(graph_description(w[pos:], ell, allowed))
    check(expand(descr) == w)
    check(sum(len(st) for st, power in descr if power) <= (H + 1) * ell)
    check(sum(len(st) for st, power in descr if not power) <= (3 * H + 2) * ell)
    return descr


def test_graph():
    graphs, walks = 0, 0
    for ell in range(1, 5):
        pool = ["".join(bits) for bits in product("01", repeat=ell)]
        for size in range(ell + 1):
            for allowed in combinations(pool, size):
                graphs += 1
                reach = defaultdict(set)
                for e in allowed:
                    reach[e[:-1]].add(e[1:])
                    reach[e[1:]].add(e[1:])
                for mid in list(reach):
                    for source in list(reach):
                        if mid in reach[source]:
                            reach[source].update(reach[mid])
                for source in reach:
                    check(
                        sum(
                            1
                            for arc in allowed
                            if arc[:-1] == source
                            and (source == arc[1:] or source in reach[arc[1:]])
                        )
                        <= 1
                    )
                paths = list(allowed)
                while paths:
                    candidate = paths.pop()
                    walks += 1
                    graph_description(candidate, ell, allowed)
                    if len(candidate) < ell + 11:
                        for new in allowed:
                            if candidate[len(candidate) - ell + 1 :] == new[:-1]:
                                paths.append(candidate + new[-1])
    # Explicit cycles, long repetitions, and overlapping exceptions.
    template("0" * 33 + "1" * 42 + "00" + "1" * 23, 3, ["000", "111"], 8)
    template("01" * 55 + "111" + "10" * 51, 2, ["01", "10"], 5)
    print(
        "factor graphs:",
        graphs,
        "graphs,",
        walks,
        "walks, all internal branch and period checks OK",
    )


# Sparse nonnegative-height rows keyed by (state,height).
# A step is (source,sign,label,displacement,destination,weight). Silent label is "".
def step(row, label, rules, bulk=False):
    result = {}
    for (state, height), value in row.items():
        for src, sign, a, jump, dest, weight in rules:
            if (
                src == state
                and a == label
                and (bulk and sign == 1 or not bulk and sign == int(height > 0))
            ):
                check(bulk or height + jump >= 0)
                add_entry(result, (dest, height + jump), value * weight)
    return result


def finish(row, final):
    return sum(value * final.get((st, int(ht > 0)), 0) for (st, ht), value in row.items())


def post(row, w, rules, bulk=False):
    for a in w:
        row = step(row, a, rules, bulk)
    return row


def check_relation(w, rel, func):
    return sum(c * func(w[0] + a + w[1]) for a, c in rel.items())


def test_realtime():
    # Both signs, both heights on an input, and independent rational weights.
    rules = [
        (0, 0, "a", 1, 0, 1),
        (0, 0, "a", 0, 1, 2),
        (0, 1, "a", 1, 0, 1),
        (0, 1, "a", -1, 1, -1),
        (1, 1, "a", 0, 0, F(3, 2)),
        (1, 0, "a", 0, 0, 1),
        (0, 0, "b", 0, 0, -1),
        (0, 1, "b", -1, 0, 1),
        (1, 1, "b", 1, 0, -1),
        (1, 0, "b", 1, 1, 1),
        (1, 1, "b", 0, 1, F(1, 3)),
    ]
    p, L = 2, 6
    blocks = words("ab", L)

    def symbol(v):
        return {
            (s, r, h): n
            for s in range(p)
            for (r, h), n in post({(s, 0): 1}, v, rules, True).items()
        }

    good, deps = sparse_basis((v, symbol(v)) for v in blocks)
    check(0 < len(good) <= p * p * (2 * L + 1) and deps)
    pref = words("ab", 3)
    tails = words("ab", 3)
    image_rows = []
    init = {(0, 0): 1}
    final = {(0, 0): 2, (1, 1): 1}

    @lru_cache(None)
    def f(w):
        return finish(post(init, w, rules), final)

    for x in pref:
        P = post(init, x, rules)
        vals = {v: post(P, v, rules) for v in blocks}
        for v in blocks:
            err = scale_add(dict(vals[v]), -1, post(P, v, rules, True))
            check(all(-len(v) <= ht <= len(v) for _, ht in err))
        for rel in deps.values():
            d = {}
            for item, coeff in rel.items():
                scale_add(d, coeff, vals[item])
            check(all(0 <= ht <= L for _, ht in d))
            image_rows.append(d)
            if x in ["", "ab", "baa"]:
                for y in tails:
                    check(finish(post(d, y, rules), final) == check_relation((x, y), rel, f))
    check(1 <= rank(image_rows) <= p * (L + 1))
    # Actual first-witness triangular minors for every binary string of length <= 7.
    # Rows are the common defects of the same symbol relations for a singleton series.
    overlapping = False
    for w in words("ab", 7):
        if len(w) < 2:
            continue
        for ell in range(1, min(L, len(w)) + 1):
            bad = [idx for idx in range(len(w) - ell + 1) if w[idx : idx + ell] in deps]
            if any(right - left < ell for left, right in zip(bad, bad[1:])):
                overlapping = True
            matrix = []
            for start in bad:
                rel = deps[w[start : start + ell]]
                row = {}
                for stop in bad:
                    value = check_relation(
                        (w[:start], w[stop + ell :]), rel, lambda u, target=w: int(u == target)
                    )
                    check(stop < start or value == int(stop == start))
                    add_entry(row, stop, value)
                matrix.append(row)
            check(rank(matrix) == len(bad))
    check(overlapping)
    print(
        "real time:",
        len(deps),
        "symbol relations, shared residual rows and overlapping triangular minors OK",
    )


# Scalar Laurent polynomials in (t,z) and matrices thereof. All exponents exact.
def padd(*terms):
    result = {}
    for value in terms:
        scale_add(result, 1, value)
    return result


def times(a, b):
    result = {}
    for (i, j), c in a.items():
        for (k, r), d in b.items():
            add_entry(result, (i + k, j + r), c * d)
    return result


def mono(a, b, c=1):
    return {(a, b): c} if c else {}


def neg(poly):
    return scale_add({}, -1, poly)


def power(poly, n):
    out = mono(0, 0)
    for _ in range(n):
        out = times(out, poly)
    return out


def pmm(a, b):
    return [
        [padd(*(times(left, right) for left, right in zip(row, col))) for col in zip(*b)]
        for row in a
    ]


def pms(poly, matrix):
    return [[times(poly, value) for value in row] for row in matrix]


def pmadd(a, b):
    return [[padd(v, w) for v, w in zip(ra, rb)] for ra, rb in zip(a, b)]


def adj2(matrix):
    (a, b), (c, d) = matrix
    return [[d, neg(b)], [neg(c), a]], padd(times(a, d), neg(times(b, c)))


def transitions(rules, label, sign):
    out = [[{} for _ in range(2)] for _ in range(2)]
    for src, guard, a, delta, dest, weight in rules:
        if label == a and guard == sign:
            add_entry(out[src][dest], (0, delta), weight)
    return out


def eval_t(poly, tvalue):
    out = {}
    for (i, j), c in poly.items():
        add_entry(out, j, c * tvalue**i)
    return out


def truncate(matrix, limit, zero_height=False):
    return [
        [
            {(i, j): c for (i, j), c in a.items() if i <= limit and (not zero_height or j == 0)}
            for a in row
        ]
        for row in matrix
    ]


def as_series(rows, p=2):
    result = [[{} for _ in range(p)]]
    for i, row in enumerate(rows):
        for (s, h), value in row.items():
            add_entry(result[0][s], (i, h), value)
    return result


def closure(rowlist, rules):
    out = []
    for i, element in enumerate(rowlist):
        dest = dict(element)
        if i:
            scale_add(dest, 1, step(out[i - 1], "", rules))
        out.append(dest)
    return out


def silent_step(rowlist, label, rules):
    return closure([step(row, label, rules) for row in rowlist], rules)


def test_padded():
    rules = [
        (0, 0, "", 1, 1, 1),
        (0, 1, "", -1, 1, 1),
        (1, 1, "", 1, 0, 2),
        (1, 1, "", 0, 1, -1),
        (0, 0, "a", 0, 1, -2),
        (0, 1, "a", -1, 0, -1),
        (1, 1, "a", 1, 0, 1),
        (1, 0, "a", 1, 0, 1),
        (0, 1, "b", 1, 1, 3),
        (0, 0, "b", 0, 0, 1),
        (1, 1, "b", -1, 0, 1),
        (1, 1, "b", 0, 1, 1),
    ]
    # Only formal finite t jets are used for this identity. No success promise needed.
    A = {lab: transitions(rules, lab, 1) for lab in ["", "a", "b"]}
    B = {
        lab: pmadd(transitions(rules, lab, 0), pms(mono(0, 0, -1), mat))
        for lab, mat in A.items()
    }
    eye = [[mono(0, 0), {}], [{}, mono(0, 0)]]
    X = pmadd(eye, pms(mono(1, 0, -1), A[""]))
    C, D = adj2(X)
    check(pmm(X, C) == pmm(C, X) == pms(D, eye))
    G = {letter: pmm(A[letter], C) for letter in "ab"}
    limit, L = 6, 4
    DP = [power(D, i) for i in range(L + 1)]
    for start in [{(0, 0): 1}, {(0, 3): -1, (1, 0): 1}, {(1, 5): F(2, 3)}]:
        base = closure([start] + [{} for _ in range(limit)], rules)
        for v in words("ab", L):
            P = base
            product_g = eye
            for a in v:
                Q = silent_step(P, a, rules)
                pp, qq = as_series(P), as_series(Q)
                err = pmadd(
                    pmm(truncate(pp, limit, True), B[a]),
                    pms(mono(1, 0), pmm(truncate(qq, limit, True), B[""])),
                )
                check(
                    truncate(pms(D, qq), limit)
                    == truncate(pmadd(pmm(pp, G[a]), pmm(err, C)), limit)
                )
                P = Q
                product_g = pmm(product_g, G[a])
            S = pms(DP[L - len(v)], product_g)
            R = truncate(
                pmadd(pms(DP[L], as_series(P)), pms(mono(0, 0, -1), pmm(as_series(base), S))),
                limit,
            )
            for polyrow in S + R:
                for poly in polyrow:
                    check(all(abs(j) <= 2 * L for i, j in poly))
    print("silent algebra: noncommuting two-state adjugates, one-step and padded identities OK")


# Section 3.2. Entries of these columns are polynomials in t (z exponent 0).
def det_columns(columns, indices):
    """Leibniz expansion over the polynomial ring, for small square minors."""
    total = {}
    size = len(columns)
    check(len(indices) == size)
    for perm in permutations(range(size)):
        term = mono(0, 0)
        for j, i in enumerate(perm):
            term = times(term, columns[j].get(indices[i], {}))
            if not term:
                break
        if term:
            parity = sum(perm[i] > perm[j] for j in range(size) for i in range(j))
            scale_add(total, (-1) ** parity, term)
    return total


def leading_at_one(poly):
    """First nonzero coefficient of poly(1+s), with its order."""
    shifted = {}
    for (i, j), value in poly.items():
        check(j == 0)
        for k in range(i + 1):
            add_entry(shifted, k, value * comb(i, k))
    order = min(shifted)
    return order, shifted[order]


def test_specialization():
    # State 0 can silently count down. A silent push into state 1 starts
    # a dead branch with a weight-one self-loop, even on the empty input.
    rules = [
        (0, 1, "", -1, 0, 1),
        (1, 1, "", 0, 1, 1),
        (0, 0, "", 1, 1, 1),
        (0, 1, "", 1, 1, 1),
        (0, 0, "a", 1, 0, 1),
        (0, 1, "a", 1, 0, 1),
        (0, 0, "b", 1, 0, -1),
        (0, 1, "b", 0, 0, 1),
    ]
    final = {(0, 0): 2, (0, 1): 1}
    start = {(0, 0): 1}
    jet = closure([start] + [{} for _ in range(10)], rules)
    check(all(row == {(1, 1): 1} for row in jet[1:]))
    eye = [[mono(0, 0), {}], [{}, mono(0, 0)]]
    operator = pmadd(eye, pms(mono(1, 0, -1), transitions(rules, "", 1)))
    adj, determinant = adj2(operator)
    check(
        determinant
        == times(padd(mono(0, 0), mono(1, 0, -1)), padd(mono(0, 0), mono(1, -1, -1)))
    )
    check(determinant and not eval_t(determinant, 1))
    letter = {a: pmm(transitions(rules, a, 1), adj) for a in "ab"}
    blocks = words("ab", 2)
    columns, orders = {}, {}
    for block in blocks:
        symbol = pms(power(determinant, 2 - len(block)), eye)
        for a in block:
            symbol = pmm(symbol, letter[a])
        col = {}
        for i, row in enumerate(symbol):
            for j, poly in enumerate(row):
                check(not eval_t(poly, 1))
                for (degree, height), value in poly.items():
                    add_entry(col.setdefault((i, j, height), {}), (degree, 0), value)
        columns[block] = col
        orders[block] = min(leading_at_one(pol)[0] for pol in col.values())

    # All nonempty symbols have only the first row, a multiple of
    # (1-t, tz) by (1-t) times a Laurent polynomial in degrees -1..2.
    # Thus rank <= 5, and a nonzero 5-minor needs the empty column.
    check(orders[""] == 2 and {orders[block] for block in blocks[1:]} == {1})
    pivots = ["", "aa", "ab", "bb", "b"]
    chosen = [columns[v] for v in pivots]
    rows = [(1, 1, 0)] + [(0, 1, j) for j in range(4)]
    denominator = det_columns(chosen, rows)
    order, lead = leading_at_one(denominator)
    check(order == 6)  # the column orders force this lower bound
    relations = []
    for v in blocks:
        if v in pivots:
            continue
        relation = {v: F(1)}
        residual = {idx: times(denominator, poly) for idx, poly in columns[v].items()}
        for j, pivot in enumerate(pivots):
            trial = chosen.copy()
            trial[j] = columns[v]
            numerator = det_columns(trial, rows)
            if not numerator:
                continue
            degree, coeff = leading_at_one(numerator)
            check(degree >= order)
            if degree == order:
                relation[pivot] = -F(coeff, lead)
            for idx, poly in columns[pivot].items():
                residual[idx] = padd(residual.get(idx, {}), neg(times(poly, numerator)))
        check(not any(residual.values()))  # identity before specialization
        relations.append(relation)
    check(rank(relations) == 2 and any(len(rel) == 3 for rel in relations))

    @lru_cache(None)
    def value(w):
        # Successful paths use at most len(w) silent decrements. Compute
        # their exact t polynomial and compare against deleting the dead state.
        data = closure([start] + [{} for _ in w], rules)
        live = start
        for a in w:
            data = silent_step(data, a, rules)
            live = step(live, a, rules)
            frontier = dict(live)
            while frontier:
                frontier = {(0, h - 1): c for (_, h), c in frontier.items() if h > 0}
                scale_add(live, 1, frontier)
        total = sum(finish(row, final) for row in data)
        check(total == finish(live, final))
        return total

    contexts = words("ab", 4)
    images = []
    for x, rel in product(contexts, relations):
        image = {}
        for y in contexts:
            add_entry(image, y, check_relation((x, y), rel, value))
        images.append(image)
    dimension = rank(images)
    check(0 < dimension <= 2 * (2 * 2 * 2 + 1) < len(contexts))
    print(
        "specialization: D(1,z) = 0, minimum minor order",
        order,
        "and specialized row rank",
        dimension,
        "OK",
    )


# Section 4.1. Bit i of an integer is the coefficient of eta^i in F_2[eta].
def binary_times(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
    return out


def binary_divmod(a, b):
    check(b != 0)
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        a ^= b << shift
        quotient ^= 1 << shift
    return quotient, a


def binary_rank(vectors):
    """Fraction-free row elimination over F_2(eta), removing common factors."""
    pivots = {}
    for vector in vectors:
        row = dict(vector)
        while row:
            idx = max(row)
            if idx not in pivots:
                pivots[idx] = row
                break
            basis = pivots[idx]
            left, right = basis[idx], row[idx]
            reduced = {}
            common = 0
            for key in row.keys() | basis.keys():
                coeff = binary_times(left, row.get(key, 0)) ^ binary_times(
                    right, basis.get(key, 0)
                )
                if coeff:
                    reduced[key] = coeff
                    divisor = coeff
                    while divisor:
                        common, divisor = divisor, binary_divmod(common, divisor)[1]
            if common > 1:
                for key, value in reduced.items():
                    quotient, remainder = binary_divmod(value, common)
                    check(not remainder)
                    reduced[key] = quotient
            row = reduced
    return len(pivots)


def test_deformation():
    # y1 = z, y2 = y1^2, y3 = y2^2 and P = y3^2, attaining (11).
    # The undeformed intersection has order eight, inseparable in F_2.
    eta, one_plus_eta = 0b10, 0b11
    equations = [
        {(0, 0, 2): one_plus_eta, (2, 0, 0): eta},
        {(0, 1, 0): one_plus_eta, (2, 0, 0): one_plus_eta, (0, 2, 0): eta},
        {(0, 0, 1): one_plus_eta, (0, 2, 0): one_plus_eta, (0, 0, 2): eta},
    ]
    standard = [{exps: 1} for exps in product(range(2), repeat=3)]
    powers = [{(j, 0, 0): 1} for j in range(8)]
    for degree in (4, 7):
        multiples = []
        for shift in product(range(degree - 1), repeat=3):
            if sum(shift) <= degree - 2:
                for eq in equations:
                    multiples.append(
                        {tuple(a + b for a, b in zip(term, shift)): c for term, c in eq.items()}
                    )
        ambient = comb(degree + 3, 3)
        check(binary_rank(multiples) == ambient - 8)
        check(binary_rank(multiples + standard) == ambient)
        if degree == 7:
            check(binary_rank(multiples + powers) == ambient)
        at_one = [
            {key: 1 for key, value in eq.items() if bin(value).count("1") % 2}
            for eq in multiples + standard
        ]
        check(binary_rank(at_one) == ambient)

    # Solve the last two equations in F_2[eta,u]/(eta^7,u^17).
    # Sets store precisely the nonzero monomials. Symmetric difference is +.
    def square(terms):
        return {(2 * i, 2 * j) for i, j in terms if 2 * i < 7 and 2 * j < 17}

    def shift_eta(terms):
        return {(i + 1, j) for i, j in terms if i + 1 < 7}

    u = {(0, 1)}
    branch = u
    for _ in range(2):
        rhs = square(branch)
        iterate = set()
        for _ in range(7):
            iterate = rhs ^ shift_eta(rhs ^ iterate ^ square(iterate))
        check(not (iterate ^ rhs ^ shift_eta(iterate ^ rhs ^ square(iterate))))
        check(any(i for i, j in iterate))
        branch = iterate
    value = square(branch) ^ shift_eta(square(branch) ^ square(u))
    check({j for i, j in value if not i} == {8} and (1, 2) in value)
    check(8 == 2 ** (3 - 1) * 2)
    print("deformation: F_2(eta) quotient dimension 8, independent powers and order 8 OK")


# Section 4.2. Sparse polynomials keyed by multidegrees, with an optional
# total-degree truncation when evaluating the branch series.
def multi_product(left, right, limit=None):
    out = {}
    for alpha, a in left.items():
        for beta, b in right.items():
            degree = tuple(i + j for i, j in zip(alpha, beta))
            if limit is None or sum(degree) <= limit:
                add_entry(out, degree, a * b)
    return out


def catalan(index):
    return comb(2 * index, index) // (index + 1)


def gap_identity(k):
    """Compare the cleared profile with the Catalan series for Y = a + Y^2."""
    size, limit = k + 1, 5
    zero = (0,) * size
    unit = {zero: 1}
    slopes = [(-1) ** i * (i + 1) for i in range(size)]
    marks = list(range(2, k + 2))
    delta = {}
    for i, j in combinations(range(size), 2):
        poly = dict(unit)
        for gap in (i, j):
            poly[tuple(int(pos == gap) for pos in range(size))] = -1
        delta[i, j] = poly

    def trees(i, j):
        if j == i + 1:
            yield {(i, j)}, marks[i]
        for mid in range(i + 1, j):
            for left, a in trees(i, mid):
                for right, b in trees(mid, j):
                    check(left.isdisjoint(right))
                    yield left | right | {(i, j)}, a * b

    denominator = unit
    for factor in delta.values():
        denominator = multi_product(denominator, factor)
    numerator = {}
    expansions = list(trees(0, k))
    check(len(expansions) == catalan(k - 1))
    for used, weight in expansions:
        check(len(used) == 2 * k - 1)
        term = {zero: weight}
        for key in delta.keys() - used:
            term = multi_product(term, delta[key])
        scale_add(numerator, 1, term)
    check(max(map(sum, numerator)) <= comb(size, 2) - (2 * k - 1))
    check(denominator[zero] == 1)

    def evaluate(poly):
        result = {}
        for powers, scalar in poly.items():
            term = {zero: scalar}
            for gap, exponent in enumerate(powers):
                y = {
                    tuple(n if pos == gap else 0 for pos in range(size)): catalan(n - 1)
                    * slopes[gap] ** n
                    for n in range(1, limit + 1)
                }
                for _ in range(exponent):
                    term = multi_product(term, y, limit)
            scale_add(result, 1, term)
        return result

    # Direct substitution on each word a^n, without the interval formula.
    profile = {}
    for lengths in product(range(limit + 1), repeat=size):
        if sum(lengths) > limit:
            continue
        value = catalan(k + sum(lengths) - 1)
        for scalar in marks:
            value *= scalar
        for slope, n in zip(slopes, lengths):
            value *= slope**n
        profile[lengths] = value
    check(multi_product(evaluate(denominator), profile, limit) == evaluate(numerator))
    check(min(map(sum, profile)) + k <= gap_bound(1, k))
    return len(profile)


def test_gap_cutoff():
    terms_checked = sum(gap_identity(k) for k in range(1, 5))
    print("gap cutoff:", terms_checked, "coefficients, interval denominators and degrees OK")


def marked_test(description):
    """Build the sparse diagonal and superdiagonal transitions of Section 4.3."""
    marks, lengths, entries = [], [0], [0]
    edges = {}
    for block, copies in description:
        if not copies:
            for letter in block:
                marks.append(letter)
                lengths.append(0)
                entries.append(0)
        else:
            marks.append(block[0])
            lengths.append(len(block) * copies - 1)
            entries.append(1 % len(block))
            for pos, letter in enumerate(block):
                edges[len(marks), pos, letter] = (pos + 1) % len(block)
    for i, letter in enumerate(marks):
        # Exit state 0. Keep both choices when a mark also matches a cycle edge.
        edges[i, 0, letter, "mark"] = entries[i + 1]
    return edges, tuple(lengths)


def block_coefficients(word, edges, gaps):
    start = (0, 0, (0,) * gaps)
    row = {start: 1}
    for letter in word:
        out = {}
        for (gap, state, degree), weight in row.items():
            key = (gap, state, letter)
            if key in edges:
                new_degree = list(degree)
                new_degree[gap] += 1
                add_entry(out, (gap, edges[key], tuple(new_degree)), weight)
            step_key = key + ("mark",)
            if step_key in edges:
                add_entry(out, (gap + 1, edges[step_key], degree), weight)
        row = out
    return {
        index: count
        for (gap, state, index), count in row.items()
        if gap == gaps - 1 and state == 0
    }


def test_detection():
    # Adjacent powers, a singleton power, a literal-only input, and an
    # empty initial or terminal gap. Each word is tested independently.
    descriptions = [
        [("ba", 2), ("b", 1), ("ab", 1), ("a", 0)],
        [("ab", 0), ("a", 3), ("a", 1), ("ba", 0)],
        [("b", 1)],
        [("aba", 0)],
        [("baa", 3)],
        [("", 0)],
    ]
    for desc in descriptions:
        target = expand(desc)
        edges, lengths = marked_test(desc)
        nonzero = {}
        for word in words("ab", len(target)):
            profile = block_coefficients(word, edges, len(lengths))
            check(all(sum(alpha) + len(lengths) - 1 == len(word) for alpha in profile))
            add_entry(nonzero, word, profile.get(lengths, 0))
        check(nonzero == {target: 1})
    print("detection:", len(descriptions), "marked products including adjacent powers OK")


# Sections 5 and 6 use the same rational example. Signs select different
# final weights. Parallel c-edges cancel, and state 2 can never accept.
def example_machine():
    initial = {0: F(1, 2)}
    ends = {(0, 0): F(1, 2), (0, 1): -2, (1, 0): 1, (1, 1): F(1, 2)}
    rules = [
        (0, 1, "", -1, 0, F(1, 2)),
        (1, 1, "", -1, 1, -1),
        (0, 0, "b", 0, 1, -1),
        (0, 1, "b", -1, 1, 2),
        (1, 0, "b", 1, 0, 1),
        (1, 1, "b", 0, 1, F(-1, 2)),
    ]
    for sign in (0, 1):
        rules.extend(
            [
                (0, sign, "", 0, 1, F(1, 2)),
                (1, sign, "", 0, 2, 1),
                (2, sign, "", 0, 2, 1),
                (0, sign, "a", 1, 0, 1),
                (0, sign, "a", 0, 1, -1),
                (1, sign, "a", 1, 0, F(1, 2)),
                (0, sign, "c", 0, 0, 1),
                (0, sign, "c", 0, 0, -1),
            ]
        )
    return 3, initial, rules, ends


def successful_paths(machine, word):
    """Independent enumeration. Ignore only the inescapable dead state 2."""
    _, initial, rules, ends = machine
    pending = [(st, 0, 0, 0, weight) for st, weight in initial.items()]
    while pending:
        state, height, pos, length, weight = pending.pop()
        sign = int(height > 0)
        if pos == len(word) and (state, sign) in ends:
            yield length, height, weight * ends[state, sign]
        for src, guard, label, change, dest, cost in rules:
            if src == state and guard == sign and dest != 2 and word.startswith(label, pos):
                pending.append(
                    (dest, height + change, pos + len(label), length + 1, weight * cost)
                )


def quadratic_grammar(machine):
    """Construct all eleven matrices of (13), without summing alternatives."""
    p, initial, rules, ends = machine
    r = p + 1
    names = ["S0", "S1", "U0", "U1", "D", "G0", "G1", "B0", "B1", "C0", "C1"]
    variables = set(product(names, range(r), range(r)))
    leaves, pairs = defaultdict(list), defaultdict(list)
    drain = [(st, sign, "", 0, p, value) for (st, sign), value in ends.items()]
    drain.append((p, 1, "", -1, p, 1))
    for src, sign, label, change, dst, weight in rules + drain:
        name = "D" if change == -1 else ("S" if change == 0 else "U") + str(sign)
        leaves[name, src, dst].append((label, weight))
    for sign in ("0", "1"):
        g, b, c, s, u = [kind + sign for kind in "GBCSU"]
        for i in range(r):
            leaves[g, i, i].append(("", 1))
        for head, left, right in [(g, s, g), (g, b, c), (b, u, "G1"), (c, "D", g)]:
            for i, j, mid in product(range(r), repeat=3):
                pairs[head, i, j].append(((left, i, mid), (right, mid, j)))
    roots = {("G0", st, p): weight for st, weight in initial.items()}
    check(len(variables) == parameters(p, True)[3])
    return variables, leaves, pairs, roots


def trim(variables, leaves, pairs, roots):
    productive = {v for v in variables if leaves[v]}
    while True:
        added = {
            v
            for v in variables - productive
            if any(a in productive and b in productive for a, b in pairs[v])
        }
        if not added:
            break
        productive.update(added)
    useful = set(roots) & productive
    queue = list(useful)
    while queue:
        head = queue.pop()
        for left, right in pairs[head]:
            if left in productive and right in productive:
                for child in (left, right):
                    if child not in useful:
                        useful.add(child)
                        queue.append(child)
    return {v: [(a, b) for a, b in pairs[v] if a in useful and b in useful] for v in useful}


def raw_series(leaves, useful, limit):
    """Sum trees by height until all truncated coefficients stabilize."""
    base = {v: {} for v in useful}
    for v in useful:
        for word, weight in leaves[v]:
            add_entry(base[v], word, weight)
    current = base
    for _ in range((2 * limit + 2) * len(useful)):
        updated = {v: dict(base[v]) for v in useful}
        for v in useful:
            for left, right in useful[v]:
                for x, a in current[left].items():
                    for y, b in current[right].items():
                        if len(x) + len(y) <= limit:
                            add_entry(updated[v], x + y, a * b)
        if updated == current:
            return updated
        current = updated
    raise AssertionError("tree expansion failed to stabilize")


def proper_system(leaves, useful):
    # Compute nullable support before taking any sums. Even an empty
    # coefficient of zero may arise from several distinct empty trees.
    nullable = {v for v in useful if any(not w for w, _ in leaves[v])}
    while True:
        added = {
            v
            for v in useful.keys() - nullable
            if any(a in nullable and b in nullable for a, b in useful[v])
        }
        if not added:
            break
        nullable.update(added)

    @lru_cache(None)
    def empty(v):
        if v not in nullable:
            return 0
        return sum(c for w, c in leaves[v] if not w) + sum(
            empty(a) * empty(b) for a, b in useful[v] if a in nullable and b in nullable
        )

    positive = {v for v in useful if any(w for w, _ in leaves[v])}
    while True:
        added = {
            v
            for v in useful.keys() - positive
            if any(a in positive or b in positive for a, b in useful[v])
        }
        if not added:
            break
        positive.update(added)

    unit = defaultdict(list)
    for v in positive:
        for a, b in useful[v]:
            if a in positive and b in nullable:
                unit[v].append((a, empty(b)))
            if b in positive and a in nullable:
                unit[v].append((b, empty(a)))
    check(unit)

    @lru_cache(None)
    def contract(v):
        terms, products = {}, {}
        for w, c in leaves[v]:
            if w:
                add_entry(terms, w, c)
        for a, b in useful[v]:
            if a in positive and b in positive:
                add_entry(products, (a, b), 1)
        for child, weight in unit[v]:
            letters, binary = contract(child)
            scale_add(terms, weight, letters)
            scale_add(products, weight, binary)
        return terms, products

    return {v: empty(v) for v in useful}, {v: contract(v) for v in positive}


def proper_evaluator(system):
    """Coefficient recursion for (10)."""

    @lru_cache(None)
    def coefficient(v, w):
        if v not in system:
            return 0
        terminals, binary = system[v]
        return terminals.get(w, 0) + sum(
            weight * coefficient(a, w[:cut]) * coefficient(b, w[cut:])
            for (a, b), weight in binary.items()
            for cut in range(1, len(w))
        )

    return coefficient


def test_grammar():
    machine = example_machine()
    variables, leaves, pairs, roots = quadratic_grammar(machine)
    useful = trim(variables, leaves, pairs, roots)
    check(0 < len(useful) < len(variables))
    check(not any(i == 2 or j == 2 for _, i, j in useful))
    limit = 4
    trees = raw_series(leaves, useful, limit)
    empty, system = proper_system(leaves, useful)
    coeff = proper_evaluator(system)
    samples = words("abc", limit)
    positive_end = False
    for v in useful:
        check(empty[v] == trees[v].get("", 0))
        for w in samples[1:]:
            check(coeff(v, w) == trees[v].get(w, 0))
    for w in samples:
        paths = list(successful_paths(machine, w))
        positive_end |= any(height >= 2 for _, height, _ in paths)
        value = sum(cost for _, _, cost in paths)
        raw = sum(weight * trees[v].get(w, 0) for v, weight in roots.items())
        proper = sum(weight * (coeff(v, w) if w else empty[v]) for v, weight in roots.items())
        check(value == raw == proper, "grammar mismatch on " + repr(w))
        if w == "c":
            check(paths and not value)
    check(positive_end and all(empty[v] for v in roots))
    print(
        "grammar:",
        len(variables),
        "variables,",
        len(useful),
        "useful,",
        len(samples),
        "words by paths, drain trees and proper system OK",
    )


def letter_at(description, pos):
    for block, exponent in description:
        size = len(block) * max(1, exponent)
        if pos < size:
            return block[pos % len(block)]
        pos -= size
    raise IndexError(pos)


def scaled_graph(machine, desc, bound):
    p, initial, rules, ends = machine
    n = sum(len(w) * max(1, e) for w, e in desc)
    weights = list(initial.values()) + list(ends.values()) + [r[-1] for r in rules]
    scale = lcm(*(F(w).denominator for w in weights))
    graph = defaultdict(dict)
    choices = defaultdict(int)
    source, sink = -1, -2

    def edge(first, last, weight):
        scaled = F(weight) * scale
        check(scaled.denominator == 1)
        choices[first] += 1
        add_entry(graph[first], last, scaled.numerator)

    edge(sink, sink, 1)
    for st, coeff in initial.items():
        edge(source, (0, st, 0), coeff)
    for pos, st, ht in product(range(n + 1), range(p), range(bound + 1)):
        here, sign = (pos, st, ht), int(ht > 0)
        if pos == n and (st, sign) in ends:
            edge(here, sink, ends[st, sign])
        for src, guard, label, jump, dest, cost in rules:
            if src != st or guard != sign or ht + jump > bound:
                continue
            if label and (pos == n or label != letter_at(desc, pos)):
                continue
            check(ht + jump >= 0)
            edge(here, (pos + len(label), dest, ht + jump), cost)
    maximum = max(abs(int(scale * w)) for w in weights + [1])
    bits = (max(choices.values()) * maximum).bit_length()
    return graph, source, sink, scale, bits


def power_entry(graph, source, sink, exponent, modulus):
    """Balanced matrix powering. Modulus zero asks for the full integer."""

    @lru_cache(None)
    def entry(u, v, n):
        if n == 1:
            raw = graph.get(u, {}).get(v, 0)
            return raw % modulus if modulus else raw
        total, split = 0, n // 2
        for mid in graph:
            left = entry(u, mid, split)
            if left:
                total += left * entry(mid, v, n - split)
                if modulus:
                    total %= modulus
        return total

    result = entry(source, sink, exponent)
    entry.cache_clear()
    return result


def test_modular():
    machine = example_machine()
    cases = [
        [],
        [("a", 1)],
        [("b", 0)],
        [("c", 0)],
        [("a", 2)],
        [("a", 1), ("b", 1)],
        [("b", 2)],
        [("ba", 1)],
    ]
    # Follow each description from its marked coefficient in (10) all
    # the way to the integer sink entry, including the empty coefficient.
    variables, leaves, pairs, roots = quadratic_grammar(machine)
    empty, system = proper_system(leaves, trim(variables, leaves, pairs, roots))
    evaluate = proper_evaluator(system)

    def grammar_value(word):
        return sum(
            weight * (evaluate(v, word) if word else empty[v]) for v, weight in roots.items()
        )

    residues, signs = 0, set()
    for desc in cases:
        w = expand(desc)
        check("".join(letter_at(desc, i) for i in range(len(w))) == w)
        # A tighter instance of (14). Each successful path has at most n
        # silent pops and at most one silent stay per interletter gap.
        bound = 3 * len(w) + 1
        paths = list(successful_paths(machine, w))
        check(all(length <= bound for length, _, _ in paths))
        graph, src, dst, scale, bits = scaled_graph(machine, desc, bound)
        exponent = bound + 2
        actual = power_entry(graph, src, dst, exponent, 0)
        check(scale > 1 and graph[dst][dst] == scale)
        edges, lengths = marked_test(desc)
        profile = sum(
            grammar_value(word) * block_coefficients(word, edges, len(lengths)).get(lengths, 0)
            for word in words("abc", len(w))
            if len(word) == len(w)
        )
        check(profile == grammar_value(w) == sum(c for _, _, c in paths))
        check(actual == scale**exponent * profile)
        signs.add((actual > 0) - (actual < 0))
        r0 = bits * exponent
        check(abs(actual) < 1 << r0 <= lcm(*range(1, 2 * r0 + 1)))
        detected = False
        for modulus in range(2, 2 * r0 + 1):
            residue = power_entry(graph, src, dst, exponent, modulus)
            residues += 1
            check(residue == actual % modulus)
            detected |= bool(residue)
        check(detected == bool(actual))
    check(signs == {-1, 0, 1})
    print(
        "modular powering:",
        len(cases),
        "scaled path sums and",
        residues,
        "residues including zero and negative entries OK",
    )


# Section 7. An instruction is (counter, next) for increment or
# (counter, if_zero, if_positive) for a conditional decrement.
def control_edges(program):
    edges = {}
    for pc, inst in enumerate(program):
        for branch, dest in enumerate(inst[1:]):
            operation = 1 if len(inst) == 2 else -branch
            edges[chr(97 + len(edges))] = (pc, inst[0], operation, dest)
    return edges


def true_history(program, edges, limit):
    """Independently run the deterministic program up to the input length."""
    pc, values, letters = 0, [0, 0], []
    while pc != len(program) and len(letters) < limit:
        inst = program[pc]
        counter = inst[0]
        if len(inst) == 2:
            delta, dest = 1, inst[1]
        elif values[counter] == 0:
            delta, dest = 0, inst[1]
        else:
            delta, dest = -1, inst[2]
        letters.append(
            next(a for a, info in edges.items() if info == (pc, counter, delta, dest))
        )
        values[counter] += delta
        pc = dest
    return "".join(letters) if pc == len(program) else None


def complemented_checkers(program, edges):
    halt, sink = len(program), len(program) + 1
    rules, accept = [], {}
    for i, pc, sign in product(range(2), range(sink + 1), range(2)):
        if pc != halt:
            accept[(i, pc), sign] = 1
        for letter, (src, counter, delta, dest) in edges.items():
            valid = src == pc and (counter != i or delta == 1 or sign == -delta)
            update = delta if valid and counter == i else 0
            target = dest if valid else sink
            rules.append(((i, pc), sign, letter, update, (i, target), 1))
    return {((0, 0), 0): 1, ((1, 0), 0): 1}, rules, accept


def test_ambiguity():
    programs = [
        [(0, 1), (0, 3, 2), (1, 3, 0)],  # halts
        [(1, 1), (1, 2, 0)],  # loops
        [],
    ]  # starts halted
    lengths, observed, tested = [], set(), 0
    for program in programs:
        edges = control_edges(program)
        start, rules, accept = complemented_checkers(program, edges)
        limit = 5
        history = true_history(program, edges, limit)
        lengths.append(None if history is None else len(history))
        missing = []
        for w in words(tuple(edges), limit):
            row = post(start, w, rules)
            check(sum(row.values()) == 2)
            multiplicity = finish(row, accept)
            check(0 <= multiplicity <= 2)
            observed.add(multiplicity)
            check((multiplicity == 0) == (w == history))
            if not multiplicity:
                missing.append(w)
            tested += 1
        check(missing == ([] if history is None else [history]))
    check(lengths == [3, None, 0] and observed == {0, 1, 2})
    print("ambiguity:", tested, "histories, complemented checkers and path counts 0/1/2 OK")


def main():
    tests = (
        test_bounds,
        test_graph,
        test_realtime,
        test_padded,
        test_specialization,
        test_deformation,
        test_gap_cutoff,
        test_detection,
        test_grammar,
        test_modular,
        test_ambiguity,
    )
    discovered = {
        func for name, func in globals().items() if name.startswith("test_") and callable(func)
    }
    check(
        len(tests) == len(discovered) and set(tests) == discovered,
        "test list missing a test or containing a duplicate",
    )
    for test in tests:
        test()
        print("PASS", test.__name__)
    print(f"PASS: {len(tests)}/{len(discovered)} exact tests completed.")


if __name__ == "__main__":
    main()
