"""Hermetic zero-dependency exact permutation-group verification for cubic maps."""

# Standard Library
from itertools import permutations
from math import factorial

# First Party
from ouropen_emit import Emitter, format_tex_int


def _steps(seq):
    return zip(seq, seq[1:] + seq[:1])


def _mul(p, q):
    """Right-to-left permutation composition: (_mul(p, q))[x] = p[q[x]]."""
    return tuple(map(p.__getitem__, q))


def _inv(p):
    out = [0] * len(p)
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def _comm(p, q):
    return _mul(_mul(p, q), _mul(_inv(p), _inv(q)))


def _is_single_k_cycle(p):
    k = len(p)
    if k == 0:
        return False
    seen = set()
    cur = 0
    while cur not in seen:
        seen.add(cur)
        cur = p[cur]
    return len(seen) == k


class _StabChain:
    """Incremental deterministic Schreier-Sims stabilizer chain in Sym(degree).

    Level i keeps the base point base[i], a transversal trans[i] (orbit point
    -> coset representative), the cached inverses of those representatives,
    and the strong generators that fix base[0..i-1].  After every call to
    extend() or add() the chain is a complete base and strong generating set:
    every Schreier generator has been sifted to the identity, so sift() is an
    exact membership test and order() is the exact group order.
    """

    def __init__(self, degree):
        self.ident = tuple(range(degree))
        self.degree = degree
        self.base = []
        self.trans = []
        self.tinv = []
        self.level_gens = []
        self.stack = []

    def _u_inv(self, lvl, pt):
        cache = self.tinv[lvl]
        out = cache.get(pt)
        if out is None:
            out = cache[pt] = _inv(self.trans[lvl][pt])
        return out

    def sift(self, perm):
        g = perm
        for idx, bpt in enumerate(self.base):
            img = g[bpt]
            if img not in self.trans[idx]:
                return idx, g
            g = _mul(self._u_inv(idx, img), g)
        if g == self.ident:
            return None, self.ident
        return len(self.base), g

    def _add_gen_at_level(self, lvl, new_g):
        if new_g in self.level_gens[lvl]:
            return
        gens = self.level_gens[lvl]
        gens.append(new_g)
        tr = self.trans[lvl]
        ident, stack = self.ident, self.stack
        new_pts = []
        for x in list(tr.keys()):
            y = new_g[x]
            su = _mul(new_g, tr[x])
            if y not in tr:
                tr[y] = su
                new_pts.append(y)
            else:
                sch = _mul(self._u_inv(lvl, y), su)
                if sch != ident:
                    stack.append(sch)
        head = 0
        while head < len(new_pts):
            x = new_pts[head]
            head += 1
            u_x = tr[x]
            for s in gens:
                y = s[x]
                su = _mul(s, u_x)
                if y not in tr:
                    tr[y] = su
                    new_pts.append(y)
                else:
                    sch = _mul(self._u_inv(lvl, y), su)
                    if sch != ident:
                        stack.append(sch)

    def _close(self):
        stack = self.stack
        while stack:
            g = stack.pop()
            fail_lvl, rem = self.sift(g)
            if fail_lvl is None:
                continue
            if fail_lvl == len(self.base):
                bpt = next(i for i in range(self.degree) if rem[i] != i)
                self.base.append(bpt)
                self.trans.append({bpt: self.ident})
                self.tinv.append({bpt: self.ident})
                self.level_gens.append([])
            for lvl in range(fail_lvl + 1):
                self._add_gen_at_level(lvl, rem)

    def extend(self, perms):
        """Adjoin perms and restore a complete base and strong gen. set."""
        self.stack.extend(perms)
        self._close()

    def add(self, perm):
        """Adjoin perm if it is not already a member; report whether it was."""
        if self.sift(perm)[0] is None:
            return False
        self.stack.append(perm)
        self._close()
        return True

    def order(self):
        out = 1
        for tr in self.trans:
            out *= len(tr)
        return out


def _schreier_sims_order(gens, degree):
    """Exact deterministic Schreier-Sims order of <gens> <= Sym(degree)."""
    chain = _StabChain(degree)
    chain.extend(gens)
    return chain.order()


def _derived_order(gens, degree):
    """Exact |[G, G]| for G = <gens> by normal closure in one stabilizer chain.

    [G, G] is the normal closure in G of the generator commutators [g, h].
    Keep one incremental Schreier-Sims chain for N.  Queue each nontrivial
    generator commutator, adding it to the chain.  For each queued element c
    and each s in gens and their inverses, sift s c s^-1 through the chain;
    when it does not sift to the identity, add it to the chain and queue it.
    On exit <N> is normalized by every generator of G and contains every
    generator commutator, while each queued element is a G-conjugate of a
    commutator, so N = [G, G].  |N| is the product of the transversal sizes.
    """
    chain = _StabChain(degree)
    queue = []
    for i, g in enumerate(gens):
        for h in gens[i + 1:]:
            c = _comm(g, h)
            if chain.add(c):
                queue.append(c)
    if not queue:
        return 1
    conj = [(s, _inv(s)) for s in gens] + [(_inv(s), s) for s in gens]
    head = 0
    while head < len(queue):
        c = queue[head]
        head += 1
        for s, s_inv in conj:
            x = _mul(_mul(s, c), s_inv)
            if chain.add(x):
                queue.append(x)
    return chain.order()


def incidence_orders(faces):
    """Compute (|R_V|, |H_3|, |H_2|, |H_1|) directly from face polygons."""
    vertices, edges, sectors, ends = {}, {}, {}, {}
    for face_idx, face in enumerate(faces):
        assert len({x for x, _ in face}) == len(face)
        assert len({ed for _, ed in face}) == len(face)
        for (x, ed), (y, _) in _steps(face):
            vertices.setdefault(x, len(vertices))
            edges.setdefault(ed, len(edges))
            sectors.setdefault(x, {})[face_idx] = ed
            ends.setdefault(ed, {})[face_idx] = (x, y)
    for pair in ends.values():
        assert len(pair) == 2
        first, second = pair.values()
        assert first == second[::-1]
    orders = {}
    for x, labels in sectors.items():
        assert len(labels) == 3
        cycle = [next(iter(labels))]
        for _ in range(3):
            edge = labels[cycle[-1]]
            (other,) = set(ends[edge]) - {cycle[-1]}
            cycle.append(other)
        assert cycle[0] == cycle[-1] and set(cycle) == set(labels)
        orders[x] = cycle[:3]

    n_vert, n_edge = len(vertices), len(edges)
    assert 3 * n_vert == 2 * n_edge
    gens = [[], [], [], []]
    for face_idx, face in enumerate(faces):
        v_perm = list(range(n_vert))
        c_perm = list(range(3 * n_vert))
        e_perm = list(range(n_edge))
        s_perm = list(range(2 * n_edge))
        for (x, p_edge), (y, q_edge) in _steps(face):
            i_v, j_v = vertices[x], vertices[y]
            v_perm[i_v] = j_v
            for r in range(3):
                src = (orders[x].index(face_idx) + r) % 3
                dst = (orders[y].index(face_idx) + r) % 3
                c_perm[3 * i_v + src] = 3 * j_v + dst
            i_e, j_e = edges[p_edge], edges[q_edge]
            e_perm[i_e] = j_e
            for r in range(2):
                src = list(ends[p_edge]).index(face_idx) ^ r
                dst = list(ends[q_edge]).index(face_idx) ^ r
                s_perm[2 * i_e + src] = 2 * j_e + dst
        ce_perm = c_perm + [3 * n_vert + x for x in e_perm]
        cs_perm = c_perm + [3 * n_vert + x for x in s_perm]
        for grp_gens, row in zip(gens, [v_perm, c_perm, ce_perm, cs_perm]):
            grp_gens.append(tuple(row))

    # Check vertex transitivity
    seen = {0}
    queue = [0]
    while queue:
        cur = queue.pop()
        for g in gens[0]:
            nxt = g[cur]
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    assert len(seen) == n_vert

    degs = (n_vert, 3 * n_vert, 3 * n_vert + n_edge, 3 * n_vert + 2 * n_edge)
    o_v, o_c, o_ce, o_cs = [
        _schreier_sims_order(g_list, deg) for g_list, deg in zip(gens, degs)
    ]
    assert o_c % o_v == 0 and o_ce % o_c == 0 and o_cs % o_ce == 0
    return o_v, o_c // o_v, o_ce // o_c, o_cs // o_ce


def conj1_orders(v_cnt, e_cnt, all_odd):
    """Conjecture 1 predicted factor orders (|R_V|, |H_3|, |H_2|, |H_1|)."""
    rv = factorial(v_cnt) // 2 if all_odd else factorial(v_cnt)
    h3 = 3 ** (v_cnt - 1)
    h2 = factorial(e_cnt) // 2
    h1 = 2 ** (e_cnt - 1)
    return rv, h3, h2, h1


def thm_a_orders(n_base, m_base, g_ord, ab_ord, t_ord):
    """Exact factor orders from Theorem A for f >= 4."""
    rv = (factorial(n_base) // 2) * (g_ord ** n_base) * t_ord // ab_ord
    h3 = 3 ** (n_base - 1)
    h2 = (factorial(m_base) // 2) * (g_ord ** m_base) // ab_ord
    h1 = 2 ** (m_base - 1)
    return rv, h3, h2, h1


def thm_b_orders(g_ord, ab_ord, delta):
    """Exact factor orders from Theorem B for f = 3."""
    rv = 2 * (g_ord ** 2)
    h3 = delta
    h2 = (g_ord ** 3) // ab_ord
    h1 = 4
    return rv, h3, h2, h1


def build_three_face(b_tuple):
    """Construct 3-face oriented map for a = (0 1 ... k-1) and given b."""
    k = len(b_tuple)
    a_tuple = tuple((i + 1) % k for i in range(k))
    matchings = [tuple(range(k)), a_tuple, b_tuple]
    faces = []
    for j in range(3):
        nxt = (j + 1) % 3
        face, x = [], 0
        for _ in range(k):
            y = matchings[j][x]
            face.append((x, (j, x)))
            x = matchings[nxt].index(y)
            face.append((k + y, (nxt, x)))
            if x == 0:
                break
        if len(face) != 2 * k:
            return None
        faces.append(face)
    g_ord = _schreier_sims_order([a_tuple, b_tuple], k)
    der_ord = _derived_order([a_tuple, b_tuple], k)
    ab_ord = g_ord // der_ord
    graph_gens = [
        tuple(list(t) + [k + (i + step) % 3 for i in range(3)])
        for t, step in [(a_tuple, 1), (b_tuple, -1)]
    ]
    delta = _schreier_sims_order(graph_gens, k + 3) // g_ord
    return faces, g_ord, ab_ord, delta


def lifted_faces(polygons, voltages, deg):
    """Lift base oriented polygons along a degree-deg voltage assignment."""
    ident = tuple(range(deg))
    out = []
    for poly in polygons:
        face, sheet = [], 0
        for _ in range(deg):
            for x, y in _steps(poly):
                edge = tuple(sorted((x, y)))
                perm = voltages.get(edge, ident)
                nxt = perm[sheet] if x < y else perm.index(sheet)
                face.append(((x, sheet), (edge, sheet if x < y else nxt)))
                sheet = nxt
            if sheet == 0:
                break
        assert len(face) == deg * len(poly) and sheet == 0
        out.append(face)
    return out


def map_darts(faces):
    """Dart tables (faceNext, rev) of the map incidence_orders verifies.

    Dart (f, i) is side i of face f: it runs along edge faces[f][i][1]
    from vertex faces[f][i][0] to the next vertex of the face.  Edge
    labels tell parallel edges apart, so this is the actual map.
    """
    darts = [(f, i) for f, face in enumerate(faces) for i in range(len(face))]
    idx = {d: n for n, d in enumerate(darts)}
    fnext = tuple(idx[f, (i + 1) % len(faces[f])] for f, i in darts)
    sides = {}
    for f, face in enumerate(faces):
        for i, (_, ed) in enumerate(face):
            sides.setdefault(ed, []).append(idx[f, i])
    rev = [None] * len(darts)
    for ed, pair in sides.items():
        if len(pair) != 2:
            raise ValueError(f'edge {ed!r} has {len(pair)} sides, not 2')
        rev[pair[0]], rev[pair[1]] = pair[1], pair[0]
    tail = [faces[f][i][0] for f, i in darts]
    for d, r in enumerate(rev):
        # rev runs the edge backwards: its next side leaves d's tail
        if tail[fnext[r]] != tail[d]:
            raise ValueError(f'dart {darts[d]} breaks the vertex rotation')
    return fnext, tuple(rev)


def map_canon(faces):
    """Canonical form of an oriented map up to dart bijections that
    commute with faceNext and rev.

    Every root dart is tried; darts are labeled in BFS order over the
    generators (faceNext, rev) and the lexicographically least relabeled
    (faceNext, rev) table wins.
    """
    fnext, rev = map_darts(faces)
    gens = (fnext, rev)
    forms = []
    for root in range(len(fnext)):
        lab, order = {root: 0}, [root]
        for d in order:
            for g in gens:
                if g[d] not in lab:
                    lab[g[d]] = len(order)
                    order.append(g[d])
        if len(order) != len(fnext):
            raise ValueError('map is not connected')
        forms.append(tuple(tuple(lab[g[d]] for d in order) for g in gens))
    return min(forms)


def class_sizes(forms):
    """Sorted multiplicities of the isomorphism classes among forms."""
    sizes = {}
    for form in forms:
        sizes[form] = sizes.get(form, 0) + 1
    return sorted(sizes.values())


# Nonabelian examples at k = 7 and 9, then the cyclic k = 9 case b = a².
EXTRA_B = [
    (2, 0, 6, 1, 3, 4, 5),
    (2, 0, 7, 5, 3, 1, 8, 6, 4),
    tuple((i + 2) % 9 for i in range(9)),
]
# S_4 monodromy generators of the tetrahedron cover
X4, Y4 = (1, 2, 3, 0), (1, 3, 0, 2)


def covering_inputs():
    """Face lists of the f >= 4 direct-check maps, in check order."""
    tetra = [[0, 1, 2], [0, 2, 3], [0, 3, 1], [1, 3, 2]]
    shift2, shift3 = (1, 0), (1, 2, 0)
    out = [
        ('tetra_c1', lifted_faces(tetra, {}, 1)),
        ('tetra_c2', lifted_faces(
            tetra, {(1, 2): shift2, (1, 3): shift2, (2, 3): shift2}, 2)),
        ('tetra_c3', lifted_faces(
            tetra, {(1, 2): shift3, (1, 3): shift3, (2, 3): shift3}, 3)),
        ('tetra_s4', lifted_faces(
            tetra, {(1, 2): X4, (1, 3): X4, (2, 3): Y4}, 4)),
    ]
    prism = [[0, 1, 2], [5, 4, 3], [1, 0, 3, 4], [2, 1, 4, 5],
             [0, 2, 5, 3]]
    out.append(('prism3', lifted_faces(prism, {}, 1)))

    # Digon + square base and linked-parity C_2 cover
    digon_base = [
        [(0, 0), (1, 1)],
        [(2, 2), (3, 3)],
        [(1, 0), (0, 4), (3, 2), (2, 5)],
        [(0, 1), (1, 5), (2, 3), (3, 4)],
    ]
    out.append(('digon_base', digon_base))
    digon2_faces = []
    for face in digon_base:
        boundary, sheet = [], 0
        for (x, ed), (y, _) in _steps(face * 2):
            nxt = sheet ^ int(ed in (0, 3))
            boundary.append(((x, sheet), (ed, sheet if x < y else nxt)))
            sheet = nxt
        digon2_faces.append(boundary)
    out.append(('digon_linked_c2', digon2_faces))

    # Truncated torus D_8 cover (n = 8, m = 12, d = 4, G = D_8, |B| = 4,
    # |T| = 2)
    torus_base = [
        [6, 3, 2, 5, 1, 4, 7],
        [7, 4, 2, 3, 1, 5, 8],
        [8, 5, 2, 4, 1, 3, 6],
        [6, 7, 8],
    ]
    s_d8, t_d8 = (0, 3, 2, 1), (1, 0, 3, 2)
    out.append(('torus_d8', lifted_faces(
        torus_base,
        {(2, 4): s_d8, (2, 5): s_d8, (6, 7): t_d8, (6, 8): X4,
         (7, 8): t_d8},
        4,
    )))

    # Classical 3x3x3 Rubik's cube (n=8, m=12, f=6, d=1, |T|=2)
    cube_faces = [
        [0, 1, 2, 3],
        [7, 6, 5, 4],
        [0, 4, 5, 1],
        [1, 5, 6, 2],
        [2, 6, 7, 3],
        [3, 7, 4, 0],
    ]
    out.append(('cube', lifted_faces(cube_faces, {}, 1)))
    return out


def box1_closed_forms():
    """Evaluate closed forms and construct the cycle witnesses.

    main() checks each returned value against the Schreier-Sims orders.
    """
    from math import factorial as fac
    # Theorem B exact order at k=3 vs Conj. 1:
    k3 = 8 * (3**5) // 3
    k3_c1 = fac(6) * 3**5 * (fac(9)//2) * 2**8
    assert k3_c1 > k3 and k3_c1 % k3 == 0
    # Theorem A (d=2 tet. cover) vs Cube:
    tet2 = 2**5 * 3**3 * (fac(4)*fac(6)//4)
    tet2 *= (2**10 // 4) * 2
    cube = 2**11 * 3**7 * (fac(8)*fac(12)//4) * 2
    assert cube > tet2 and cube % tet2 == 0
    # Explicit A_k full-cycle witness b = t*a^{-1}:
    witnesses = {}
    for k in (5, 7, 9, 11):
        t = {k-1: 2, 2: 1, 1: k-1}
        b = [t.get((x-1)%k, (x-1)%k)
             for x in range(k)]
        orb, cur = set(), 0
        while cur not in orb:
            orb.add(cur); cur = b[cur]
        assert len(orb) == k
        witnesses[k] = tuple(b)
    return k3, k3_c1, tet2, cube, witnesses


APPROX_SIG = 4  # significant figures of a table cell marked \approx
EXACT_DIGITS = 12  # longest integer a Table 1 or Conj. 1 cell prints
EXTREMA_DIGITS = 15  # longest integer a Table 2 extremum cell prints


def _fmt_int(val):
    return '$' + format_tex_int(val) + '$'


def _fmt_approx(val, sig=APPROX_SIG):
    """Round a positive integer to sig significant figures (half up),
    in exact integer arithmetic, and mark the cell \\approx."""
    if val <= 0 or len(str(val)) <= sig:
        raise ValueError(f'{val} is exact at {sig} significant figures')
    exp = len(str(val)) - 1
    unit = 10 ** (exp - sig + 1)
    mant, rem = divmod(val, unit)
    if 2 * rem >= unit:
        mant += 1
    if mant == 10 ** sig:
        mant, exp = 10 ** (sig - 1), exp + 1
    digits = str(mant)
    return f'$\\approx {digits[0]}.{digits[1:]}\\times 10^{{{exp}}}$'


def _fmt_cell(val, max_digits=EXACT_DIGITS):
    """(tex, approx): an exact integer up to max_digits digits, else a
    four-figure approximation marked \\approx."""
    if len(str(val)) <= max_digits:
        return _fmt_int(val), False
    return _fmt_approx(val), True


def _fmt_alt_max(k, val):
    """Exact Table 2 maximum 24 (k!/2)^5 (Theorem B extrema, k >= 5)."""
    if val != 24 * (factorial(k) // 2) ** 5:
        raise ValueError(f'{val} is not 24 ({k}!/2)^5')
    if len(str(val)) <= EXTREMA_DIGITS:
        return _fmt_int(val)
    return f'$24\\cdot({k}!/2)^5$'


def main():
    em = Emitter()
    verified_maps = []

    # 1. Exhaustive normalized 3-face census for k = 1, 3, 5 + exact Schreier-Sims checks
    census_counts = {}
    k5_min_act = None
    k5_max_act = None
    for k in (1, 3, 5):
        found = 0
        for b_tuple in permutations(range(k)):
            built = build_three_face(b_tuple)
            if built is None:
                continue
            faces, g_ord, ab_ord, delta = built
            act = incidence_orders(faces)
            exp = thm_b_orders(g_ord, ab_ord, delta)
            em.check(f'three_face_k{k}_b{found}', act == exp)
            verified_maps.append((f'3f_k{k}_{found}', act, faces))
            found += 1
            if k == 5 and g_ord == 5 and k5_min_act is None:
                k5_min_act = act
            if k == 5 and g_ord == 60 and k5_max_act is None:
                k5_max_act = act
        census_counts[k] = found
    em.check('census_k1_k3_k5', census_counts == {1: 1, 3: 1, 5: 8})
    for k in (1, 3, 5):
        em.emit(f'three_face_k{k}_count', census_counts[k],
                note=f'Normalized 3-face presentations at k={k}')

    # Check the three extra presentations beyond the census.
    for idx, b_tuple in enumerate(EXTRA_B):
        faces, g_ord, ab_ord, delta = build_three_face(b_tuple)
        act = incidence_orders(faces)
        exp = thm_b_orders(g_ord, ab_ord, delta)
        em.check(f'three_face_extra_{idx}', act == exp)
        verified_maps.append((f'3f_extra_{idx}', act, faces))

    # 2. Direct Schreier-Sims checks on f >= 4 covers and base maps;
    # 3. the classical 3x3x3 Rubik's cube (n=8, m=12, f=6, d=1, |T|=2)
    acts = {}
    for name, faces in covering_inputs():
        acts[name] = incidence_orders(faces)
        verified_maps.append((name, acts[name], faces))
    tet1_act, tet2_act = acts['tetra_c1'], acts['tetra_c2']
    tet3_act, tet_s4_act = acts['tetra_c3'], acts['tetra_s4']
    prism_act, digon2_act = acts['prism3'], acts['digon_linked_c2']
    torus_d8_act, cube_act = acts['torus_d8'], acts['cube']
    em.check('tetra_c1', tet1_act == thm_a_orders(4, 6, 1, 1, 1))
    em.check('tetra_c2', tet2_act == thm_a_orders(4, 6, 2, 2, 2))
    em.check('tetra_c3', tet3_act == thm_a_orders(4, 6, 3, 3, 3))
    em.check('s4_monodromy_order', _schreier_sims_order([X4, Y4], 4) == 24)
    em.check('tetra_s4', tet_s4_act == thm_a_orders(4, 6, 24, 2, 2))
    em.check('prism3', prism_act == thm_a_orders(6, 9, 1, 1, 2))
    em.check('digon_base',
             acts['digon_base'] == thm_a_orders(4, 6, 1, 1, 2))
    em.check('digon_linked_c2', digon2_act == thm_a_orders(4, 6, 2, 2, 2))
    em.check('torus_d8', torus_d8_act == thm_a_orders(8, 12, 8, 4, 2))
    cube_thm_a = thm_a_orders(8, 12, 1, 1, 2)
    cube_ord = cube_act[0] * cube_act[1] * cube_act[2] * cube_act[3]
    em.check('cube_exact_match', cube_act == cube_thm_a and cube_ord == 43_252_003_274_489_856_000)

    # Oriented-map isomorphism classes among the verified presentations
    forms = [map_canon(faces) for _, _, faces in verified_maps]
    sizes = class_sizes(forms)
    em.check('direct_map_classes_16', len(sizes) == 16,
             detail=f'{len(sizes)} classes')
    em.check('direct_map_class_sizes', sizes == [1] * 14 + [3, 5],
             detail=f'class sizes {sizes}')
    em.check('direct_classes_le_presentations',
             len(sizes) <= len(verified_maps))
    census_classes = {}
    for k in (1, 3, 5):
        tag = f'3f_k{k}_'
        census_classes[k] = len({
            form for (name, _, _), form in zip(verified_maps, forms)
            if name.startswith(tag)
        })
        em.check(f'three_face_k{k}_classes_le_presentations',
                 census_classes[k] <= census_counts[k])
    em.check('census_classes_k1_k3_k5',
             census_classes == {1: 1, 3: 1, 5: 2},
             detail=f'classes {census_classes}')

    # 4. Extrema A_k realization b = t * a^{-1} for odd k = 5..101
    odd_ks = list(range(5, 102, 2))
    checked_odd_ks = []
    checked_group_ks = []
    ext_b_perms = {}
    for k in odd_ks:
        a_perm = tuple((i + 1) % k for i in range(k))
        t_list = list(range(k))
        t_list[k - 1], t_list[2], t_list[1] = 2, 1, k - 1
        t_perm = tuple(t_list)
        b_perm = _mul(t_perm, _inv(a_perm))
        ext_b_perms[k] = b_perm
        ba_perm = _mul(_inv(b_perm), a_perm)
        em.check(f'ext_cycle_b_k{k}', _is_single_k_cycle(b_perm))
        em.check(f'ext_cycle_ba_k{k}', _is_single_k_cycle(ba_perm))
        checked_odd_ks.append(k)
        if k <= 11:
            em.check(
                f'ext_alt_order_k{k}',
                _schreier_sims_order([a_perm, b_perm], k) == factorial(k) // 2,
            )
            checked_group_ks.append(k)

    # 5. Planar Euler bound check for f >= 4, d >= 2
    for f_cnt in range(4, 25):
        for deg in range(2, 12):
            for chi_q in (2, 0, -2, -4):
                em.check(
                    f'euler_f{f_cnt}_d{deg}_c{chi_q}',
                    deg * chi_q - (deg - 1) * f_cnt <= 0,
                )

    # 6. Audit Dutour Sikiric (arXiv:2012.00473v1) Section 3 p. 3 Prism_3 generator 2 typo
    gen2_cycles = [(28, 27, 25), (30, 28, 26), (6, 14, 22), (4, 12, 20), (1, 9, 17)]
    seen = [x for cyc in gen2_cycles for x in cyc]
    dups = sorted({x for x in seen if seen.count(x) > 1})
    missing_block = sorted(set(range(25, 31)) - set(seen))
    em.check('prism_typo_dup_28', dups == [28] and missing_block == [29])

    # Emit exact verified numbers for prose and abstract
    theta_act = thm_b_orders(1, 1, 3)
    k3_act = thm_b_orders(3, 3, 1)
    theta_ord = theta_act[0] * theta_act[1] * theta_act[2] * theta_act[3]
    theta_conj = conj1_orders(2, 3, False)
    theta_conj_ord = theta_conj[0] * theta_conj[1] * theta_conj[2] * theta_conj[3]
    k3_ord = k3_act[0] * k3_act[1] * k3_act[2] * k3_act[3]
    tet2_ord = tet2_act[0] * tet2_act[1] * tet2_act[2] * tet2_act[3]
    tet1_ord = tet1_act[0] * tet1_act[1] * tet1_act[2] * tet1_act[3]
    tet3_ord = tet3_act[0] * tet3_act[1] * tet3_act[2] * tet3_act[3]
    prism_ord = prism_act[0] * prism_act[1] * prism_act[2] * prism_act[3]

    k3_conj = conj1_orders(6, 9, False)
    k3_conj_ord = k3_conj[0] * k3_conj[1] * k3_conj[2] * k3_conj[3]
    tet2_conj = conj1_orders(8, 12, False)
    tet2_conj_ord = tet2_conj[0] * tet2_conj[1] * tet2_conj[2] * tet2_conj[3]

    em.check('k3_ratio_div', k3_conj_ord % k3_ord == 0)
    em.check('tet2_ratio_div', tet2_conj_ord % tet2_ord == 0)
    em.check('tet2_conj_equals_cube', tet2_conj_ord == cube_ord)

    # The closed forms must agree with the exact orders above
    bx_k3, bx_k3_c1, bx_tet2, bx_cube, bx_wit = box1_closed_forms()
    em.check('box1_k3_ord', bx_k3 == k3_ord)
    em.check('box1_k3_conj_ord', bx_k3_c1 == k3_conj_ord)
    em.check('box1_tet2_ord', bx_tet2 == tet2_ord)
    em.check('box1_cube_ord', bx_cube == cube_ord)
    for k, b in bx_wit.items():
        em.check(f'box1_witness_k{k}', b == ext_b_perms[k])

    em.emit('direct_maps_checked', len(verified_maps),
            note='Map presentations verified via exact Schreier-Sims '
            'permutation groups (not pairwise non-isomorphic)')
    em.emit('direct_map_classes', len(sizes),
            note='Oriented-map isomorphism classes (dart bijections '
            'commuting with faceNext and rev) among the verified '
            'presentations; class sizes ' + str(sizes))
    for k in (1, 3, 5):
        em.emit(f'three_face_k{k}_classes', census_classes[k],
                note='Oriented-map isomorphism classes among the '
                f'normalized 3-face presentations at k={k}')
    em.emit('extrema_odd_count', len(checked_odd_ks), note='Odd integers k in [5, 101] checked for b = t a^{-1} cycle condition')
    em.emit('extrema_max_k', max(checked_odd_ks), note='input_param: maximum odd k checked for A_k cycle condition')
    em.emit('extrema_group_max_k', max(checked_group_ks), note='input_param: maximum odd k with exact Schreier-Sims order |<a,b>| = k!/2 verified')

    em.emit('theta_ord', theta_ord, note='Exact |R| for 3-face k=1 sphere theta map')
    em.emit('theta_conj_ord', theta_conj_ord, note='Conjecture 1 predicted |R| for theta map')
    em.emit('k3_rv', k3_act[0], note='|R_V| for 3-face k=3 torus map')
    em.emit('k3_h3', k3_act[1], note='|H_3| for 3-face k=3 torus map')
    em.emit('k3_h2', k3_act[2], note='|H_2| for 3-face k=3 torus map')
    em.emit('k3_h1', k3_act[3], note='|H_1| for 3-face k=3 torus map')
    em.emit('k3_ord', k3_ord, note='Exact |R| for 3-face k=3 torus map')
    em.emit('k3_conj_rv', k3_conj[0], note='Conjecture 1 |R_V| for v=6, e=9 even-face map')
    em.emit('k3_conj_h3', k3_conj[1], note='Conjecture 1 |H_3| for v=6, e=9')
    em.emit('k3_conj_h2', k3_conj[2], note='Conjecture 1 |H_2| for v=6, e=9')
    em.emit('k3_conj_h1', k3_conj[3], note='Conjecture 1 |H_1| for v=6, e=9')
    em.emit('k3_conj_ord', k3_conj_ord, note='Conjecture 1 |R| for v=6, e=9 even-face map')
    em.emit('k3_collapse_factor', k3_conj_ord // k3_ord, note='Exact ratio |R_conj|/|R| for k=3 torus map')

    em.emit('tet1_ord', tet1_ord, note='Exact |R| for sphere tetrahedron')
    em.emit('tet2_rv', tet2_act[0], note='|R_V| for 4-face degree-2 tetrahedron cover')
    em.emit('tet2_h3', tet2_act[1], note='|H_3| for 4-face degree-2 tetrahedron cover')
    em.emit('tet2_h2', tet2_act[2], note='|H_2| for 4-face degree-2 tetrahedron cover')
    em.emit('tet2_h1', tet2_act[3], note='|H_1| for 4-face degree-2 tetrahedron cover')
    em.emit('tet2_ord', tet2_ord, note='Exact |R| for 4-face degree-2 tetrahedron cover')
    em.emit('tet2_conj_rv', tet2_conj[0], note='Conjecture 1 |R_V| for v=8, e=12 even-face map')
    em.emit('tet2_conj_h3', tet2_conj[1], note='Conjecture 1 |H_3| for v=8, e=12')
    em.emit('tet2_conj_h2', tet2_conj[2], note='Conjecture 1 |H_2| for v=8, e=12')
    em.emit('tet2_conj_h1', tet2_conj[3], note='Conjecture 1 |H_1| for v=8, e=12')
    em.emit('tet2_conj_ord', tet2_conj_ord, note='Conjecture 1 |R| for v=8, e=12 even-face map')
    em.emit('tet2_collapse_factor', tet2_conj_ord // tet2_ord, note='Exact ratio |R_conj|/|R| for degree-2 tetrahedron cover')

    # Worked example: linked-parity digon-square C_2 cover beside tet2
    digon2_ord = digon2_act[0] * digon2_act[1] * digon2_act[2] * digon2_act[3]
    em.check('digon2_matches_tet2', digon2_act == tet2_act)
    em.emit('digon2_rv', digon2_act[0], note='|R_V| for linked-parity digon-square C_2 cover')
    em.emit('digon2_h3', digon2_act[1], note='|H_3| for linked-parity digon-square C_2 cover')
    em.emit('digon2_h2', digon2_act[2], note='|H_2| for linked-parity digon-square C_2 cover')
    em.emit('digon2_h1', digon2_act[3], note='|H_1| for linked-parity digon-square C_2 cover')
    em.emit('digon2_ord', digon2_ord, note='Exact |R| for linked-parity digon-square C_2 cover')
    em.emit('cube_ord', cube_ord, note='Exact |R| for classical 3x3x3 Rubik cube')
    em.emit('prism_ord', prism_ord, note='Exact |R| for triangular prism')
    em.emit('tet3_ord', tet3_ord, note='Exact |R| for degree-3 tetrahedron cover')
    em.emit('tet_s4_rv', tet_s4_act[0], note='|R_V| for S_4 tetrahedron cover')
    em.emit('tet_s4_h2', tet_s4_act[2], note='|H_2| for S_4 tetrahedron cover')
    em.emit('torus_d8_rv', torus_d8_act[0], note='|R_V| for D_8 truncated torus cover')
    em.emit('torus_d8_h2', torus_d8_act[2], note='|H_2| for D_8 truncated torus cover')

    # Three-face sharp extrema for k = 5, 7, 9, 11 derived from Theorem B formula
    ext_min_by_k = {}
    ext_max_by_k = {}
    for k in (5, 7, 9, 11):
        d_k = 1 if k % 3 == 0 else 3
        mn_t = thm_b_orders(k, k, d_k)
        mx_t = thm_b_orders(factorial(k) // 2, 1, 3)
        ext_min_by_k[k] = mn_t[0] * mn_t[1] * mn_t[2] * mn_t[3]
        ext_max_by_k[k] = mx_t[0] * mx_t[1] * mx_t[2] * mx_t[3]
    em.check('k5_ext_match', ext_min_by_k[5] == k5_min_act[0] * k5_min_act[1] * k5_min_act[2] * k5_min_act[3])
    em.check('k5_max_match', ext_max_by_k[5] == k5_max_act[0] * k5_max_act[1] * k5_max_act[2] * k5_max_act[3])
    em.check('k7_to_k9_drop', ext_min_by_k[9] < ext_min_by_k[7])
    em.emit('ext_k5_min', ext_min_by_k[5], note='Sharp minimum |R| for 3-face k=5 (g=2)')
    em.emit('ext_k5_max', ext_max_by_k[5], note='Sharp maximum |R| for 3-face k=5 (g=2)')
    em.emit('ext_k7_min', ext_min_by_k[7], note='Sharp minimum |R| for 3-face k=7 (g=3)')
    em.emit('ext_k9_min', ext_min_by_k[9], note='Sharp minimum |R| for 3-face k=9 (g=4, drops below k=7)')
    em.emit('ext_k11_min', ext_min_by_k[11], note='Sharp minimum |R| for 3-face k=11 (g=5)')
    em.emit('prism_typo_dup', dups[0], note='Repeated label in arXiv:2012.00473v1 Section 3 generator 2')
    em.emit('prism_typo_missing', missing_block[0], note='Omitted label in arXiv:2012.00473v1 Section 3 generator 2')

    # Table 1: Conjecture 1 vs Exact Orders across 10 flagship verified maps
    table1_specs = [
        ('Theta ($f=3, k=1$, sphere)', 2, 3, 3, 0, False, '$k=1, G=1, \\delta=3$', theta_act),
        ('Torus $3$-face ($k=3$)', 6, 9, 3, 1, False, '$k=3, G=C_3, \\delta=1$', k3_act),
        ('Genus-$2$ $3$-face min ($k=5$)', 10, 15, 3, 2, False, '$k=5, G=C_5, \\delta=3$', k5_min_act),
        ('Genus-$2$ $3$-face max ($k=5$)', 10, 15, 3, 2, False, '$k=5, G=A_5, \\delta=3$', k5_max_act),
        ('Tetrahedron ($f=4$, sphere)', 4, 6, 4, 0, True, '$d=1, G=1, |T|=1$', tet1_act),
        ('Tetrahedron $C_2$ cover (torus)', 8, 12, 4, 1, False, '$d=2, G=C_2, |T|=2$', tet2_act),
        ('Digon--square $C_2$ cover (torus)', 8, 12, 4, 1, False, '$d=2, G=C_2, |T|=2$', digon2_act),
        ('Tetrahedron $C_3$ cover ($g=2$)', 12, 18, 4, 2, True, '$d=3, G=C_3, |T|=3$', tet3_act),
        ('Tetrahedron $S_4$ cover ($g=3$)', 16, 24, 4, 3, False, '$d=4, G=S_4, |T|=2$', tet_s4_act),
        ('Cube ($f=6$, sphere)', 8, 12, 6, 0, False, '$d=1, G=1, |T|=2$', cube_act),
    ]
    t1_rows, approx_cells = [], []
    for label, v_c, e_c, f_c, g_c, all_odd, params, act in table1_specs:
        em.check(f'euler_{v_c}_{e_c}_{f_c}_{g_c}', v_c - e_c + f_c == 2 - 2 * g_c)
        pred = conj1_orders(v_c, e_c, all_odd)
        fails = []
        if act[3] != pred[3]:
            fails.append('(i)')
        if act[2] != pred[2]:
            fails.append('(ii)')
        if act[1] != pred[1]:
            fails.append('(iii)')
        if act[0] != pred[0]:
            fails.append('(iv)')
        status = 'Matches Conj.~1' if not fails else 'Fails ' + ', '.join(fails)
        cells = []
        for col, val in zip(('rv', 'h3', 'h2', 'h1'), act):
            tex, approx = _fmt_cell(val)
            if approx:
                approx_cells.append(f'map_comparison:{label}:{col}')
            cells.append(tex)
        t1_rows.append(
            f'{label} & $({v_c},{e_c},{f_c})$ & {params} & '
            + ' & '.join(cells) + f' & {status} \\\\'
        )
    em.emit_table('map_comparison', '\n'.join(t1_rows))

    # Table 2: Three-face sharp genus-wise extrema (min and max exact)
    t2_rows = []
    for k in (1, 3, 5, 7, 9, 11):
        genus = (k - 1) // 2
        if k == 1:
            mn, mx, d_min = 24, 24, 3
        elif k == 3:
            mn, mx, d_min = 648, 648, 1
        else:
            d_min = 1 if k % 3 == 0 else 3
            mn = 8 * d_min * (k ** 4)
            mx = 24 * ((factorial(k) // 2) ** 5)
        em.check(f'ext_k{k}_min_exact_digits',
                 len(str(mn)) <= EXTREMA_DIGITS)
        mx_s = _fmt_alt_max(k, mx) if k >= 5 else _fmt_int(mx)
        conj_v = conj1_orders(2 * k, 3 * k, False)
        conj_ord = conj_v[0] * conj_v[1] * conj_v[2] * conj_v[3]
        conj_s, approx = _fmt_cell(conj_ord)
        if approx:
            approx_cells.append(f'three_face_extrema:k={k}:conj')
            em.emit(f'ext_k{k}_conj_ord', conj_ord, auxiliary=True,
                    note=f'Exact Conjecture 1 |R| for v={2 * k}, '
                    f'e={3 * k} (Table 2, printed rounded)')
        if k >= 7:
            em.emit(f'ext_k{k}_max', mx, auxiliary=True,
                    note=f'Sharp maximum |R| = 24 ({k}!/2)^5 for 3-face '
                    f'k={k} (Table 2, printed factored)')
        t2_rows.append(
            f'${k}$ & ${2 * k}$ & ${genus}$ & ${d_min}$ & '
            f'{_fmt_int(mn)} & {mx_s} & {conj_s} \\\\'
        )
    em.emit_table('three_face_extrema', '\n'.join(t2_rows))
    # The captions say every Table 1 cell and every Table 2 extremum is
    # exact; only Conjecture 1 cells may be rounded
    em.check('approx_cells_only_conj',
             all(c.startswith('three_face_extrema:') and c.endswith(':conj')
                 for c in approx_cells),
             detail=f'approximate cells {approx_cells}')
    em.emit('approx_sig_figs', APPROX_SIG,
            note='Significant figures of table cells marked \\approx '
            '(rounded half up); numbers.json holds the exact integers')
    em.emit('approx_cell_count', len(approx_cells), auxiliary=True,
            note='Table cells marked \\approx: ' + ', '.join(approx_cells))

    em.save()


if __name__ == '__main__':
    main()
