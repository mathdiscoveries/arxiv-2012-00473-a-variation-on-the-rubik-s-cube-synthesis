# Proof of the exact move group formulas

We use the incidence model of [Dutour Sikirić, §§2–4](https://arxiv.org/pdf/2012.00473v1). A turn cycles vertices and edges of a simple facial boundary, preserving cyclic orders on corner triples and carrying the turning face's labels to themselves on both kinds of pieces. We work with finite connected oriented cellular cubic maps with the distinct incidences specified in the statement. We compose right to left. All the arguments below concern the actual action on labelled pieces. In particular a kernel taken in a projected group only specifies the action visible there.

The main issue is independence. A turn around a base face permutes copies of vertices and of edges by the same circuit, so their totals in the abelianization agree. Sections 3–5 show why no further relation between those copies survives when the base has at least four faces. With three faces, the relation between the two vertex parts and the three matching types needs a separate argument in §§7–8.

## 1. Passing to the base map for \(f\ge4\)

Write \(s_F,t_F\) for the vertex and edge cycles of face \(F\). Each family acts transitively, since adjacent vertices share a face, and two incident edges share a face. A stable partition has constant cyclic face triples on classes, and each \(s_F\) sends equivalent vertices to equivalent vertices. The refinement terminates and gives the coarsest such partition by induction over the rounds. Fix any stable partition. Each \(s_F\) permutes its classes, since its inverse is a positive power. Thus the class size \(d\) is constant.

A dart is an edge with a direction. Group darts by the class of their tail and their left face. Facial succession respects these classes, as does rotation at the tail by the cyclic triple condition. So does reversal, since reversal followed by a fixed sense of vertex rotation is facial succession. Reversal changes the left face and has no fixed class. At a vertex class the three dart classes are distinct. This gives a graph covering of degree \(d\), with the induced rotations giving an oriented map \(Q\) (equivalently glue the oriented boundary polygons along opposite darts). Each face projects to one cycle of dart classes, repeated \(d\) times, since the darts on that face form one cycle upstairs. No two classes in that cycle have the same tail or the same underlying edge, by their common left face. Thus the incidence assumptions hold again. The quotient is connected, and has no loops, since a loop would repeat a vertex on a face of length greater than one and its two sides are distinct. The same observation applies upstairs. The base has \(n\ge4\) vertices since a cubic map on two vertices has at most three faces by Euler's formula. Write \(m=3n/2\).

Conversely, let \(p:M\to Q\) be any face-preserving covering, naming corresponding faces alike. It respects reversal and facial succession, hence also rotation at the tail, which is succession after reversal. The local bijection on outgoing darts thus preserves cyclic face triples. Since incidence with \(F\) agrees at a vertex and its image, \(p\) intertwines the two vertex permutations \(s_F\) even off \(F\), where both act trivially. Thus the vertex fibres form a stable partition. Two darts have the same image exactly when their tails have the same image and their left faces agree, since a tail and a left face determine a unique dart downstairs. Hence the covering identifies the dart quotient for its fibre partition with \(Q\).

It follows that every face-preserving covering \(Q\to Q'\) has degree one exactly when the only stable partition of \(Q\) is the partition into singletons. Indeed, the degree is the common fibre size, and every stable partition gives such a covering by the dart construction. The quotient by the coarsest stable partition of \(M\) is minimal, since a stable partition downstairs merging two vertices would pull back to a strictly coarser stable partition upstairs.

Now let \(p:M\to Q\) be any minimal quotient. Since the fibre partition is stable, each class of the coarsest stable partition of \(M\) is a union of fibres. The images of these classes therefore partition \(Q\), and this partition is stable because cyclic face triples and facial steps project under \(p\). By minimality the images are singletons. Thus the fibres are exactly the coarsest stable classes, and the resulting isomorphism of oriented quotients commutes with the projections from \(M\).

We prove both position actions on \(Q\) primitive, meaning that no invariant partition exists other than singletons and the one-part partition. For a single cycle preserving a partition, either its support lies in a block or it cycles whole blocks nontrivially. This follows by considering the orbit of a block meeting the support and noting that a moved block contains no fixed point.

In a proper invariant vertex partition a whole face cannot lie in a block. Each neighbor would have two consecutive vertices in that block, forcing containment too, and the dual graph is connected. Thus each block has a common unordered face triple. Some adjacent vertices have different triples, else only three faces occur. Along a directed step on \(F\) between such vertices, the two triples intersect in precisely \(F\) and the opposite face of the step. This identifies the opposite face throughout the source block, determining the cyclic order there. Once a block has a common order, each outgoing step has a known opposite face throughout, which determines the order at the entire successor block by reversal. Propagation gives stability.

For a proper invariant edge partition, if one face were contained in a block, any neighbor moving that block would have to contain every edge of the first face. This is impossible since consecutive edges have different opposite faces. Containment would therefore propagate. Each edge block consequently has a common face pair. Group darts by block and left face. Reversal and facial succession preserve this partition, hence so does vertex rotation. Each rotation orbit of dart classes has length three by the three distinct left faces. Its three classes have the same tail set, containing one tail per dart of each class. These sets partition the vertices since the three outgoing darts at any tail exhaust its rotation orbit there. They give a stable partition by facial succession. Its class size is the edge block size, and it cannot be one part since \(f>3\). This proves both primitivity assertions.

## 2. Joint position permutations on the base

We use [G. A. Jones, *Primitive permutation groups containing a cycle*, Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/1209.5169#page=2). A primitive group containing a single cycle fixing at least three points contains the alternating group. With two fixed points in degree eight the only possible exception is the projective line action of \(\mathrm{PGL}_2(7)\).

A shortest face has length \(p\le 3n/f\). Its edge cycle fixes at least \(m/2\ge3\) edges. For vertices, if \(f\ge5\) then \(n\ge6\) by Euler and \(n-p\ge2n/5>2\). If \(f=4\) then \(n=4+4g_Q\) for the base genus \(g_Q\), and \(n-p\ge n/4\). A primitive group of degree four acts transitively on the three pair partitions (else it fixes one), so its order is divisible by 12 and it contains \(A_4\).

The only outstanding case is four hexagons on eight vertices. Each vertex misses one face, so the four fixed pairs partition the vertices. On a given hexagon \(F\), deleting the fixed pair of another face \(J\) leaves four vertices paired by the two edges shared with \(J\). Indeed at each common vertex precisely one edge is shared. Thus the deleted pair is adjacent or opposite. If all three pairs were adjacent they would tile the hexagon, and deleting any pair forces the other two as the unique perfect matching of the remaining path. An edge would then have two opposite faces. Choose \(J\) missing an opposite pair. The half-turn \(s_F^3\) swaps those two fixed points of \(s_J\) and interchanges the two shared edges, preserving their directions along \(F\), hence along \(J\) too. In the exceptional projective action, put the fixed points of \(s_J\) at zero and infinity. Multiplication by a scalar is conjugated to its inverse by a map \(x\mapsto c/x\). Thus \(s_F^3\) would conjugate \(s_J\) to its inverse, contradicting preservation of those directed steps of a six-cycle.

The joint image \(P\) on the base positions is therefore \(A_n\times A_m\) if all base faces are odd and the equal-parity subgroup of \(S_n\times S_m\) otherwise. Indeed each face has the same sign on both sets. The edge projection of the kernel fixing vertices is normal in the edge image and contained in \(A_m\). It is nontrivial by \(m!/2>n!\), hence all of \(A_m\) by simplicity. This proves the assertion.

## 3. Transport and point stabilizers

Use the spanning-tree numbering in Theorem A. A step between consecutive vertices travels along the intervening edge. A step between consecutive midpoints travels via their common vertex. Both transport the sheet index by the graph covering and translate the local label coordinate, in \(C_3\) and \(C_2\) respectively. At a stationary slot the transport is the identity. Call a base vertex or midpoint a slot. Put
\[
 L_V=G\times C_3,\qquad L_E=G\times C_2,\qquad
 K=\ker(R\to P).
\]
Thus \(K\le L_V^n\times L_E^m\). A word \(r\) has a local transport \(l_r(i)\) at each source slot with
\(l_{rs}(i)=l_r(si)l_s(i)\).
The sum of the sheet classes in \(B=G/[G,G]\) is additive on each type, and on a turn equals \(h_F\) on both types by reading the same circuit from different starting points. The label shifts sum to zero on each type by telescoping the coordinates of the moving face. This proves necessity of all the constraints.

At any one slot the full stabilizer in \(R\) realizes every element of the corresponding \(L\). For vertices, any graph walk can be followed by choosing a face at each step. For midpoints, any walk between midpoints can be followed after erasing immediate reversals, since each pair of incident edges shares a face and inverse turns are available. Closed walks therefore realize \(G\) on the sheets, since tree transport is trivial. There are also pure local label generators. At a vertex traverse an edge along \(F\) then back along its other face \(J\). The sheet returns unchanged. If \(z_x(F)\) denotes the label of face \(F\) at vertex \(x\), the shift for this walk \(x\to y\to x\) is
\[
 (z_y(F)-z_y(J))-(z_x(F)-z_x(J)).
\]
The two differences are opposite units by coherent orientation. The resulting unit is the same for every such directed walk, since at the tail the ordered pair (left face, right face) always has the same cyclic sense. At a midpoint take the triangle through the three incident edges at one endpoint, moving between successive midpoints via that endpoint. Sheet transport cancels by backtracking. At each midpoint the arriving and departing face labels differ, so the net shift is \(1+1+1=1\) in \(C_2\).

We need two stabilizer facts.

* The projection of \(K\) at each slot is all of \(L\).
* On the pointwise stabilizer of any two distinct slots of one type, every homomorphism to an abelian group vanishing on \(K\) and on all conjugated turns missing those slots is zero. Here a conjugated turn misses the slots when its conjugated base support avoids them.

For the first, the local image of \(K\) is normal in \(L\). Modulo it the local action of the stabilizer factors through the point stabilizer in \(P\), killing every conjugated turn missing that point, since its local transport is trivial. For the second we likewise work in \(P\). We give the generation details for \(s=1,2\) specified slots of one type. The two remaining degrees are \(n-s,m\) or \(n,m-s\).

If an even face exists there is an even face missing at least two vertices. Indeed an even non-Hamiltonian face suffices since \(n\) is even. In the presence of a Hamiltonian face, each other face has its vertices paired by shared edges with it, hence is even, and some face is non-Hamiltonian. Every face misses at least \(m-n\ge2\) edges. Conjugate this even turn to miss the specified slots using transitivity on pairs. Its projections are odd in both remaining symmetric groups. Its normal closure in the equal-parity stabilizer is the whole stabilizer. To see this, commute with elements of each separate alternating factor. In degree at least five simplicity and the trivial centralizer of the alternating group give that factor. In degree four an odd permutation is a transposition or four-cycle, and acts by inversion on \(A_4/V_4=C_3\), where \(V_4\) is the double-transposition group with identity. The commutators thus generate a normal subgroup of \(A_4\) containing a three-cycle, hence \(A_4\). Degree three also gives inversion on \(A_3\), and degree two needs nothing. The odd pair finishes generation.

If all faces are odd and \(n>4\), then \(n\ge8\) since \(n=6\) would have an odd number \(5-2g_Q\) of odd faces summing to 18. A shortest face misses at least three vertices by §2 and oddness (at \(n=8\), its length is at most five). The two remaining alternating factors are simple nonabelian, and the same separate commutators work.

If all faces are odd and \(n=4\), all four faces are triangles. The stabilizers for one vertex, one edge or two edges respectively have factors
\[
 (A_3,A_6),\quad (A_4,A_5),\quad (A_4,A_4).
\]
A triangular turn can be conjugated to avoid the specified slots. In the first two cases the simple second factor is obtained separately, then the first by normal generation by a three-cycle. In the last case we can invert the edge three-cycle alone by conjugation in \(P\), swapping two of its letters and two outside its support. The resulting conjugate still misses the pair. This isolates a three-cycle in the second factor, giving both factors as before. For two vertices we need only the second assertion, immediate since the stabilizer is \(A_6\), which is perfect. This proves both facts.

## 4. Separating the abelian coordinates

Write \(A=L/[L,L]=B\times C_r\) for the abelianized local group of either type, with \(r=3,2\) respectively, and \(q=n,m\) slots. Let \(\overline K\) denote the simultaneous coordinatewise abelianization image of \(K\) on both types. Conjugation acts on this image just by \(P\) permuting slots.

First, the subgroup of \(A\) generated by all differences \(k_i-k_j\) on this type for \(k\in\overline K\) is all of \(A\). Denote the quotient by those differences by \(D\). In \(D\) every kernel vector is constant. Write \(b_u(i)\in D\) for the transport of word \(u\) reduced to this quotient.

Suppose first the position action on this type is triply transitive, as it is except at \(q=4\) with image \(A_4\). On the pointwise stabilizer of \(i,j\), the difference \(b_u(i)-b_u(j)\) is a homomorphism killing \(K\) and all conjugated turns missing the pair, so is zero by §3. Transport one fixed ordered pair to \((i,j)\) and let \(d(i,j)\) be the transport difference at the source. Two transports differ on the right by a pair stabilizer, so this is well defined and
\[
 d(ui,uj)-d(i,j)=b_u(i)-b_u(j).
\]
On distinct triples \(d(i,j)+d(j,k)-d(i,k)\) is invariant, hence constant. Subtract that constant from each \(d\) to obtain an additive difference. Comparing orders \(i,j,k\) and \(j,i,k\) gives antisymmetry, and fixing a reference slot gives \(d(i,j)=t_i-t_j\) for the adjusted values. Thus the adjusted transports \(b_u(i)+t_i-t_{ui}\) are constant across slots. For a closed walk at a slot this adjustment cancels.

Every face misses a midpoint, so each turn on the midpoint type has constant zero. On vertices let the constants be \(c_F\). For any edge between faces \(F,J\), the return walk in §3 gives \(c_F+c_J\) equal to the image of the same pure unit twist. At each vertex the three pair sums are equal, forcing all three constants equal by cancellation. By connectivity all are equal, and some face misses a vertex, giving zero everywhere. In either case every stabilizer transport is zero in \(D\), whence \(D=0\) by local surjectivity.

For the four-vertex all-triangle case, a face turn cubed belongs to \(K\) and gives the vector \((h_F,0)\) at its three vertices and zero at the fourth. The \(h_F\) generate \(B\): the base is the tetrahedron (parallel edges would force a digon since their common sector lies on a simple face), and with a star tree its three fundamental triangles generate the graph walk group after cancellation of tree paths. Subdivision does not change this argument. Changing the tree conjugates based loop transports by a common renumbering, with the same generation property. Thus \(D\) is generated by the twist component. If that component survived, all twist vectors of \(K\) would be constant, hence zero by their zero sum and \(3\nmid4\). This contradicts §3.

We next show \(\overline K\) contains every pair difference on each type separately, with zeros on the other type. For \(q\ge5\), subtract a translate by a three-cycle on this type alone to place any given difference in one coordinate, with support of size at most three. Subtract a translate cycling this coordinate with two outside the support. This isolates the desired pair difference, and double transitivity moves it anywhere. For \(q=4\) with symmetric action, first subtract a translate swapping the two relevant vertices and also two edges. The vertex result is a pair difference. Subtract its translate by a three-cycle fixing one of that pair and moving the other, now leaving zero on edges. This works over any abelian group.

For \(q=4\) with alternating action the cubed turns above, minus translates by \(A_4\) alone, already give all pure \(B\) differences. Choose a kernel element with a nonzero twist vector using §3. Its twist vector is nonconstant by zero sum. Subtract a translate by \(A_4\) alone changing it, then remove the sheet differences just obtained. This leaves a nonzero pure twist vector of sum zero. Some two entries have nonzero sum \(s\), since otherwise every entry vanishes in \(C_3\). Add the translate swapping within this pair and within its complement. This yields \((s,s,-s,-s)\) in the indicated order. The three pairings yield three independent vectors since the sign vectors are mutually orthogonal with squared length \(4\ne0\) modulo three. This finishes the separation in every degree.

## 5. Separating the nonabelian coordinates

We show that \(K\) projects onto the full product at any two different slots. This step matters because arbitrary covers can have noncommuting monodromy.

For two slots of one type, let \(N_{i;j}\) be the image at \(i\) of those kernel elements trivial at \(j\). It is normal in \(L\) by §3. Conjugating by words stabilizing \(i\) and moving \(j\) shows that this is a single subgroup \(N_i\) independent of \(j\ne i\) of that type: the local conjugation at \(i\) is inner. Moving \(i\) likewise gives one common \(N\). For each two slots the maps \(K\to L/N\) at those slots have the same kernel. Indeed if the value at \(j\) lies in \(N\), cancel it by a kernel element trivial at \(i\), and use the definition of \(N\) at \(i\). Thus they define one quotient \(U\) of \(K\) with possibly different identifications with \(L/N\). Its defining kernel is normal in \(R\), since conjugation permutes the slots up to inner conjugations.

Conjugation on \(U\) by a turn missing even one slot of this type is trivial, by evaluating at the missed slot. This handles all turns on midpoints. On vertices a Hamiltonian face \(F\) has a non-Hamiltonian neighbor \(J\): any non-Hamiltonian face exists among the others and meets \(F\) along edges, since every vertex lies on \(F\). The two-step return along \(F,J\) from §3 fixes a slot with central local value, so its conjugation on \(U\) is trivial as well. Thus \(F\) also acts trivially. All of \(R\) centralizes \(U\), in particular \(U\) is abelian. In this case the identifications at any two slots agree, by moving one to the other and using that conjugation both on \(U\) and inside the abelian quotient is trivial. Hence all coordinate differences vanish in \(L/N\), forcing it to be trivial by §4. This proves full pair projections within each type.

For a vertex \(i\) and midpoint \(j\), the subgroup \(N_{i;j}\) is again independent of \(j\) by transitivity of the midpoint action fixing \(i\). Take another midpoint \(j'\). Any \(k\in K\) can be multiplied by an element trivial at \(j'\) canceling its value at \(j\), by the just-proved pair projection. Both the multiplier and the product have value at \(i\) in \(N_{i;j}\). Thus \(N_{i;j}=L_V\), proving the mixed pair assertion too.

Here are details upgrading pair projections to all independent commutators. Write \(\gamma_1(L)=L,\ \gamma_{a+1}(L)=[\gamma_a(L),L]\) for the lower central series and \(s=n+m\). At any fixed slot choose \(s-1\) kernel elements with arbitrary prescribed values there, each trivial at a different one of the other slots. Their left-nested commutator is supported at the chosen slot. Such commutators generate \(\gamma_{s-1}(L)\) there, by the commutator product identities and closure under conjugation (or inductively take their normal closure). Hence \(K\) contains the product of these subgroups.

Descend from depth \(s-1\) to depth two. If the product at depth \(a+1\) is contained, take a left-nested commutator of length \(a\ge2\) of elements of \(K\). At the desired slot prescribe arbitrary values modulo \(\gamma_2\), using §4 to put the first two abelianized vectors on pairs meeting only there, and the remaining vectors on any such pairs through that slot. Modulo \(\gamma_{a+1}\) the commutator depends only on the abelianized inputs and vanishes elsewhere. This uses the elementary lower central series identity \([\gamma_i,\gamma_j]\le\gamma_{i+j}\) (by induction on \(j\) using the three-subgroup lemma), together with the product identities for commutators. Equivalently a change by a commutator in one input raises the weight by at least one. The depth \(a+1\) errors can be canceled independently by hypothesis, so these elements generate the depth \(a\) product. We obtain
\[
 [L_V,L_V]^n\times [L_E,L_E]^m\ \le K .
\]
Together with §4 this gives all local tuples of zero abelianized sum on each type separately. No solvability assumption on \(G\) was used.

## 6. Finishing Theorem A

The map recording the two base permutations and the common sheet sum has image in \(P\times B\). Its projection to the permutation factor is onto. Its commutators therefore supply \(P'\times\{0\}\). In the equal-parity case \(P'=A_n\times A_m\), by commuting with the separate alternating factors (in degree four use also an odd pair as in §3). In the all-odd case this also holds for \(n\ge5\) by perfection. Consequently the remaining image is exactly prescribed by \(T\), which records the sum and parity on generators.

There is a small extra issue when \(P=A_4\times A_6\), since \(A_4\) has a cyclic quotient of order three. The four coherently directed triangles give the same class in \(A_4/V_4\): all are related by even relabelings of an oriented tetrahedron, acting transitively on its four faces. This class generates the quotient. Multiply the four turns once each. Their sheet sum is zero because the two traversals of every edge cancel in \(B\), whereas four copies of the generator still generate \(C_3\). Together with \(P'\times\{0\}\) this supplies \(P\times\{0\}\), as required.

Given allowed data, choose a word realizing the specified base permutations and sum. Its discrepancy from the desired action now lies in the product of local groups with zero abelianized sums, realized by §5. This proves sufficiency. The kernels follow by successively fixing corners and edges, then only corners, or only vertices in the corner image. For instance with corners fixed the edge permutations are even on the base and the sheet tuple is in \(D_m(G)\), with no further condition. Each prescribed sum on \(j\) slots gives \(|G|^j/|B|\) sheet tuples, and each prescribed parity gives half the permutations. The formulas in A follow.

## 7. The three-face model and vertex action

All three faces visit every vertex once. The cyclic orders of their names reverse across an edge, so they distinguish two parts \(A,B_0\). The three face pairs each give a perfect matching. Following a boundary from \(A\), the matching used to return is the next one in a fixed cyclic order, by the common rotation at each part. Use that order to name matchings \(0,1,2\) and faces \(F_i\) as in B. The two parts have the same size \(k\), and Euler characteristic \(3-k\) makes \(k\) odd. Identify letters along matching zero, so \(p_0=1,p_1=a,p_2=b\). Each two-step return
\[
 q_i=p_{i+1}^{-1}p_i,\qquad (q_0,q_1,q_2)=(a^{-1},b^{-1}a,b)
\]
is a \(k\)-cycle. Conversely these cycle conditions give three simple Hamiltonian boundaries. Gluing along matching edges gives opposite traversals on each edge and a triangular link at each vertex since each pair of matching types meets once there. This gives the required connected oriented map, also when \(k=1\).

Let \(r_i\) turn \(F_i\). The following descriptions follow by taking the next vertex or edge along the indicated boundary.

* The turn exchanges the parts, applying \(p_i\) from \(A\) and \(p_{i+1}^{-1}\) from \(B_0\).
* The common corner-label permutation is \(t_i=(i\ i+1)\) because local orders reverse and the missing matching of \(F_i\) stays fixed.
* Edge matching names undergo \(t_i\). From matching \(i\) the edge letter changes by \(q_i\), from the other two it stays unchanged. With the side bit recording the starting part of the oriented dart, exactly the two moved matching types have their bits reversed.

Thus matching permutation and corner-label permutation always agree, with parity equal to the exchange bit. The bit vector lies in \(W_3(2)\), and the sums of the edge and vertex letter classes agree, both being \([q_i]\) on this generator.

On vertices \(r_0r_1\) and \(r_1r_2\) fix part \(A\) pointwise and act on \(B_0\) by \(b^{-1}\) and \(a\), respectively. This gives all of \(G=\langle a,b\rangle\) there, and conjugating by a turn supplies the other factor. Thus the vertex action is exactly \(G^2\rtimes S_2\).

The corner kernel over vertices is a subgroup of \(\langle\rho\rangle=C_3\), where \(\rho=t_0t_1=t_1t_2\). If trivial, the common permutation \(\pi\) factors through the vertex action. Restricting to the second factor gives a character into \(C_3\) taking \(b^{-1},a\) to 1 by the two products above. On the first factor it is its negative, since a turn conjugates the factors via an inner relabeling and inverts \(\rho\).

Conversely if such a character \(\chi\) exists, send a part-preserving pair \((u,w)\) to \(\rho^{\chi(w)-\chi(u)}\) and pure exchange to \(\rho^{-1}t_0\). This is a homomorphism since the latter is an involution inverting \(\rho\). An exchanging action first applies its source pair then exchanges, giving the formula in B. On \(r_0,r_1,r_2\) the exponents before \(t_0\) are respectively \(0,-1,1\) modulo three, giving exactly \(t_0,t_1,t_2\). Hence the kernel is trivial in this case and has order three otherwise. This proves the complete corner description.

## 8. Three-face edge and side freedom

Let \(J=\ker(\pi:R\to S_3)\). On edges and sides its image lies in \(G^3\times W_3(2)\). We first show it fills that product, temporarily ignoring vertices.

The squares \(r_i^2\) have no flips and act by \(q_i\) on both incident matching types. Their projections at each type generate \(G\), since any two of \(a^{-1},b^{-1}a,b\) do. Commuting two different squares places the commutator of those generators on the unique shared type alone. Its conjugates by the squares generate \(G'=[G,G]\) there, since forcing two generators to commute makes the quotient abelian. This gives \((G')^3\) independently without flips. In \(B^3\) the squares and their conjugates by all turns give \([q_i]\) on any pair of types, still without flips. The group \(B\) has odd order since it is abelian generated by two elements of odd order. Adding two such pair vectors and subtracting the third gives twice a singleton, so all singles are available. Thus all \(G^3\) is realized without flips.

To obtain flips, apply turns in chronological order \(0,1,0,2\). The matching permutation is identity since \(t_0t_1t_0=t_2\). The numbers of switches for source types \(0,1,2\) are respectively \(3,2,3\). Cancel the letter action by the preceding paragraph, then conjugate to obtain every double flip. This proves the product claim.

Let \(U\le G^2\) be the vertex image of \(J\). It is \(G^2\) when \(\delta=3\), and otherwise the pairs with \(\chi(u)=\chi(w)\). In both cases
\[
 [U,U]=(G')^2 .
\]
Indeed write \(N=G\) or \(N=\ker\chi\) respectively. Then \([N,G]=G'\) since modulo \([N,G]\) the image of \(N\) is central with cyclic quotient. Commute elements of \(N\) on just one part with elements of \(U\), which projects onto all of \(G\) there. This gives the asserted independent derived factors.

Let \(Z\) be the edge and side image of the kernel fixing every corner, normal in \(G^3\times W_3(2)\) by the product claim. The quotient
\[
 Y=(G^3\times W_3(2))/Z
\]
is an image of \(U\), since any two words of \(J\) with identical vertex action agree on corners. All these quotient maps are equivariant for conjugation by turns, since \(J\) and the corner kernel are normal in \(R\).

Write \(X_i\) for the image of the \(i\)-th edge factor in \(Y\). The three \(X_i\) commute with one another and together with the central flip image generate \(Y\). Write \(L_A,L_B\) for the images in \(Y\) of \(N\times1,1\times N\) in \(U\). These are normal. Conjugation by \(r_0r_1\) fixes \(L_A\) pointwise, since its vertex action is trivial on \(A\), and cycles the \(X_i\). A conjugate of that word by one turn does the same for \(L_B\). Consequently for either \(L=L_A,L_B\),
\[
 [L,X_i]\ \le\ L\cap X_i\ \le\ X_0\cap X_1\cap X_2\ \le\ Z(Y),
\]
where \(Z(Y)\) denotes the center. Indeed any element in the first intersection is fixed by the respective conjugation cycling the factors. Thus \([L,Y]\) is central for both \(L\). The computation of \([U,U]\) by commuting the two single-part subgroups with \(U\) now shows \(Y'\) is central.

On \(U/[U,U]\le B^2\), conjugation by \(r_0r_1\) is trivial, since its vertex action is part-preserving. Therefore it is trivial on \(Y/Y'\), so the three \(X_i\) have identical images there. As \(Y'\) is central, any element of \(X_i\) can be replaced modulo the center by one in a different \(X_j\). It follows that elements within \(X_i\) commute too. Hence \(Y\) is abelian.

It is now an image of a subgroup of the odd-order group \(B^2\), killing all flips. Rotation by \(r_0r_1\) acts trivially on \(Y\), identifying the three maps from \(G\) into it (the intervening letter conjugations are inner). Hence \(Y\) is a quotient of \(B\) via the sum of the three classes. Conversely that sum vanishes on \(Z\) by equality with the vertex sum, and is onto \(B\). This proves
\[
 Z=D_3(G)\times W_3(2).
\]
For any allowed state first realize its corners. The discrepancy on edges and sides fixes matching names, has class sum zero and has even flip vector, so is realized by \(Z\). This proves sufficiency and gives the three kernels and order in B.

## 9. Sharp extrema for three faces

Since \(a,b\) are odd-length cycles, \(G\le A_k\). If \(3\nmid k\), the character is impossible. If \(G=\langle a\rangle\), write \(b=a^j\). Both \(j,j-1\) are units modulo \(k\), so \(j=-1\bmod 3\) when \(3\mid k\), and then the character exists. Such maps always exist by taking \(b=a^{-1}\). Since \(|B|\le|G|\) and \(|G|\ge k\), the order \(8\delta |G|^5/|B|\) gives the claimed minimum with exactly the indicated equality condition. For \(k=1,3\) only the cyclic case occurs.

For \(k\ge5\) the upper bound follows from \(\delta\le3\) and \(G\le A_k\). Equality requires \(G=A_k\), which conversely suffices by perfection. Here is a realization for every odd \(k\ge5\). On residues modulo \(k\) take
\[
 a:x\mapsto x+1,\quad t=(k-1\ \ 2\ \ 1),\qquad b=t a^{-1}.
\]
Multiplying a full cycle on the left by a three-cycle whose entries occur in that cyclic order leaves a full cycle: cutting just before the three entries reconnects the three arcs in a single circuit. The entries of \(t\) occur in order on \(a^{-1}\). Those of \(t^{-1}=(k-1\ \ 1\ \ 2)\) occur in order on \(a^2\), since \(k\) is odd. Hence \(b\) and \(b^{-1}a=a t^{-1}a\), conjugate in the latter case to \(t^{-1}a^2\), are full cycles.

Finally \(G\) contains \(t\) and all its translates, whose supports form a connected family of triples since they include every consecutive pair. Three-cycles on connected triples generate the alternating group on their union. To see this, grow the union one meeting triple at a time. From the alternating group on at least three old letters, a triple with two old letters generates all triples using the new one by conjugation and inversion (the old group is transitive on unordered pairs). For a triple with only one old letter, conjugate to replace that letter by another old one. Multiplying one cycle by the other's inverse gives a triple on two old letters and one new one, reducing twice to the previous case. This proves the construction and the extrema.

The general argument uses no enumeration of possible monodromy groups.
