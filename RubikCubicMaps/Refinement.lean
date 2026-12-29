/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Quotient
public import RubikCubicMaps.Transport

/-! # Stable Partitions, Color Refinement, and Uniqueness of the Minimal Quotient (§1)

Color refinement starts from the cyclic face triples of the vertices and refines by the vertex
turns until a round changes nothing. Its result is the coarsest stable partition. Stable
partitions of a map are exactly the vertex-fibre partitions of its face-preserving coverings.
A face-preserving quotient of `M` is minimal exactly when its vertex fibres are the classes of
color refinement on `M`, and any two minimal quotients of `M` are isomorphic by an isomorphism
that commutes with the projections from `M`. No number of faces is assumed and nothing here
depends on `JonesCycleTheorem`. -/

@[expose] public section

namespace RubikCubicMaps

open Classical

namespace OrientedCubicMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)

/-! ## Cyclic Face Triples -/

/-- Two vertices have the same cyclic triple of incident faces: outgoing darts `a` at `v` and
`b` at `w` can be chosen so that the left faces of `a, rot a, rot² a` are those of
`b, rot b, rot² b`, in this order. A triple and its reversal count as different. -/
def SameFaceTriple (v w : M.Vertex) : Prop :=
  ∃ a b : D, M.vertexOf a = v ∧ M.vertexOf b = w ∧ M.faceOf a = M.faceOf b ∧
    M.faceOf (M.rot a) = M.faceOf (M.rot b) ∧
    M.faceOf (M.rot (M.rot a)) = M.faceOf (M.rot (M.rot b))

lemma faceOf_rot_ne (d : D) : M.faceOf (M.rot d) ≠ M.faceOf d := fun h =>
  M.rot_ne d (M.distinct_vertex_face' (M.vertexOf_rot d) h)

lemma faceOf_rot_rot_ne (d : D) : M.faceOf (M.rot (M.rot d)) ≠ M.faceOf d := fun h =>
  M.rot_sq_ne d (M.distinct_vertex_face' (by rw [M.vertexOf_rot, M.vertexOf_rot]) h)

/-- In §1, "by the cyclic triple condition": rotation at the tail respects the dart classes. -/
lemma SameFaceTriple.faceOf_rot {d₁ d₂ : D}
    (h : M.SameFaceTriple (M.vertexOf d₁) (M.vertexOf d₂)) (hf : M.faceOf d₁ = M.faceOf d₂) :
    M.faceOf (M.rot d₁) = M.faceOf (M.rot d₂) := by
  rcases h with ⟨a, b, ha, hb, h0, h1, h2⟩
  have na := M.faceOf_rot_ne a
  have na' := M.faceOf_rot_ne (M.rot a)
  have na'' := M.faceOf_rot_rot_ne a
  rw [M.vertexOf_eq_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    try simp only [M.rot_apply_rot_apply_rot] at hf ⊢
  · exact h1
  · exact absurd (hf.trans h1.symm).symm na
  · exact absurd (hf.trans h2.symm).symm na''
  · exact absurd (hf.trans h0.symm) na
  · exact h2
  · exact absurd (hf.trans h2.symm).symm na'
  · exact absurd (hf.trans h0.symm) na''
  · exact absurd (hf.trans h1.symm) na'
  · exact h0

lemma SameFaceTriple.exists_dart {d : D} {w : M.Vertex}
    (h : M.SameFaceTriple (M.vertexOf d) w) :
    ∃ d' : D, M.vertexOf d' = w ∧ M.faceOf d' = M.faceOf d := by
  rcases h with ⟨a, b, ha, rfl, h0, h1, h2⟩
  rw [M.vertexOf_eq_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨b, rfl, h0.symm⟩
  · exact ⟨M.rot b, M.vertexOf_rot b, h1.symm⟩
  · exact ⟨M.rot (M.rot b), by rw [M.vertexOf_rot, M.vertexOf_rot], h2.symm⟩

/-- The two ends of an edge see its two sides in opposite cyclic orders. This is why reversal and
facial succession fix no dart class. -/
lemma not_sameFaceTriple_rev (d : D) :
    ¬ M.SameFaceTriple (M.vertexOf d) (M.vertexOf (M.rev d)) := by
  intro h
  have hfn : M.rot (M.rev d) = M.faceNext d := by rw [M.faceNext_eq_rot_mul_rev]; rfl
  have hrd : M.faceOf (M.rot d) = M.faceOf (M.rev d) := M.faceOf_faceNext' (M.rev d)
  have h' : M.SameFaceTriple (M.vertexOf d) (M.vertexOf (M.rot (M.rev d))) := by
    rwa [M.vertexOf_rot]
  have hr := SameFaceTriple.faceOf_rot M h' (by rw [hfn, M.faceOf_faceNext'])
  exact M.faceOf_rot_rot_ne (M.rev d) (hr.symm.trans hrd)

/-! ## Color Refinement -/

/-- The initial coloring of the vertices by their cyclic face triples, as a partition. -/
def initialColoring : Setoid M.Vertex where
  r := M.SameFaceTriple
  iseqv :=
    { refl := fun v => Quotient.inductionOn v fun d => ⟨d, d, rfl, rfl, rfl, rfl, rfl⟩
      symm := fun ⟨a, b, ha, hb, h0, h1, h2⟩ => ⟨b, a, hb, ha, h0.symm, h1.symm, h2.symm⟩
      trans := by
        rintro u v w ⟨a, b, rfl, rfl, h0, h1, h2⟩ ⟨b', c, hb', rfl, k0, k1, k2⟩
        have hab' : M.SameFaceTriple (M.vertexOf a) (M.vertexOf b') :=
          hb' ▸ ⟨a, b, rfl, rfl, h0, h1, h2⟩
        have hb'a : M.SameFaceTriple (M.vertexOf b') (M.vertexOf a) :=
          hb'.symm ▸ ⟨b, a, rfl, rfl, h0.symm, h1.symm, h2.symm⟩
        rcases SameFaceTriple.exists_dart M hb'a with ⟨a', ha', hf'⟩
        rw [← ha'] at hab' ⊢
        have e1 := SameFaceTriple.faceOf_rot M hab' hf'
        have e2 := SameFaceTriple.faceOf_rot M
          (by rw [M.vertexOf_rot, M.vertexOf_rot]; exact hab') e1
        exact ⟨a', c, rfl, rfl, hf'.trans k0, e1.trans k1, e2.trans k2⟩ }

/-- One simultaneous round of color refinement. Two vertices stay together when they had the same
color and, for every face `F`, so did their images under the vertex turn of `F`. That image is the
successor along `F` of a vertex on `F` and the vertex itself off `F`. -/
def refineColoring (r : Setoid M.Vertex) : Setoid M.Vertex where
  r v w := r v w ∧ ∀ F : M.Face, r (M.turnVertex F v) (M.turnVertex F w)
  iseqv :=
    { refl := fun v => ⟨r.refl v, fun _ => r.refl _⟩
      symm := fun h => ⟨r.symm h.1, fun F => r.symm (h.2 F)⟩
      trans := fun h k => ⟨r.trans h.1 k.1, fun F => r.trans (h.2 F) (k.2 F)⟩ }

/-- The round in the words of §1. For a coloring that already separates different cyclic face
triples, it appends the old color of the successor on each incident face, indexed by the face. -/
lemma refineColoring_iff_successors {r : Setoid M.Vertex} (hr : r ≤ M.initialColoring)
    (v w : M.Vertex) :
    M.refineColoring r v w ↔ r v w ∧ ∀ x y : D, M.vertexOf x = v → M.vertexOf y = w →
      M.faceOf x = M.faceOf y → r (M.vertexOf (M.faceNext x)) (M.vertexOf (M.faceNext y)) := by
  constructor
  · rintro ⟨h, hF⟩
    refine ⟨h, ?_⟩
    rintro x y rfl rfl hxy
    have hx := hF (M.faceOf x)
    rwa [M.turnVertex_apply_of_faceOf rfl, M.turnVertex_apply_of_faceOf hxy.symm] at hx
  · rintro ⟨h, hs⟩
    refine ⟨h, fun F => ?_⟩
    have hfix : ∀ u : M.Vertex, (¬ ∃ x : D, M.vertexOf x = u ∧ M.faceOf x = F) →
        M.turnVertex F u = u := by
      intro u hu
      induction u using Quotient.inductionOn with | _ x => ?_
      exact M.turnVertex_apply_of_not_on_face (fun h0 => hu ⟨x, rfl, h0⟩)
        (fun h1 => hu ⟨_, M.vertexOf_rot_symm x, h1⟩) (fun h2 => hu ⟨_, M.vertexOf_rot x, h2⟩)
    by_cases hv : ∃ x : D, M.vertexOf x = v ∧ M.faceOf x = F
    · rcases hv with ⟨x, rfl, hx⟩
      rcases SameFaceTriple.exists_dart M (hr h) with ⟨y, rfl, hy⟩
      rw [M.turnVertex_apply_of_faceOf hx, M.turnVertex_apply_of_faceOf (hy.trans hx)]
      exact hs x y rfl rfl hy.symm
    · have hw : ¬ ∃ y : D, M.vertexOf y = w ∧ M.faceOf y = F := by
        rintro ⟨y, rfl, hy⟩
        rcases SameFaceTriple.exists_dart M (hr (r.symm h)) with ⟨x, hxv, hx⟩
        exact hv ⟨x, hxv, hx.trans hy⟩
      rw [hfix v hv, hfix w hw]
      exact h

/-- The coloring after `n` rounds of refinement. -/
def coloringRound : ℕ → Setoid M.Vertex
  | 0 => M.initialColoring
  | n + 1 => M.refineColoring (coloringRound n)

lemma coloringRound_succ_le (n : ℕ) : M.coloringRound (n + 1) ≤ M.coloringRound n :=
  fun _ _ h => h.1

/-- Termination of color refinement. -/
theorem exists_coloringRound_succ_eq : ∃ n, M.coloringRound (n + 1) = M.coloringRound n := by
  have hanti : Antitone M.coloringRound := antitone_nat_of_succ_le M.coloringRound_succ_le
  have : Finite (Setoid M.Vertex) :=
    Finite.of_injective (fun r : Setoid M.Vertex => fun v w => r v w)
      fun r s h => Setoid.ext fun v w => iff_of_eq (congrFun (congrFun h v) w)
  rcases Finite.exists_ne_map_eq_of_infinite M.coloringRound with ⟨i, j, hij, he⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, le_antisymm (hanti (Nat.le_succ i)) (he.le.trans (hanti h))⟩
  · exact ⟨j, le_antisymm (hanti (Nat.le_succ j)) (he.ge.trans (hanti h))⟩

/-- The result of color refinement: the coloring at the first round that the next round leaves
unchanged. -/
noncomputable def colorRefinement : Setoid M.Vertex :=
  M.coloringRound (Nat.find M.exists_coloringRound_succ_eq)

/-- A vertex partition is stable when the cyclic face triple is constant on its classes and the
vertex turn of every face sends equivalent vertices to equivalent vertices. -/
def IsStablePartition (r : Setoid M.Vertex) : Prop :=
  (∀ v w, r v w → M.SameFaceTriple v w) ∧
  ∀ (F : M.Face) (v w), r v w → r (M.turnVertex F v) (M.turnVertex F w)

lemma coloringRound_le_initialColoring (n : ℕ) : M.coloringRound n ≤ M.initialColoring :=
  antitone_nat_of_succ_le M.coloringRound_succ_le (Nat.zero_le n)

/-- The partition where color refinement stops is stable. -/
theorem colorRefinement_isStablePartition : M.IsStablePartition M.colorRefinement := by
  refine ⟨fun v w h => M.coloringRound_le_initialColoring _ h, fun F v w h => ?_⟩
  have h' : M.coloringRound (Nat.find M.exists_coloringRound_succ_eq + 1) v w := by
    rw [Nat.find_spec M.exists_coloringRound_succ_eq]; exact h
  exact h'.2 F

variable {M}

/-- The induction over the rounds in §1. -/
lemma IsStablePartition.le_coloringRound {r : Setoid M.Vertex} (hr : M.IsStablePartition r)
    (n : ℕ) : r ≤ M.coloringRound n := by
  induction n with
  | zero => exact fun v w h => hr.1 v w h
  | succ n ih => exact fun v w h => ⟨ih h, fun F => ih (hr.2 F v w h)⟩

/-- Color refinement gives the coarsest stable partition: every stable partition refines it. -/
theorem IsStablePartition.le_colorRefinement {r : Setoid M.Vertex}
    (hr : M.IsStablePartition r) : r ≤ M.colorRefinement :=
  hr.le_coloringRound _

lemma isStablePartition_bot : M.IsStablePartition ⊥ := by
  refine ⟨?_, ?_⟩
  · rintro v _ rfl
    exact M.initialColoring.refl v
  · rintro F v _ rfl
    exact rfl

/-- No map has a stable partition with a single class, since the two ends of an edge differ. -/
lemma not_isStablePartition_top : ¬ M.IsStablePartition ⊤ := fun h => by
  rcases M.nonempty with ⟨d⟩
  exact M.not_sameFaceTriple_rev d (h.1 _ _ trivial)

end OrientedCubicMap

/-! ## Vertex Fibres of a Covering Form a Stable Partition -/

section Fibers

variable {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
variable {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {π : D → DQ} {d : ℕ}

/-- The partition of the vertices of `M` into the fibres of a covering `M → Q`. -/
def IsMapCovering.fiberPartition (hcov : IsMapCovering M Q π d) : Setoid M.Vertex :=
  Setoid.ker hcov.projV

lemma IsMapCovering.projV_vertexOf (hcov : IsMapCovering M Q π d) (x : D) :
    hcov.projV (M.vertexOf x) = Q.vertexOf (π x) := rfl

/-- A tail and a left face determine a unique dart downstairs. -/
theorem IsMapCovering.apply_eq_iff (hcov : IsMapCovering M Q π d) (x y : D) :
    π x = π y ↔ hcov.fiberPartition (M.vertexOf x) (M.vertexOf y) ∧
      M.faceOf x = M.faceOf y := by
  constructor
  · intro h
    refine ⟨congrArg Q.vertexOf h, ?_⟩
    rw [hcov.faceOf_eq_iff, h]; rfl
  · rintro ⟨hv, hf⟩
    exact Q.distinct_vertex_face' hv ((hcov.faceOf_eq_iff x _).mp hf)

lemma IsMapCovering.exists_dart_over (hcov : IsMapCovering M Q π d) {v : M.Vertex} {y : DQ}
    (h : hcov.projV v = Q.vertexOf y) : ∃ x : D, M.vertexOf x = v ∧ π x = y := by
  induction v using Quotient.inductionOn with | _ x₀ => ?_
  change Q.vertexOf (π x₀) = Q.vertexOf y at h
  rw [Q.vertexOf_eq_iff] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨x₀, rfl, rfl⟩
  · exact ⟨M.rot x₀, M.vertexOf_rot x₀, hcov.rot x₀⟩
  · exact ⟨M.rot (M.rot x₀), (M.vertexOf_rot _).trans (M.vertexOf_rot x₀),
      by rw [hcov.rot, hcov.rot]⟩

/-- In §1, "`p` intertwines the two vertex permutations `s_F` even off `F`". -/
lemma IsMapCovering.projV_turnVertex (hcov : IsMapCovering M Q π d) (F : M.Face)
    (v : M.Vertex) :
    hcov.projV (M.turnVertex F v) = Q.turnVertex (hcov.faceEquiv F) (hcov.projV v) := by
  induction v using Quotient.inductionOn with | _ x => ?_
  exact congrArg Q.vertexOf (hcov.turnCorner F x)

/-- The vertex fibres of a face-preserving covering form a stable partition. -/
theorem IsMapCovering.fiberPartition_isStablePartition (hcov : IsMapCovering M Q π d) :
    M.IsStablePartition hcov.fiberPartition := by
  refine ⟨fun v w h => ?_, fun F v w h => ?_⟩
  · induction w using Quotient.inductionOn with | _ b => ?_
    rcases hcov.exists_dart_over (y := π b) h with ⟨a, ha, hab⟩
    have hr : π (M.rot a) = π (M.rot b) := by rw [hcov.rot, hcov.rot, hab]
    have hrr : π (M.rot (M.rot a)) = π (M.rot (M.rot b)) := by
      rw [hcov.rot, hcov.rot (M.rot b), hr]
    exact ⟨a, b, ha, rfl, ((hcov.apply_eq_iff _ _).mp hab).2, ((hcov.apply_eq_iff _ _).mp hr).2,
      ((hcov.apply_eq_iff _ _).mp hrr).2⟩
  · change hcov.projV _ = hcov.projV _
    rw [hcov.projV_turnVertex, hcov.projV_turnVertex]
    exact congrArg _ h

/-- The degree of a covering is the size of every vertex fibre. -/
theorem IsMapCovering.card_fiberPartition_class (hcov : IsMapCovering M Q π d) (w : M.Vertex) :
    (Finset.univ.filter fun v : M.Vertex => hcov.fiberPartition v w).card = d := by
  induction w using Quotient.inductionOn with | _ b => ?_
  refine Eq.trans (Eq.symm ?_) (hcov.2.2.2.1 (π b))
  refine Finset.card_bij (fun x _ => M.vertexOf x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ((hcov.apply_eq_iff x b).mp hx).1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact M.distinct_vertex_face' hxy
      (((hcov.apply_eq_iff x b).mp hx).2.trans ((hcov.apply_eq_iff y b).mp hy).2.symm)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hcov.exists_dart_over (y := π b) hv with ⟨x, hxv, hxb⟩
    exact ⟨x, by simpa using hxb, hxv⟩

lemma IsMapCovering.degree_eq_one_iff (hcov : IsMapCovering M Q π d) :
    d = 1 ↔ hcov.fiberPartition = ⊥ := by
  constructor
  · intro hd
    refine le_bot_iff.mp fun v w h => ?_
    rcases Finset.card_eq_one.mp ((hcov.card_fiberPartition_class w).trans hd) with ⟨u, hu⟩
    have hv : v ∈ ({u} : Finset M.Vertex) := by rw [← hu]; simpa using h
    have hw : w ∈ ({u} : Finset M.Vertex) := by
      rw [← hu]; simp
    exact (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm
  · intro h
    rcases M.nonempty_vertex with ⟨w⟩
    refine (hcov.card_fiberPartition_class w).symm.trans ?_
    rw [h, Finset.card_eq_one]
    refine ⟨w, Finset.ext fun v => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact Iff.rfl

end Fibers

/-! ## Every Stable Partition Comes from a Covering -/

/-- The dart construction of §1. A stable partition `r` is the partition into vertex fibres of a
face-preserving covering. Its darts are the classes of darts with equivalent tails and the same
left face. -/
theorem OrientedCubicMap.IsStablePartition.exists_covering {D : Type} [Fintype D] [DecidableEq D]
    {M : OrientedCubicMap D} {r : Setoid M.Vertex} (hr : M.IsStablePartition r) :
    ∃ (n d : ℕ) (Q : OrientedCubicMap (Fin n)) (π : D → Fin n) (hcov : IsMapCovering M Q π d),
      hcov.fiberPartition = r := by
  let rD : Setoid D :=
    { r := fun x y => r (M.vertexOf x) (M.vertexOf y) ∧ M.faceOf x = M.faceOf y
      iseqv :=
        { refl := fun _ => ⟨r.refl _, rfl⟩
          symm := fun h => ⟨r.symm h.1, h.2.symm⟩
          trans := fun h k => ⟨r.trans h.1 k.1, h.2.trans k.2⟩ } }
  have hfn : ∀ x y, rD x y → rD (M.faceNext x) (M.faceNext y) := by
    rintro x y ⟨hv, hf⟩
    refine ⟨?_, by rw [M.faceOf_faceNext', M.faceOf_faceNext', hf]⟩
    rw [← M.turnVertex_apply_of_faceOf rfl, ← M.turnVertex_apply_of_faceOf hf.symm]
    exact hr.2 _ _ _ hv
  have hrot : ∀ x y, rD x y → rD (M.rot x) (M.rot y) := by
    rintro x y ⟨hv, hf⟩
    exact ⟨by rw [M.vertexOf_rot, M.vertexOf_rot]; exact hv,
      SameFaceTriple.faceOf_rot M (hr.1 _ _ hv) hf⟩
  have hrev : ∀ x y, rD x y → rD (M.rev x) (M.rev y) := by
    intro x y h
    have hrr : ∀ z : D, M.rot (M.rot (M.faceNext z)) = M.rev z := by
      intro z
      have : M.faceNext z = M.rot (M.rev z) := by rw [M.faceNext_eq_rot_mul_rev]; rfl
      rw [this, M.rot_apply_rot_apply_rot]
    simpa only [hrr] using hrot _ _ (hrot _ _ (hfn x y h))
  have hfn_ne : ∀ x, ¬ rD (M.faceNext x) x := by
    rintro x ⟨hv, _⟩
    rw [M.vertexOf_faceNext_eq_vertexOf_rev] at hv
    exact M.not_sameFaceTriple_rev x (hr.1 _ _ (r.symm hv))
  let c : D → ℕ := fun x₀ => (Finset.univ.filter fun x : D => rD x x₀).card
  have hperm : ∀ p : Equiv.Perm D, (∀ x y, rD x y → rD (p x) (p y)) → ∀ x₀, c (p x₀) = c x₀ := by
    intro p hp x₀
    refine (Finset.card_equiv p fun x => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hp x x₀, fun h => ?_⟩
    simpa using perm_inv_preserves_setoid rD p hp _ _ h
  have hc : ∀ g ∈ Subgroup.closure ({M.rev, M.faceNext} : Set (Equiv.Perm D)),
      ∀ x, c (g x) = c x := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with rfl | rfl
      · exact hperm _ hrev
      · exact hperm _ hfn
    | one => exact fun _ => rfl
    | mul p q _ _ ihp ihq => exact fun x => (ihp (q x)).trans (ihq x)
    | inv p _ ihp =>
      intro x
      have h := ihp (p⁻¹ x)
      simpa using h.symm
  rcases M.nonempty with ⟨x₀⟩
  have hconst : ∀ x, c x = c x₀ := by
    intro x
    rcases M.connected x₀ x with ⟨g, hg, rfl⟩
    exact hc g hg x₀
  have hpos : 0 < c x₀ := Finset.card_pos.mpr ⟨x₀, by simp⟩
  rcases exists_covering_of_dart_setoid_fibers M rD (c x₀) hpos (fun _ _ h => h.2) hrev hfn hfn_ne
    hconst with ⟨n, Q, π, hcov, hker⟩
  refine ⟨n, c x₀, Q, π, hcov, Setoid.ext fun v w => ?_⟩
  induction w using Quotient.inductionOn with | _ b => ?_
  constructor
  · intro h
    rcases hcov.exists_dart_over (y := π b) h with ⟨a, rfl, hab⟩
    exact ((hker a b).mp hab).1
  · intro h
    rcases SameFaceTriple.exists_dart M (hr.1 _ _ (r.symm h)) with ⟨a, rfl, hf⟩
    exact ((hcov.apply_eq_iff a b).mp ((hker a b).mpr ⟨h, hf⟩)).1

/-! ## Minimality and Uniqueness over the Original Map -/

/-- Every face-preserving covering `Q → Q'` has degree one exactly when the only stable partition
of `Q` is the partition into singletons. -/
theorem minimal_iff_stablePartition_eq_bot {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) :
    (∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) ↔
    ∀ r : Setoid Q.Vertex, Q.IsStablePartition r → r = ⊥ := by
  constructor
  · intro hmin r hr
    rcases hr.exists_covering with ⟨n', d', Q', π', hcov, rfl⟩
    exact hcov.degree_eq_one_iff.mp (hmin n' d' Q' π' hcov)
  · intro h n' d' Q' π' hcov
    exact hcov.degree_eq_one_iff.mpr (h _ hcov.fiberPartition_isStablePartition)

section Uniqueness

variable {D : Type} [Fintype D] [DecidableEq D] {M : OrientedCubicMap D}
variable {DQ DQ' : Type} [Fintype DQ] [DecidableEq DQ] [Fintype DQ'] [DecidableEq DQ']
variable {Q : OrientedCubicMap DQ} {Q' : OrientedCubicMap DQ'}
variable {π : D → DQ} {π' : D → DQ'} {d d' : ℕ}

/-- A face-preserving quotient `Q` of `M` is minimal, meaning that every face-preserving covering
from `Q` has degree one, exactly when its vertex fibres are the classes of color refinement on
`M`. -/
theorem IsMapCovering.minimal_iff_fiberPartition_eq_colorRefinement
    (hcov : IsMapCovering M Q π d) :
    (∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) ↔
    hcov.fiberPartition = M.colorRefinement := by
  constructor
  · intro hmin
    refine le_antisymm hcov.fiberPartition_isStablePartition.le_colorRefinement ?_
    have hle : hcov.fiberPartition ≤ M.colorRefinement :=
      hcov.fiberPartition_isStablePartition.le_colorRefinement
    have hst := M.colorRefinement_isStablePartition
    have hsurj : ∀ u : Q.Vertex, ∃ v : M.Vertex, hcov.projV v = u := by
      intro u
      induction u using Quotient.inductionOn with | _ y => ?_
      rcases hcov.surjective y with ⟨x, rfl⟩
      exact ⟨M.vertexOf x, rfl⟩
    -- The images in `Q` of the classes of color refinement on `M`.
    let s : Setoid Q.Vertex :=
      { r := fun u₁ u₂ => ∃ v₁ v₂, hcov.projV v₁ = u₁ ∧ hcov.projV v₂ = u₂ ∧
          M.colorRefinement v₁ v₂
        iseqv :=
          { refl := fun u => by
              rcases hsurj u with ⟨v, hv⟩
              exact ⟨v, v, hv, hv, M.colorRefinement.refl v⟩
            symm := fun ⟨v₁, v₂, h₁, h₂, h⟩ => ⟨v₂, v₁, h₂, h₁, M.colorRefinement.symm h⟩
            trans := fun ⟨v₁, v₂, h₁, h₂, h⟩ ⟨w₁, w₂, k₁, k₂, k⟩ =>
              ⟨v₁, w₂, h₁, k₂, M.colorRefinement.trans h
                (M.colorRefinement.trans (hle (h₂.trans k₁.symm)) k)⟩ } }
    have hs : Q.IsStablePartition s := by
      refine ⟨?_, ?_⟩
      · rintro _ _ ⟨v₁, v₂, rfl, rfl, h⟩
        rcases hst.1 _ _ h with ⟨a, b, rfl, rfl, h0, h1, h2⟩
        have hF : ∀ x y : D, M.faceOf x = M.faceOf y → Q.faceOf (π x) = Q.faceOf (π y) :=
          fun x y hxy => (hcov.faceOf_eq_iff x _).mp hxy
        refine ⟨π a, π b, rfl, rfl, hF _ _ h0, ?_, ?_⟩
        · rw [← hcov.rot, ← hcov.rot]; exact hF _ _ h1
        · rw [← hcov.rot, ← hcov.rot, ← hcov.rot, ← hcov.rot]; exact hF _ _ h2
      · rintro F _ _ ⟨v₁, v₂, rfl, rfl, h⟩
        refine ⟨M.turnVertex (hcov.faceEquiv.symm F) v₁, M.turnVertex (hcov.faceEquiv.symm F) v₂,
          ?_, ?_, hst.2 _ _ _ h⟩ <;>
        rw [hcov.projV_turnVertex, Equiv.apply_symm_apply]
    have hbot := (minimal_iff_stablePartition_eq_bot Q).mp hmin s hs
    intro v w h
    have hvw : s (hcov.projV v) (hcov.projV w) := ⟨v, w, rfl, rfl, h⟩
    rw [hbot] at hvw
    exact hvw
  · intro heq n' d' Q' π' hcov'
    have hle := (hcov.comp hcov').fiberPartition_isStablePartition.le_colorRefinement
    rw [← heq] at hle
    refine hcov'.degree_eq_one_iff.mpr (le_bot_iff.mp fun u₁ u₂ h => ?_)
    induction u₁ using Quotient.inductionOn with | _ y₁ => ?_
    induction u₂ using Quotient.inductionOn with | _ y₂ => ?_
    rcases hcov.surjective y₁ with ⟨x₁, rfl⟩
    rcases hcov.surjective y₂ with ⟨x₂, rfl⟩
    exact hle (x := M.vertexOf x₁) (y := M.vertexOf x₂) h

/-- Two face-preserving quotients of `M` with the same vertex fibres are isomorphic as oriented
maps, by an isomorphism that commutes with the projections from `M`. -/
theorem IsMapCovering.exists_iso_of_fiberPartition_eq
    (hcov : IsMapCovering M Q π d) (hcov' : IsMapCovering M Q' π' d')
    (h : hcov.fiberPartition = hcov'.fiberPartition) :
    ∃ e : DQ ≃ DQ', IsMapIso Q Q' e ∧ ∀ x, e (π x) = π' x := by
  have hker : ∀ x y, π x = π y ↔ π' x = π' y := fun x y => by
    rw [hcov.apply_eq_iff, hcov'.apply_eq_iff, h]
  let f : DQ → DQ' := fun q => π' (Function.surjInv hcov.surjective q)
  have hf : ∀ x, f (π x) = π' x := fun x =>
    (hker _ _).mp (Function.surjInv_eq hcov.surjective (π x))
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      rcases hcov.surjective q₁ with ⟨x₁, rfl⟩
      rcases hcov.surjective q₂ with ⟨x₂, rfl⟩
      rw [hf, hf] at hq
      exact (hker _ _).mpr hq
    · intro q
      rcases hcov'.surjective q with ⟨x, rfl⟩
      exact ⟨π x, hf x⟩
  refine ⟨Equiv.ofBijective f hbij, ⟨fun q => ?_, fun q => ?_⟩, hf⟩ <;>
    rcases hcov.surjective q with ⟨x, rfl⟩
  · change f (Q.rev (π x)) = Q'.rev (f (π x))
    rw [← hcov.2.1, hf, hf, hcov'.2.1]
  · change f (Q.faceNext (π x)) = Q'.faceNext (f (π x))
    rw [← hcov.2.2.1, hf, hf, hcov'.2.2.1]

/-- Uniqueness of the minimal quotient over `M`. Two minimal face-preserving quotients of `M` have
the same degree and are isomorphic as oriented maps, by an isomorphism that commutes with the
projections from `M`. -/
theorem minimal_quotient_unique
    (hcov : IsMapCovering M Q π d) (hcov' : IsMapCovering M Q' π' d')
    (hmin : ∀ (n₁ d₁ : ℕ) (Q₁ : OrientedCubicMap (Fin n₁)) (π₁ : DQ → Fin n₁),
      IsMapCovering Q Q₁ π₁ d₁ → d₁ = 1)
    (hmin' : ∀ (n₁ d₁ : ℕ) (Q₁ : OrientedCubicMap (Fin n₁)) (π₁ : DQ' → Fin n₁),
      IsMapCovering Q' Q₁ π₁ d₁ → d₁ = 1) :
    d = d' ∧ ∃ e : DQ ≃ DQ', IsMapIso Q Q' e ∧ ∀ x, e (π x) = π' x := by
  have h : hcov.fiberPartition = hcov'.fiberPartition :=
    (hcov.minimal_iff_fiberPartition_eq_colorRefinement.mp hmin).trans
      (hcov'.minimal_iff_fiberPartition_eq_colorRefinement.mp hmin').symm
  refine ⟨?_, hcov.exists_iso_of_fiberPartition_eq hcov' h⟩
  rcases M.nonempty_vertex with ⟨w⟩
  refine (hcov.card_fiberPartition_class w).symm.trans ?_
  rw [h]
  exact hcov'.card_fiberPartition_class w

end Uniqueness

/-- The quotient of `M` by color refinement exists and is minimal: some face-preserving covering
`M → Q` has the classes of color refinement as its vertex fibres, and every face-preserving
covering from this `Q` has degree one. -/
theorem exists_colorRefinement_quotient {D : Type} [Fintype D] [DecidableEq D]
    (M : OrientedCubicMap D) :
    ∃ (n d : ℕ) (Q : OrientedCubicMap (Fin n)) (π : D → Fin n) (hcov : IsMapCovering M Q π d),
      hcov.fiberPartition = M.colorRefinement ∧
      ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : Fin n → Fin n'),
        IsMapCovering Q Q' π' d' → d' = 1 := by
  rcases M.colorRefinement_isStablePartition.exists_covering with ⟨n, d, Q, π, hcov, h⟩
  exact ⟨n, d, Q, π, hcov, h, hcov.minimal_iff_fiberPartition_eq_colorRefinement.mpr h⟩

end RubikCubicMaps
