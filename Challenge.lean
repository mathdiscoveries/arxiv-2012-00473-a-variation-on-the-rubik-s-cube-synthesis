/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Challenge: Exact Rubik Groups of Oriented Cubic Maps via Graph Coverings -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-- A finite connected oriented cellular cubic map with simple face boundaries, represented by
darts `D` with fixed-point-free edge reversal `rev` and facial succession `faceNext`, where
`rot := faceNext * rev` is the degree-3 vertex rotation. -/
structure OrientedCubicMap (D : Type) [Fintype D] [DecidableEq D] where
  rev : Equiv.Perm D
  faceNext : Equiv.Perm D
  nonempty : Nonempty D
  rev_sq : rev * rev = 1
  rev_ne : ∀ d, rev d ≠ d
  faceNext_ne : ∀ d, faceNext d ≠ d
  rot_cube : (faceNext * rev) ^ 3 = 1
  rot_ne : ∀ d, (faceNext * rev) d ≠ d
  connected : ∀ d₁ d₂ : D,
    ∃ g ∈ Subgroup.closure ({rev, faceNext} : Set (Equiv.Perm D)), g d₁ = d₂
  distinct_vertex_face : ∀ d₁ d₂ : D,
    (∃ i : Fin 3, ((faceNext * rev) ^ (i : ℕ)) d₁ = d₂) →
    (∃ k : ℤ, (faceNext ^ k) d₁ = d₂) → d₁ = d₂
  distinct_edge_face : ∀ d : D, ∀ k : ℤ, (faceNext ^ k) d ≠ rev d

namespace OrientedCubicMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)

/-- Cyclic vertex rotation around the tail of each dart. -/
def rot : Equiv.Perm D := M.faceNext * M.rev

/-- Vertex equivalence classes (`⟨rot⟩`-orbits on darts). -/
abbrev Vertex := Quotient (MulAction.orbitRel (Subgroup.zpowers M.rot) D)

/-- Edge equivalence classes (`⟨rev⟩`-orbits on darts). -/
abbrev Edge := Quotient (MulAction.orbitRel (Subgroup.zpowers M.rev) D)

/-- Face equivalence classes (`⟨faceNext⟩`-orbits on darts). -/
abbrev Face := Quotient (MulAction.orbitRel (Subgroup.zpowers M.faceNext) D)

noncomputable instance : Fintype M.Vertex := Fintype.ofFinite _
noncomputable instance : Fintype M.Edge := Fintype.ofFinite _
noncomputable instance : Fintype M.Face := Fintype.ofFinite _

/-- Tail vertex of a dart. -/
def vertexOf (d : D) : M.Vertex := Quotient.mk _ d

/-- Underlying undirected edge of a dart. -/
def edgeOf (d : D) : M.Edge := Quotient.mk _ d

/-- Left incident face of a dart. -/
def faceOf (d : D) : M.Face := Quotient.mk _ d

/-- Length (number of boundary vertices/edges) of a face `F`. -/
noncomputable def faceLength (F : M.Face) : ℕ :=
  (Finset.univ.filter fun d : D => M.faceOf d = F).card

/-- Underlying function of a face turn on corners (`D` via `d ↔ (tail d, leftFace d)`). -/
noncomputable def turnCornerFn (F : M.Face) (d : D) : D :=
  if M.faceOf d = F then M.faceNext d
  else if M.faceOf (M.rot.symm d) = F then M.rot (M.faceNext (M.rot.symm d))
  else if M.faceOf (M.rot d) = F then M.rot.symm (M.faceNext (M.rot d))
  else d

/-- Inverse function of `turnCornerFn`. -/
noncomputable def turnCornerInvFn (F : M.Face) (d : D) : D :=
  if M.faceOf d = F then M.faceNext.symm d
  else if M.faceOf (M.rot.symm d) = F then M.rot (M.faceNext.symm (M.rot.symm d))
  else if M.faceOf (M.rot d) = F then M.rot.symm (M.faceNext.symm (M.rot d))
  else d

/-- Corner permutation induced by turning face `F` one step forward. -/
noncomputable def turnCorner (F : M.Face) : Equiv.Perm D :=
  let hfn : ∀ x : D, M.faceOf (M.faceNext x) = M.faceOf x :=
    fun _ => Quotient.sound ⟨⟨M.faceNext, Subgroup.mem_zpowers _⟩, rfl⟩
  let hfns : ∀ x : D, M.faceOf (M.faceNext.symm x) = M.faceOf x :=
    fun x => ((hfn (M.faceNext.symm x)).symm.trans (congrArg M.faceOf (M.faceNext.apply_symm_apply x)))
  let hmul3 : M.rot * (M.rot * M.rot) = 1 :=
    (mul_assoc M.rot M.rot M.rot).symm.trans ((pow_three' M.rot).symm.trans M.rot_cube)
  let hrot_symm : ∀ x : D, M.rot.symm x = M.rot (M.rot x) :=
    fun x => congrArg (fun p : Equiv.Perm D => p x) (inv_eq_of_mul_eq_one_right hmul3)
  let hrot_ss : ∀ x : D, M.rot.symm (M.rot.symm x) = M.rot x :=
    fun x => M.rot.injective ((M.rot.apply_symm_apply _).trans (hrot_symm x))
  let hfr : ∀ x : D, M.faceOf (M.rot x) ≠ M.faceOf x :=
    fun x h =>
      Exists.elim (Quotient.exact h) fun g hg =>
        Exists.elim g.2 fun k hk =>
          M.rot_ne x
            (M.distinct_vertex_face x (M.rot x)
              ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
                congrArg (fun p : Equiv.Perm D => p x) (pow_one M.rot)⟩
              ⟨k, (congrArg (fun p : Equiv.Perm D => p x) hk).trans hg⟩).symm
  let hfrs : ∀ x : D, M.faceOf (M.rot.symm x) ≠ M.faceOf x :=
    fun x h => hfr (M.rot.symm x) ((congrArg M.faceOf (M.rot.apply_symm_apply x)).trans h.symm)
  { toFun := M.turnCornerFn F
    invFun := M.turnCornerInvFn F
    left_inv := fun d =>
      dite (M.faceOf d = F)
        (fun h0 =>
          (congrArg (M.turnCornerInvFn F) (ite_eq_left h0)).trans
            ((ite_eq_left ((hfn d).trans h0)).trans (M.faceNext.symm_apply_apply d)))
        (fun h0 =>
          dite (M.faceOf (M.rot.symm d) = F)
            (fun h1 =>
              let y := M.faceNext (M.rot.symm d)
              let hy0 : M.faceOf (M.rot y) ≠ F :=
                fun he => hfr y (he.trans (h1.symm.trans (hfn (M.rot.symm d)).symm))
              let hy1 : M.faceOf (M.rot.symm (M.rot y)) = F :=
                (congrArg M.faceOf (M.rot.symm_apply_apply y)).trans ((hfn _).trans h1)
              (congrArg (M.turnCornerInvFn F) ((ite_eq_right h0).trans (ite_eq_left h1))).trans
                ((ite_eq_right hy0).trans
                  ((ite_eq_left hy1).trans
                    ((congrArg M.rot
                      ((congrArg M.faceNext.symm (M.rot.symm_apply_apply y)).trans
                        (M.faceNext.symm_apply_apply _))).trans
                      (M.rot.apply_symm_apply d)))))
            (fun h1 =>
              dite (M.faceOf (M.rot d) = F)
                (fun h2 =>
                  let y := M.faceNext (M.rot d)
                  let hy0 : M.faceOf (M.rot.symm y) ≠ F :=
                    fun he => hfrs y (he.trans (h2.symm.trans (hfn (M.rot d)).symm))
                  let hy1 : M.faceOf (M.rot.symm (M.rot.symm y)) ≠ F :=
                    fun he => hfr y ((congrArg M.faceOf (hrot_ss y)).symm.trans
                      (he.trans (h2.symm.trans (hfn (M.rot d)).symm)))
                  let hy2 : M.faceOf (M.rot (M.rot.symm y)) = F :=
                    (congrArg M.faceOf (M.rot.apply_symm_apply y)).trans ((hfn _).trans h2)
                  (congrArg (M.turnCornerInvFn F)
                    ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2)))).trans
                    ((ite_eq_right hy0).trans
                      ((ite_eq_right hy1).trans
                        ((ite_eq_left hy2).trans
                          ((congrArg M.rot.symm
                            ((congrArg M.faceNext.symm (M.rot.apply_symm_apply y)).trans
                              (M.faceNext.symm_apply_apply _))).trans
                            (M.rot.symm_apply_apply d))))))
                (fun h2 =>
                  (congrArg (M.turnCornerInvFn F)
                    ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2)))).trans
                    ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2))))))
    right_inv := fun d =>
      dite (M.faceOf d = F)
        (fun h0 =>
          (congrArg (M.turnCornerFn F) (ite_eq_left h0)).trans
            ((ite_eq_left ((hfns d).trans h0)).trans (M.faceNext.apply_symm_apply d)))
        (fun h0 =>
          dite (M.faceOf (M.rot.symm d) = F)
            (fun h1 =>
              let y := M.faceNext.symm (M.rot.symm d)
              let hy0 : M.faceOf (M.rot y) ≠ F :=
                fun he => hfr y (he.trans (h1.symm.trans (hfns (M.rot.symm d)).symm))
              let hy1 : M.faceOf (M.rot.symm (M.rot y)) = F :=
                (congrArg M.faceOf (M.rot.symm_apply_apply y)).trans ((hfns _).trans h1)
              (congrArg (M.turnCornerFn F) ((ite_eq_right h0).trans (ite_eq_left h1))).trans
                ((ite_eq_right hy0).trans
                  ((ite_eq_left hy1).trans
                    ((congrArg M.rot
                      ((congrArg M.faceNext (M.rot.symm_apply_apply y)).trans
                        (M.faceNext.apply_symm_apply _))).trans
                      (M.rot.apply_symm_apply d)))))
            (fun h1 =>
              dite (M.faceOf (M.rot d) = F)
                (fun h2 =>
                  let y := M.faceNext.symm (M.rot d)
                  let hy0 : M.faceOf (M.rot.symm y) ≠ F :=
                    fun he => hfrs y (he.trans (h2.symm.trans (hfns (M.rot d)).symm))
                  let hy1 : M.faceOf (M.rot.symm (M.rot.symm y)) ≠ F :=
                    fun he => hfr y ((congrArg M.faceOf (hrot_ss y)).symm.trans
                      (he.trans (h2.symm.trans (hfns (M.rot d)).symm)))
                  let hy2 : M.faceOf (M.rot (M.rot.symm y)) = F :=
                    (congrArg M.faceOf (M.rot.apply_symm_apply y)).trans ((hfns _).trans h2)
                  (congrArg (M.turnCornerFn F)
                    ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2)))).trans
                    ((ite_eq_right hy0).trans
                      ((ite_eq_right hy1).trans
                        ((ite_eq_left hy2).trans
                          ((congrArg M.rot.symm
                            ((congrArg M.faceNext (M.rot.apply_symm_apply y)).trans
                              (M.faceNext.apply_symm_apply _))).trans
                            (M.rot.symm_apply_apply d))))))
                (fun h2 =>
                  (congrArg (M.turnCornerFn F)
                    ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2)))).trans
                    ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2)))))) }

/-- Underlying function of a face turn on sides (`D` via `d ↔ (edge d, leftFace d)`). -/
noncomputable def turnSideFn (F : M.Face) (d : D) : D :=
  if M.faceOf d = F then M.faceNext d
  else if M.faceOf (M.rev d) = F then M.rev (M.faceNext (M.rev d))
  else d

/-- Inverse function of `turnSideFn`. -/
noncomputable def turnSideInvFn (F : M.Face) (d : D) : D :=
  if M.faceOf d = F then M.faceNext.symm d
  else if M.faceOf (M.rev d) = F then M.rev (M.faceNext.symm (M.rev d))
  else d

/-- Side permutation induced by turning face `F` one step forward. -/
noncomputable def turnSide (F : M.Face) : Equiv.Perm D :=
  let hfn : ∀ x : D, M.faceOf (M.faceNext x) = M.faceOf x :=
    fun _ => Quotient.sound ⟨⟨M.faceNext, Subgroup.mem_zpowers _⟩, rfl⟩
  let hfns : ∀ x : D, M.faceOf (M.faceNext.symm x) = M.faceOf x :=
    fun x => ((hfn (M.faceNext.symm x)).symm.trans (congrArg M.faceOf (M.faceNext.apply_symm_apply x)))
  let hrev_invol : ∀ x : D, M.rev (M.rev x) = x :=
    fun x => congrArg (fun p : Equiv.Perm D => p x) M.rev_sq
  let hfrev : ∀ x : D, M.faceOf (M.rev x) ≠ M.faceOf x :=
    fun x h =>
      Exists.elim (Quotient.exact h) fun g hg =>
        Exists.elim g.2 fun k hk =>
          M.distinct_edge_face x k ((congrArg (fun p : Equiv.Perm D => p x) hk).trans hg)
  { toFun := M.turnSideFn F
    invFun := M.turnSideInvFn F
    left_inv := fun d =>
      dite (M.faceOf d = F)
        (fun h0 =>
          (congrArg (M.turnSideInvFn F) (ite_eq_left h0)).trans
            ((ite_eq_left ((hfn d).trans h0)).trans (M.faceNext.symm_apply_apply d)))
        (fun h0 =>
          dite (M.faceOf (M.rev d) = F)
            (fun h1 =>
              let y := M.faceNext (M.rev d)
              let hy0 : M.faceOf (M.rev y) ≠ F :=
                fun he => hfrev y (he.trans (h1.symm.trans (hfn (M.rev d)).symm))
              let hy1 : M.faceOf (M.rev (M.rev y)) = F :=
                (congrArg M.faceOf (hrev_invol y)).trans ((hfn _).trans h1)
              (congrArg (M.turnSideInvFn F) ((ite_eq_right h0).trans (ite_eq_left h1))).trans
                ((ite_eq_right hy0).trans
                  ((ite_eq_left hy1).trans
                    ((congrArg M.rev
                      ((congrArg M.faceNext.symm (hrev_invol y)).trans
                        (M.faceNext.symm_apply_apply _))).trans
                      (hrev_invol d)))))
            (fun h1 =>
              (congrArg (M.turnSideInvFn F) ((ite_eq_right h0).trans (ite_eq_right h1))).trans
                ((ite_eq_right h0).trans (ite_eq_right h1))))
    right_inv := fun d =>
      dite (M.faceOf d = F)
        (fun h0 =>
          (congrArg (M.turnSideFn F) (ite_eq_left h0)).trans
            ((ite_eq_left ((hfns d).trans h0)).trans (M.faceNext.apply_symm_apply d)))
        (fun h0 =>
          dite (M.faceOf (M.rev d) = F)
            (fun h1 =>
              let y := M.faceNext.symm (M.rev d)
              let hy0 : M.faceOf (M.rev y) ≠ F :=
                fun he => hfrev y (he.trans (h1.symm.trans (hfns (M.rev d)).symm))
              let hy1 : M.faceOf (M.rev (M.rev y)) = F :=
                (congrArg M.faceOf (hrev_invol y)).trans ((hfns _).trans h1)
              (congrArg (M.turnSideFn F) ((ite_eq_right h0).trans (ite_eq_left h1))).trans
                ((ite_eq_right hy0).trans
                  ((ite_eq_left hy1).trans
                    ((congrArg M.rev
                      ((congrArg M.faceNext (hrev_invol y)).trans
                        (M.faceNext.apply_symm_apply _))).trans
                      (hrev_invol d)))))
            (fun h1 =>
              (congrArg (M.turnSideFn F) ((ite_eq_right h0).trans (ite_eq_right h1))).trans
                ((ite_eq_right h0).trans (ite_eq_right h1)))) }

/-- Joint `(corner, side)` permutation of turning face `F`. -/
noncomputable def faceTurn (F : M.Face) : Equiv.Perm D × Equiv.Perm D :=
  (M.turnCorner F, M.turnSide F)

/-- Full Rubik move group `R` generated on corners and sides by all face turns. -/
noncomputable def rubikGroup : Subgroup (Equiv.Perm D × Equiv.Perm D) :=
  Subgroup.closure (Set.range M.faceTurn)

/-- Permutation descended to a quotient by a commuting permutation subgroup. -/
noncomputable def permOnQuot {G : Subgroup (Equiv.Perm D)} (p : Equiv.Perm D)
    (hp : ∀ g ∈ G, ∀ d, p (g d) = g (p d)) :
    Equiv.Perm (Quotient (MulAction.orbitRel G D)) where
  toFun := Quotient.map' p fun _ d₂ ⟨⟨g, hg⟩, hd⟩ =>
    ⟨⟨g, hg⟩, (hp g hg d₂).symm.trans (congrArg p hd)⟩
  invFun := Quotient.map' p.symm fun d₁ d₂ ⟨⟨g, hg⟩, hd⟩ =>
    ⟨⟨g, hg⟩, p.injective
      ((hp g hg (p.symm d₂)).trans
        ((congrArg g (p.apply_symm_apply d₂)).trans
          (hd.trans (p.apply_symm_apply d₁).symm)))⟩
  left_inv q := Quotient.inductionOn' q fun d => congrArg Quotient.mk'' (p.symm_apply_apply d)
  right_inv q := Quotient.inductionOn' q fun d => congrArg Quotient.mk'' (p.apply_symm_apply d)

/-- Induced vertex permutation of an element of `R`. -/
noncomputable def projV : M.rubikGroup →* Equiv.Perm M.Vertex :=
  let hmul3 : M.rot * (M.rot * M.rot) = 1 :=
    (mul_assoc M.rot M.rot M.rot).symm.trans ((pow_three' M.rot).symm.trans M.rot_cube)
  let hrot_symm : ∀ x : D, M.rot.symm x = M.rot (M.rot x) :=
    fun x => congrArg (fun p : Equiv.Perm D => p x) (inv_eq_of_mul_eq_one_right hmul3)
  let hfr : ∀ x : D, M.faceOf (M.rot x) ≠ M.faceOf x :=
    fun x h =>
      Exists.elim (Quotient.exact h) fun g hg =>
        Exists.elim g.2 fun k hk =>
          M.rot_ne x
            (M.distinct_vertex_face x (M.rot x)
              ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
                congrArg (fun p : Equiv.Perm D => p x) (pow_one M.rot)⟩
              ⟨k, (congrArg (fun p : Equiv.Perm D => p x) hk).trans hg⟩).symm
  let hfr_rs : ∀ x : D, M.faceOf (M.rot x) ≠ M.faceOf (M.rot.symm x) :=
    fun x h => hfr (M.rot x) ((congrArg M.faceOf (hrot_symm x).symm).trans h.symm)
  let htc : ∀ (F : M.Face) (d : D), M.turnCorner F (M.rot d) = M.rot (M.turnCorner F d) :=
    fun F d =>
      dite (M.faceOf d = F)
        (fun h0 =>
          let ha : M.faceOf (M.rot d) ≠ F := fun h => hfr d (h.trans h0.symm)
          let hb : M.faceOf (M.rot.symm (M.rot d)) = F :=
            (congrArg M.faceOf (M.rot.symm_apply_apply d)).trans h0
          ((ite_eq_right ha).trans
            ((ite_eq_left hb).trans
              (congrArg M.rot (congrArg M.faceNext (M.rot.symm_apply_apply d))))).trans
            (congrArg M.rot (ite_eq_left h0)).symm)
        (fun h0 =>
          dite (M.faceOf (M.rot.symm d) = F)
            (fun h1 =>
              let ha : M.faceOf (M.rot d) ≠ F := fun h => hfr_rs d (h.trans h1.symm)
              let hb : M.faceOf (M.rot.symm (M.rot d)) ≠ F :=
                fun h => h0 ((congrArg M.faceOf (M.rot.symm_apply_apply d)).symm.trans h)
              let hc : M.faceOf (M.rot (M.rot d)) = F :=
                (congrArg M.faceOf (hrot_symm d).symm).trans h1
              ((ite_eq_right ha).trans
                ((ite_eq_right hb).trans
                  ((ite_eq_left hc).trans
                    ((congrArg M.rot.symm (congrArg M.faceNext (hrot_symm d).symm)).trans
                      (hrot_symm _))))).trans
                (congrArg M.rot ((ite_eq_right h0).trans (ite_eq_left h1))).symm)
            (fun h1 =>
              dite (M.faceOf (M.rot d) = F)
                (fun h2 =>
                  (ite_eq_left h2).trans
                    (((M.rot.apply_symm_apply _).symm).trans
                      (congrArg M.rot ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2)))).symm))
                (fun h2 =>
                  let hb : M.faceOf (M.rot.symm (M.rot d)) ≠ F :=
                    fun h => h0 ((congrArg M.faceOf (M.rot.symm_apply_apply d)).symm.trans h)
                  let hc : M.faceOf (M.rot (M.rot d)) ≠ F :=
                    fun h => h1 ((congrArg M.faceOf (hrot_symm d)).trans h)
                  ((ite_eq_right h2).trans ((ite_eq_right hb).trans (ite_eq_right hc))).trans
                    (congrArg M.rot
                      ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2)))).symm)))
  let hcomm : ∀ g ∈ M.rubikGroup, ∀ d, g.1 (M.rot d) = M.rot (g.1 d) :=
    fun _ hg =>
      Subgroup.closure_induction
        (fun _ ⟨F, hF⟩ => hF ▸ htc F)
        (fun _ => rfl)
        (fun x y _ _ hx hy d => (congrArg x.1 (hy d)).trans (hx (y.1 d)))
        (fun x _ hx d =>
          x.1.injective
            ((x.1.apply_symm_apply (M.rot d)).trans
              ((congrArg M.rot (x.1.apply_symm_apply d).symm).trans (hx (x.1⁻¹ d)).symm)))
        hg
  let hzp : ∀ {p : Equiv.Perm D}, (∀ d, p (M.rot d) = M.rot (p d)) →
      ∀ h ∈ Subgroup.zpowers M.rot, ∀ d, p (h d) = h (p d) :=
    fun hp _ ⟨k, hk⟩ d =>
      hk ▸ congrArg (fun q : Equiv.Perm D => q d) (Commute.zpow_right (Equiv.Perm.ext hp) k)
  { toFun := fun g => permOnQuot g.1.1 (hzp (hcomm g.1 g.2))
    map_one' := Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl
    map_mul' := fun _ _ => Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl }

/-- Projection `R → Perm D` to corners alone. -/
noncomputable def projC : M.rubikGroup →* Equiv.Perm D :=
  (MonoidHom.fst _ _).comp M.rubikGroup.subtype

/-- Projection `R → Perm D × Perm Edge` to corners and undirected edges. -/
noncomputable def projCE : M.rubikGroup →* Equiv.Perm D × Equiv.Perm M.Edge :=
  let hrev_invol : ∀ x : D, M.rev (M.rev x) = x :=
    fun x => congrArg (fun p : Equiv.Perm D => p x) M.rev_sq
  let hfrev : ∀ x : D, M.faceOf (M.rev x) ≠ M.faceOf x :=
    fun x h =>
      Exists.elim (Quotient.exact h) fun g hg =>
        Exists.elim g.2 fun k hk =>
          M.distinct_edge_face x k ((congrArg (fun p : Equiv.Perm D => p x) hk).trans hg)
  let hts : ∀ (F : M.Face) (d : D), M.turnSide F (M.rev d) = M.rev (M.turnSide F d) :=
    fun F d =>
      dite (M.faceOf d = F)
        (fun h0 =>
          let h1 : M.faceOf (M.rev d) ≠ F := fun h => hfrev d (h.trans h0.symm)
          let h2 : M.faceOf (M.rev (M.rev d)) = F :=
            (congrArg M.faceOf (hrev_invol d)).trans h0
          ((ite_eq_right h1).trans
            ((ite_eq_left h2).trans (congrArg M.rev (congrArg M.faceNext (hrev_invol d))))).trans
            (congrArg M.rev (ite_eq_left h0)).symm)
        (fun h0 =>
          dite (M.faceOf (M.rev d) = F)
            (fun h1 =>
              (ite_eq_left h1).trans
                ((hrev_invol _).symm.trans
                  (congrArg M.rev ((ite_eq_right h0).trans (ite_eq_left h1))).symm))
            (fun h1 =>
              let h2 : M.faceOf (M.rev (M.rev d)) ≠ F :=
                fun h => h0 ((congrArg M.faceOf (hrev_invol d)).symm.trans h)
              ((ite_eq_right h1).trans (ite_eq_right h2)).trans
                (congrArg M.rev ((ite_eq_right h0).trans (ite_eq_right h1))).symm))
  let hcomm : ∀ g ∈ M.rubikGroup, ∀ d, g.2 (M.rev d) = M.rev (g.2 d) :=
    fun _ hg =>
      Subgroup.closure_induction
        (fun _ ⟨F, hF⟩ => hF ▸ hts F)
        (fun _ => rfl)
        (fun x y _ _ hx hy d => (congrArg x.2 (hy d)).trans (hx (y.2 d)))
        (fun x _ hx d =>
          x.2.injective
            ((x.2.apply_symm_apply (M.rev d)).trans
              ((congrArg M.rev (x.2.apply_symm_apply d).symm).trans (hx (x.2⁻¹ d)).symm)))
        hg
  let hzp : ∀ {p : Equiv.Perm D}, (∀ d, p (M.rev d) = M.rev (p d)) →
      ∀ h ∈ Subgroup.zpowers M.rev, ∀ d, p (h d) = h (p d) :=
    fun hp _ ⟨k, hk⟩ d =>
      hk ▸ congrArg (fun q : Equiv.Perm D => q d) (Commute.zpow_right (Equiv.Perm.ext hp) k)
  { toFun := fun g => (g.1.1, permOnQuot g.1.2 (hzp (hcomm g.1 g.2)))
    map_one' := Prod.ext rfl (Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl)
    map_mul' := fun _ _ => Prod.ext rfl (Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl) }

/-- Image `R_{C,E}` on corners and undirected edges. -/
noncomputable def R_CE : Subgroup (Equiv.Perm D × Equiv.Perm M.Edge) := M.projCE.range

/-- Image `R_C` on corners alone. -/
noncomputable def R_C : Subgroup (Equiv.Perm D) := M.projC.range

/-- Image `R_V` on vertices alone. -/
noncomputable def R_V : Subgroup (Equiv.Perm M.Vertex) := M.projV.range

/-- Surjection `R_{C,E} → R_C`. -/
noncomputable def projCE_to_C : M.R_CE →* M.R_C where
  toFun x := ⟨x.1.1, Exists.elim x.2 fun g hg => ⟨g, congrArg Prod.fst hg⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Surjection `R_C → R_V`. -/
noncomputable def projC_to_V : M.R_C →* M.R_V :=
  let hcomm : ∀ x : M.R_C, ∀ d, x.1 (M.rot d) = M.rot (x.1 d) :=
    fun x d =>
      Exists.elim x.2 fun g hg =>
        let hv : M.projV g (M.vertexOf (M.rot d)) = M.projV g (M.vertexOf d) :=
          congrArg (M.projV g) (Quotient.sound ⟨⟨M.rot, Subgroup.mem_zpowers _⟩, rfl⟩)
        let _ := hv
        let hmul3 : M.rot * (M.rot * M.rot) = 1 :=
          (mul_assoc M.rot M.rot M.rot).symm.trans ((pow_three' M.rot).symm.trans M.rot_cube)
        let hrot_symm : ∀ y : D, M.rot.symm y = M.rot (M.rot y) :=
          fun y => congrArg (fun p : Equiv.Perm D => p y) (inv_eq_of_mul_eq_one_right hmul3)
        let hfr : ∀ y : D, M.faceOf (M.rot y) ≠ M.faceOf y :=
          fun y h =>
            Exists.elim (Quotient.exact h) fun k hk =>
              Exists.elim k.2 fun m hm =>
                M.rot_ne y
                  (M.distinct_vertex_face y (M.rot y)
                    ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
                      congrArg (fun p : Equiv.Perm D => p y) (pow_one M.rot)⟩
                    ⟨m, (congrArg (fun p : Equiv.Perm D => p y) hm).trans hk⟩).symm
        let hfr_rs : ∀ y : D, M.faceOf (M.rot y) ≠ M.faceOf (M.rot.symm y) :=
          fun y h => hfr (M.rot y) ((congrArg M.faceOf (hrot_symm y).symm).trans h.symm)
        let htc : ∀ (F : M.Face) (y : D), M.turnCorner F (M.rot y) = M.rot (M.turnCorner F y) :=
          fun F y =>
            dite (M.faceOf y = F)
              (fun h0 =>
                let ha : M.faceOf (M.rot y) ≠ F := fun h => hfr y (h.trans h0.symm)
                let hb : M.faceOf (M.rot.symm (M.rot y)) = F :=
                  (congrArg M.faceOf (M.rot.symm_apply_apply y)).trans h0
                ((ite_eq_right ha).trans
                  ((ite_eq_left hb).trans
                    (congrArg M.rot (congrArg M.faceNext (M.rot.symm_apply_apply y))))).trans
                  (congrArg M.rot (ite_eq_left h0)).symm)
              (fun h0 =>
                dite (M.faceOf (M.rot.symm y) = F)
                  (fun h1 =>
                    let ha : M.faceOf (M.rot y) ≠ F := fun h => hfr_rs y (h.trans h1.symm)
                    let hb : M.faceOf (M.rot.symm (M.rot y)) ≠ F :=
                      fun h => h0 ((congrArg M.faceOf (M.rot.symm_apply_apply y)).symm.trans h)
                    let hc : M.faceOf (M.rot (M.rot y)) = F :=
                      (congrArg M.faceOf (hrot_symm y).symm).trans h1
                    ((ite_eq_right ha).trans
                      ((ite_eq_right hb).trans
                        ((ite_eq_left hc).trans
                          ((congrArg M.rot.symm (congrArg M.faceNext (hrot_symm y).symm)).trans
                            (hrot_symm _))))).trans
                      (congrArg M.rot ((ite_eq_right h0).trans (ite_eq_left h1))).symm)
                  (fun h1 =>
                    dite (M.faceOf (M.rot y) = F)
                      (fun h2 =>
                        (ite_eq_left h2).trans
                          (((M.rot.apply_symm_apply _).symm).trans
                            (congrArg M.rot ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2)))).symm))
                      (fun h2 =>
                        let hb : M.faceOf (M.rot.symm (M.rot y)) ≠ F :=
                          fun h => h0 ((congrArg M.faceOf (M.rot.symm_apply_apply y)).symm.trans h)
                        let hc : M.faceOf (M.rot (M.rot y)) ≠ F :=
                          fun h => h1 ((congrArg M.faceOf (hrot_symm y)).trans h)
                        ((ite_eq_right h2).trans ((ite_eq_right hb).trans (ite_eq_right hc))).trans
                          (congrArg M.rot
                            ((ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2)))).symm)))
        let hrg : ∀ y, g.1.1 (M.rot y) = M.rot (g.1.1 y) :=
          Subgroup.closure_induction
            (fun _ ⟨F, hF⟩ => hF ▸ htc F)
            (fun _ => rfl)
            (fun a b _ _ ha hb y => (congrArg a.1 (hb y)).trans (ha (b.1 y)))
            (fun a _ ha y =>
              a.1.injective
                ((a.1.apply_symm_apply (M.rot y)).trans
                  ((congrArg M.rot (a.1.apply_symm_apply y).symm).trans (ha (a.1⁻¹ y)).symm)))
            g.2
        hg ▸ hrg d
  let hzp : ∀ {p : Equiv.Perm D}, (∀ d, p (M.rot d) = M.rot (p d)) →
      ∀ h ∈ Subgroup.zpowers M.rot, ∀ d, p (h d) = h (p d) :=
    fun hp _ ⟨k, hk⟩ d =>
      hk ▸ congrArg (fun q : Equiv.Perm D => q d) (Commute.zpow_right (Equiv.Perm.ext hp) k)
  { toFun := fun x =>
      ⟨permOnQuot x.1 (hzp (hcomm x)),
       Exists.elim x.2 fun g hg =>
         ⟨g, Equiv.Perm.ext fun q => Quotient.inductionOn' q fun d =>
           congrArg Quotient.mk'' (congrArg (fun p : Equiv.Perm D => p d) hg)⟩⟩
    map_one' := Subtype.ext (Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl)
    map_mul' := fun _ _ => Subtype.ext (Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl) }

/-- `H₁ = ker(R → R_{C,E})`: side flips fixing all corners and edges. -/
noncomputable def H₁ : Subgroup M.rubikGroup := M.projCE.ker

/-- `H₂ = ker(R_{C,E} → R_C)`: edge moves fixing all corners. -/
noncomputable def H₂ : Subgroup M.R_CE := M.projCE_to_C.ker

/-- `H₃ = ker(R_C → R_V)`: corner twists fixing all vertices. -/
noncomputable def H₃ : Subgroup M.R_C := M.projC_to_V.ker

end OrientedCubicMap

/-- Zero-sum subgroup `W_α(r) = {z : α → ZMod r | ∑ z = 0}` written multiplicatively. -/
def ZeroSum (α : Type*) [Fintype α] (r : ℕ) : Subgroup (α → Multiplicative (ZMod r)) where
  carrier := {z | ∑ i : α, Multiplicative.toAdd (z i) = 0}
  one_mem' := Finset.sum_const_zero
  mul_mem' ha hb := (Finset.sum_add_distrib).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
  inv_mem' {a} ha :=
    (Finset.sum_neg_distrib (fun i => Multiplicative.toAdd (a i))).trans
      ((congrArg Neg.neg ha).trans neg_zero)

/-- Kernel `D_α(G) = {x : α → G | ∏ [x_i] = 1}` of the abelianized product map. -/
def AbelianizationZeroSum (α : Type*) [Fintype α] (G : Type*) [Group G] :
    Subgroup (α → G) where
  carrier := {x | (∏ i : α, Abelianization.of (x i)) = 1}
  one_mem' := Finset.prod_eq_one fun _ _ => map_one Abelianization.of
  mul_mem' ha hb :=
    (Finset.prod_congr rfl fun _ _ => map_mul Abelianization.of _ _).trans
      ((Finset.prod_mul_distrib).trans ((congrArg₂ (· * ·) ha hb).trans (mul_one 1)))
  inv_mem' {a} ha :=
    (Finset.prod_congr rfl fun _ _ => map_inv Abelianization.of _).trans
      ((Finset.prod_inv_distrib (fun i => Abelianization.of (a i))).trans
        ((congrArg Inv.inv ha).trans inv_one))

/-- Coordinate-permutation action of `Equiv.Perm α` on `α → G`. -/
def permActFull (α : Type*) (G : Type*) [Group G] :
    Equiv.Perm α →* MulAut (α → G) where
  toFun σ :=
    { toFun := fun x i => x (σ⁻¹ i)
      invFun := fun x i => x (σ i)
      left_inv := fun x => funext fun i => congrArg x (σ.symm_apply_apply i)
      right_inv := fun x => funext fun i => congrArg x (σ.apply_symm_apply i)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => funext fun _ => rfl

/-- Coordinate-permutation action of `alternatingGroup α` on `AbelianizationZeroSum α G`. -/
def permAct (α : Type*) [Fintype α] [DecidableEq α] (G : Type*) [Group G] :
    alternatingGroup α →* MulAut (AbelianizationZeroSum α G) where
  toFun σ :=
    { toFun := fun x =>
        ⟨fun i => x.1 (σ.1⁻¹ i),
         (Equiv.prod_comp σ.1⁻¹ fun i => Abelianization.of (x.1 i)).trans x.2⟩
      invFun := fun x =>
        ⟨fun i => x.1 (σ.1 i),
         (Equiv.prod_comp σ.1 fun i => Abelianization.of (x.1 i)).trans x.2⟩
      left_inv := fun x => Subtype.ext (funext fun i => congrArg x.1 (σ.1.symm_apply_apply i))
      right_inv := fun x => Subtype.ext (funext fun i => congrArg x.1 (σ.1.apply_symm_apply i))
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- Any two elements lie in the same orbit of `g`. This holds for the identity on a singleton
and vacuously on the empty type. -/
def IsFullCycle {α : Type*} (g : Equiv.Perm α) : Prop :=
  ∀ x y : α, g.SameCycle x y

/-- Parity of a permutation in `Multiplicative (ZMod 2)` (`0` for even, `1` for odd). -/
def signMod2 {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if Equiv.Perm.sign σ = 1 then 0 else 1)

/-- Evaluate `(a*x + b)/(c*x + d)` on the projective line over `ZMod 7`, with `none` denoting
infinity. At infinity use `a/c`. A zero denominator gives `none` in either case.
The formula defines a Möbius transformation when `a * d - b * c ≠ 0`. -/
def mobiusFn (a b c d : ZMod 7) : Option (ZMod 7) → Option (ZMod 7) :=
  let : Fact (Nat.Prime 7) := ⟨of_decide_eq_true rfl⟩
  fun
  | none => if c = 0 then none else some (a / c)
  | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))

/-- The projective general linear group `PGL₂(7)` acting on `ℙ¹(𝔽₇) = Option (ZMod 7)`. -/
def PGL2_7 : Set (Equiv.Perm (Option (ZMod 7))) :=
  {g | ∃ a b c d : ZMod 7, a * d - b * c ≠ 0 ∧ ∀ x, g x = mobiusFn a b c d x}

/-- Atomic external citation: G. A. Jones (2014), *Primitive permutation groups containing a cycle*,
Theorem 1.2 & Corollary 1.3 (`arXiv:1209.5169`, relying on CFSG). -/
def JonesCycleTheorem : Prop :=
  (∀ {α : Type} [Fintype α] [DecidableEq α] (H : Subgroup (Equiv.Perm α)),
    MulAction.IsPreprimitive H α →
    ∀ g ∈ H, g.IsCycle →
    3 ≤ (Finset.univ.filter fun x : α => g x = x).card →
    alternatingGroup α ≤ H) ∧
  (∀ {α : Type} [Fintype α] [DecidableEq α] (H : Subgroup (Equiv.Perm α)),
    Fintype.card α = 8 →
    MulAction.IsPreprimitive H α →
    ∀ g ∈ H, g.IsCycle →
    (Finset.univ.filter fun x : α => g x = x).card = 2 →
    alternatingGroup α ≤ H ∨
      ∃ e : α ≃ Option (ZMod 7), ∀ h ∈ H, e.permCongr h ∈ PGL2_7)

/-- Dutour Sikirić's Conjecture 1 ("First law of cubology", `arXiv:2012.00473v1`, §4). -/
def FirstLawOfCubology {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D) : Prop :=
  Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
  Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
  Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
  ((∀ F : M.Face, Odd (M.faceLength F)) → Nonempty (M.R_V ≃* alternatingGroup M.Vertex)) ∧
  ((∃ F : M.Face, Even (M.faceLength F)) → Nonempty (M.R_V ≃* Equiv.Perm M.Vertex))

/-- Matching bijection `p_j` (`p_0 = 1, p_1 = a, p_2 = b`) for a three-face map. -/
def threeFaceMatching {k : ℕ} (a b : Equiv.Perm (Fin k)) : Fin 3 → Equiv.Perm (Fin k)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b

/-- Reversal permutation on `Fin 2 × Fin 3 × Fin k` for a three-face map. -/
def threeFaceRev (k : ℕ) : Equiv.Perm (Fin 2 × Fin 3 × Fin k) where
  toFun := fun ⟨s, j, x⟩ => ⟨1 - s, j, x⟩
  invFun := fun ⟨s, j, x⟩ => ⟨1 - s, j, x⟩
  left_inv := fun ⟨s, _, _⟩ =>
    match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv := fun ⟨s, _, _⟩ =>
    match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Facial succession permutation on `Fin 2 × Fin 3 × Fin k` for a three-face map. -/
def threeFaceNext {k : ℕ} (a b : Equiv.Perm (Fin k)) : Equiv.Perm (Fin 2 × Fin 3 × Fin k) where
  toFun := fun ⟨s, j, x⟩ =>
    if s = 0 then (1, j + 1, (threeFaceMatching a b (j + 1))⁻¹ (threeFaceMatching a b j x))
    else (0, j - 1, x)
  invFun := fun ⟨s, j, x⟩ =>
    if s = 0 then (1, j + 1, x)
    else (0, j - 1, (threeFaceMatching a b (j - 1))⁻¹ (threeFaceMatching a b j x))
  left_inv := fun ⟨s, j, x⟩ =>
    match s with
    | ⟨0, _⟩ =>
      let hj : (j + 1) - 1 = j := add_sub_cancel_right j 1
      Prod.ext rfl (Prod.ext hj
        ((congrArg (fun r => (threeFaceMatching a b r).symm
            (threeFaceMatching a b (j + 1)
              ((threeFaceMatching a b (j + 1)).symm (threeFaceMatching a b j x)))) hj).trans
          ((congrArg (threeFaceMatching a b j).symm
            ((threeFaceMatching a b (j + 1)).apply_symm_apply _)).trans
            ((threeFaceMatching a b j).symm_apply_apply x))))
    | ⟨1, _⟩ =>
      Prod.ext rfl (Prod.ext (sub_add_cancel j 1) rfl)
  right_inv := fun ⟨s, j, x⟩ =>
    match s with
    | ⟨0, _⟩ =>
      Prod.ext rfl (Prod.ext (add_sub_cancel_right j 1) rfl)
    | ⟨1, _⟩ =>
      let hj : (j - 1) + 1 = j := sub_add_cancel j 1
      Prod.ext rfl (Prod.ext hj
        ((congrArg (fun r => (threeFaceMatching a b r).symm
            (threeFaceMatching a b (j - 1)
              ((threeFaceMatching a b (j - 1)).symm (threeFaceMatching a b j x)))) hj).trans
          ((congrArg (threeFaceMatching a b j).symm
            ((threeFaceMatching a b (j - 1)).apply_symm_apply _)).trans
            ((threeFaceMatching a b j).symm_apply_apply x))))

/-- Predicate that a map `M` is isomorphic to the three-face model with parameters `(k, a, b)`. -/
def IsThreeFaceIso {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)
    (k : ℕ) (a b : Equiv.Perm (Fin k)) (e : D ≃ Fin 2 × Fin 3 × Fin k) : Prop :=
  (∀ d, e (M.rev d) = threeFaceRev k (e d)) ∧
  (∀ d, e (M.faceNext d) = threeFaceNext a b (e d))

/-- Corner-coordinate bijection `(side, matching, A-letter) ≃ (part, vertexLetter, missingMatching)`
for the three-face model. -/
def threeFaceCornerEquiv {k : ℕ} (a b : Equiv.Perm (Fin k)) :
    (Fin 2 × Fin 3 × Fin k) ≃ (Fin 2 × Fin k × Fin 3) where
  toFun := fun ⟨s, j, x⟩ =>
    if s = 0 then (0, x, j - 1) else (1, threeFaceMatching a b j x, j + 1)
  invFun := fun ⟨s, v, c⟩ =>
    if s = 0 then (0, c + 1, v) else (1, c - 1, (threeFaceMatching a b (c - 1))⁻¹ v)
  left_inv := fun ⟨s, j, x⟩ =>
    match s with
    | ⟨0, _⟩ =>
      Prod.ext rfl (Prod.ext (sub_add_cancel j 1) rfl)
    | ⟨1, _⟩ =>
      let hj : (j + 1) - 1 = j := add_sub_cancel_right j 1
      Prod.ext rfl (Prod.ext hj
        ((congrArg (fun r => (threeFaceMatching a b r).symm (threeFaceMatching a b j x)) hj).trans
          ((threeFaceMatching a b j).symm_apply_apply x)))
  right_inv := fun ⟨s, v, c⟩ =>
    match s with
    | ⟨0, _⟩ =>
      Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right c 1))
    | ⟨1, _⟩ =>
      Prod.ext rfl (Prod.ext ((threeFaceMatching a b (c - 1)).apply_symm_apply v)
        (sub_add_cancel c 1))

/-- The transposition `t_0 = (0 1)` on `Fin 3`. -/
def t0Fin3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The 3-cycle `ρ = t_0 t_1 = (0 1 2)` on `Fin 3`. -/
def rhoFin3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Corner-label permutation `π` forced by `χ : G → ZMod 3` when `δ = 1` in Theorem B. -/
def threeFaceForcedPi {G : Type*} [Group G] (χ : G →* Multiplicative (ZMod 3))
    (u w : G) (exch : Bool) : Equiv.Perm (Fin 3) :=
  if exch then
    rhoFin3 ^ (Multiplicative.toAdd (χ u) - Multiplicative.toAdd (χ w) - 1).val * t0Fin3
  else
    rhoFin3 ^ (Multiplicative.toAdd (χ w) - Multiplicative.toAdd (χ u)).val

/-- Exact Theorem B coordinate-membership predicate on `Fin 2 × Fin 3 × Fin k`. -/
def ThreeFaceAllowed {k : ℕ} (a b : Equiv.Perm (Fin k))
    (c s : Equiv.Perm (Fin 2 × Fin 3 × Fin k)) : Prop :=
  let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
  ∃ (u w : G) (exch : Bool) (π : Equiv.Perm (Fin 3))
    (y : Fin 3 → G) (flip : Fin 3 → ZMod 2),
    (Equiv.Perm.sign π = if exch then -1 else 1) ∧
    (∀ χ : G →* Multiplicative (ZMod 3),
      χ ⟨a, Subgroup.subset_closure (Set.mem_insert a {b})⟩ = Multiplicative.ofAdd 1 →
      χ ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)⟩ = Multiplicative.ofAdd (-1) →
      π = threeFaceForcedPi χ u w exch) ∧
    (∏ i : Fin 3, Abelianization.of (y i)) = Abelianization.of u * Abelianization.of w ∧
    (∑ i : Fin 3, flip i = 0) ∧
    (∀ (pt : Fin 2) (v : Fin k) (cl : Fin 3),
      threeFaceCornerEquiv a b (c ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
        if exch then
          if pt = 0 then (1, u.1 v, π cl) else (0, w.1 v, π cl)
        else
          if pt = 0 then (0, u.1 v, π cl) else (1, w.1 v, π cl)) ∧
    (∀ (sb : Fin 2) (j : Fin 3) (x : Fin k),
      s (sb, j, x) = (if flip j = 0 then sb else 1 - sb, π j, (y j).1 x))

/-- Subgraph of the subdivided bipartite graph `Q.Vertex ⊕ Q.Edge` formed by a dart subset `T_sub`. -/
def subdividedSubgraph {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (T_sub : Finset DQ) : SimpleGraph (Q.Vertex ⊕ Q.Edge) where
  Adj u v :=
    ∃ q ∈ T_sub,
      (u = Sum.inl (Q.vertexOf q) ∧ v = Sum.inr (Q.edgeOf q)) ∨
      (v = Sum.inl (Q.vertexOf q) ∧ u = Sum.inr (Q.edgeOf q))
  symm := ⟨fun _ _ ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ =>
    Or.elim h (fun ⟨h1, h2⟩ => Sum.inl_ne_inr (h1.symm.trans h2))
      (fun ⟨h1, h2⟩ => Sum.inl_ne_inr (h1.symm.trans h2))⟩

/-- A degree-`d` covering map `π : M → Q` preserving faces 1-to-1. -/
def IsMapCovering {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
    (M : OrientedCubicMap D) (Q : OrientedCubicMap DQ) (π : D → DQ) (d : ℕ) : Prop :=
  0 < d ∧
  (∀ x, π (M.rev x) = Q.rev (π x)) ∧
  (∀ x, π (M.faceNext x) = Q.faceNext (π x)) ∧
  (∀ y : DQ, (Finset.univ.filter fun x : D => π x = y).card = d) ∧
  Nat.card Q.Face = Nat.card M.Face

/-- Corner/side sheet coordinate equivalences compatible with covering `π` and identical across copies. -/
def IsCompatibleCoords {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
    (M : OrientedCubicMap D) (Q : OrientedCubicMap DQ) (π : D → DQ) (d : ℕ)
    (eC : D ≃ Q.Vertex × Fin d × ZMod 3) (eS : D ≃ Q.Edge × Fin d × ZMod 2) : Prop :=
  (∀ x, (eC x).1 = Q.vertexOf (π x)) ∧
  (∀ x, (eC (M.rot x)).1 = (eC x).1 ∧ (eC (M.rot x)).2.1 = (eC x).2.1 ∧
    (eC (M.rot x)).2.2 = (eC x).2.2 + 1) ∧
  (∀ x₁ x₂, π x₁ = π x₂ → (eC x₁).2.2 = (eC x₂).2.2) ∧
  (∀ x, (eS x).1 = Q.edgeOf (π x)) ∧
  (∀ x, (eS (M.rev x)).1 = (eS x).1 ∧ (eS (M.rev x)).2.1 = (eS x).2.1 ∧
    (eS (M.rev x)).2.2 = (eS x).2.2 + 1) ∧
  (∀ x₁ x₂, π x₁ = π x₂ → (eS x₁).2.2 = (eS x₂).2.2)

/-- Subgroup `T = ⟨(h_F, (p_F - 1) mod 2) : F ∈ Face(Q)⟩ ≤ B × ZMod 2` from half-edge monodromy. -/
noncomputable def faceClassParitySubgroup {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) {d : ℕ} (hEdge : DQ → Equiv.Perm (Fin d)) :
    Subgroup (Abelianization (Subgroup.closure (Set.range hEdge)) × Multiplicative (ZMod 2)) :=
  Subgroup.closure (Set.range fun F : Q.Face =>
    (∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F),
       Abelianization.of (⟨(hEdge (Q.rev q))⁻¹ * hEdge q,
         Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨Q.rev q, rfl⟩))
           (Subgroup.subset_closure ⟨q, rfl⟩)⟩ : Subgroup.closure (Set.range hEdge)),
     Multiplicative.ofAdd (((Q.faceLength F - 1 : ℕ) : ZMod 2))))


/-- Claim C1 (Disproof of Dutour Sikirić's Conjecture 1, unconditional):
the First Law of Cubology fails across all four clauses (i)-(iv) both among three-face maps
and among maps with at least four faces. -/
theorem disproof_first_law_of_cubology :
    (∃ (N : ℕ) (M : OrientedCubicMap (Fin N)),
      Nat.card M.Face = 3 ∧
      ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
      ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
      ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
      ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) ∧
      ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) ∧
      ¬ FirstLawOfCubology M) ∧
    (∃ (N : ℕ) (M : OrientedCubicMap (Fin N)),
      4 ≤ Nat.card M.Face ∧
      ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
      ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
      ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
      ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) ∧
      ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) ∧
      ¬ FirstLawOfCubology M) := by
  sorry

/-- Claim C2 (Theorem B — Three faces, unconditional):
exact bipartite matching classification, converse existence, coordinate characterization of `R`,
exact vertex action `G² ⋊ S₂`, kernels `H₁ ≅ W₃(2)`, `H₂ ≅ D₃(G)`, `H₃ ≅ C_δ`, and exact order
`|R| = 8 δ |G|⁵ / |B|`. -/
theorem theorem_B_three_faces :
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D),
      Nat.card M.Face = 3 →
      ∃ (k : ℕ) (_ : Odd k) (a b : Equiv.Perm (Fin k))
        (e : D ≃ Fin 2 × Fin 3 × Fin k),
        IsFullCycle a ∧ IsFullCycle b ∧ IsFullCycle (b⁻¹ * a) ∧
        IsThreeFaceIso M k a b e ∧
        Nat.card M.Vertex = 2 * k ∧
        let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
        let δ : ℕ :=
          if ∃ χ : G →* Multiplicative (ZMod 3),
            χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
            χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
          then 1 else 3
        (∀ g : Equiv.Perm D × Equiv.Perm D,
          g ∈ M.rubikGroup ↔ ThreeFaceAllowed a b (e.permCongr g.1) (e.permCongr g.2)) ∧
        Nonempty (M.R_V ≃* ((Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2))) ∧
        Nonempty (M.H₁ ≃* ZeroSum (Fin 3) 2) ∧
        Nonempty (M.H₂ ≃* AbelianizationZeroSum (Fin 3) G) ∧
        Nonempty (M.H₃ ≃* Multiplicative (ZMod δ)) ∧
        Nat.card (Abelianization G) ∣ (Nat.card G) ^ 5 ∧
        Nat.card M.rubikGroup * Nat.card (Abelianization G) = 8 * δ * (Nat.card G) ^ 5) ∧
    (∀ (k : ℕ), Odd k → ∀ a b : Equiv.Perm (Fin k),
      IsFullCycle a → IsFullCycle b → IsFullCycle (b⁻¹ * a) →
      ∃ M : OrientedCubicMap (Fin 2 × Fin 3 × Fin k),
        M.rev = threeFaceRev k ∧ M.faceNext = threeFaceNext a b ∧ Nat.card M.Face = 3) := by
  sorry

/-- Claim C3 (Theorem B sharp extrema — Three faces, unconditional):
exact group orders for `k = 1` (`24`) and `k = 3` (`648`), and for every odd `k ≥ 5` the sharp
minimum `8 k⁴` (`3 ∣ k`) / `24 k⁴` (`3 ∤ k`) with equality iff `G = ⟨a⟩`, and sharp maximum
`24 (k!/2)⁵` with equality iff `G = A_k`, both realized for every odd `k ≥ 5`. -/
theorem theorem_B_extrema :
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D),
      Nat.card M.Face = 3 → Nat.card M.Vertex = 2 → Nat.card M.rubikGroup = 24) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D),
      Nat.card M.Face = 3 → Nat.card M.Vertex = 6 → Nat.card M.rubikGroup = 648) ∧
    (∀ (k : ℕ), Odd k → 5 ≤ k →
      (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)
        (a b : Equiv.Perm (Fin k)) (e : D ≃ Fin 2 × Fin 3 × Fin k),
        IsThreeFaceIso M k a b e →
        IsFullCycle a → IsFullCycle b → IsFullCycle (b⁻¹ * a) →
        let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
        let minOrd := if 3 ∣ k then 8 * k ^ 4 else 24 * k ^ 4
        let maxOrd := 24 * (Nat.factorial k / 2) ^ 5
        minOrd ≤ Nat.card M.rubikGroup ∧
        (Nat.card M.rubikGroup = minOrd ↔ G = Subgroup.zpowers a) ∧
        Nat.card M.rubikGroup ≤ maxOrd ∧
        (Nat.card M.rubikGroup = maxOrd ↔ G = alternatingGroup (Fin k))) ∧
      (∃ M : OrientedCubicMap (Fin 2 × Fin 3 × Fin k),
        Nat.card M.Face = 3 ∧
        Nat.card M.rubikGroup = if 3 ∣ k then 8 * k ^ 4 else 24 * k ^ 4) ∧
      (∃ M : OrientedCubicMap (Fin 2 × Fin 3 × Fin k),
        Nat.card M.Face = 3 ∧
        Nat.card M.rubikGroup = 24 * (Nat.factorial k / 2) ^ 5)) := by
  sorry

/-- Claim C4 (Theorem A — Four or more faces, parameterized only by atomic `JonesCycleTheorem`):
existence of a minimal face-preserving quotient `Q` of constant covering degree `d` (every
face-preserving covering `Q → Q'` has degree 1), spanning-tree sheet numbering and
monodromy `G ≤ S_d`, face-class/parity subgroup `T ≤ B × ZMod 2`, exact coordinate
characterization of `R`, exact kernels `H₁ ≅ W_m(2)`, `H₂ ≅ D_m(G) ⋊ A_m`, `H₃ ≅ W_n(3)`, and
exact orders `|R_V|` and `|R|`. The statement is existential in `Q`. The library
module `RubikCubicMaps/Refinement.lean` proves separately that the vertex fibres of every minimal
quotient of `M` are the classes of color refinement on `M`, and that any two minimal quotients
are isomorphic over `M`. -/
theorem theorem_A_four_or_more_faces (hJones : JonesCycleTheorem)
    {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)
    (hf : 4 ≤ Nat.card M.Face) :
    ∃ (nDarts d : ℕ) (Q : OrientedCubicMap (Fin nDarts))
      (π : D → Fin nDarts)
      (eC : D ≃ Q.Vertex × Fin d × ZMod 3)
      (eS : D ≃ Q.Edge × Fin d × ZMod 2)
      (hEdge : Fin nDarts → Equiv.Perm (Fin d))
      (T_sub : Finset (Fin nDarts)),
      IsMapCovering M Q π d ∧
      (∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : Fin nDarts → Fin n'),
        IsMapCovering Q Q' π' d' → d' = 1) ∧
      IsCompatibleCoords M Q π d eC eS ∧
      (∀ x : D, (eS x).2.1 = hEdge (π x) (eC x).2.1) ∧
      (subdividedSubgraph Q T_sub).Connected ∧
      T_sub.card + 1 = Nat.card Q.Vertex + Nat.card Q.Edge ∧
      (∀ q ∈ T_sub, hEdge q = 1) ∧
      4 ≤ Nat.card Q.Vertex ∧
      Nat.card M.Vertex = d * Nat.card Q.Vertex ∧
      Nat.card M.Edge = d * Nat.card Q.Edge ∧
      let G := Subgroup.closure (Set.range hEdge)
      let T := faceClassParitySubgroup Q hEdge
      (∀ g : Equiv.Perm D × Equiv.Perm D,
        g ∈ M.rubikGroup ↔
          ∃ (σ : Equiv.Perm Q.Vertex) (τ : Equiv.Perm Q.Edge)
            (x : Q.Vertex → G) (y : Q.Edge → G)
            (cc : Q.Vertex → ZMod 3) (bb : Q.Edge → ZMod 2),
            (∀ i u z, eC (g.1 (eC.symm (i, u, z))) = (σ i, (x i).1 u, z + cc i)) ∧
            (∀ j u w, eS (g.2 (eS.symm (j, u, w))) = (τ j, (y j).1 u, w + bb j)) ∧
            (∑ i : Q.Vertex, cc i = 0) ∧
            (∑ j : Q.Edge, bb j = 0) ∧
            Equiv.Perm.sign σ = Equiv.Perm.sign τ ∧
            (∏ i : Q.Vertex, Abelianization.of (x i)) =
              (∏ j : Q.Edge, Abelianization.of (y j)) ∧
            ((∏ i : Q.Vertex, Abelianization.of (x i)), signMod2 σ) ∈ T) ∧
      Nonempty (M.H₁ ≃* ZeroSum Q.Edge 2) ∧
      Nonempty (M.H₂ ≃*
        (AbelianizationZeroSum Q.Edge G ⋊[permAct Q.Edge G] alternatingGroup Q.Edge)) ∧
      Nonempty (M.H₃ ≃* ZeroSum Q.Vertex 3) ∧
      (2 * Nat.card (Abelianization G)) ∣
        (Nat.factorial (Nat.card Q.Vertex) * (Nat.card G) ^ (Nat.card Q.Vertex) * Nat.card T) ∧
      Nat.card M.R_V * (2 * Nat.card (Abelianization G)) =
        Nat.factorial (Nat.card Q.Vertex) * (Nat.card G) ^ (Nat.card Q.Vertex) * Nat.card T ∧
      (4 * (Nat.card (Abelianization G)) ^ 2) ∣
        (Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
          (Nat.card G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge)) ∧
      Nat.card M.rubikGroup * (4 * (Nat.card (Abelianization G)) ^ 2) =
        2 ^ (Nat.card Q.Edge - 1) * 3 ^ (Nat.card Q.Vertex - 1) *
          Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
          (Nat.card G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge) * Nat.card T := by
  sorry

end RubikCubicMaps
