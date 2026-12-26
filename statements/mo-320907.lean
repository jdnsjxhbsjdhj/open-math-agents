import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Covering.Basic

/-!
# Generalized Wu formula for general Bockstein homomorphisms

Formalizes MathOverflow question 320907: for the Bockstein homomorphism
`β_{(2, 2^n)} : H^*(−, ℤ_{2^n}) → H^{*+1}(−, ℤ_2)` associated to the extension
`0 → ℤ_2 → ℤ_{2^{n+1}} → ℤ_{2^n} → 0`, on a closed smooth `d`-manifold `M` and for any
`x_{d-1} ∈ H^{d-1}(M, ℤ_{2^n})`,
`β_{(2, 2^n)}(x_{d-1}) = (1 / 2^{n-1}) w̃_1(TM) ∪ x_{d-1}`,
where `ℤ_{w_1}` is the orientation local system, `w̃_1 ∈ H^1(BO(d), ℤ_{w_1})` is the pullback of
the unique nonzero element of `H^1(BO(1), ℤ_{w_1}) = ℤ_2` under `Bdet : BO(d) → BO(1)`, and
`w̃_1(TM)` is the pullback of `w̃_1` under a classifying map `M → BO(d)` of `TM`.
-/

namespace OMA.S_mo_320907

open Bundle
open scoped ContDiff Manifold

noncomputable section

/-- The standard topological `k`-simplex `Δ^k ⊆ ℝ^{k+1}`. -/
abbrev StdSimplex (k : ℕ) : Type := ↥(stdSimplex ℝ (Fin (k + 1)))

/-- The `i`-th face inclusion `Δ^k → Δ^{k+1}`, inserting `0` at vertex `i`. -/
def simplexFace {k : ℕ} (i : Fin (k + 2)) : C(StdSimplex k, StdSimplex (k + 1)) where
  toFun t :=
    ⟨i.insertNth (0 : ℝ) t.1,
      ⟨i.forall_iff_succAbove.2
        ⟨le_of_eq (i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) t.1).symm,
          fun j =>
            le_of_le_of_eq (t.2.1 j)
              (i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) t.1 j).symm⟩,
        (Fin.sum_univ_succAbove _ i).trans
          ((congrArg₂ (· + ·) (i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) t.1)
            (Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
              i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) t.1 j)).trans
            ((zero_add _).trans t.2.2))⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun j =>
        Fin.succAboveCases i
          ((continuous_const : Continuous fun _ : StdSimplex k => (0 : ℝ)).congr
            fun t : StdSimplex k =>
              (i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) t.1).symm)
          (fun r =>
            (show Continuous fun t : StdSimplex k => t.1 r from
              (continuous_apply r).comp continuous_subtype_val).congr
              fun t : StdSimplex k =>
                (i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) t.1 r).symm)
          j)
      _

/-- The front `1`-face inclusion `Δ^1 → Δ^d` (for `1 ≤ d`) onto vertices `0` and `1`. -/
def simplexFrontOne {d : ℕ} (hd : 1 ≤ d) : C(StdSimplex 1, StdSimplex d) where
  toFun t :=
    let f : Fin (d + 1) → ℝ := fun j =>
      if j.1 = 0 then t.1 0 else if j.1 = 1 then t.1 1 else 0
    ⟨f,
      ⟨fun j =>
        dite (j.1 = 0)
          (fun h0 => le_of_le_of_eq (t.2.1 0) (if_pos h0).symm)
          fun h0 =>
            dite (j.1 = 1)
              (fun h1 => le_of_le_of_eq (t.2.1 1) ((if_neg h0).trans (if_pos h1)).symm)
              fun h1 => le_of_eq ((if_neg h0).trans (if_neg h1)).symm,
        let j0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
        let j1 : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
        have hne : j1 ≠ j0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
        have hrest : ∀ j ∈ (Finset.univ.erase j0).erase j1, f j = 0 := fun j hj =>
          have hj1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
          have hj0 : j.1 ≠ 0 := fun h =>
            (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
          (if_neg hj0).trans (if_neg hj1)
        have hf0 : f j0 = t.1 0 := if_pos rfl
        have hf1 : f j1 = t.1 1 := (if_neg Nat.one_ne_zero).trans (if_pos rfl)
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0)).symm.trans
          ((congrArg₂ (· + ·) hf0
            ((Finset.add_sum_erase (Finset.univ.erase j0) f
              (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j1⟩)).symm.trans
              ((congrArg₂ (· + ·) hf1 (Finset.sum_eq_zero hrest)).trans (add_zero _)))).trans
            ((Fin.sum_univ_two t.1).symm.trans t.2.2))⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun j : Fin (d + 1) =>
        dite (j.1 = 0)
          (fun h0 =>
            (((continuous_apply (0 : Fin 2)).comp
              (continuous_subtype_val : Continuous fun t : StdSimplex 1 => t.1)).congr
              fun _ : StdSimplex 1 => (if_pos h0).symm))
          fun h0 =>
            dite (j.1 = 1)
              (fun h1 =>
                (((continuous_apply (1 : Fin 2)).comp
                  (continuous_subtype_val : Continuous fun t : StdSimplex 1 => t.1)).congr
                  fun _ : StdSimplex 1 => ((if_neg h0).trans (if_pos h1)).symm))
              fun h1 =>
                continuous_const.congr fun _ : StdSimplex 1 =>
                  ((if_neg h0).trans (if_neg h1)).symm)
      _

/-- The back `(d - 1)`-face inclusion `Δ^{d-1} → Δ^d` (for `1 ≤ d`) onto vertices `1, …, d`. -/
def simplexBackSubOne {d : ℕ} (hd : 1 ≤ d) : C(StdSimplex (d - 1), StdSimplex d) where
  toFun t :=
    have hidx : ∀ (j : Fin (d + 1)), j.1 ≠ 0 → j.1 - 1 < d - 1 + 1 := fun j hj =>
      lt_of_lt_of_eq
        (Nat.sub_lt_right_of_lt_add (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj)) j.2)
        (Nat.sub_add_cancel hd).symm
    let g : Fin (d + 1) → ℝ := fun j =>
      if hj : j.1 = 0 then 0 else t.1 ⟨j.1 - 1, hidx j hj⟩
    ⟨g,
      ⟨fun j =>
        dite (j.1 = 0)
          (fun h0 => le_of_eq (dif_pos h0 : g j = 0).symm)
          fun h0 =>
            le_of_le_of_eq (t.2.1 ⟨j.1 - 1, hidx j h0⟩)
              (dif_neg h0 : g j = t.1 ⟨j.1 - 1, hidx j h0⟩).symm,
        let e : Fin (d - 1 + 1) → Fin (d + 1) := fun i =>
          ⟨i.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_eq i.2 (Nat.sub_add_cancel hd))⟩
        let j0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
        let p : Fin (d + 1) → Fin (d - 1 + 1) := fun j =>
          if hj : j.1 = 0 then ⟨0, Nat.succ_pos _⟩ else ⟨j.1 - 1, hidx j hj⟩
        (Finset.add_sum_erase Finset.univ g (Finset.mem_univ j0)).symm.trans
          ((zero_add _).trans
            ((Finset.sum_nbij' p e
              (fun _ _ => Finset.mem_univ _)
              (fun i _ =>
                Finset.mem_erase.2
                  ⟨fun h => Nat.succ_ne_zero i.1 (congrArg Fin.val h), Finset.mem_univ _⟩)
              (fun j hj =>
                have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
                (congrArg e (dif_neg hj0)).trans
                  (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))))
              (fun i _ => dif_neg (Nat.succ_ne_zero i.1))
              (fun j hj =>
                have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
                (dif_neg hj0).trans (congrArg t.1 (dif_neg hj0).symm))).trans t.2.2))⟩⟩
  continuous_toFun :=
    have hidx : ∀ (j : Fin (d + 1)), j.1 ≠ 0 → j.1 - 1 < d - 1 + 1 := fun j hj =>
      lt_of_lt_of_eq
        (Nat.sub_lt_right_of_lt_add (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj)) j.2)
        (Nat.sub_add_cancel hd).symm
    Continuous.subtype_mk
      (continuous_pi fun j : Fin (d + 1) =>
        dite (j.1 = 0)
          (fun h0 => continuous_const.congr fun _ : StdSimplex (d - 1) => (dif_pos h0).symm)
          fun h0 =>
            (((continuous_apply (⟨j.1 - 1, hidx j h0⟩ : Fin (d - 1 + 1))).comp
              (continuous_subtype_val : Continuous fun t : StdSimplex (d - 1) => t.1)).congr
              fun t : StdSimplex (d - 1) =>
                (dif_neg (c := j.1 = 0) h0 :
                  (if hj : j.1 = 0 then (0 : ℝ) else t.1 ⟨j.1 - 1, hidx j hj⟩) =
                    t.1 ⟨j.1 - 1, hidx j h0⟩).symm))
      _

/-- Untwisted singular `k`-cochains on `X` with coefficients in an abelian group `A`. -/
abbrev SingularCochain (X : Type*) [TopologicalSpace X] (k : ℕ)
    (A : Type*) [AddCommGroup A] : Type _ :=
  C(StdSimplex k, X) → A

/-- The singular coboundary homomorphism `δ^k : C^k(X, A) → C^{k+1}(X, A)`. -/
def singularCoboundary (X : Type*) [TopologicalSpace X] (k : ℕ)
    (A : Type*) [AddCommGroup A] :
    SingularCochain X k A →+ SingularCochain X (k + 1) A where
  toFun c σ := ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c (σ.comp (simplexFace i))
  map_zero' := funext fun _ => Finset.sum_eq_zero fun _ _ => smul_zero _
  map_add' c₁ c₂ := funext fun σ =>
    (Finset.sum_congr rfl fun i : Fin (k + 2) => fun _ =>
      smul_add ((-1 : ℤ) ^ (i : ℕ)) (c₁ (σ.comp (simplexFace i)))
        (c₂ (σ.comp (simplexFace i)))).trans
      Finset.sum_add_distrib

/-- Singular `k`-cocycles `Z^k(X, A) = ker δ^k`. -/
def SingularCocycle (X : Type*) [TopologicalSpace X] (k : ℕ)
    (A : Type*) [AddCommGroup A] : AddSubgroup (SingularCochain X k A) :=
  (singularCoboundary X k A).ker

/-- Singular `k`-coboundaries `B^k(X, A) = im δ^{k-1}` (and `0` for `k = 0`). -/
def SingularCoboundary (X : Type*) [TopologicalSpace X] :
    (k : ℕ) → (A : Type*) → [AddCommGroup A] → AddSubgroup (SingularCochain X k A)
  | 0, _, _ => ⊥
  | m + 1, A, _ => (singularCoboundary X m A).range

/-- Untwisted singular cohomology `H^k(X, A) = Z^k(X, A) / B^k(X, A)`. -/
def SingularCohomology (X : Type*) [TopologicalSpace X] (k : ℕ)
    (A : Type*) [AddCommGroup A] : Type _ :=
  ↥(SingularCocycle X k A) ⧸
    (SingularCoboundary X k A).comap (SingularCocycle X k A).subtype

instance instAddCommGroupSingularCohomology (X : Type*) [TopologicalSpace X] (k : ℕ)
    (A : Type*) [AddCommGroup A] : AddCommGroup (SingularCohomology X k A) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The cohomology class `[u] ∈ H^k(X, A)` of a singular `k`-cocycle `u`. -/
def singularClass {X : Type*} [TopologicalSpace X] {k : ℕ} {A : Type*} [AddCommGroup A] :
    ↥(SingularCocycle X k A) →+ SingularCohomology X k A :=
  QuotientAddGroup.mk' _

/-- The inclusion `ℤ_2 → ℤ_{2^{n+1}}` (multiplication by `2^n`) in the coefficient extension
`0 → ℤ_2 → ℤ_{2^{n+1}} → ℤ_{2^n} → 0`. -/
def bocksteinInc (n : ℕ) : ZMod 2 →+ ZMod (2 ^ (n + 1)) :=
  have htwo : (2 : ℕ) • ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 :=
    (nsmul_eq_mul 2 ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).trans
      ((Nat.cast_mul (α := ZMod (2 ^ (n + 1))) 2 (2 ^ n)).symm.trans
        ((congrArg (Nat.cast (R := ZMod (2 ^ (n + 1)))) (@Nat.pow_succ' 2 n).symm).trans
          (ZMod.natCast_self (2 ^ (n + 1)))))
  ZMod.lift 2 ⟨zmultiplesHom (ZMod (2 ^ (n + 1))) ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))),
    (natCast_zsmul ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) 2).trans htwo⟩

/-- The projection `ℤ_{2^{n+1}} → ℤ_{2^n}` (reduction modulo `2^n`) in the coefficient extension
`0 → ℤ_2 → ℤ_{2^{n+1}} → ℤ_{2^n} → 0`. -/
def bocksteinProj (n : ℕ) : ZMod (2 ^ (n + 1)) →+ ZMod (2 ^ n) :=
  (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))).toAddMonoidHom

/-- The Bockstein connecting homomorphism `β_{(2, 2^n)} : H^k(X, ℤ_{2^n}) → H^{k+1}(X, ℤ_2)`
associated to `0 → ℤ_2 → ℤ_{2^{n+1}} → ℤ_{2^n} → 0`: `IsBockstein X n h x y` holds iff `x = [u]`
lifts to a cochain `uLift ∈ C^k(X, ℤ_{2^{n+1}})` whose coboundary is `2^n · b` with `y = [b]`. -/
def IsBockstein (X : Type*) [TopologicalSpace X] (n : ℕ) {k m : ℕ} (h : k + 1 = m)
    (x : SingularCohomology X k (ZMod (2 ^ n)))
    (y : SingularCohomology X m (ZMod 2)) : Prop :=
  ∃ (u : SingularCocycle X k (ZMod (2 ^ n)))
    (uLift : SingularCochain X k (ZMod (2 ^ (n + 1))))
    (b : SingularCocycle X m (ZMod 2)),
    singularClass u = x ∧
    singularClass b = y ∧
    (∀ σ, bocksteinProj n (uLift σ) = u.1 σ) ∧
    (∀ σ : C(StdSimplex (k + 1), X),
      singularCoboundary X k (ZMod (2 ^ (n + 1))) uLift σ =
        bocksteinInc n (b.1 (σ.comp ⟨Equiv.cast (congrArg StdSimplex h.symm),
          h ▸ continuous_id⟩)))

/-- A space over `X` equipped with a continuous fiber-preserving involution `inv`
(a `2`-sheeted orientation double cover defining the local system `ℤ_{w_1}`). -/
structure DoubleCover (X : Type) [TopologicalSpace X] where
  Total : Type
  topTotal : TopologicalSpace Total
  proj : @ContinuousMap Total X topTotal _
  inv : @ContinuousMap Total Total topTotal topTotal
  proj_inv : ∀ e, proj (inv e) = proj e
  inv_inv : ∀ e, inv (inv e) = e

instance instTopologicalSpaceDoubleCoverTotal {X : Type} [TopologicalSpace X]
    (P : DoubleCover X) : TopologicalSpace P.Total :=
  P.topTotal

/-- `IsTwoSheetedCover P` records that `P` is a genuine `2`-sheeted covering map over `X` with
fixed-point-free deck involution acting transitively on every fiber. -/
def IsTwoSheetedCover {X : Type} [TopologicalSpace X] (P : DoubleCover X) : Prop :=
  IsCoveringMap P.proj ∧
    Function.Surjective P.proj ∧
    (∀ e, P.inv e ≠ e) ∧
    (∀ e₁ e₂, P.proj e₁ = P.proj e₂ → e₂ = e₁ ∨ e₂ = P.inv e₁)

/-- A morphism of double covers inducing pullback on `w_1`-twisted cohomology. -/
structure CoverMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : DoubleCover X) (Q : DoubleCover Y) where
  base : C(X, Y)
  total : C(P.Total, Q.Total)
  proj_comp : ∀ e, Q.proj (total e) = base (P.proj e)
  inv_comp : ∀ e, total (P.inv e) = Q.inv (total e)

/-- Twisted singular `k`-cochains `C^k(X, A_P)` with coefficients in the local system `A_P`
where the deck involution of `P` acts by `-1`. -/
def TwistedCochain {X : Type} [TopologicalSpace X] (P : DoubleCover X) (k : ℕ)
    (A : Type*) [AddCommGroup A] : AddSubgroup (C(StdSimplex k, P.Total) → A) where
  carrier := { c | ∀ σ, c (P.inv.comp σ) = -c σ }
  zero_mem' _ := neg_zero.symm
  add_mem' {c₁ c₂} h₁ h₂ σ :=
    (congrArg₂ (· + ·) (h₁ σ) (h₂ σ)).trans (neg_add (c₁ σ) (c₂ σ)).symm
  neg_mem' {_} h σ := congrArg Neg.neg (h σ)

/-- The twisted singular coboundary `δ^k : C^k(X, A_P) → C^{k+1}(X, A_P)`. -/
def twistedCoboundary {X : Type} [TopologicalSpace X] (P : DoubleCover X) (k : ℕ)
    (A : Type*) [AddCommGroup A] :
    ↥(TwistedCochain P k A) →+ ↥(TwistedCochain P (k + 1) A) where
  toFun c :=
    ⟨fun σ => ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c.1 (σ.comp (simplexFace i)),
      fun σ =>
        (Finset.sum_congr rfl fun (i : Fin (k + 2)) _ =>
          (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (c.2 (σ.comp (simplexFace i)))).trans
            (smul_neg ((-1 : ℤ) ^ (i : ℕ)) (c.1 (σ.comp (simplexFace i))))).trans
          (Finset.sum_neg_distrib
            (f := fun i : Fin (k + 2) => (-1 : ℤ) ^ (i : ℕ) • c.1 (σ.comp (simplexFace i))))⟩
  map_zero' := Subtype.ext (funext fun _ =>
    Finset.sum_eq_zero (s := Finset.univ) fun (i : Fin (k + 2)) _ =>
      smul_zero ((-1 : ℤ) ^ (i : ℕ)))
  map_add' c₁ c₂ := Subtype.ext (funext fun σ =>
    (Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : Fin (k + 2)) _ =>
      smul_add ((-1 : ℤ) ^ (i : ℕ)) (c₁.1 (σ.comp (simplexFace i)))
        (c₂.1 (σ.comp (simplexFace i)))).trans
      (Finset.sum_add_distrib (s := Finset.univ)
        (f := fun i : Fin (k + 2) => (-1 : ℤ) ^ (i : ℕ) • c₁.1 (σ.comp (simplexFace i)))
        (g := fun i : Fin (k + 2) => (-1 : ℤ) ^ (i : ℕ) • c₂.1 (σ.comp (simplexFace i)))))

/-- Twisted singular `k`-cocycles `Z^k(X, A_P) = ker δ^k`. -/
def TwistedCocycle {X : Type} [TopologicalSpace X] (P : DoubleCover X) (k : ℕ)
    (A : Type*) [AddCommGroup A] : AddSubgroup ↥(TwistedCochain P k A) :=
  (twistedCoboundary P k A).ker

/-- Twisted singular `k`-coboundaries `B^k(X, A_P) = im δ^{k-1}` (and `0` for `k = 0`). -/
def TwistedCoboundary {X : Type} [TopologicalSpace X] (P : DoubleCover X) :
    (k : ℕ) → (A : Type*) → [AddCommGroup A] → AddSubgroup ↥(TwistedCochain P k A)
  | 0, _, _ => ⊥
  | m + 1, A, _ => (twistedCoboundary P m A).range

/-- Twisted singular cohomology `H^k(X, A_P) = Z^k(X, A_P) / B^k(X, A_P)`. -/
def TwistedCohomology {X : Type} [TopologicalSpace X] (P : DoubleCover X) (k : ℕ)
    (A : Type*) [AddCommGroup A] : Type _ :=
  ↥(TwistedCocycle P k A) ⧸
    (TwistedCoboundary P k A).comap (TwistedCocycle P k A).subtype

instance instAddCommGroupTwistedCohomology {X : Type} [TopologicalSpace X] (P : DoubleCover X)
    (k : ℕ) (A : Type*) [AddCommGroup A] : AddCommGroup (TwistedCohomology P k A) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The cohomology class `[u] ∈ H^k(X, A_P)` of a twisted singular `k`-cocycle `u`. -/
def twistedClass {X : Type} [TopologicalSpace X] {P : DoubleCover X} {k : ℕ}
    {A : Type*} [AddCommGroup A] :
    ↥(TwistedCocycle P k A) →+ TwistedCohomology P k A :=
  QuotientAddGroup.mk' _

/-- Pullback on twisted cochains along a morphism `F : P → Q` of double covers. -/
def CoverMap.pullbackCochain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : DoubleCover X} {Q : DoubleCover Y} (F : CoverMap P Q) (k : ℕ)
    (A : Type*) [AddCommGroup A] :
    ↥(TwistedCochain Q k A) →+ ↥(TwistedCochain P k A) where
  toFun c :=
    ⟨fun σ => c.1 (F.total.comp σ),
      fun σ =>
        (congrArg c.1 (ContinuousMap.ext fun t => F.inv_comp (σ t))).trans
          (c.2 (F.total.comp σ))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pullback `F* : H^k(Y, A_Q) → H^k(X, A_P)` on twisted singular cohomology. -/
def CoverMap.pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : DoubleCover X} {Q : DoubleCover Y} (F : CoverMap P Q) (k : ℕ)
    (A : Type*) [AddCommGroup A] :
    TwistedCohomology Q k A →+ TwistedCohomology P k A :=
  have hcomm : ∀ (r : ℕ) (c : ↥(TwistedCochain Q r A)),
      twistedCoboundary P r A (F.pullbackCochain r A c) =
        F.pullbackCochain (r + 1) A (twistedCoboundary Q r A c) :=
    fun r c => Subtype.ext (funext fun σ =>
      show (∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • c.1 (F.total.comp (σ.comp (simplexFace i)))) =
          ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • c.1 ((F.total.comp σ).comp (simplexFace i)) from
        rfl)
  let cocycleMap : ∀ r : ℕ, ↥(TwistedCocycle Q r A) →+ ↥(TwistedCocycle P r A) := fun r =>
    { toFun := fun c =>
        ⟨F.pullbackCochain r A c.1,
          (hcomm r c.1).trans
            ((congrArg (F.pullbackCochain (r + 1) A) c.2).trans (map_zero _))⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  match k with
  | 0 =>
    QuotientAddGroup.map _ _ (cocycleMap 0) fun c hc =>
      show cocycleMap 0 c ∈ (TwistedCoboundary P 0 A).comap (TwistedCocycle P 0 A).subtype from
        (show c = 0 from Subtype.ext (AddSubgroup.mem_bot.1 hc)) ▸
          (map_zero (cocycleMap 0)).symm ▸ AddSubgroup.zero_mem _
  | m + 1 =>
    QuotientAddGroup.map _ _ (cocycleMap (m + 1)) fun _ ⟨b, hb⟩ =>
      ⟨F.pullbackCochain m A b, (hcomm m b).trans (congrArg _ hb)⟩

/-- The Alexander-Whitney twisted cup product `∪ : C^1(X, ℤ_P) × C^{d-1}(X, A) → C^d(X, A_P)`. -/
def twistedCupCochain {X : Type} [TopologicalSpace X] (P : DoubleCover X) {d : ℕ} (hd : 1 ≤ d)
    {A : Type*} [AddCommGroup A] (u : ↥(TwistedCochain P 1 ℤ))
    (v : SingularCochain X (d - 1) A) : ↥(TwistedCochain P d A) :=
  ⟨fun σ =>
    u.1 (σ.comp (simplexFrontOne hd)) • v (P.proj.comp (σ.comp (simplexBackSubOne hd))),
    fun σ =>
      have hproj :
          P.proj.comp ((P.inv.comp σ).comp (simplexBackSubOne hd)) =
            P.proj.comp (σ.comp (simplexBackSubOne hd)) :=
        ContinuousMap.ext fun t => P.proj_inv (σ (simplexBackSubOne hd t))
      (congrArg₂ (· • ·) (u.2 (σ.comp (simplexFrontOne hd))) (congrArg v hproj)).trans
        (neg_smul _ _)⟩

/-- `IsTwistedCup P hd α x z` holds when `z = α ∪ x ∈ H^d(X, A_P)` is the twisted cup product
of `α ∈ H^1(X, ℤ_P)` and `x ∈ H^{d-1}(X, A)`. -/
def IsTwistedCup {X : Type} [TopologicalSpace X] (P : DoubleCover X) {d : ℕ} (hd : 1 ≤ d)
    {A : Type*} [AddCommGroup A] (α : TwistedCohomology P 1 ℤ)
    (x : SingularCohomology X (d - 1) A) (z : TwistedCohomology P d A) : Prop :=
  ∃ (u : TwistedCocycle P 1 ℤ) (v : SingularCocycle X (d - 1) A)
    (w : TwistedCocycle P d A),
    twistedClass u = α ∧
    singularClass v = x ∧
    twistedClass w = z ∧
    w.1 = twistedCupCochain P hd u.1 v.1

/-- The `w_1`-equivariant coefficient embedding `ℤ_2 → (ℤ_{2^n})_{w_1}` given by multiplication
by `2^{n-1}` (for `1 ≤ n`), since `-2^{n-1} = 2^{n-1}` in `ℤ_{2^n}`. -/
def twoPowSubOneHom {n : ℕ} (hn : 1 ≤ n) : ZMod 2 →+ ZMod (2 ^ n) :=
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n :=
    (@Nat.pow_succ' 2 (n - 1)).symm.trans (congrArg (2 ^ ·) (Nat.sub_add_cancel hn))
  have htwo : (2 : ℕ) • ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) = 0 :=
    (nsmul_eq_mul 2 ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))).trans
      ((Nat.cast_mul (α := ZMod (2 ^ n)) 2 (2 ^ (n - 1))).symm.trans
        ((congrArg (Nat.cast (R := ZMod (2 ^ n))) hpow).trans (ZMod.natCast_self (2 ^ n))))
  ZMod.lift 2 ⟨zmultiplesHom (ZMod (2 ^ n)) ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)),
    (natCast_zsmul ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) 2).trans htwo⟩

/-- Cochain map `C^k(X, ℤ_2) → C^k(X, (ℤ_{2^n})_{w_1})` induced by multiplication by `2^{n-1}`. -/
def twoPowMulCochain {X : Type} [TopologicalSpace X] (P : DoubleCover X) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : SingularCochain X k (ZMod 2) →+ ↥(TwistedCochain P k (ZMod (2 ^ n))) where
  toFun c :=
    ⟨fun σ => twoPowSubOneHom hn (c (P.proj.comp σ)),
      fun σ =>
        have hproj : P.proj.comp (P.inv.comp σ) = P.proj.comp σ :=
          ContinuousMap.ext fun t => P.proj_inv (σ t)
        have htwo : ∀ a : ZMod 2, -twoPowSubOneHom hn a = twoPowSubOneHom hn a := fun a =>
          neg_eq_iff_add_eq_zero.2
            ((map_add (twoPowSubOneHom hn) a a).symm.trans
              ((congrArg (twoPowSubOneHom hn)
                ((two_nsmul a).symm.trans
                  ((nsmul_eq_mul 2 a).trans
                    ((congrArg (· * a) (ZMod.natCast_self 2)).trans (zero_mul a))))).trans
                (map_zero _)))
        (congrArg (fun τ => twoPowSubOneHom hn (c τ)) hproj).trans
          (htwo (c (P.proj.comp σ))).symm⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (twoPowSubOneHom hn) _ _)

/-- The induced homomorphism `2^{n-1} · (−) : H^k(X, ℤ_2) → H^k(X, (ℤ_{2^n})_{w_1})`, whose
inverse on `2`-torsion defines `(1 / 2^{n-1})`. -/
def twoPowMulMap {X : Type} [TopologicalSpace X] (P : DoubleCover X) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : SingularCohomology X k (ZMod 2) →+ TwistedCohomology P k (ZMod (2 ^ n)) :=
  let φ := twoPowSubOneHom hn
  have hcomm : ∀ (r : ℕ) (c : SingularCochain X r (ZMod 2)),
      twistedCoboundary P r (ZMod (2 ^ n)) (twoPowMulCochain P hn r c) =
        twoPowMulCochain P hn (r + 1) (singularCoboundary X r (ZMod 2) c) :=
    fun r c => Subtype.ext (funext fun σ =>
      show (∑ i : Fin (r + 2),
            (-1 : ℤ) ^ (i : ℕ) • φ (c (P.proj.comp (σ.comp (simplexFace i))))) =
          φ (∑ i : Fin (r + 2),
            (-1 : ℤ) ^ (i : ℕ) • c ((P.proj.comp σ).comp (simplexFace i))) from
        (Finset.sum_congr rfl fun (i : Fin (r + 2)) _ =>
          (map_zsmul φ ((-1 : ℤ) ^ (i : ℕ))
            (c ((P.proj.comp σ).comp (simplexFace i)))).symm).trans
          (map_sum φ
            (fun i : Fin (r + 2) =>
              (-1 : ℤ) ^ (i : ℕ) • c ((P.proj.comp σ).comp (simplexFace i)))
            Finset.univ).symm)
  let cocycleMap : ∀ r : ℕ,
      ↥(SingularCocycle X r (ZMod 2)) →+ ↥(TwistedCocycle P r (ZMod (2 ^ n))) := fun r =>
    { toFun := fun c =>
        ⟨twoPowMulCochain P hn r c.1,
          (hcomm r c.1).trans
            ((congrArg (twoPowMulCochain P hn (r + 1)) c.2).trans (map_zero _))⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c₁ c₂ => Subtype.ext (map_add (twoPowMulCochain P hn r) c₁.1 c₂.1) }
  match k with
  | 0 =>
    QuotientAddGroup.map _ _ (cocycleMap 0) fun c hc =>
      show cocycleMap 0 c ∈
          (TwistedCoboundary P 0 (ZMod (2 ^ n))).comap
            (TwistedCocycle P 0 (ZMod (2 ^ n))).subtype from
        (show c = 0 from Subtype.ext (AddSubgroup.mem_bot.1 hc)) ▸
          (map_zero (cocycleMap 0)).symm ▸ AddSubgroup.zero_mem _
  | m + 1 =>
    QuotientAddGroup.map _ _ (cocycleMap (m + 1)) fun _ ⟨b, hb⟩ =>
      ⟨twoPowMulCochain P hn m b, (hcomm m b).trans (congrArg _ hb)⟩

/-- The ambient separable infinite-dimensional real Hilbert space `ℝ^∞ = ℓ²(ℕ, ℝ)`. -/
abbrev RealHilbert : Type := lp (fun _ : ℕ => ℝ) 2

/-- The contractible Stiefel space `EO(d) = V_d(ℝ^∞)` of orthonormal `d`-frames in `ℓ²(ℕ, ℝ)`. -/
def Stiefel (d : ℕ) : Type := { v : Fin d → RealHilbert // Orthonormal ℝ v }

instance instTopologicalSpaceStiefel (d : ℕ) : TopologicalSpace (Stiefel d) :=
  instTopologicalSpaceSubtype

/-- The `d`-dimensional subspace of `ℝ^∞` spanned by an orthonormal `d`-frame. -/
def frameSpan {d : ℕ} (v : Stiefel d) : Submodule ℝ RealHilbert :=
  Submodule.span ℝ (Set.range v.1)

/-- The `O(d)`-equivalence relation on `EO(d)`: two frames span the same unoriented `d`-plane. -/
def boSetoid (d : ℕ) : Setoid (Stiefel d) where
  r v w := frameSpan v = frameSpan w
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The `SO(d)`-equivalence relation on `EO(d)`: two frames span the same oriented `d`-plane. -/
def bsoSetoid (d : ℕ) : Setoid (Stiefel d) where
  r v w :=
    ∃ A : Matrix (Fin d) (Fin d) ℝ, 0 < A.det ∧ ∀ i, w.1 i = ∑ j, A i j • v.1 j
  iseqv :=
    ⟨fun v =>
      ⟨1, (Matrix.det_one (n := Fin d) (R := ℝ)).symm ▸ zero_lt_one, fun i =>
        ((Finset.sum_eq_single i
          (fun j _ hji =>
            (congrArg (· • v.1 j) (Matrix.one_apply_ne (α := ℝ) hji.symm)).trans (zero_smul _ _))
          (fun hi => False.elim (hi (Finset.mem_univ i)))).trans
          ((congrArg (· • v.1 i) (Matrix.one_apply_eq (α := ℝ) i)).trans (one_smul _ _))).symm⟩,
      fun {v w} ⟨A, hdet, hA⟩ =>
        have horth : A * A.transpose = 1 := Matrix.ext fun i k =>
          have h1 : @inner ℝ RealHilbert _ (w.1 i) (w.1 k) = if i = k then (1 : ℝ) else 0 :=
            dite (i = k)
              (fun hik => hik ▸
                ((real_inner_self_eq_norm_sq (w.1 i)).trans
                  ((congrArg (· ^ 2) (w.2.1 i)).trans ((one_pow 2).trans (if_pos rfl).symm))))
              (fun hik => (w.2.2 hik).trans (if_neg hik).symm)
          have h2 : @inner ℝ RealHilbert _ (w.1 i) (w.1 k) = (A * A.transpose) i k :=
            (congrArg₂ (inner ℝ) (hA i) (hA k)).trans
              ((sum_inner Finset.univ (fun j => A i j • v.1 j) _).trans
                (Finset.sum_congr rfl fun j _ =>
                  (real_inner_smul_left (v.1 j) _ (A i j)).trans
                    (congrArg (A i j * ·)
                      ((inner_sum Finset.univ (fun l => A k l • v.1 l) (v.1 j)).trans
                        ((Finset.sum_eq_single j
                          (fun l _ hlj =>
                            (real_inner_smul_right (v.1 j) (v.1 l) (A k l)).trans
                              ((congrArg (A k l * ·) (v.2.2 hlj.symm)).trans (mul_zero _)))
                          (fun hj => False.elim (hj (Finset.mem_univ j)))).trans
                          ((real_inner_smul_right (v.1 j) (v.1 j) (A k j)).trans
                            ((congrArg (A k j * ·)
                              ((real_inner_self_eq_norm_sq (v.1 j)).trans
                                ((congrArg (· ^ 2) (v.2.1 j)).trans (one_pow 2)))).trans
                              (mul_one _))))))))
          h2.symm.trans (h1.trans (Matrix.one_apply (α := ℝ) (i := i) (j := k)).symm)
        have htr : A.transpose * A = 1 := mul_eq_one_comm.1 horth
        ⟨A.transpose, (Matrix.det_transpose A).symm ▸ hdet, fun j =>
          ((Finset.sum_congr rfl fun i _ =>
            (congrArg (A.transpose j i • ·) (hA i)).trans
              ((Finset.smul_sum (r := A.transpose j i)).trans
                (Finset.sum_congr rfl fun l _ =>
                  smul_smul (A.transpose j i) (A i l) (v.1 l)))).trans
            (Finset.sum_comm.trans
              ((Finset.sum_congr rfl fun l _ =>
                (Finset.sum_smul (s := Finset.univ)
                  (f := fun i => A.transpose j i * A i l) (x := v.1 l)).symm.trans
                  (congrArg (· • v.1 l)
                    (show (∑ i : Fin d, A.transpose j i * A i l) =
                        (1 : Matrix (Fin d) (Fin d) ℝ) j l from
                      congrFun (congrFun htr j) l))).trans
                ((Finset.sum_eq_single j
                  (fun l _ hlj =>
                    (congrArg (· • v.1 l) (Matrix.one_apply_ne (α := ℝ) hlj.symm)).trans
                      (zero_smul _ _))
                  (fun hj => False.elim (hj (Finset.mem_univ j)))).trans
                  ((congrArg (· • v.1 j) (Matrix.one_apply_eq (α := ℝ) j)).trans
                    (one_smul _ _)))))).symm⟩,
      fun {u _ _} ⟨A, hA, hAv⟩ ⟨B, hB, hBw⟩ =>
        ⟨B * A, (Matrix.det_mul B A).symm ▸ mul_pos hB hA, fun i =>
          (hBw i).trans
            ((Finset.sum_congr rfl fun j _ =>
              (congrArg (B i j • ·) (hAv j)).trans
                ((Finset.smul_sum (r := B i j)).trans
                  (Finset.sum_congr rfl fun l _ => smul_smul (B i j) (A j l) (u.1 l)))).trans
              (Finset.sum_comm.trans
                (Finset.sum_congr rfl fun l _ =>
                  (Finset.sum_smul (f := fun j => B i j * A j l) (x := u.1 l)).symm)))⟩⟩

/-- The classifying space `BO(d) = Gr_d(ℝ^∞) = EO(d) / O(d)` of rank-`d` real vector bundles. -/
def BO (d : ℕ) : Type := Quotient (boSetoid d)

instance instTopologicalSpaceBO (d : ℕ) : TopologicalSpace (BO d) :=
  instTopologicalSpaceQuotient

/-- The classifying space `BSO(d) = Gr̃_d(ℝ^∞) = EO(d) / SO(d)` (orientation double cover of
`BO(d)`). -/
def BSO (d : ℕ) : Type := Quotient (bsoSetoid d)

instance instTopologicalSpaceBSO (d : ℕ) : TopologicalSpace (BSO d) :=
  instTopologicalSpaceQuotient

/-- The tautological rank-`d` subspace `γ^d_W ⊆ ℝ^∞` over `W ∈ BO(d)`. -/
def boTautologicalSubspace {d : ℕ} (W : BO d) : Submodule ℝ RealHilbert :=
  Quotient.liftOn W frameSpan fun _ _ h => h

/-- Orientation reversal on `EO(d)` (for `1 ≤ d`), negating the first frame vector. -/
def stiefelFlip {d : ℕ} (hd : 1 ≤ d) (v : Stiefel d) : Stiefel d :=
  let i0 : Fin d := ⟨0, hd⟩
  let g : Fin d → RealHilbert := fun i => if i = i0 then -v.1 i else v.1 i
  ⟨g,
    ⟨fun i =>
      dite (i = i0)
        (fun hi => (congrArg norm (if_pos hi)).trans ((norm_neg (v.1 i)).trans (v.2.1 i)))
        (fun hi => (congrArg norm (if_neg hi)).trans (v.2.1 i)),
      fun {i j} hij =>
        dite (i = i0)
          (fun hi =>
            have hj : j ≠ i0 := fun h => hij (hi.trans h.symm)
            (congrArg₂ (inner ℝ) (if_pos hi) (if_neg hj)).trans
              ((inner_neg_left (v.1 i) (v.1 j)).trans
                ((congrArg Neg.neg (v.2.2 hij)).trans neg_zero)))
          (fun hi =>
            dite (j = i0)
              (fun hj =>
                (congrArg₂ (inner ℝ) (if_neg hi) (if_pos hj)).trans
                  ((inner_neg_right (v.1 i) (v.1 j)).trans
                    ((congrArg Neg.neg (v.2.2 hij)).trans neg_zero)))
              (fun hj => (congrArg₂ (inner ℝ) (if_neg hi) (if_neg hj)).trans (v.2.2 hij)))⟩⟩

/-- The orientation double cover `BSO(d) → BO(d)` defining `ℤ_{w_1}` on `BO(d)` (for `1 ≤ d`). -/
def boOrientCover {d : ℕ} (hd : 1 ≤ d) : DoubleCover (BO d) :=
  let i0 : Fin d := ⟨0, hd⟩
  let sgn : Fin d → ℝ := fun i => if i = i0 then (-1 : ℝ) else 1
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal sgn
  have hflip : ∀ (u : Stiefel d) (i : Fin d), (stiefelFlip hd u).1 i = sgn i • u.1 i :=
    fun u i =>
      dite (i = i0)
        (fun hi =>
          (if_pos hi).trans
            ((neg_one_smul ℝ (u.1 i)).symm.trans (congrArg (· • u.1 i) (if_pos hi).symm)))
        (fun hi =>
          (if_neg hi).trans
            ((one_smul ℝ (u.1 i)).symm.trans (congrArg (· • u.1 i) (if_neg hi).symm)))
  have hSsq : ∀ i : Fin d, sgn i * sgn i = 1 := fun i =>
    dite (i = i0)
      (fun hi =>
        (congrArg (fun r => r * r) (if_pos hi)).trans ((neg_mul_neg (1 : ℝ) 1).trans (mul_one 1)))
      (fun hi => (congrArg (fun r => r * r) (if_neg hi)).trans (mul_one 1))
  have hdetS : S.det * S.det = 1 :=
    (Matrix.det_mul S S).symm.trans
      ((congrArg Matrix.det
        ((Matrix.diagonal_mul_diagonal sgn sgn).trans
          ((congrArg Matrix.diagonal (funext hSsq)).trans
            (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin d => (1 : ℝ)) = 1)))).trans
        Matrix.det_one)
  have hprojRel : ∀ v w : Stiefel d, (bsoSetoid d).r v w → (boSetoid d).r v w := fun v w h =>
    have hsym : (bsoSetoid d).r w v := (bsoSetoid d).iseqv.symm h
    match h, hsym with
    | ⟨_, _, hA⟩, ⟨_, _, hB⟩ =>
      le_antisymm
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
          (hB i).symm ▸ Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
          (hA i).symm ▸ Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  have hinvRel :
      ∀ v w : Stiefel d,
        (bsoSetoid d).r v w → (bsoSetoid d).r (stiefelFlip hd v) (stiefelFlip hd w) :=
    fun v w ⟨A, hdet, hA⟩ =>
      ⟨S * A * S,
        ((Matrix.det_mul (S * A) S).trans
          ((congrArg (· * S.det) (Matrix.det_mul S A)).trans
            ((mul_right_comm S.det A.det S.det).trans
              ((congrArg (· * A.det) hdetS).trans (one_mul A.det))))).symm ▸ hdet,
        fun i =>
          (hflip w i).trans
            ((congrArg (sgn i • ·) (hA i)).trans
              ((Finset.smul_sum (r := sgn i)).trans
                (Finset.sum_congr rfl fun j _ =>
                  (smul_smul (sgn i) (A i j) (v.1 j)).trans
                    ((congrArg ((sgn i * A i j) • ·)
                      (((one_smul ℝ (v.1 j)).symm.trans
                        ((congrArg (· • v.1 j) (hSsq j).symm).trans
                          (mul_smul (sgn j) (sgn j) (v.1 j)))).trans
                        (congrArg (sgn j • ·) (hflip v j).symm))).trans
                      ((smul_smul (sgn i * A i j) (sgn j) ((stiefelFlip hd v).1 j)).trans
                        (congrArg (· • (stiefelFlip hd v).1 j)
                          (show sgn i * A i j * sgn j = (S * A * S) i j from
                            ((congrArg (· * sgn j) (Matrix.diagonal_mul sgn A i j)).symm.trans
                              (Matrix.mul_diagonal sgn (S * A) i j).symm))))))))⟩
  have hflipCont : Continuous (stiefelFlip hd) :=
    Continuous.subtype_mk
      (continuous_pi fun i : Fin d =>
        dite (i = i0)
          (fun hi =>
            (((continuous_apply i).comp
              (continuous_subtype_val : Continuous fun v : Stiefel d => v.1)).neg).congr
              fun v : Stiefel d => (if_pos hi : (stiefelFlip hd v).1 i = -v.1 i).symm)
          (fun hi =>
            ((continuous_apply i).comp
              (continuous_subtype_val : Continuous fun v : Stiefel d => v.1)).congr
              fun v : Stiefel d => (if_neg hi : (stiefelFlip hd v).1 i = v.1 i).symm))
      _
  { Total := BSO d
    topTotal := instTopologicalSpaceBSO d
    proj :=
      ⟨Quotient.lift (fun v : Stiefel d => (Quotient.mk (boSetoid d) v : BO d))
          fun v w h => Quotient.sound (hprojRel v w h),
        (continuous_coinduced_rng :
          Continuous fun v : Stiefel d => (Quotient.mk (boSetoid d) v : BO d)).quotient_lift _⟩
    inv :=
      ⟨Quotient.lift
          (fun v : Stiefel d => (Quotient.mk (bsoSetoid d) (stiefelFlip hd v) : BSO d))
          fun v w h => Quotient.sound (hinvRel v w h),
        ((continuous_coinduced_rng :
          Continuous fun v : Stiefel d => (Quotient.mk (bsoSetoid d) v : BSO d)).comp
          hflipCont).quotient_lift _⟩
    proj_inv := fun e =>
      Quotient.inductionOn e fun v =>
        Quotient.sound
          (le_antisymm
            (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
              (hflip v i).symm ▸
                Submodule.smul_mem _ (sgn i) (Submodule.subset_span ⟨i, rfl⟩)))
            (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
              have hv : v.1 i = sgn i • (stiefelFlip hd v).1 i :=
                ((congrArg (sgn i • ·) (hflip v i)).trans
                  ((smul_smul (sgn i) (sgn i) (v.1 i)).trans
                    ((congrArg (· • v.1 i) (hSsq i)).trans (one_smul ℝ (v.1 i))))).symm
              hv ▸ Submodule.smul_mem _ (sgn i) (Submodule.subset_span ⟨i, rfl⟩))))
    inv_inv := fun e =>
      Quotient.inductionOn e fun v =>
        congrArg (Quotient.mk (bsoSetoid d))
          (Subtype.ext (funext fun i =>
            (hflip (stiefelFlip hd v) i).trans
              ((congrArg (sgn i • ·) (hflip v i)).trans
                ((smul_smul (sgn i) (sgn i) (v.1 i)).trans
                  ((congrArg (· • v.1 i) (hSsq i)).trans (one_smul ℝ (v.1 i))))))) }

/-- Plücker coordinates of the exterior product `v_0 ∧ ⋯ ∧ v_{d-1}` on strictly increasing
`d`-tuples `s : Fin d → ℕ` (encoded injectively in `ℕ` by `s ↦ ∑ k, 2 ^ (s k)`), defining the
determinant line `det(span v) = ⋀^d (span v)` as a line in `ℝ^∞`. -/
def pluckerCoord {d : ℕ} (v : Fin d → RealHilbert) (m : ℕ) : ℝ :=
  open scoped Classical in
  if h : ∃ s : Fin d → ℕ, StrictMono s ∧ (∑ k : Fin d, 2 ^ (s k)) = m then
    (Matrix.of fun i j : Fin d => v i (Classical.choose h j)).det
  else 0

/-- `IsBDetCoverMap hd F` characterizes the determinant map `Bdet : BO(d) → BO(1)` together with
its orientation-cover lift `BSO(d) → BSO(1)`, sending each oriented `d`-plane `[v_0, …, v_{d-1}]`
to its oriented determinant line `[v_0 ∧ ⋯ ∧ v_{d-1}]`. -/
def IsBDetCoverMap {d : ℕ} (hd : 1 ≤ d)
    (F : CoverMap (boOrientCover hd) (boOrientCover (d := 1) le_rfl)) : Prop :=
  ∀ v : Stiefel d, ∃ u : Stiefel 1,
    F.total (Quotient.mk (bsoSetoid d) v) = Quotient.mk (bsoSetoid 1) u ∧
      ∀ m : ℕ, u.1 0 m = pluckerCoord v.1 m

/-- The positive-determinant equivalence relation on ordered linear frames of the tangent space
`T_x M` of a `d`-manifold `M`. -/
def tangentFrameSetoid (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) :
    Setoid (EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] TangentSpace (𝓡 d) x) where
  r e₁ e₂ :=
    0 < LinearMap.det
      ((e₁.symm.trans e₂).toLinearMap :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  iseqv :=
    ⟨fun e =>
      have hid :
          ((e.symm.trans e).toLinearMap :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id :=
        LinearMap.ext fun u => e.apply_symm_apply u
      lt_of_lt_of_eq zero_lt_one ((congrArg LinearMap.det hid).trans LinearMap.det_id).symm,
      fun {e₁ e₂} h =>
        let f₁₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (e₁.symm.trans e₂).toLinearMap
        let f₂₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (e₂.symm.trans e₁).toLinearMap
        have hcomp : f₁₂.comp f₂₁ = LinearMap.id :=
          LinearMap.ext fun u =>
            show e₂ (e₁.symm (e₁ (e₂.symm u))) = u from
              (congrArg e₂ (e₁.symm_apply_apply (e₂.symm u))).trans (e₂.apply_symm_apply u)
        have hprod : LinearMap.det f₁₂ * LinearMap.det f₂₁ = 1 :=
          (LinearMap.det_comp f₁₂ f₂₁).symm.trans
            ((congrArg LinearMap.det hcomp).trans LinearMap.det_id)
        pos_of_mul_pos_right (lt_of_lt_of_eq zero_lt_one hprod.symm) (le_of_lt h),
      fun {e₁ e₂ e₃} h₁₂ h₂₃ =>
        let f₁₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (e₁.symm.trans e₂).toLinearMap
        let f₂₃ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (e₂.symm.trans e₃).toLinearMap
        let f₁₃ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (e₁.symm.trans e₃).toLinearMap
        have hcomp : f₂₃.comp f₁₂ = f₁₃ :=
          LinearMap.ext fun u =>
            show e₃ (e₂.symm (e₂ (e₁.symm u))) = e₃ (e₁.symm u) from
              congrArg e₃ (e₂.symm_apply_apply (e₁.symm u))
        lt_of_lt_of_eq (mul_pos h₂₃ h₁₂)
          ((LinearMap.det_comp f₂₃ f₁₂).symm.trans (congrArg LinearMap.det hcomp))⟩

/-- The `2`-element set of orientations of the tangent space `T_x M`. -/
def TangentOrientation (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) : Type :=
  Quotient (tangentFrameSetoid d M x)

/-- Reflection across the first coordinate hyperplane in `ℝ^d` (for `1 ≤ d`). -/
def euclideanFlipLin {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u :=
    WithLp.toLp 2 fun i : Fin d => if i = ⟨0, hd⟩ then -u.ofLp i else u.ofLp i
  map_add' u v :=
    (WithLp.ofLp_injective 2) (funext fun i : Fin d =>
      show (if i = ⟨0, hd⟩ then -(u.ofLp i + v.ofLp i) else u.ofLp i + v.ofLp i) =
          (if i = ⟨0, hd⟩ then -u.ofLp i else u.ofLp i) +
            (if i = ⟨0, hd⟩ then -v.ofLp i else v.ofLp i) from
        dite (i = ⟨0, hd⟩)
          (fun hi =>
            (if_pos hi).trans
              ((neg_add (u.ofLp i) (v.ofLp i)).trans
                (congrArg₂ (· + ·) (if_pos hi).symm (if_pos hi).symm)))
          (fun hi =>
            (if_neg hi).trans (congrArg₂ (· + ·) (if_neg hi).symm (if_neg hi).symm)))
  map_smul' r u :=
    (WithLp.ofLp_injective 2) (funext fun i : Fin d =>
      show (if i = ⟨0, hd⟩ then -(r * u.ofLp i) else r * u.ofLp i) =
          r * (if i = ⟨0, hd⟩ then -u.ofLp i else u.ofLp i) from
        dite (i = ⟨0, hd⟩)
          (fun hi =>
            (if_pos hi).trans
              ((mul_neg r (u.ofLp i)).symm.trans (congrArg (r * ·) (if_pos hi).symm)))
          (fun hi => (if_neg hi).trans (congrArg (r * ·) (if_neg hi).symm)))

/-- Reflection across the first coordinate hyperplane as a linear automorphism of `ℝ^d`. -/
def euclideanFlip {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.ofInvolutive (euclideanFlipLin hd) fun u =>
    (WithLp.ofLp_injective 2) (funext fun i : Fin d =>
      let w : Fin d → ℝ := fun k => if k = ⟨0, hd⟩ then -u.ofLp k else u.ofLp k
      show (if i = ⟨0, hd⟩ then -w i else w i) = u.ofLp i from
        dite (i = ⟨0, hd⟩)
          (fun hi =>
            (if_pos hi).trans
              ((congrArg Neg.neg (if_pos hi : w i = -u.ofLp i)).trans (neg_neg (u.ofLp i))))
          (fun hi => (if_neg hi).trans (if_neg hi : w i = u.ofLp i)))

/-- Orientation reversal on `TangentOrientation d M x` (for `1 ≤ d`). -/
def tangentOrientFlip {d : ℕ} (hd : 1 ≤ d) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) :
    TangentOrientation d M x → TangentOrientation d M x :=
  let ρ := euclideanFlip hd
  Quotient.lift
    (fun e => Quotient.mk (tangentFrameSetoid d M x) (ρ.trans e))
    fun e₁ e₂ h =>
      Quotient.sound
        (let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
            (e₁.symm.trans e₂).toLinearMap
          let g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
            ((ρ.trans e₁).symm.trans (ρ.trans e₂)).toLinearMap
          have hcomp : g = f :=
            LinearMap.ext fun u =>
              show e₂ (ρ (ρ.symm (e₁.symm u))) = e₂ (e₁.symm u) from
                congrArg e₂ (ρ.apply_symm_apply (e₁.symm u))
          lt_of_lt_of_eq h (congrArg LinearMap.det hcomp).symm)

/-- The local tangent orientation over `(chartAt x₀).source` induced by the chart at `x₀`. -/
def chartTangentOrient (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (x₀ x : M) (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d)) x₀).baseSet) :
    TangentOrientation d M x :=
  Quotient.mk (tangentFrameSetoid d M x)
    (((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))
      x₀).continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv)

/-- The orientation double cover `M̃ → M` of a smooth `d`-manifold `M` (for `1 ≤ d`), defining the
orientation local system `ℤ_{w_1}` of `M`. -/
def tangentOrientCover {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] :
    DoubleCover M :=
  let E : Type := Σ x : M, TangentOrientation d M x
  let bset (x₀ : M) : Set M :=
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).baseSet
  let sec (b : Bool) (x₀ x : M) (hx : x ∈ bset x₀) : E :=
    match b with
    | false => ⟨x, chartTangentOrient d M x₀ x hx⟩
    | true => ⟨x, tangentOrientFlip hd x (chartTangentOrient d M x₀ x hx)⟩
  let pre (b : Bool) (x₀ : M) (U : Set E) : Set M :=
    { x : M | ∃ hx : x ∈ bset x₀, sec b x₀ x hx ∈ U }
  have hflipInv : ∀ (x : M) (o : TangentOrientation d M x),
      tangentOrientFlip hd x (tangentOrientFlip hd x o) = o :=
    fun x o => Quotient.inductionOn o fun e =>
      congrArg (Quotient.mk (tangentFrameSetoid d M x))
        (LinearEquiv.ext fun u =>
          show e (euclideanFlip hd (euclideanFlip hd u)) = e u from
            congrArg e ((euclideanFlip hd).symm_apply_apply u))
  let topE : TopologicalSpace E :=
    { IsOpen := fun U => ∀ (b : Bool) (x₀ : M), IsOpen (pre b x₀ U)
      isOpen_univ := fun b x₀ =>
        have heq : pre b x₀ Set.univ = bset x₀ :=
          Set.ext fun _ => ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, trivial⟩⟩
        heq.symm ▸
          (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).open_baseSet
      isOpen_inter := fun U V hU hV b x₀ =>
        have heq : pre b x₀ U ∩ pre b x₀ V = pre b x₀ (U ∩ V) :=
          Set.ext fun _ =>
            ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩,
              fun ⟨hx, h1, h2⟩ => ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩⟩
        heq ▸ (hU b x₀).inter (hV b x₀)
      isOpen_sUnion := fun S hS b x₀ =>
        have heq : (⋃ U ∈ S, pre b x₀ U) = pre b x₀ (⋃₀ S) :=
          Set.ext fun _ =>
            ⟨fun h =>
              let ⟨U, hUS, hx, hxU⟩ := Set.mem_iUnion₂.1 h
              ⟨hx, U, hUS, hxU⟩,
              fun ⟨hx, U, hUS, hxU⟩ => Set.mem_iUnion₂.2 ⟨U, hUS, hx, hxU⟩⟩
        heq ▸ isOpen_biUnion fun U hUS => hS U hUS b x₀ }
  let invFun : E → E := fun p => ⟨p.1, tangentOrientFlip hd p.1 p.2⟩
  { Total := E
    topTotal := topE
    proj :=
      @ContinuousMap.mk E M topE _ Sigma.fst
        ((@continuous_def E M topE _ Sigma.fst).2 fun V hV b x₀ =>
          have heq : bset x₀ ∩ V = pre b x₀ (Sigma.fst ⁻¹' V) :=
            Set.ext fun _ =>
              match b with
              | false => ⟨fun h => ⟨h.1, h.2⟩, fun ⟨hx, hxV⟩ => ⟨hx, hxV⟩⟩
              | true => ⟨fun h => ⟨h.1, h.2⟩, fun ⟨hx, hxV⟩ => ⟨hx, hxV⟩⟩
          heq ▸
            ((trivializationAt (EuclideanSpace ℝ (Fin d))
              (TangentSpace (𝓡 d)) x₀).open_baseSet.inter hV))
    inv :=
      @ContinuousMap.mk E E topE topE invFun
        ((@continuous_def E E topE topE invFun).2 fun U hU b x₀ =>
          match b with
          | false => hU true x₀
          | true =>
            have heq : pre false x₀ U = pre true x₀ (invFun ⁻¹' U) :=
              Set.ext fun x =>
                exists_congr fun hx =>
                  have hs : invFun (sec true x₀ x hx) = sec false x₀ x hx :=
                    Sigma.ext rfl (heq_of_eq (hflipInv x (chartTangentOrient d M x₀ x hx)))
                  ⟨fun h : sec false x₀ x hx ∈ U =>
                    show invFun (sec true x₀ x hx) ∈ U from hs.symm ▸ h,
                    fun h : invFun (sec true x₀ x hx) ∈ U => hs ▸ h⟩
            heq ▸ hU false x₀)
    proj_inv := fun _ => rfl
    inv_inv := fun p => Sigma.ext rfl (heq_of_eq (hflipInv p.1 p.2)) }

/-- A classifying map `f : M → BO(d)` of the tangent bundle `TM` of a smooth `d`-manifold `M`,
witnessed by a continuous vector bundle isomorphism `TM ≅ f*(γ^d)` together with the induced
morphism of orientation covers `(M, ℤ_{w_1(TM)}) → (BO(d), ℤ_{w_1})`. -/
structure TangentClassifyingMap {d : ℕ} (hd : 1 ≤ d) (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] where
  map : C(M, BO d)
  fiberIso : ∀ x : M, TangentSpace (𝓡 d) x ≃ₗ[ℝ] ↥(boTautologicalSubspace (map x))
  continuous_bundleMap :
    Continuous fun p : TangentBundle (𝓡 d) M => (fiberIso p.1 p.2).1
  orientMap : CoverMap (tangentOrientCover hd M) (boOrientCover hd)
  orientMap_base : orientMap.base = map
  orientMap_pos :
    ∀ (x : M) (e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] TangentSpace (𝓡 d) x) (v : Stiefel d),
      orientMap.total ⟨x, Quotient.mk (tangentFrameSetoid d M x) e⟩ =
          (Quotient.mk (bsoSetoid d) v : BSO d) →
        0 < (Matrix.of fun i j : Fin d =>
          @inner ℝ RealHilbert _ (v.1 i)
            (fiberIso x (e (EuclideanSpace.single j (1 : ℝ)))).1).det

/-- Generalized Wu formula for general Bockstein homomorphisms `β_{(2, 2^n)}`:
`H^1(BO(1), ℤ_{w_1})` has a unique nonzero element `w1One`, whose pullback along the unique
determinant map `Bdet : BO(d) → BO(1)` defines `w̃_1 ∈ H^1(BO(d), ℤ_{w_1})`; for every `d ≥ 1`
and every closed smooth `d`-manifold `M`, the tangent bundle admits a classifying map
`M → BO(d)`, and for every such classifying map `c` the pullback `w̃_1(TM) = c*(w̃_1)` satisfies
`2 • w̃_1(TM) = 0`, while for every `n ≥ 1` and every `x ∈ H^{d-1}(M, ℤ_{2^n})`, multiplication
by `2^{n-1}` from `H^d(M, ℤ_2)` to `H^d(M, (ℤ_{2^n})_{w_1})` is injective and sends
`β_{(2, 2^n)}(x)` to `w̃_1(TM) ∪ x`, so `β_{(2, 2^n)}(x) = (1 / 2^{n-1}) w̃_1(TM) ∪ x`. -/
theorem main :
    IsTwoSheetedCover (boOrientCover (d := 1) le_rfl) ∧
    (∃! w1One : TwistedCohomology (boOrientCover (d := 1) le_rfl) 1 ℤ, w1One ≠ 0) ∧
    ∀ (w1One : TwistedCohomology (boOrientCover (d := 1) le_rfl) 1 ℤ), w1One ≠ 0 →
    ∀ (d : ℕ) (hd : 1 ≤ d),
    IsTwoSheetedCover (boOrientCover hd) ∧
    (∃! bdet : CoverMap (boOrientCover hd) (boOrientCover (d := 1) le_rfl),
      IsBDetCoverMap hd bdet) ∧
    ∀ (bdet : CoverMap (boOrientCover hd) (boOrientCover (d := 1) le_rfl)),
      IsBDetCoverMap hd bdet →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M],
    IsTwoSheetedCover (tangentOrientCover hd M) ∧
    Nonempty (TangentClassifyingMap hd M) ∧
    ∀ (c : TangentClassifyingMap hd M),
    let w1Tilde : TwistedCohomology (boOrientCover hd) 1 ℤ := bdet.pullback 1 ℤ w1One
    let w1TM : TwistedCohomology (tangentOrientCover hd M) 1 ℤ :=
      c.orientMap.pullback 1 ℤ w1Tilde
    (2 : ℤ) • w1TM = 0 ∧
    ∀ (n : ℕ) (hn : 1 ≤ n) (x : SingularCohomology M (d - 1) (ZMod (2 ^ n))),
      Function.Injective (twoPowMulMap (tangentOrientCover hd M) hn d) ∧
      (∃! y : SingularCohomology M d (ZMod 2),
        IsBockstein M n (Nat.sub_add_cancel hd) x y) ∧
      (∃! z : TwistedCohomology (tangentOrientCover hd M) d (ZMod (2 ^ n)),
        IsTwistedCup (tangentOrientCover hd M) hd w1TM x z) ∧
      ∀ (y : SingularCohomology M d (ZMod 2))
        (z : TwistedCohomology (tangentOrientCover hd M) d (ZMod (2 ^ n))),
        IsBockstein M n (Nat.sub_add_cancel hd) x y →
        IsTwistedCup (tangentOrientCover hd M) hd w1TM x z →
          twoPowMulMap (tangentOrientCover hd M) hn d y = z := by
  sorry

end

end OMA.S_mo_320907
