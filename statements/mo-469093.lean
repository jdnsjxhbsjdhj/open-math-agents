import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Integral equivariant formality for Hamiltonian T-actions

Source: https://mathoverflow.net/questions/469093
Credit: @592pmp4wyd-dot

The MathOverflow question asks for the simplest example of a compact
symplectic manifold `M` with a Hamiltonian action of a torus `T` whose
integral equivariant cohomology is not equivariantly formal, i.e.
`H_T^*(M; ℤ) ≇ H^*(M; ℤ) ⊗ H^*(BT; ℤ)`.  "Simplest" is not a precise
mathematical predicate, so `main` formalizes the definite mathematical
content: such an example exists.  (Rationally, formality always holds for
Hamiltonian torus actions on compact symplectic manifolds by
Atiyah–Bott–Kirwan; the integral statement is the content of the question.)

Encoding choices, since Mathlib has neither singular cohomology nor
equivariant cohomology:

* Singular cohomology with integral coefficients is defined concretely
  below: singular cochains `C(Δ^p, X) → ℤ`, the usual coboundary, the
  front/back-face cup product, and cohomology as cocycles modulo
  coboundaries, with cup product and pullback proved well-defined.
* `ET` is the concrete model given by tuples of finite-support unit
  vectors in `ℂ^ℕ`, one per circle factor; `BT = ET/T` and the Borel
  construction `ET ×_T M` are quotients by the explicit torus actions, and
  `H_T^*(M; ℤ) := H^*(ET ×_T M; ℤ)`.
* A Hamiltonian torus action is spelled out in `HamiltonianExample`: a
  compact smooth `2n`-manifold with a smooth closed nondegenerate 2-form
  (closedness via the Cartan formula with `VectorField.mlieBracket`), a
  smooth torus action preserving the form, and an invariant moment map
  satisfying `dμ_a = -ι_{X_a} ω` for each circle factor, where `X_a` is the
  derivative of the orbit curve.
* Equivariant formality is stated for every basis of `H²(BT; ℤ)` (a basis
  gives polynomial generators `t₁, …, t_r` of `H^*(BT; ℤ) ≅ ℤ[t₁, …, t_r]`
  with `|tᵢ| = 2`, and formality is independent of this choice): there is
  no graded isomorphism `H^*(M; ℤ) ⊗ ℤ[t₁, …, t_r] ≅ H_T^*(M; ℤ)`
  intertwining multiplication by each `tᵢ` with cup product by the
  pullback of the corresponding basis class along `ET ×_T M → BT`.
  Intertwining the generators is equivalent to being an isomorphism of
  graded `H^*(BT; ℤ)`-modules.
-/

open Finset

namespace OMA.S_mo_469093

/-- The standard `p`-simplex, with barycentric coordinates indexed by `ℕ`
(coordinates above `p` are zero). -/
abbrev Simplex (p : ℕ) : Type :=
  { x : ℕ → ℝ // (∀ i, 0 ≤ x i) ∧ (∀ i, p < i → x i = 0) ∧
      ∑ i ∈ Finset.range (p + 1), x i = 1 }


/-- The `i`-th face map `Δ^p → Δ^m` (insert a zero coordinate at `i`), for `p + 1 ≤ m`. -/
def faceMap {p m i : ℕ} (hm : p + 1 ≤ m) : C(Simplex p, Simplex m) where
  toFun x := ⟨fun j => if j < i then x.1 j else if j = i then 0 else x.1 (j - 1), by
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact x.2.1 j
      · exact le_rfl
      · exact x.2.1 (j - 1)
    · dsimp only
      split_ifs with h1 h2
      · exact x.2.2.1 j (by omega)
      · rfl
      · exact x.2.2.1 (j - 1) (by omega)
    · -- sum
      by_cases hi : i ≤ p + 1
      · have h1 : ∑ j ∈ Finset.range (m + 1),
            (if j < i then x.1 j else if j = i then 0 else x.1 (j - 1))
            = ∑ j ∈ Finset.range (p + 2),
            (if j < i then x.1 j else if j = i then 0 else x.1 (j - 1)) := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro j hj hj'
          simp only [Finset.mem_range] at hj hj'
          split_ifs with h1 h2
          · exact x.2.2.1 j (by omega)
          · rfl
          · exact x.2.2.1 (j - 1) (by omega)
        rw [h1]
        have h2 : p + 2 = i + (p + 2 - i) := by omega
        conv_lhs => rw [h2]
        rw [Finset.sum_range_add]
        have h3 : ∑ j ∈ Finset.range i,
            (if j < i then x.1 j else if j = i then 0 else x.1 (j - 1))
            = ∑ j ∈ Finset.range i, x.1 j := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_range] at hj
          rw [if_pos hj]
        have h4 : ∑ j ∈ Finset.range (p + 2 - i),
            (if i + j < i then x.1 (i + j) else if i + j = i then 0 else x.1 (i + j - 1))
            = ∑ j ∈ Finset.range (p + 1 - i), x.1 (i + j) := by
          have h5 : p + 2 - i = (p + 1 - i) + 1 := by omega
          conv_lhs => rw [h5]
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero, lt_self_iff_false, ↓reduceIte, add_zero]
          apply Finset.sum_congr rfl
          intro j hj
          have : ¬ (i + (j + 1) < i) := by omega
          have : ¬ (i + (j + 1) = i) := by omega
          rw [if_neg ‹¬ (i + (j + 1) < i)›, if_neg ‹¬ (i + (j + 1) = i)›]
          congr 1
        rw [h3, h4, ← Finset.sum_range_add]
        have h6 : i + (p + 1 - i) = p + 1 := by omega
        rw [h6]
        exact x.2.2.2
      · have : ∑ j ∈ Finset.range (m + 1),
            (if j < i then x.1 j else if j = i then 0 else x.1 (j - 1))
            = ∑ j ∈ Finset.range (m + 1), x.1 j := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_range] at hj
          by_cases hji : j < i
          · rw [if_pos hji]
          · by_cases hje : j = i
            · subst hje
              rw [if_neg (by omega), if_pos rfl, x.2.2.1 j (by omega)]
            · rw [if_neg hji, if_neg hje]
              by_cases hjp : p < j - 1
              · rw [x.2.2.1 (j - 1) hjp, x.2.2.1 j (by omega)]
              · exfalso
                omega
        rw [this]
        have h7 : ∑ j ∈ Finset.range (m + 1), x.1 j
            = ∑ j ∈ Finset.range (p + 1), x.1 j := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro j hj hj'
          simp only [Finset.mem_range] at hj hj'
          exact x.2.2.1 j (by omega)
        rw [h7]
        exact x.2.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases h1 : j < i
    · simp only [h1, ↓reduceIte]
      exact (continuous_apply j).comp continuous_subtype_val
    · by_cases h2 : j = i
      · subst h2
        simpa using (continuous_const : Continuous fun _ : Simplex p => (0 : ℝ))
      · simp only [h1, h2, ↓reduceIte]
        exact (continuous_apply (j - 1)).comp continuous_subtype_val

def faceMap_apply {p m i : ℕ} (hm : p + 1 ≤ m) (x : Simplex p) (j : ℕ) :
    (faceMap (i := i) hm x).1 j
      = if j < i then x.1 j else if j = i then 0 else x.1 (j - 1) := rfl

/-- The front `p`-face inclusion `Δ^p → Δ^m` (first `p + 1` vertices), for `p ≤ m`. -/
def frontMap {p m : ℕ} (hm : p ≤ m) : C(Simplex p, Simplex m) where
  toFun x := ⟨fun j => if j ≤ p then x.1 j else 0, by
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact x.2.1 j
      · exact le_rfl
    · dsimp only
      split_ifs with h
      · exact x.2.2.1 j (by omega)
      · rfl
    · have h1 : m + 1 = (p + 1) + (m - p) := by omega
      conv_lhs => rw [h1]
      rw [Finset.sum_range_add]
      have h2 : ∑ j ∈ Finset.range (p + 1), (if j ≤ p then x.1 j else 0)
          = ∑ j ∈ Finset.range (p + 1), x.1 j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [if_pos (by omega)]
      have h3 : ∑ j ∈ Finset.range (m - p), (if p + 1 + j ≤ p then x.1 (p + 1 + j) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg (by omega)]
      rw [h2, h3, add_zero]
      exact x.2.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases h : j ≤ p
    · simp only [h, ↓reduceIte]
      exact (continuous_apply j).comp continuous_subtype_val
    · simp only [h, ↓reduceIte]
      exact continuous_const

def frontMap_apply {p m : ℕ} (hm : p ≤ m) (x : Simplex p) (j : ℕ) :
    (frontMap hm x).1 j = if j ≤ p then x.1 j else 0 := rfl

/-- The back `q`-face inclusion `Δ^q → Δ^m` (vertices `p, …, p + q`), for `p + q ≤ m`. -/
def backMap {p q m : ℕ} (hm : p + q ≤ m) : C(Simplex q, Simplex m) where
  toFun y := ⟨fun j => if p ≤ j then y.1 (j - p) else 0, by
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact y.2.1 (j - p)
      · exact le_rfl
    · dsimp only
      split_ifs with h
      · exact y.2.2.1 (j - p) (by omega)
      · rfl
    · have h1 : m + 1 = p + (m + 1 - p) := by omega
      conv_lhs => rw [h1]
      rw [Finset.sum_range_add]
      have h2 : ∑ j ∈ Finset.range p, (if p ≤ j then y.1 (j - p) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [if_neg (by omega)]
      have h3 : ∑ j ∈ Finset.range (m + 1 - p), (if p ≤ p + j then y.1 (p + j - p) else 0)
          = ∑ j ∈ Finset.range (q + 1), y.1 j := by
        have h4 : ∑ j ∈ Finset.range (m + 1 - p), (if p ≤ p + j then y.1 (p + j - p) else 0)
            = ∑ j ∈ Finset.range (m + 1 - p), y.1 j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [if_pos (by omega), Nat.add_sub_cancel_left]
        rw [h4]
        have hm2 : p + q ≤ m := hm
        have hle : q + 1 ≤ m + 1 - p := Nat.le_sub_of_add_le (show q + 1 + p ≤ m + 1 from by
          rw [Nat.add_right_comm]
          exact Nat.succ_le_succ (Nat.add_comm q p ▸ hm2))
        apply Eq.symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr hle)
        intro j hj hj'
        simp only [Finset.mem_range] at hj hj'
        exact y.2.2.1 j (by omega)
      rw [h2, h3, zero_add]
      exact y.2.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases h : p ≤ j
    · simp only [h, ↓reduceIte]
      exact (continuous_apply (j - p)).comp continuous_subtype_val
    · simp only [h, ↓reduceIte]
      exact continuous_const

def backMap_apply {p q m : ℕ} (hm : p + q ≤ m) (y : Simplex q) (j : ℕ) :
    (backMap hm y).1 j = if p ≤ j then y.1 (j - p) else 0 := rfl


def face_face {p m a b : ℕ} (hm : p + 2 ≤ m) (h : b < a)
    (hm1 : p + 1 + 1 ≤ m) (hm2 : p + 1 ≤ p + 1) (hm3 : p + 1 + 1 ≤ m) (hm4 : p + 1 ≤ p + 1) :
    (faceMap (p := p + 1) (m := m) (i := a) hm1).comp (faceMap (p := p) (m := p + 1) (i := b) hm2)
      = (faceMap (p := p + 1) (m := m) (i := b) hm3).comp
          (faceMap (p := p) (m := p + 1) (i := a - 1) hm4) := by
  ext x k
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, faceMap_apply,
    frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply x.2.2.1; omega)
    | (apply x.2.2.1; omega)

def front_face_le {p q i : ℕ} (hi : i ≤ p)
    (hm1 : p + q + 1 ≤ p + q + 1) (hm2 : p ≤ p + q) (hm3 : p + 1 ≤ p + q + 1) (hm4 : p + 1 ≤ p + 1) :
    (faceMap (p := p + q) (m := p + q + 1) (i := i) hm1).comp (frontMap (p := p) (m := p + q) hm2)
      = (frontMap (p := p + 1) (m := p + q + 1) hm3).comp
          (faceMap (p := p) (m := p + 1) (i := i) hm4) := by
  ext x k
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, faceMap_apply,
    frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply x.2.2.1; omega)
    | (apply x.2.2.1; omega)

def back_face_le {p q i : ℕ} (hi : i ≤ p)
    (hm1 : p + q + 1 ≤ p + q + 1) (hm2 : p + q ≤ p + q) (hm3 : p + 1 + q ≤ p + q + 1) :
    (faceMap (p := p + q) (m := p + q + 1) (i := i) hm1).comp
        (backMap (p := p) (q := q) (m := p + q) hm2)
      = backMap (p := p + 1) (q := q) (m := p + q + 1) hm3 := by
  ext y k
  simp only [ContinuousMap.comp_apply, faceMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply y.2.2.1; omega)
    | (apply y.2.2.1; omega)

def front_face_gt {p q i : ℕ} (hi : p < i)
    (hm1 : p + q + 1 ≤ p + q + 1) (hm2 : p ≤ p + q) (hm3 : p ≤ p + q + 1) :
    (faceMap (p := p + q) (m := p + q + 1) (i := i) hm1).comp (frontMap (p := p) (m := p + q) hm2)
      = frontMap (p := p) (m := p + q + 1) hm3 := by
  ext x k
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, faceMap_apply,
    frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply x.2.2.1; omega)
    | (apply x.2.2.1; omega)

def back_face_gt {p q j : ℕ}
    (hm1 : p + q + 1 ≤ p + q + 1) (hm2 : p + q ≤ p + q)
    (hm3 : p + (q + 1) ≤ p + q + 1) (hm4 : q + 1 ≤ q + 1) :
    (faceMap (p := p + q) (m := p + q + 1) (i := p + (j + 1)) hm1).comp
        (backMap (p := p) (q := q) (m := p + q) hm2)
      = (backMap (p := p) (q := q + 1) (m := p + q + 1) hm3).comp
          (faceMap (p := q) (m := q + 1) (i := j + 1) hm4) := by
  ext y k
  simp only [ContinuousMap.comp_apply, faceMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply y.2.2.1; omega)
    | (apply y.2.2.1; omega)

def front_face_last {p m : ℕ} (hm1 : p + 1 ≤ m) (hm2 : p + 1 ≤ p + 1) (hm3 : p ≤ m) :
    (frontMap (p := p + 1) (m := m) hm1).comp (faceMap (p := p) (m := p + 1) (i := p + 1) hm2)
      = frontMap (p := p) (m := m) hm3 := by
  ext x k
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, faceMap_apply,
    frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply x.2.2.1; omega)
    | (apply x.2.2.1; omega)

def back_face_zero {p q m : ℕ} (hm1 : p + (q + 1) ≤ m) (hm2 : q + 1 ≤ q + 1)
    (hm3 : p + 1 + q ≤ m) :
    (backMap (p := p) (q := q + 1) (m := m) hm1).comp (faceMap (p := q) (m := q + 1) (i := 0) hm2)
      = backMap (p := p + 1) (q := q) (m := m) hm3 := by
  ext y k
  simp only [ContinuousMap.comp_apply, faceMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply y.2.2.1; omega)
    | (apply y.2.2.1; omega)

def front_front {p q m : ℕ} (hm1 : p + q ≤ m) (hm2 : p ≤ p + q) (hm3 : p ≤ m) :
    (frontMap (p := p + q) (m := m) hm1).comp (frontMap (p := p) (m := p + q) hm2)
      = frontMap (p := p) (m := m) hm3 := by
  ext x k
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, faceMap_apply,
    frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply x.2.2.1; omega)
    | (apply x.2.2.1; omega)

def back_front {p q r m : ℕ} (hm1 : p + (q + r) ≤ m) (hm2 : q ≤ q + r)
    (hm3 : p + q ≤ m) (hm4 : p + q ≤ p + q) :
    (backMap (p := p) (q := q + r) (m := m) hm1).comp (frontMap (p := q) (m := q + r) hm2)
      = (frontMap (p := p + q) (m := m) hm3).comp (backMap (p := p) (q := q) (m := p + q) hm4) := by
  ext y k
  simp only [ContinuousMap.comp_apply, frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply y.2.2.1; omega)
    | (apply y.2.2.1; omega)

def back_back {p q r m : ℕ} (hm1 : p + (q + r) ≤ m) (hm2 : q + r ≤ q + r)
    (hm3 : p + q + r ≤ m) :
    (backMap (p := p) (q := q + r) (m := m) hm1).comp (backMap (p := q) (q := r) (m := q + r) hm2)
      = backMap (p := p + q) (q := r) (m := m) hm3 := by
  ext y k
  simp only [ContinuousMap.comp_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply y.2.2.1; omega)
    | (apply y.2.2.1; omega)

def front_id {p : ℕ} (hm : p ≤ p) :
    frontMap (p := p) (m := p) hm = ContinuousMap.id (Simplex p) := by
  ext x k
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, faceMap_apply,
    frontMap_apply, backMap_apply]
  split_ifs <;> first
    | rfl
    | (apply congrArg; omega)
    | (exfalso; omega)
    | (symm; apply x.2.2.1; omega)
    | (apply x.2.2.1; omega)

def back_zero_id {q : ℕ} (hm : 0 + q ≤ q) :
    backMap (p := 0) (q := q) (m := q) hm = ContinuousMap.id (Simplex q) := by
  ext y k
  simp only [ContinuousMap.id_apply, backMap_apply]
  split_ifs with h
  · congr 2
  · exact (y.2.2.1 k (by omega)).symm

/-- Singular `p`-cochains with integer coefficients. -/
abbrev Cochain (X : Type*) [TopologicalSpace X] (p : ℕ) : Type _ :=
  C(Simplex p, X) → ℤ

/-- The singular coboundary. -/
def coboundary {X : Type*} [TopologicalSpace X] {p : ℕ} (f : Cochain X p) :
    Cochain X (p + 1) :=
  fun σ => ∑ i ∈ Finset.range (p + 2), (-1 : ℤ) ^ i *
    f (σ.comp (faceMap (p := p) (m := p + 1) (i := i) (by omega)))

def coboundary_add {X : Type*} [TopologicalSpace X] {p : ℕ}
    (f g : Cochain X p) : coboundary (f + g) = coboundary f + coboundary g := by
  funext σ
  simp only [coboundary, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

def coboundary_zero {X : Type*} [TopologicalSpace X] {p : ℕ} :
    coboundary (0 : Cochain X p) = 0 := by
  funext σ
  simp [coboundary]

def coboundary_neg {X : Type*} [TopologicalSpace X] {p : ℕ} (f : Cochain X p) :
    coboundary (-f) = -coboundary f := by
  funext σ
  simp only [coboundary, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib]

def coboundary_sub {X : Type*} [TopologicalSpace X] {p : ℕ}
    (f g : Cochain X p) : coboundary (f - g) = coboundary f - coboundary g := by
  rw [sub_eq_add_neg, coboundary_add, coboundary_neg, sub_eq_add_neg]

def coboundary_coboundary {X : Type*} [TopologicalSpace X] {p : ℕ}
    (f : Cochain X p) : coboundary (coboundary f) = 0 := by
  funext σ
  have hsum : coboundary (coboundary f) σ
      = ∑ x ∈ Finset.range (p + 2) ×ˢ Finset.range (p + 3),
          (-1 : ℤ) ^ (x.1 + x.2) *
            f (σ.comp ((faceMap (p := p + 1) (m := p + 2) (i := x.2) (by omega)).comp
              (faceMap (p := p) (m := p + 1) (i := x.1) (by omega)))) := by
    have step1 : coboundary (coboundary f) σ
        = ∑ j ∈ Finset.range (p + 3), ∑ i ∈ Finset.range (p + 2),
            (-1 : ℤ) ^ (i + j) *
              f (σ.comp ((faceMap (p := p + 1) (m := p + 2) (i := j) (by omega)).comp
                (faceMap (p := p) (m := p + 1) (i := i) (by omega)))) := by
      simp only [coboundary, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← pow_add, ContinuousMap.comp_assoc]
      congr 2
      omega
    rw [step1, Finset.sum_comm, Finset.sum_product]
  rw [hsum]
  apply Finset.sum_involution
    (g := fun x : ℕ × ℕ => fun _ : x ∈ Finset.range (p + 2) ×ˢ Finset.range (p + 3) =>
      if x.1 < x.2 then (x.2 - 1, x.1) else (x.2, x.1 + 1))
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      have hface : (faceMap (p := p + 1) (m := p + 2) (i := j) (by omega)).comp
            (faceMap (p := p) (m := p + 1) (i := i) (by omega))
          = (faceMap (p := p + 1) (m := p + 2) (i := i) (by omega)).comp
            (faceMap (p := p) (m := p + 1) (i := j - 1) (by omega)) :=
        face_face (by omega) h _ _ _ _
      rw [hface]
      have hsign : (-1 : ℤ) ^ (i + j) = -(-1 : ℤ) ^ (j - 1 + i) := by
        rw [show i + j = (j - 1 + i) + 1 by omega, pow_succ]
        ring
      rw [hsign]
      ring
    · simp only [h, ↓reduceIte]
      have hface : (faceMap (p := p + 1) (m := p + 2) (i := i + 1) (by omega)).comp
            (faceMap (p := p) (m := p + 1) (i := j) (by omega))
          = (faceMap (p := p + 1) (m := p + 2) (i := j) (by omega)).comp
            (faceMap (p := p) (m := p + 1) (i := i) (by omega)) := by
        have hff := face_face (p := p) (m := p + 2) (a := i + 1) (b := j) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        simpa using hff
      rw [hface]
      have hsign : (-1 : ℤ) ^ (j + (i + 1)) = -(-1 : ℤ) ^ (i + j) := by
        rw [show j + (i + 1) = (i + j) + 1 by omega, pow_succ]
        ring
      rw [hsign]
      ring
  · rintro ⟨i, j⟩ hx -
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      intro hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      omega
    · simp only [h, ↓reduceIte]
      intro hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      omega
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    by_cases h : i < j
    · simp only [h, ↓reduceIte, Finset.mem_product, Finset.mem_range]
      constructor <;> omega
    · simp only [h, ↓reduceIte, Finset.mem_product, Finset.mem_range]
      constructor <;> omega
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      have h2 : ¬ (j - 1 < i) := by omega
      simp only [h2, ↓reduceIte]
      congr <;> omega
    · simp only [h, ↓reduceIte]
      have h2 : j < i + 1 := by omega
      simp only [h2, ↓reduceIte]
      congr <;> omega

/-- The cup product of singular cochains (front face / back face formula),
with the result degree given explicitly. -/
def cup {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (g : Cochain X q) : Cochain X m :=
  fun σ => f (σ.comp (frontMap (p := p) (m := m) (by omega))) *
    g (σ.comp (backMap (p := p) (q := q) (m := m) (by omega)))

def cup_add_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f₁ f₂ : Cochain X p) (g : Cochain X q) :
    cup hm (f₁ + f₂) g = cup hm f₁ g + cup hm f₂ g := by
  funext σ
  simp [cup, add_mul]

def cup_add_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (g₁ g₂ : Cochain X q) :
    cup hm f (g₁ + g₂) = cup hm f g₁ + cup hm f g₂ := by
  funext σ
  simp [cup, mul_add]

def cup_zero_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (g : Cochain X q) : cup hm (0 : Cochain X p) g = 0 := by
  funext σ
  simp [cup]

def cup_zero_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) : cup hm f (0 : Cochain X q) = 0 := by
  funext σ
  simp [cup]

def cup_neg_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (g : Cochain X q) : cup hm (-f) g = -cup hm f g := by
  funext σ
  simp [cup]

def cup_neg_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (g : Cochain X q) : cup hm f (-g) = -cup hm f g := by
  funext σ
  simp [cup]

/-- The unit `0`-cochain, constantly `1`. -/
def unitCochain (X : Type*) [TopologicalSpace X] : Cochain X 0 := fun _ => 1

def coboundary_unitCochain {X : Type*} [TopologicalSpace X] :
    coboundary (unitCochain X) = 0 := by
  funext σ
  simp [coboundary, unitCochain, Finset.sum_range_succ]

def cup_unit_left {X : Type*} [TopologicalSpace X] {q : ℕ} (g : Cochain X q) :
    cup (m := q) (by omega) (unitCochain X) g = g := by
  funext σ
  simp only [cup, unitCochain, one_mul, back_zero_id, ContinuousMap.comp_id]

def cup_unit_right {X : Type*} [TopologicalSpace X] {p : ℕ} (f : Cochain X p) :
    cup (m := p) (by omega) f (unitCochain X) = f := by
  funext σ
  simp only [cup, unitCochain, mul_one, front_id, ContinuousMap.comp_id]

def cup_assoc {X : Type*} [TopologicalSpace X] {p q r m : ℕ} (hm : m = p + (q + r))
    (f : Cochain X p) (g : Cochain X q) (h : Cochain X r) :
    cup (m := m) (by omega) (cup (m := p + q) rfl f g) h
      = cup hm f (cup (m := q + r) rfl g h) := by
  subst hm
  funext σ
  have hf : (σ.comp (frontMap (p := p + q) (m := p + (q + r)) (by omega))).comp
        (frontMap (p := p) (m := p + q) (by omega))
      = σ.comp (frontMap (p := p) (m := p + (q + r)) (by omega)) := by
    rw [ContinuousMap.comp_assoc,
      front_front (p := p) (q := q) (m := p + (q + r)) (by omega) (by omega) (by omega)]
  have hg : (σ.comp (frontMap (p := p + q) (m := p + (q + r)) (by omega))).comp
        (backMap (p := p) (q := q) (m := p + q) (by omega))
      = (σ.comp (backMap (p := p) (q := q + r) (m := p + (q + r)) (by omega))).comp
        (frontMap (p := q) (m := q + r) (by omega)) := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
      back_front (p := p) (q := q) (r := r) (m := p + (q + r)) (by omega) (by omega)
        (by omega) (by omega)]
  have hh : σ.comp (backMap (p := p + q) (q := r) (m := p + (q + r)) (by omega))
      = (σ.comp (backMap (p := p) (q := q + r) (m := p + (q + r)) (by omega))).comp
        (backMap (p := q) (q := r) (m := q + r) (by omega)) := by
    rw [ContinuousMap.comp_assoc,
      back_back (p := p) (q := q) (r := r) (m := p + (q + r)) (by omega) (by omega) (by omega)]
  simp only [cup, hf, hg, hh, mul_assoc]


def coboundary_cup {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (g : Cochain X q) :
    coboundary (cup hm f g)
      = cup (m := m + 1) (by omega) (coboundary f) g
        + (-1 : ℤ) ^ p • cup (m := m + 1) (by omega) f (coboundary g) := by
  subst hm
  funext σ
  -- The two parts of the left-hand sum.
  set A : ℤ := ∑ i ∈ Finset.range (p + 1), (-1 : ℤ) ^ i *
    f ((σ.comp (frontMap (p := p + 1) (m := p + q + 1) (by omega))).comp
      (faceMap (p := p) (m := p + 1) (i := i) (by omega))) *
    g (σ.comp (backMap (p := p + 1) (q := q) (m := p + q + 1) (by omega))) with hA
  set B : ℤ := ∑ j ∈ Finset.range (q + 1), (-1 : ℤ) ^ (p + (j + 1)) *
    f (σ.comp (frontMap (p := p) (m := p + q + 1) (by omega))) *
    g ((σ.comp (backMap (p := p) (q := q + 1) (m := p + q + 1) (by omega))).comp
      (faceMap (p := q) (m := q + 1) (i := j + 1) (by omega))) with hB
  have hL : coboundary (cup (m := p + q) rfl f g) σ = A + B := by
    simp only [coboundary, cup]
    have hsplit := Finset.sum_range_add
      (fun i => (-1 : ℤ) ^ i *
        (f ((σ.comp (faceMap (p := p + q) (m := p + q + 1) (i := i) (by omega))).comp
            (frontMap (p := p) (m := p + q) (by omega))) *
         g ((σ.comp (faceMap (p := p + q) (m := p + q + 1) (i := i) (by omega))).comp
            (backMap (p := p) (q := q) (m := p + q) (by omega))))) (p + 1) (q + 1)
    rw [show (p + 1) + (q + 1) = p + q + 2 by omega] at hsplit
    rw [hsplit]
    congr 1
    · rw [hA]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hfront : (σ.comp (faceMap (p := p + q) (m := p + q + 1) (i := i) (by omega))).comp
            (frontMap (p := p) (m := p + q) (by omega))
          = (σ.comp (frontMap (p := p + 1) (m := p + q + 1) (by omega))).comp
            (faceMap (p := p) (m := p + 1) (i := i) (by omega)) := by
        rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
          front_face_le (p := p) (q := q) (i := i) (by omega) (by omega) (by omega)
            (by omega) (by omega)]
      have hback : (σ.comp (faceMap (p := p + q) (m := p + q + 1) (i := i) (by omega))).comp
            (backMap (p := p) (q := q) (m := p + q) (by omega))
          = σ.comp (backMap (p := p + 1) (q := q) (m := p + q + 1) (by omega)) := by
        rw [ContinuousMap.comp_assoc,
          back_face_le (p := p) (q := q) (i := i) (by omega) (by omega) (by omega) (by omega)]
      rw [hfront, hback]
      ring
    · rw [hB]
      apply Finset.sum_congr rfl
      intro j _
      have hidx : p + 1 + j = p + (j + 1) := by omega
      rw [hidx]
      have hfront : (σ.comp (faceMap (p := p + q) (m := p + q + 1) (i := p + (j + 1))
            (by omega))).comp (frontMap (p := p) (m := p + q) (by omega))
          = σ.comp (frontMap (p := p) (m := p + q + 1) (by omega)) := by
        rw [ContinuousMap.comp_assoc,
          front_face_gt (p := p) (q := q) (i := p + (j + 1)) (by omega) (by omega)
            (by omega) (by omega)]
      have hback : (σ.comp (faceMap (p := p + q) (m := p + q + 1) (i := p + (j + 1))
            (by omega))).comp (backMap (p := p) (q := q) (m := p + q) (by omega))
          = (σ.comp (backMap (p := p) (q := q + 1) (m := p + q + 1) (by omega))).comp
            (faceMap (p := q) (m := q + 1) (i := j + 1) (by omega)) := by
        rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
          back_face_gt (p := p) (q := q) (j := j) (by omega) (by omega) (by omega) (by omega)]
      rw [hfront, hback]
      ring
  have hR : (cup (m := p + q + 1) (by omega) (coboundary f) g
        + (-1 : ℤ) ^ p • cup (m := p + q + 1) (by omega) f (coboundary g)) σ = A + B := by
    have h1 : cup (m := p + q + 1) (by omega) (coboundary f) g σ
        = A + (-1 : ℤ) ^ (p + 1) *
            f (σ.comp (frontMap (p := p) (m := p + q + 1) (by omega))) *
            g (σ.comp (backMap (p := p + 1) (q := q) (m := p + q + 1) (by omega))) := by
      simp only [cup, coboundary, Finset.sum_mul]
      rw [Finset.sum_range_succ]
      have hA' : (∑ i ∈ Finset.range (p + 1), (-1 : ℤ) ^ i *
            f ((σ.comp (frontMap (p := p + 1) (m := p + q + 1) (by omega))).comp
              (faceMap (p := p) (m := p + 1) (i := i) (by omega))) *
            g (σ.comp (backMap (p := p + 1) (q := q) (m := p + q + 1) (by omega)))) = A := by
        rw [hA]
      rw [hA']
      congr 1
      have hfront : (σ.comp (frontMap (p := p + 1) (m := p + q + 1) (by omega))).comp
              (faceMap (p := p) (m := p + 1) (i := p + 1) (by omega))
            = σ.comp (frontMap (p := p) (m := p + q + 1) (by omega)) := by
          rw [ContinuousMap.comp_assoc,
            front_face_last (p := p) (m := p + q + 1) (by omega) (by omega) (by omega)]
      rw [hfront]
    have h2 : ((-1 : ℤ) ^ p • cup (m := p + q + 1) (by omega) f (coboundary g)) σ
        = B + (-1 : ℤ) ^ p *
            f (σ.comp (frontMap (p := p) (m := p + q + 1) (by omega))) *
            g (σ.comp (backMap (p := p + 1) (q := q) (m := p + q + 1) (by omega))) := by
      simp only [Pi.smul_apply, smul_eq_mul, cup, coboundary, Finset.mul_sum]
      rw [Finset.sum_range_succ']
      have hterm : ∀ j : ℕ, (-1 : ℤ) ^ p * (f (σ.comp (frontMap (p := p) (m := p + q + 1)
            (by omega))) * ((-1 : ℤ) ^ (j + 1) *
            g ((σ.comp (backMap (p := p) (q := q + 1) (m := p + q + 1) (by omega))).comp
              (faceMap (p := q) (m := q + 1) (i := j + 1) (by omega)))))
          = (-1 : ℤ) ^ (p + (j + 1)) *
            f (σ.comp (frontMap (p := p) (m := p + q + 1) (by omega))) *
            g ((σ.comp (backMap (p := p) (q := q + 1) (m := p + q + 1) (by omega))).comp
              (faceMap (p := q) (m := q + 1) (i := j + 1) (by omega))) := by
        intro j
        rw [pow_add]
        ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      rw [hB]
      congr 1
      have hback : (σ.comp (backMap (p := p) (q := q + 1) (m := p + q + 1) (by omega))).comp
            (faceMap (p := q) (m := q + 1) (i := 0) (by omega))
          = σ.comp (backMap (p := p + 1) (q := q) (m := p + q + 1) (by omega)) := by
        rw [ContinuousMap.comp_assoc,
          back_face_zero (p := p) (q := q) (m := p + q + 1) (by omega) (by omega) (by omega)]
      rw [hback]
      simp
      ring
    rw [Pi.add_apply, h1, h2]
    have hsign : (-1 : ℤ) ^ (p + 1) = -(-1 : ℤ) ^ p := by
      rw [pow_succ]
      ring
    rw [hsign]
    ring
  rw [hL, hR]

/-- Pullback of singular cochains along a continuous map. -/
def pullCochain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (f : Cochain Y p) : Cochain X p :=
  fun σ => f (φ.comp σ)

def pullCochain_add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (f g : Cochain Y p) :
    pullCochain φ (f + g) = pullCochain φ f + pullCochain φ g := rfl

def pullCochain_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} : pullCochain φ (0 : Cochain Y p) = 0 := rfl

def pullCochain_neg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (f : Cochain Y p) :
    pullCochain φ (-f) = -pullCochain φ f := rfl

def coboundary_pullCochain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (f : Cochain Y p) :
    coboundary (pullCochain φ f) = pullCochain φ (coboundary f) := by
  funext σ
  rfl

def cup_pullCochain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p q m : ℕ} (hm : m = p + q) (f : Cochain Y p) (g : Cochain Y q) :
    cup hm (pullCochain φ f) (pullCochain φ g) = pullCochain φ (cup hm f g) := by
  funext σ
  rfl

def pullCochain_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (φ : C(X, Y)) (ψ : C(Y, Z)) {p : ℕ} (f : Cochain Z p) :
    pullCochain φ (pullCochain ψ f) = pullCochain (ψ.comp φ) f := by
  funext σ
  rfl

def pullCochain_id {X : Type*} [TopologicalSpace X] {p : ℕ} (f : Cochain X p) :
    pullCochain (ContinuousMap.id X) f = f := by
  funext σ
  simp [pullCochain]

def coboundary_smul {X : Type*} [TopologicalSpace X] {p : ℕ} (c : ℤ)
    (f : Cochain X p) : coboundary (c • f) = c • coboundary f := by
  funext σ
  simp only [coboundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def cup_smul_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (c : ℤ) (f : Cochain X p) (g : Cochain X q) :
    cup hm (c • f) g = c • cup hm f g := by
  funext σ
  simp only [cup, Pi.smul_apply, smul_eq_mul]
  ring

def cup_smul_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (c : ℤ) (g : Cochain X q) :
    cup hm f (c • g) = c • cup hm f g := by
  funext σ
  simp only [cup, Pi.smul_apply, smul_eq_mul]
  ring


def cup_sub_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f f' : Cochain X p) (g : Cochain X q) :
    cup hm (f - f') g = cup hm f g - cup hm f' g := by
  funext σ
  simp only [cup, Pi.sub_apply]
  ring

def cup_sub_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : Cochain X p) (g g' : Cochain X q) :
    cup hm f (g - g') = cup hm f g - cup hm f g' := by
  funext σ
  simp only [cup, Pi.sub_apply]
  ring

/-- Singular cocycles, as an additive subgroup of singular cochains. -/
def CocycleSub (X : Type*) [TopologicalSpace X] (p : ℕ) : AddSubgroup (Cochain X p) where
  carrier := {f | coboundary f = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [coboundary_add, ha, hb, add_zero]
  zero_mem' := coboundary_zero
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [coboundary_neg, ha, neg_zero]

/-- The coboundary as an additive homomorphism. -/
def coboundaryHom {X : Type*} [TopologicalSpace X] {p : ℕ} :
    Cochain X p →+ Cochain X (p + 1) where
  toFun := coboundary
  map_add' := coboundary_add
  map_zero' := coboundary_zero

/-- Singular coboundaries, as an additive subgroup of singular cochains. -/
def CoboundarySub (X : Type*) [TopologicalSpace X] (p : ℕ) : AddSubgroup (Cochain X p) :=
  match p with
  | 0 => ⊥
  | p + 1 => (coboundaryHom (X := X) (p := p)).range

def mem_coboundarySub_zero {X : Type*} [TopologicalSpace X] {f : Cochain X 0} :
    f ∈ CoboundarySub X 0 ↔ f = 0 :=
  AddSubgroup.mem_bot

def coboundary_mem_coboundarySub {X : Type*} [TopologicalSpace X] {d : ℕ}
    (h : Cochain X d) : coboundary h ∈ CoboundarySub X (d + 1) :=
  ⟨h, rfl⟩

def mem_coboundarySub_cases {X : Type*} [TopologicalSpace X] {p : ℕ}
    {f : Cochain X p} (hf : f ∈ CoboundarySub X p) :
    f = 0 ∨ ∃ (d : ℕ) (h : Cochain X d) (hd : d + 1 = p), f = hd ▸ coboundary h := by
  cases p with
  | zero => exact Or.inl (mem_coboundarySub_zero.mp hf)
  | succ d =>
    obtain ⟨h, hh⟩ := hf
    exact Or.inr ⟨d, h, rfl, hh.symm⟩

def cast_mem_coboundarySub {X : Type*} [TopologicalSpace X] {d e : ℕ} (h : d = e)
    {f : Cochain X d} (hf : f ∈ CoboundarySub X d) :
    (h ▸ f) ∈ CoboundarySub X e := by
  subst h
  exact hf

def cup_cast {X : Type*} [TopologicalSpace X] {p q m m' : ℕ}
    (hm : m = p + q) (hm' : m' = p + q) (f : Cochain X p) (g : Cochain X q) :
    (show m = m' by omega) ▸ cup hm f g = cup hm' f g := by
  subst hm
  subst hm'
  rfl

def cup_mem_coboundarySub_left {X : Type*} [TopologicalSpace X] {p q m : ℕ}
    (hm : m = p + q) {u : Cochain X p} (hu : u ∈ CoboundarySub X p)
    {g : Cochain X q} (hg : coboundary g = 0) :
    cup hm u g ∈ CoboundarySub X m := by
  rcases mem_coboundarySub_cases hu with rfl | ⟨d, h, hd, rfl⟩
  · rw [cup_zero_left]
    exact (CoboundarySub X m).zero_mem
  · subst hd
    have hleib := coboundary_cup (m := d + q) rfl h g
    rw [hg, cup_zero_right, smul_zero, add_zero] at hleib
    have hmem : cup (m := d + q + 1) (by omega) (coboundary h) g
        ∈ CoboundarySub X (d + q + 1) := by
      rw [← hleib]
      exact coboundary_mem_coboundarySub _
    have hcast := cast_mem_coboundarySub (show d + q + 1 = m by omega) hmem
    rwa [cup_cast (by omega : d + q + 1 = d + 1 + q) hm] at hcast

def cup_mem_coboundarySub_right {X : Type*} [TopologicalSpace X] {p q m : ℕ}
    (hm : m = p + q) {f : Cochain X p} (hf : coboundary f = 0)
    {v : Cochain X q} (hv : v ∈ CoboundarySub X q) :
    cup hm f v ∈ CoboundarySub X m := by
  rcases mem_coboundarySub_cases hv with rfl | ⟨d, h, hd, rfl⟩
  · rw [cup_zero_right]
    exact (CoboundarySub X m).zero_mem
  · subst hd
    have hleib := coboundary_cup (m := p + d) rfl f h
    rw [hf, cup_zero_left, zero_add] at hleib
    have hmem : cup (m := p + d + 1) (by omega) f (coboundary h)
        ∈ CoboundarySub X (p + d + 1) := by
      have hEq : cup (m := p + d + 1) (by omega) f (coboundary h)
          = coboundary ((-1 : ℤ) ^ p • cup (m := p + d) rfl f h) := by
        rw [coboundary_smul, hleib, smul_smul, ← pow_add, show p + p = 2 * p by omega,
          pow_mul]
        simp
      rw [hEq]
      exact coboundary_mem_coboundarySub _
    have hcast := cast_mem_coboundarySub (show p + d + 1 = m by omega) hmem
    rwa [cup_cast (by omega : p + d + 1 = p + (d + 1)) hm] at hcast

/-- Singular cohomology with integral coefficients, defined concretely as
cocycles modulo coboundaries. -/
def Cohomology (X : Type*) [TopologicalSpace X] (p : ℕ) : Type _ :=
  CocycleSub X p ⧸ (CoboundarySub X p).addSubgroupOf (CocycleSub X p)

instance {X : Type*} [TopologicalSpace X] (p : ℕ) : AddCommGroup (Cohomology X p) :=
  inferInstanceAs (AddCommGroup
    (CocycleSub X p ⧸ (CoboundarySub X p).addSubgroupOf (CocycleSub X p)))

/-- The cohomology class of a cocycle. -/
def mkH {X : Type*} [TopologicalSpace X] {p : ℕ} (f : CocycleSub X p) : Cohomology X p :=
  QuotientAddGroup.mk f

def mkH_eq_iff {X : Type*} [TopologicalSpace X] {p : ℕ}
    {f g : CocycleSub X p} :
    mkH f = mkH g ↔ (-f + g).1 ∈ CoboundarySub X p :=
  QuotientAddGroup.eq

def mkH_add {X : Type*} [TopologicalSpace X] {p : ℕ} (f g : CocycleSub X p) :
    mkH (f + g) = mkH f + mkH g :=
  map_add (QuotientAddGroup.mk' ((CoboundarySub X p).addSubgroupOf (CocycleSub X p))) f g

def mkH_zero {X : Type*} [TopologicalSpace X] {p : ℕ} :
    mkH (0 : CocycleSub X p) = 0 :=
  map_zero (QuotientAddGroup.mk' ((CoboundarySub X p).addSubgroupOf (CocycleSub X p)))

def mkH_neg {X : Type*} [TopologicalSpace X] {p : ℕ} (f : CocycleSub X p) :
    mkH (-f) = -mkH f :=
  map_neg (QuotientAddGroup.mk' ((CoboundarySub X p).addSubgroupOf (CocycleSub X p))) f

def mkH_smul {X : Type*} [TopologicalSpace X] {p : ℕ} (c : ℤ) (f : CocycleSub X p) :
    mkH (c • f) = c • mkH f :=
  map_zsmul (QuotientAddGroup.mk' ((CoboundarySub X p).addSubgroupOf (CocycleSub X p))) c f

/-- A chosen cocycle representing a cohomology class. -/
noncomputable def rep {X : Type*} [TopologicalSpace X] {p : ℕ}
    (a : Cohomology X p) : CocycleSub X p :=
  Classical.choose (QuotientAddGroup.mk'_surjective _ a)

def rep_spec {X : Type*} [TopologicalSpace X] {p : ℕ} (a : Cohomology X p) :
    mkH (rep a) = a := by
  have h := Classical.choose_spec (QuotientAddGroup.mk'_surjective _ a)
  rwa [QuotientAddGroup.mk'_apply] at h

def rep_coboundary {X : Type*} [TopologicalSpace X] {p : ℕ} (a : Cohomology X p) :
    coboundary (rep a).1 = 0 :=
  (rep a).2

/-- Cup product of cocycles. -/
def cupCocycle {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : CocycleSub X p) (g : CocycleSub X q) : CocycleSub X m :=
  ⟨cup hm f.1 g.1, by
    have hf : coboundary f.1 = 0 := f.2
    have hg : coboundary g.1 = 0 := g.2
    show coboundary (cup hm f.1 g.1) = 0
    rw [coboundary_cup, hf, hg, cup_zero_left, cup_zero_right, smul_zero, add_zero]⟩

def mkH_cupCocycle_congr {X : Type*} [TopologicalSpace X] {p q m : ℕ}
    (hm : m = p + q) {f f' : CocycleSub X p} {g g' : CocycleSub X q}
    (hf : mkH f = mkH f') (hg : mkH g = mkH g') :
    mkH (cupCocycle hm f g) = mkH (cupCocycle hm f' g') := by
  rw [mkH_eq_iff] at hf hg ⊢
  have hf' : coboundary f'.1 = 0 := f'.2
  have hg' : coboundary g'.1 = 0 := g'.2
  have h1 : cup hm ((-f + f').1) g'.1 ∈ CoboundarySub X m :=
    cup_mem_coboundarySub_left hm hf hg'
  have h2 : cup hm f.1 ((-g + g').1) ∈ CoboundarySub X m :=
    cup_mem_coboundarySub_right hm f.2 hg
  have hsum := (CoboundarySub X m).add_mem h1 h2
  have heq : cup hm ((-f + f').1) g'.1 + cup hm f.1 ((-g + g').1)
      = (-cupCocycle hm f g + cupCocycle hm f' g').1 := by
    simp only [cupCocycle, AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [show (-f.1 + f'.1) = f'.1 - f.1 by abel, show (-g.1 + g'.1) = g'.1 - g.1 by abel,
      cup_sub_left, cup_sub_right]
    abel
  rwa [heq] at hsum

/-- Cup product on singular cohomology. -/
noncomputable def cupH {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (a : Cohomology X p) (b : Cohomology X q) : Cohomology X m :=
  mkH (cupCocycle hm (rep a) (rep b))

def cupH_mk {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (f : CocycleSub X p) (g : CocycleSub X q) :
    cupH hm (mkH f) (mkH g) = mkH (cupCocycle hm f g) :=
  mkH_cupCocycle_congr hm (rep_spec _) (rep_spec _)

def cupH_add_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (a a' : Cohomology X p) (b : Cohomology X q) :
    cupH hm (a + a') b = cupH hm a b + cupH hm a' b := by
  rw [← rep_spec a, ← rep_spec a', ← rep_spec b, ← mkH_add, cupH_mk, cupH_mk, cupH_mk,
    ← mkH_add]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle, AddSubgroup.coe_add]
  exact cup_add_left hm _ _ _

def cupH_add_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (a : Cohomology X p) (b b' : Cohomology X q) :
    cupH hm a (b + b') = cupH hm a b + cupH hm a b' := by
  rw [← rep_spec a, ← rep_spec b, ← rep_spec b', ← mkH_add, cupH_mk, cupH_mk, cupH_mk,
    ← mkH_add]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle, AddSubgroup.coe_add]
  exact cup_add_right hm _ _ _

def cupH_zero_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (b : Cohomology X q) : cupH hm 0 b = 0 := by
  rw [← rep_spec b, ← mkH_zero, cupH_mk]
  have : cupCocycle hm (0 : CocycleSub X p) (rep b) = 0 := by
    apply Subtype.ext
    simp [cupCocycle, cup_zero_left]
  rw [this, mkH_zero]

def cupH_zero_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (a : Cohomology X p) : cupH hm a 0 = 0 := by
  rw [← rep_spec a, ← mkH_zero, cupH_mk]
  have : cupCocycle hm (rep a) (0 : CocycleSub X q) = 0 := by
    apply Subtype.ext
    simp [cupCocycle, cup_zero_right]
  rw [this, mkH_zero]

def cupH_smul_left {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (c : ℤ) (a : Cohomology X p) (b : Cohomology X q) :
    cupH hm (c • a) b = c • cupH hm a b := by
  rw [← rep_spec a, ← rep_spec b, ← mkH_smul, cupH_mk, cupH_mk, ← mkH_smul]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle, AddSubgroup.coe_zsmul]
  exact cup_smul_left hm c _ _

def cupH_smul_right {X : Type*} [TopologicalSpace X] {p q m : ℕ} (hm : m = p + q)
    (a : Cohomology X p) (c : ℤ) (b : Cohomology X q) :
    cupH hm a (c • b) = c • cupH hm a b := by
  rw [← rep_spec a, ← rep_spec b, ← mkH_smul, cupH_mk, cupH_mk, ← mkH_smul]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle, AddSubgroup.coe_zsmul]
  exact cup_smul_right hm _ c _

def cupH_assoc {X : Type*} [TopologicalSpace X] {p q r m : ℕ}
    (hm : m = p + (q + r)) (a : Cohomology X p) (b : Cohomology X q)
    (c : Cohomology X r) :
    cupH (m := m) (by omega) (cupH (m := p + q) rfl a b) c
      = cupH hm a (cupH (m := q + r) rfl b c) := by
  rw [← rep_spec a, ← rep_spec b, ← rep_spec c, cupH_mk, cupH_mk, cupH_mk, cupH_mk]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle]
  exact cup_assoc hm _ _ _

/-- The unit class in degree-zero singular cohomology. -/
def unitH (X : Type*) [TopologicalSpace X] : Cohomology X 0 :=
  mkH ⟨unitCochain X, coboundary_unitCochain⟩

def cupH_unit_left {X : Type*} [TopologicalSpace X] {q : ℕ}
    (b : Cohomology X q) : cupH (m := q) (by omega) (unitH X) b = b := by
  rw [← rep_spec b]
  unfold unitH
  rw [cupH_mk]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle]
  exact cup_unit_left _

def cupH_unit_right {X : Type*} [TopologicalSpace X] {p : ℕ}
    (a : Cohomology X p) : cupH (m := p) (by omega) a (unitH X) = a := by
  rw [← rep_spec a]
  unfold unitH
  rw [cupH_mk]
  congr 1
  apply Subtype.ext
  simp only [cupCocycle]
  exact cup_unit_right _

/-- Pullback of a cocycle along a continuous map. -/
def pullCocycle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (f : CocycleSub Y p) : CocycleSub X p :=
  ⟨pullCochain φ f.1, by
    have hf : coboundary f.1 = 0 := f.2
    show coboundary (pullCochain φ f.1) = 0
    rw [coboundary_pullCochain, hf, pullCochain_zero]⟩

def mkH_pullCocycle_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} {f f' : CocycleSub Y p} (hf : mkH f = mkH f') :
    mkH (pullCocycle φ f) = mkH (pullCocycle φ f') := by
  rw [mkH_eq_iff] at hf ⊢
  have hmem : pullCochain φ ((-f + f').1) ∈ CoboundarySub X p := by
    rcases mem_coboundarySub_cases hf with h0 | ⟨d, h, hd, hEq⟩
    · rw [h0, pullCochain_zero]
      exact (CoboundarySub X p).zero_mem
    · subst hd
      rw [hEq, ← coboundary_pullCochain]
      exact coboundary_mem_coboundarySub _
  have heq : pullCochain φ ((-f + f').1) = (-pullCocycle φ f + pullCocycle φ f').1 := by
    simp only [pullCocycle, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      pullCochain_add, pullCochain_neg]
  rwa [heq] at hmem

/-- Pullback on singular cohomology along a continuous map. -/
noncomputable def pullH {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (a : Cohomology Y p) : Cohomology X p :=
  mkH (pullCocycle φ (rep a))

def pullH_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (f : CocycleSub Y p) :
    pullH φ (mkH f) = mkH (pullCocycle φ f) :=
  mkH_pullCocycle_congr φ (rep_spec _)

def pullH_add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (a b : Cohomology Y p) :
    pullH φ (a + b) = pullH φ a + pullH φ b := by
  rw [← rep_spec a, ← rep_spec b, ← mkH_add, pullH_mk, pullH_mk, pullH_mk, ← mkH_add]
  congr 1

def pullH_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} : pullH φ (0 : Cohomology Y p) = 0 := by
  rw [← mkH_zero, pullH_mk]
  have : pullCocycle φ (0 : CocycleSub Y p) = 0 := by
    apply Subtype.ext
    simp [pullCocycle, pullCochain_zero]
  rw [this, mkH_zero]

def pullH_smul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p : ℕ} (c : ℤ) (a : Cohomology Y p) :
    pullH φ (c • a) = c • pullH φ a := by
  rw [← rep_spec a, ← mkH_smul, pullH_mk, pullH_mk, ← mkH_smul]
  congr 1

def cupH_pullH {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p q m : ℕ} (hm : m = p + q)
    (a : Cohomology Y p) (b : Cohomology Y q) :
    cupH hm (pullH φ a) (pullH φ b) = pullH φ (cupH hm a b) := by
  rw [← rep_spec a, ← rep_spec b, pullH_mk, pullH_mk, cupH_mk, cupH_mk, pullH_mk]
  congr 1

def pullH_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (φ : C(X, Y)) (ψ : C(Y, Z)) {p : ℕ}
    (a : Cohomology Z p) :
    pullH φ (pullH ψ a) = pullH (ψ.comp φ) a := by
  rw [← rep_spec a, pullH_mk, pullH_mk, pullH_mk]
  congr 1

def pullH_id {X : Type*} [TopologicalSpace X] {p : ℕ} (a : Cohomology X p) :
    pullH (ContinuousMap.id X) a = a := by
  rw [← rep_spec a, pullH_mk]
  congr 1

def pullH_unitH {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) : pullH φ (unitH Y) = unitH X := by
  unfold unitH
  rw [pullH_mk]
  congr 1


open scoped ContDiff TensorProduct DirectSum

/-- The torus `T = (S^1)^r`. -/
abbrev Torus (r : ℕ) : Type := Fin r → Circle

/-- A concrete model for the universal principal `T`-bundle `ET`: tuples of
finite-support unit vectors in `ℂ^ℕ`, one for each circle factor. -/
abbrev ETSpace (r : ℕ) : Type :=
  { z : Fin r → ℕ → ℂ //
    (∀ a, {i | z a i ≠ 0}.Finite) ∧ ∀ a, ∑' i, ‖z a i‖ ^ 2 = 1 }

/-- The coordinatewise torus action on `ET`. -/
def torusActET {r : ℕ} (t : Torus r) (z : ETSpace r) : ETSpace r :=
  ⟨fun a i => (t a : ℂ) * z.1 a i, by
    constructor
    · intro a
      apply Set.Finite.subset (z.2.1 a)
      intro i hi
      simp only [Set.mem_setOf_eq, ne_eq, mul_eq_zero, not_or] at hi ⊢
      exact hi.2
    · intro a
      have h : ∀ i, ‖(t a : ℂ) * z.1 a i‖ ^ 2 = ‖z.1 a i‖ ^ 2 := by
        intro i
        rw [norm_mul, Circle.norm_coe, one_mul]
      simp only [h]
      exact z.2.2 a⟩

def torusActET_one {r : ℕ} (z : ETSpace r) : torusActET 1 z = z := by
  apply Subtype.ext
  funext a i
  simp [torusActET]

def torusActET_mul {r : ℕ} (s t : Torus r) (z : ETSpace r) :
    torusActET (s * t) z = torusActET s (torusActET t z) := by
  apply Subtype.ext
  funext a i
  simp [torusActET, mul_assoc]

/-- The equivalence relation on `ET` given by the torus action. -/
def etSetoid (r : ℕ) : Setoid (ETSpace r) where
  r z w := ∃ t : Torus r, w = torusActET t z
  iseqv :=
    { refl := fun z => ⟨1, (torusActET_one z).symm⟩
      symm := by
        rintro z w ⟨t, rfl⟩
        refine ⟨t⁻¹, ?_⟩
        rw [← torusActET_mul, inv_mul_cancel, torusActET_one]
      trans := by
        rintro z w u ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨t * s, (torusActET_mul t s z).symm⟩ }

/-- The classifying space `BT = ET / T`. -/
def BTSpace (r : ℕ) : Type := Quotient (etSetoid r)

instance (r : ℕ) : TopologicalSpace (BTSpace r) :=
  inferInstanceAs (TopologicalSpace (Quotient (etSetoid r)))

/-- The model space for a `2n`-dimensional manifold. -/
abbrev modelSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin (2 * n))

/-- The model with corners for a `2n`-dimensional manifold. -/
noncomputable def modelI (n : ℕ) : ModelWithCorners ℝ (modelSpace n) (modelSpace n) :=
  modelWithCornersSelf ℝ (modelSpace n)


/-- The derivative of a real-valued function on a manifold, as a real number
(using the canonical identification of the tangent space of `ℝ` with `ℝ`). -/
noncomputable def scalarDeriv {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (modelSpace n) M] (f : M → ℝ) (x : M)
    (v : TangentSpace (modelI n) x) : ℝ :=
  NormedSpace.fromTangentSpace (f x)
    (mfderiv (modelI n) (modelWithCornersSelf ℝ ℝ) f x v)

/-- A compact symplectic manifold with a Hamiltonian torus action, with all
structure spelled out concretely: a smooth closed nondegenerate 2-form `ω`,
a smooth torus action preserving `ω`, and an invariant moment map `μ`
satisfying `dμ_a = -ι_{X_a} ω` for each circle factor. -/
structure HamiltonianExample where
  r : ℕ
  n : ℕ
  hr : 0 < r
  hn : 0 < n
  M : Type
  [topM : TopologicalSpace M]
  [compactM : CompactSpace M]
  [t2M : T2Space M]
  [nonemptyM : Nonempty M]
  [chartedM : ChartedSpace (modelSpace n) M]
  smoothM : IsManifold (modelI n) ∞ M
  omegaForm : ∀ x : M, TangentSpace (modelI n) x →ₗ[ℝ] TangentSpace (modelI n) x →ₗ[ℝ] ℝ
  omega_antisymm : ∀ (x : M) (v : TangentSpace (modelI n) x), omegaForm x v v = 0
  omega_nondeg : ∀ (x : M) (v : TangentSpace (modelI n) x),
    (∀ w : TangentSpace (modelI n) x, omegaForm x v w = 0) → v = 0
  omega_smooth : ∀ V W : ∀ x : M, TangentSpace (modelI n) x,
    ContMDiff (modelI n) (modelI n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (modelI n) M)) →
    ContMDiff (modelI n) (modelI n).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (modelI n) M)) →
    ContMDiff (modelI n) (modelWithCornersSelf ℝ ℝ) ∞ (fun x => omegaForm x (V x) (W x))
  omega_closed : ∀ V W U : ∀ x : M, TangentSpace (modelI n) x,
    ContMDiff (modelI n) (modelI n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (modelI n) M)) →
    ContMDiff (modelI n) (modelI n).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (modelI n) M)) →
    ContMDiff (modelI n) (modelI n).tangent ∞ (fun x => (⟨x, U x⟩ : TangentBundle (modelI n) M)) →
    ∀ x : M,
      scalarDeriv (fun y => omegaForm y (W y) (U y)) x (V x)
        - scalarDeriv (fun y => omegaForm y (V y) (U y)) x (W x)
        + scalarDeriv (fun y => omegaForm y (V y) (W y)) x (U x)
        - omegaForm x (VectorField.mlieBracket (modelI n) V W x) (U x)
        + omegaForm x (VectorField.mlieBracket (modelI n) V U x) (W x)
        - omegaForm x (VectorField.mlieBracket (modelI n) W U x) (V x) = 0
  act : Torus r → M → M
  act_one : ∀ x : M, act 1 x = x
  act_mul : ∀ (s t : Torus r) (x : M), act (s * t) x = act s (act t x)
  act_smooth : ∀ t : Torus r, ContMDiff (modelI n) (modelI n) ∞ (act t)
  orbit_smooth : ∀ (a : Fin r) (x : M),
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelI n) ∞
      (fun s => act (Function.update 1 a (Circle.exp s)) x)
  omega_invariant : ∀ (t : Torus r) (x : M)
      (v w : TangentSpace (modelI n) x),
    omegaForm (act t x) (mfderiv (modelI n) (modelI n) (act t) x v)
        (mfderiv (modelI n) (modelI n) (act t) x w)
      = omegaForm x v w
  momentMap : M → (Fin r → ℝ)
  moment_smooth : ContMDiff (modelI n) (modelWithCornersSelf ℝ (Fin r → ℝ)) ∞ momentMap
  moment_invariant : ∀ (t : Torus r) (x : M), momentMap (act t x) = momentMap x
  hamiltonian : ∀ (a : Fin r) (x : M) (v : TangentSpace (modelI n) x),
    scalarDeriv (fun y => momentMap y a) x v
      = -omegaForm x (mfderiv (modelWithCornersSelf ℝ ℝ) (modelI n)
          (fun s => act (Function.update 1 a (Circle.exp s)) x) 0
            ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) v

instance (E : HamiltonianExample) : TopologicalSpace E.M := E.topM
instance (E : HamiltonianExample) : CompactSpace E.M := E.compactM
instance (E : HamiltonianExample) : T2Space E.M := E.t2M
instance (E : HamiltonianExample) : Nonempty E.M := E.nonemptyM
instance (E : HamiltonianExample) : ChartedSpace (modelSpace E.n) E.M := E.chartedM

/-- The equivalence relation on `ET × M` given by the diagonal torus action. -/
def borelSetoid (E : HamiltonianExample) : Setoid (ETSpace E.r × E.M) where
  r p q := ∃ t : Torus E.r, q.1 = torusActET t p.1 ∧ q.2 = E.act t p.2
  iseqv :=
    { refl := fun p => ⟨1, (torusActET_one p.1).symm, (E.act_one p.2).symm⟩
      symm := by
        rintro p q ⟨t, h1, h2⟩
        refine ⟨t⁻¹, ?_, ?_⟩
        · rw [h1, ← torusActET_mul, inv_mul_cancel, torusActET_one]
        · rw [h2, ← E.act_mul, inv_mul_cancel, E.act_one]
      trans := by
        rintro p q u ⟨s, h1, h2⟩ ⟨t, h3, h4⟩
        refine ⟨t * s, ?_, ?_⟩
        · rw [h3, h1, torusActET_mul]
        · rw [h4, h2, E.act_mul] }

/-- The Borel construction `ET ×_T M`. -/
def BorelSpace (E : HamiltonianExample) : Type := Quotient (borelSetoid E)

instance (E : HamiltonianExample) : TopologicalSpace (BorelSpace E) :=
  inferInstanceAs (TopologicalSpace (Quotient (borelSetoid E)))

/-- The projection `ET ×_T M → BT` from the Borel construction. -/
def borelProj (E : HamiltonianExample) : C(BorelSpace E, BTSpace E.r) where
  toFun := Quotient.lift (fun p => Quotient.mk'' p.1) (by
    rintro p q ⟨t, h1, -⟩
    exact Quotient.sound ⟨t, h1⟩)
  continuous_toFun :=
    (continuous_quotient_mk'.comp continuous_fst).quotient_lift _

/-- The degree-`k` part of integral equivariant cohomology
`H_T^*(M; ℤ) = H^*(ET ×_T M; ℤ)`, inside the total graded group. -/
def lhsGrade (E : HamiltonianExample) (k : ℕ) :
    Submodule ℤ (⨁ k, Cohomology (BorelSpace E) k) :=
  LinearMap.range (DirectSum.lof ℤ ℕ (fun k => Cohomology (BorelSpace E) k) k)

/-- The degree-`k` part of `H^*(M; ℤ) ⊗ ℤ[t₁, …, t_r]` (with `|tᵢ| = 2`),
inside the total graded group. -/
noncomputable def rhsGrade (E : HamiltonianExample) (k : ℕ) :
    Submodule ℤ ((⨁ p, Cohomology E.M p) ⊗[ℤ] MvPolynomial (Fin E.r) ℤ) :=
  Submodule.span ℤ {x | ∃ p q : ℕ, p + 2 * q = k ∧
    ∃ (α : Cohomology E.M p) (P : MvPolynomial (Fin E.r) ℤ),
      P.IsHomogeneous q ∧
      x = DirectSum.lof ℤ ℕ (fun p => Cohomology E.M p) p α ⊗ₜ[ℤ] P}

/-- Multiplication by the `i`-th polynomial generator on
`H^*(M; ℤ) ⊗ ℤ[t₁, …, t_r]`. -/
noncomputable def rhsMul (E : HamiltonianExample) (i : Fin E.r) :
    ((⨁ p, Cohomology E.M p) ⊗[ℤ] MvPolynomial (Fin E.r) ℤ) →ₗ[ℤ]
      ((⨁ p, Cohomology E.M p) ⊗[ℤ] MvPolynomial (Fin E.r) ℤ) :=
  TensorProduct.map LinearMap.id
    (LinearMap.mul ℤ (MvPolynomial (Fin E.r) ℤ) (MvPolynomial.X i))

/-- Cup product with a fixed degree-2 class, as a linear map on cohomology. -/
noncomputable def cupLinear {X : Type*} [TopologicalSpace X] (c : Cohomology X 2)
    (k : ℕ) : Cohomology X k →ₗ[ℤ] Cohomology X (k + 2) where
  toFun a := cupH (by omega) c a
  map_add' a b := cupH_add_right _ c a b
  map_smul' c' a := by
    simp only [RingHom.id_apply]
    exact cupH_smul_right _ c c' a

/-- The action of the `i`-th degree-2 generator of `H^*(BT; ℤ)` on integral
equivariant cohomology, by cup product with its pullback along
`ET ×_T M → BT`. -/
noncomputable def lhsMul (E : HamiltonianExample)
    (tBasis : Module.Basis (Fin E.r) ℤ (Cohomology (BTSpace E.r) 2)) (i : Fin E.r) :
    (⨁ k, Cohomology (BorelSpace E) k) →ₗ[ℤ] (⨁ k, Cohomology (BorelSpace E) k) :=
  DirectSum.toModule ℤ ℕ (⨁ k, Cohomology (BorelSpace E) k)
    (fun k => (DirectSum.lof ℤ ℕ (fun k => Cohomology (BorelSpace E) k) (k + 2)).comp
      (cupLinear (pullH (borelProj E) (tBasis i)) k))

/-- Integral equivariant formality: there is a graded isomorphism
`H^*(M; ℤ) ⊗ ℤ[t₁, …, t_r] ≅ H_T^*(M; ℤ)` intertwining multiplication by
each polynomial generator `tᵢ` with the action of the corresponding basis
class of `H²(BT; ℤ)`.  Intertwining the generators is equivalent to being
an isomorphism of graded `H^*(BT; ℤ)`-modules. -/
def Formal (E : HamiltonianExample)
    (tBasis : Module.Basis (Fin E.r) ℤ (Cohomology (BTSpace E.r) 2)) : Prop :=
  ∃ Φ : ((⨁ p, Cohomology E.M p) ⊗[ℤ] MvPolynomial (Fin E.r) ℤ) ≃ₗ[ℤ]
      (⨁ k, Cohomology (BorelSpace E) k),
    (∀ k : ℕ, Submodule.map Φ.toLinearMap (rhsGrade E k) = lhsGrade E k) ∧
    ∀ (i : Fin E.r) (x : (⨁ p, Cohomology E.M p) ⊗[ℤ] MvPolynomial (Fin E.r) ℤ),
      Φ (rhsMul E i x) = lhsMul E tBasis i (Φ x)

/-- Integral equivariant formality for Hamiltonian torus actions:
there exists a compact symplectic manifold with a Hamiltonian torus action
whose integral equivariant cohomology is not equivariantly formal, for any
choice of basis of `H²(BT; ℤ)` (i.e. any choice of polynomial generators).
This is the definite mathematical content of the MathOverflow question,
which asks for the simplest such example. -/
theorem main : ∃ E : HamiltonianExample,
    ∀ tBasis : Module.Basis (Fin E.r) ℤ (Cohomology (BTSpace E.r) 2),
      ¬ Formal E tBasis := by
  sorry


end OMA.S_mo_469093
