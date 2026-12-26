import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Local Torelli and Isotropic Holomorphic Pencil on K3 Deformations
(mo-373510.R1.H2.R1.H2.R1.H1.R1.H1)

This file reduces OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1.H1 to three independent classical
theorems on compact hyperkahler surfaces (K3 surfaces):

1. H1 (Kuranishi local Torelli and Lefschetz (1,1) for K3 surfaces): Every compact hyperkahler
   surface X is real-smoothly diffeomorphic to a compact hyperkahler surface Y carrying a
   nontrivial holomorphic polydisc-cover line bundle L = (e, g) such that both L and L⁻¹
   are effectively indecomposable and L carries a smooth Hermitian metric h whose Chern
   curvature 2-form Θ has exact wedge square (d ξ = Θ ∧ Θ, i.e., c₁(L)² = 0).
2. H2 (Hirzebruch-Riemann-Roch and Serre duality for isotropic line bundles on K3 surfaces):
   For any nontrivial holomorphic polydisc-cover line bundle L on a compact hyperkahler surface
   with exact Chern curvature square, either L or L⁻¹ has two ℂ-linearly independent
   global holomorphic sections.
3. H3 (Base-point-freeness of effectively indecomposable isotropic pencils on K3 surfaces):
   On a compact hyperkahler surface, any two ℂ-linearly independent global holomorphic sections
   of an effectively indecomposable holomorphic polydisc-cover line bundle with exact Chern
   curvature square have no common zero.

Inside main and section Helpers, we prove in Lean without extra assumptions:
- The explicit K3 intersection lattice U⊕U⊕U⊕(-E₈)⊕(-E₈) on Fin 22 is symmetric, unimodular
  (hence nondegenerate over ℝ, via an explicit integer inverse matrix), has a 3-dimensional
  positive real subspace, has a nonzero isotropic integer vector, and has a nonempty period cone.
- Every real smooth diffeomorphism between compact complex surfaces induces a smooth proper
  1-parameter submersion Step X Y (hence EqvGen Step X Y).
- Dualizing a holomorphic line bundle and its Hermitian metric (g, h) ↦ (g⁻¹, h⁻¹) preserves
  the cocycle conditions, the Hermitian metric conditions, negates the Chern curvature 2-form Θ,
  and preserves exactness of Θ ∧ Θ.
- Any two ℂ-linearly independent global holomorphic sections with no common zero on a compact
  hyperkahler surface yield a base-point-free nonconstant holomorphic pencil.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_373510 IsManifold Function Relation ContinuousAlternatingMap ContinuousLinearMap
open scoped ContDiff Manifold Topology

/-- `H1` (Kuranishi local Torelli and Lefschetz (1,1) for K3 surfaces). -/
def H1 : Prop :=
  let C2 := ComplexCoordinates 2; let M2 := ClosedComplexManifold.{0} 2; let I2 := 𝓘(ℝ, C2)
  ∀ X : M2, IsHyperkahler X → ∃ (Y : M2),
  let A := Y.carrier
  ∃ (e : A → OpenPartialHomeomorph A C2) (g : A → A → C2 → ℂ) (h : A → C2 → ℝ)
    (ξ : A → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ),
  let B a := (e a).target; let T a b w := e b ((e a).symm w)
  let Ov a b := B a ∩ (e a).symm ⁻¹' (e b).source
  let Coc (c : A → A → C2 → ℂ) := (∀ a b, AnalyticOnNhd ℂ (c a b) (Ov a b)) ∧
    (∀ a b z, z ∈ Ov a b → c a b z ≠ 0) ∧ (∀ a z, z ∈ B a → c a a z = 1) ∧
    ∀ a b d z, z ∈ Ov a b → (e a).symm z ∈ (e d).source → c b d (T a b z) * c a b z = c a d z
  let Sec (c : A → A → C2 → ℂ) (s : A → C2 → ℂ) :=
    (∀ a, AnalyticOnNhd ℂ (s a) (B a)) ∧ ∀ a b z, z ∈ Ov a b → s b (T a b z) = c a b z * s a z
  let Ind c := ∀ g₁ g₂, Coc g₁ → Coc g₂ → (∀ a b z, z ∈ Ov a b → c a b z = g₁ a b z * g₂ a b z) →
    ∀ t₁ t₂, Sec g₁ t₁ → Sec g₂ t₂ → (∃ a z, z ∈ B a ∧ t₁ a z ≠ 0) → (∃ a z, z ∈ B a ∧ t₂ a z ≠ 0) →
    (∀ a z, z ∈ B a → t₁ a z ≠ 0) ∨ ∀ a z, z ∈ B a → t₂ a z ≠ 0
  let K a := extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
    (-((fderiv ℝ (Real.log ∘ h a) w).comp ((Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ)))) (B a)
  IsHyperkahler Y ∧ Nonempty (X.carrier ≃ₘ⟮I2, I2⟯ A) ∧
  (∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω A ∧ x ∈ (e x).source ∧ ∃ z r, 0 < r ∧ B x = Metric.ball z r) ∧
  Coc g ∧ (¬ ∃ u, Sec g u ∧ ∀ a z, z ∈ B a → u a z ≠ 0) ∧ Ind g ∧ Ind (fun a b z => (g a b z)⁻¹) ∧
  (∀ a, ContDiffOn ℝ ∞ (h a) (B a)) ∧ (∀ a z, z ∈ B a → 0 < h a z) ∧
  (∀ a b z, z ∈ Ov a b → h b (T a b z) * ‖g a b z‖ ^ 2 = h a z) ∧
  (∀ a, ContDiffOn ℝ ∞ (ξ a) (B a)) ∧
  (∀ a b z, z ∈ Ov a b → (ξ b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = ξ a z) ∧
  ∀ a z, z ∈ B a → ∀ v : Fin 4 → C2, extDerivWithin (ξ a) (B a) z v =
    K a z ![v 0, v 1] * K a z ![v 2, v 3] - K a z ![v 0, v 2] * K a z ![v 1, v 3] + K a z ![v 0, v 3] * K a z ![v 1, v 2]

/-- `H2` (Hirzebruch-Riemann-Roch and Serre duality for isotropic line bundles on K3 surfaces). -/
def H2 : Prop :=
  let C2 := ComplexCoordinates 2; let M2 := ClosedComplexManifold.{0} 2
  ∀ (Y : M2), let A := Y.carrier
  ∀ (e : A → OpenPartialHomeomorph A C2) (g : A → A → C2 → ℂ) (h : A → C2 → ℝ)
    (ξ : A → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ),
  let B a := (e a).target; let T a b w := e b ((e a).symm w)
  let Ov a b := B a ∩ (e a).symm ⁻¹' (e b).source
  let Coc (c : A → A → C2 → ℂ) := (∀ a b, AnalyticOnNhd ℂ (c a b) (Ov a b)) ∧
    (∀ a b z, z ∈ Ov a b → c a b z ≠ 0) ∧ (∀ a z, z ∈ B a → c a a z = 1) ∧
    ∀ a b d z, z ∈ Ov a b → (e a).symm z ∈ (e d).source → c b d (T a b z) * c a b z = c a d z
  let Sec (c : A → A → C2 → ℂ) (s : A → C2 → ℂ) :=
    (∀ a, AnalyticOnNhd ℂ (s a) (B a)) ∧ ∀ a b z, z ∈ Ov a b → s b (T a b z) = c a b z * s a z
  let Has2 c := ∃ s₀ s₁, Sec c s₀ ∧ Sec c s₁ ∧
    ∀ c₀ c₁ : ℂ, (∀ a z, z ∈ B a → c₀ * s₀ a z + c₁ * s₁ a z = 0) → c₀ = 0 ∧ c₁ = 0
  let K a := extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
    (-((fderiv ℝ (Real.log ∘ h a) w).comp ((Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ)))) (B a)
  IsHyperkahler Y →
  (∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω A ∧ x ∈ (e x).source ∧ ∃ z r, 0 < r ∧ B x = Metric.ball z r) →
  Coc g → (¬ ∃ u, Sec g u ∧ ∀ a z, z ∈ B a → u a z ≠ 0) →
  (∀ a, ContDiffOn ℝ ∞ (h a) (B a)) → (∀ a z, z ∈ B a → 0 < h a z) →
  (∀ a b z, z ∈ Ov a b → h b (T a b z) * ‖g a b z‖ ^ 2 = h a z) →
  (∀ a, ContDiffOn ℝ ∞ (ξ a) (B a)) →
  (∀ a b z, z ∈ Ov a b → (ξ b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = ξ a z) →
  (∀ a z, z ∈ B a → ∀ v : Fin 4 → C2, extDerivWithin (ξ a) (B a) z v =
    K a z ![v 0, v 1] * K a z ![v 2, v 3] - K a z ![v 0, v 2] * K a z ![v 1, v 3] + K a z ![v 0, v 3] * K a z ![v 1, v 2]) →
  Has2 g ∨ Has2 (fun a b z => (g a b z)⁻¹)

/-- `H3` (Base-point-freeness of effectively indecomposable isotropic pencils on K3 surfaces). -/
def H3 : Prop :=
  let C2 := ComplexCoordinates 2; let M2 := ClosedComplexManifold.{0} 2
  ∀ (Y : M2), let A := Y.carrier
  ∀ (e : A → OpenPartialHomeomorph A C2) (g : A → A → C2 → ℂ) (h : A → C2 → ℝ)
    (ξ : A → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ) (s₀ s₁ : A → C2 → ℂ),
  let B a := (e a).target; let T a b w := e b ((e a).symm w)
  let Ov a b := B a ∩ (e a).symm ⁻¹' (e b).source
  let Coc (c : A → A → C2 → ℂ) := (∀ a b, AnalyticOnNhd ℂ (c a b) (Ov a b)) ∧
    (∀ a b z, z ∈ Ov a b → c a b z ≠ 0) ∧ (∀ a z, z ∈ B a → c a a z = 1) ∧
    ∀ a b d z, z ∈ Ov a b → (e a).symm z ∈ (e d).source → c b d (T a b z) * c a b z = c a d z
  let Sec (c : A → A → C2 → ℂ) (s : A → C2 → ℂ) :=
    (∀ a, AnalyticOnNhd ℂ (s a) (B a)) ∧ ∀ a b z, z ∈ Ov a b → s b (T a b z) = c a b z * s a z
  let Ind c := ∀ g₁ g₂, Coc g₁ → Coc g₂ → (∀ a b z, z ∈ Ov a b → c a b z = g₁ a b z * g₂ a b z) →
    ∀ t₁ t₂, Sec g₁ t₁ → Sec g₂ t₂ → (∃ a z, z ∈ B a ∧ t₁ a z ≠ 0) → (∃ a z, z ∈ B a ∧ t₂ a z ≠ 0) →
    (∀ a z, z ∈ B a → t₁ a z ≠ 0) ∨ ∀ a z, z ∈ B a → t₂ a z ≠ 0
  let K a := extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
    (-((fderiv ℝ (Real.log ∘ h a) w).comp ((Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ)))) (B a)
  IsHyperkahler Y →
  (∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω A ∧ x ∈ (e x).source ∧ ∃ z r, 0 < r ∧ B x = Metric.ball z r) →
  Coc g → Ind g →
  (∀ a, ContDiffOn ℝ ∞ (h a) (B a)) → (∀ a z, z ∈ B a → 0 < h a z) →
  (∀ a b z, z ∈ Ov a b → h b (T a b z) * ‖g a b z‖ ^ 2 = h a z) →
  (∀ a, ContDiffOn ℝ ∞ (ξ a) (B a)) →
  (∀ a b z, z ∈ Ov a b → (ξ b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = ξ a z) →
  (∀ a z, z ∈ B a → ∀ v : Fin 4 → C2, extDerivWithin (ξ a) (B a) z v =
    K a z ![v 0, v 1] * K a z ![v 2, v 3] - K a z ![v 0, v 2] * K a z ![v 1, v 3] + K a z ![v 0, v 3] * K a z ![v 1, v 2]) →
  Sec g s₀ → Sec g s₁ →
  (∀ c₀ c₁ : ℂ, (∀ a z, z ∈ B a → c₀ * s₀ a z + c₁ * s₁ a z = 0) → c₀ = 0 ∧ c₁ = 0) →
  ∀ a z, z ∈ B a → s₀ a z ≠ 0 ∨ s₁ a z ≠ 0

section Helpers

private abbrev C2 := ComplexCoordinates 2
private abbrev M2 := ClosedComplexManifold.{0} 2

/-! Part 1: Explicit K3 lattice U⊕U⊕U⊕(-E₈)⊕(-E₈) on Fin 22 -/

private def e8Mat (a b : Fin 8) : ℤ :=
  if a = b then -2
  else if (a.1 + 1 = b.1 ∧ b.1 < 7) ∨ (b.1 + 1 = a.1 ∧ a.1 < 7) ∨
      (a.1 = 2 ∧ b.1 = 7) ∨ (a.1 = 7 ∧ b.1 = 2) then 1
  else 0

private def e8InvRow (a : Fin 8) : Fin 8 → ℤ :=
  match a with
  | 0 => ![-4, -7, -10, -8, -6, -4, -2, -5]
  | 1 => ![-7, -14, -20, -16, -12, -8, -4, -10]
  | 2 => ![-10, -20, -30, -24, -18, -12, -6, -15]
  | 3 => ![-8, -16, -24, -20, -15, -10, -5, -12]
  | 4 => ![-6, -12, -18, -15, -12, -8, -4, -9]
  | 5 => ![-4, -8, -12, -10, -8, -6, -3, -6]
  | 6 => ![-2, -4, -6, -5, -4, -3, -2, -3]
  | 7 => ![-5, -10, -15, -12, -9, -6, -3, -8]

private def k3Q (i j : Fin 22) : ℤ :=
  if i.1 < 6 ∧ j.1 < 6 then
    if i.1 / 2 = j.1 / 2 ∧ i.1 % 2 ≠ j.1 % 2 then 1 else 0
  else if h1 : 6 ≤ i.1 ∧ i.1 < 14 ∧ 6 ≤ j.1 ∧ j.1 < 14 then
    e8Mat ⟨i.1 - 6, by omega⟩ ⟨j.1 - 6, by omega⟩
  else if h2 : 14 ≤ i.1 ∧ 14 ≤ j.1 then
    e8Mat ⟨i.1 - 14, by omega⟩ ⟨j.1 - 14, by omega⟩
  else 0

private def k3QInv (i j : Fin 22) : ℤ :=
  if i.1 < 6 ∧ j.1 < 6 then
    if i.1 / 2 = j.1 / 2 ∧ i.1 % 2 ≠ j.1 % 2 then 1 else 0
  else if h1 : 6 ≤ i.1 ∧ i.1 < 14 ∧ 6 ≤ j.1 ∧ j.1 < 14 then
    e8InvRow ⟨i.1 - 6, by omega⟩ ⟨j.1 - 6, by omega⟩
  else if h2 : 14 ≤ i.1 ∧ 14 ≤ j.1 then
    e8InvRow ⟨i.1 - 14, by omega⟩ ⟨j.1 - 14, by omega⟩
  else 0

private lemma k3Q_symm : ∀ i j : Fin 22, k3Q i j = k3Q j i := by
  decide

private lemma k3Q_mul_inv : ∀ i k : Fin 22,
    (∑ j : Fin 22, k3Q i j * k3QInv j k) = if i = k then 1 else 0 := by
  decide

private lemma k3Q_nondeg :
    ∀ v : Fin 22 → ℝ,
      (∀ w : Fin 22 → ℝ, (∑ i : Fin 22, ∑ j : Fin 22, v i * (k3Q i j : ℝ) * w j) = 0) →
      v = 0 := by
  intro v hv
  funext k
  have h := hv (fun j => (k3QInv j k : ℝ))
  have hswap : (∑ i : Fin 22, ∑ j : Fin 22, v i * (k3Q i j : ℝ) * (k3QInv j k : ℝ)) =
      ∑ i : Fin 22, v i * (∑ j : Fin 22, (k3Q i j : ℝ) * (k3QInv j k : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hswap] at h
  have hdelta : ∀ i : Fin 22,
      (∑ j : Fin 22, (k3Q i j : ℝ) * (k3QInv j k : ℝ)) = if i = k then 1 else 0 := by
    intro i
    have hi := congr_arg (fun z : ℤ => (z : ℝ)) (k3Q_mul_inv i k)
    push_cast at hi
    simpa [apply_ite] using hi
  simp only [hdelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

private def k3PosVecZ (k : Fin 3) (i : Fin 22) : ℤ :=
  if i.1 = 2 * k.1 ∨ i.1 = 2 * k.1 + 1 then 1 else 0

private def k3PosVec (k : Fin 3) : Fin 22 → ℝ :=
  fun i => (k3PosVecZ k i : ℝ)

private lemma k3Q_pos_evalZ : ∀ a b : Fin 3,
    (∑ i : Fin 22, ∑ j : Fin 22, k3PosVecZ a i * k3Q i j * k3PosVecZ b j) =
      if a = b then 2 else 0 := by
  decide

private lemma k3Q_pos_eval (a b : Fin 3) :
    (∑ i : Fin 22, ∑ j : Fin 22, k3PosVec a i * (k3Q i j : ℝ) * k3PosVec b j) =
      if a = b then 2 else 0 := by
  have h := congr_arg (fun z : ℤ => (z : ℝ)) (k3Q_pos_evalZ a b)
  push_cast at h
  simpa [k3PosVec, apply_ite] using h

private lemma k3Q_pos_evalC (a b : Fin 3) :
    (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ a i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ b j : ℂ)) =
      if a = b then 2 else 0 := by
  have h := congr_arg (fun z : ℤ => (z : ℂ)) (k3Q_pos_evalZ a b)
  push_cast at h
  simpa [apply_ite] using h

private lemma k3Q_pos3 :
    ∃ p : Fin 3 → Fin 22 → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 →
      0 < ∑ i : Fin 22, ∑ j : Fin 22,
        (∑ k : Fin 3, c k • p k) i * (k3Q i j : ℝ) * (∑ k : Fin 3, c k • p k) j := by
  refine ⟨k3PosVec, fun c hc => ?_⟩
  have hexpand :
      (∑ i : Fin 22, ∑ j : Fin 22,
        (∑ k : Fin 3, c k • k3PosVec k) i * (k3Q i j : ℝ) * (∑ l : Fin 3, c l • k3PosVec l) j) =
      ∑ k : Fin 3, ∑ l : Fin 3, c k * c l *
        (∑ i : Fin 22, ∑ j : Fin 22, k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : Fin 22, ∑ j : Fin 22,
          (∑ k : Fin 3, c k * k3PosVec k i) * (k3Q i j : ℝ) * (∑ l : Fin 3, c l * k3PosVec l j)
        = ∑ i : Fin 22, ∑ j : Fin 22, ∑ k : Fin 3, ∑ l : Fin 3,
            c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 22, ∑ j : Fin 22,
            c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) := by
          calc
            ∑ i : Fin 22, ∑ j : Fin 22, ∑ k : Fin 3, ∑ l : Fin 3,
                c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j)
              = ∑ i : Fin 22, ∑ k : Fin 3, ∑ j : Fin 22, ∑ l : Fin 3,
                  c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin 3, ∑ i : Fin 22, ∑ j : Fin 22, ∑ l : Fin 3,
                  c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) :=
                Finset.sum_comm
            _ = ∑ k : Fin 3, ∑ i : Fin 22, ∑ l : Fin 3, ∑ j : Fin 22,
                  c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 22, ∑ j : Fin 22,
                  c k * c l * (k3PosVec k i * (k3Q i j : ℝ) * k3PosVec l j) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [hexpand]
  simp only [k3Q_pos_eval, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hne : ∃ k : Fin 3, c k ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  rcases hne with ⟨k₀, hk₀⟩
  have hpos_k₀ : 0 < c k₀ * c k₀ * 2 := by nlinarith [mul_self_pos.mpr hk₀]
  have hnonneg : ∀ k : Fin 3, 0 ≤ c k * c k * 2 := fun k => by nlinarith [mul_self_nonneg (c k)]
  exact lt_of_lt_of_le hpos_k₀ (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ k₀))

private lemma k3Q_iso :
    ∃ e : Fin 22 → ℤ, e ≠ 0 ∧ (∑ i : Fin 22, ∑ j : Fin 22, e i * k3Q i j * e j) = 0 := by
  refine ⟨Pi.single 0 1, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · decide

private def k3PerPt : Fin 22 → ℂ :=
  fun i => (k3PosVecZ 0 i : ℂ) + Complex.I * (k3PosVecZ 1 i : ℂ)

private lemma k3Q_per_exists :
    ∃ η : Fin 22 → ℂ, η ∈ (Set.univ : Set (Fin 22 → ℂ)) ∧
      (∑ i : Fin 22, ∑ j : Fin 22, η i * (k3Q i j : ℂ) * η j) = 0 ∧
      0 < (∑ i : Fin 22, ∑ j : Fin 22, η i * (k3Q i j : ℂ) * star η j).re := by
  refine ⟨k3PerPt, Set.mem_univ _, ?_, ?_⟩
  · have hsum :
        (∑ i : Fin 22, ∑ j : Fin 22, k3PerPt i * (k3Q i j : ℂ) * k3PerPt j) =
        (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 0 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 0 j : ℂ)) +
        Complex.I * (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 0 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 1 j : ℂ)) +
        Complex.I * (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 1 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 0 j : ℂ)) +
        (Complex.I * Complex.I) * (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 1 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 1 j : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [k3PerPt]
      ring
    rw [hsum, k3Q_pos_evalC 0 0, k3Q_pos_evalC 0 1, k3Q_pos_evalC 1 0, k3Q_pos_evalC 1 1]
    simp [Complex.I_mul_I]
  · have hstar : ∀ j : Fin 22, star (k3PerPt j) = (k3PosVecZ 0 j : ℂ) - Complex.I * (k3PosVecZ 1 j : ℂ) := by
      intro j
      simp [k3PerPt, sub_eq_add_neg]
    have hsum :
        (∑ i : Fin 22, ∑ j : Fin 22, k3PerPt i * (k3Q i j : ℂ) * star k3PerPt j) =
        (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 0 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 0 j : ℂ)) -
        Complex.I * (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 0 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 1 j : ℂ)) +
        Complex.I * (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 1 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 0 j : ℂ)) -
        (Complex.I * Complex.I) * (∑ i : Fin 22, ∑ j : Fin 22, (k3PosVecZ 1 i : ℂ) * (k3Q i j : ℂ) * (k3PosVecZ 1 j : ℂ)) := by
      simp only [Pi.star_apply, hstar, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [k3PerPt]
      ring
    rw [hsum, k3Q_pos_evalC 0 0, k3Q_pos_evalC 0 1, k3Q_pos_evalC 1 0, k3Q_pos_evalC 1 1]
    simp [Complex.I_mul_I]

/-! Part 2: Real smooth diffeomorphism implies smooth proper 1-parameter submersion Step -/

noncomputable section

private abbrev I2 := 𝓘(ℝ, C2)

private lemma closedComplexManifold_isManifoldReal (X : M2) :
    IsManifold I2 ∞ X.carrier := by
  refine isManifold_of_contDiffOn I2 ∞ X.carrier fun e e' he he' => ?_
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C2)) he he').1
  have hcont : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  have hreal : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    (hcont.restrict_scalars ℝ).of_le le_top
  simpa using hreal

private lemma diffeomorph_pullback_chart_mem_maximalAtlas
    {X Y : M2} [IsManifold I2 ∞ X.carrier] [IsManifold I2 ∞ Y.carrier]
    (d : X.carrier ≃ₘ⟮I2, I2⟯ Y.carrier) (y : Y.carrier) :
    (d.symm.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt C2 (d.symm y))) ∈
      maximalAtlas I2 ∞ Y.carrier := by
  let ψ := d.symm.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt C2 (d.symm y))
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e he
  have hcomp1 : ContDiffOn ℝ ∞ (ψ.symm ≫ₕ e) (ψ.symm ≫ₕ e).source := by
    intro z hz
    have hz1 : z ∈ (chartAt C2 (d.symm y)).target := hz.1.1
    have hx_src : (chartAt C2 (d.symm y)).symm z ∈ (chartAt C2 (d.symm y)).source :=
      (chartAt C2 (d.symm y)).map_target hz1
    have hy_src : d ((chartAt C2 (d.symm y)).symm z) ∈ e.source := hz.2
    have hchX : chartAt C2 (d.symm y) ∈ maximalAtlas I2 ∞ X.carrier :=
      chart_mem_maximalAtlas _
    have hchY : e ∈ maximalAtlas I2 ∞ Y.carrier := subset_maximalAtlas he
    have hmd := (contMDiffAt_iff_of_mem_maximalAtlas hchX hchY hx_src hy_src).mp
      (d.contMDiff ((chartAt C2 (d.symm y)).symm z))
    have hcd := hmd.2
    rw [modelWithCornersSelf_coe, Set.range_id] at hcd
    change ContDiffWithinAt ℝ ∞ (ψ.symm ≫ₕ e) Set.univ
      ((chartAt C2 (d.symm y)) ((chartAt C2 (d.symm y)).symm z)) at hcd
    rw [(chartAt C2 (d.symm y)).right_inv hz1] at hcd
    exact hcd.mono (Set.subset_univ _)
  have hcomp2 : ContDiffOn ℝ ∞ (e.symm ≫ₕ ψ) (e.symm ≫ₕ ψ).source := by
    intro z hz
    have hz1 : z ∈ e.target := hz.1
    have hy_src : e.symm z ∈ e.source := e.map_target hz1
    have hx_src : d.symm (e.symm z) ∈ (chartAt C2 (d.symm y)).source := hz.2.2
    have hchY : e ∈ maximalAtlas I2 ∞ Y.carrier := subset_maximalAtlas he
    have hchX : chartAt C2 (d.symm y) ∈ maximalAtlas I2 ∞ X.carrier :=
      chart_mem_maximalAtlas _
    have hmd := (contMDiffAt_iff_of_mem_maximalAtlas hchY hchX hy_src hx_src).mp
      (d.symm.contMDiff (e.symm z))
    have hcd := hmd.2
    rw [modelWithCornersSelf_coe, Set.range_id] at hcd
    change ContDiffWithinAt ℝ ∞ (e.symm ≫ₕ ψ) Set.univ (e (e.symm z)) at hcd
    rw [e.right_inv hz1] at hcd
    exact hcd.mono (Set.subset_univ _)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [contDiffGroupoid, contDiffPregroupoid, ψ] using hcomp1
  · simpa [contDiffGroupoid, contDiffPregroupoid, ψ] using hcomp2
  · simpa [contDiffGroupoid, contDiffPregroupoid, ψ] using hcomp2
  · simpa [contDiffGroupoid, contDiffPregroupoid, ψ] using hcomp1

private lemma diffeomorph_implies_step {X Y : M2} (d : X.carrier ≃ₘ⟮I2, I2⟯ Y.carrier) :
    let IsFib (M : M2) (E : Type) [TopologicalSpace E] [ChartedSpace (ℝ × C2) E]
      (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) :=
      Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 𝓘(ℝ, ℝ × C2) ∞ ι ∧
      ∀ x, ∃ φ ∈ maximalAtlas 𝓘(ℝ, ℝ × C2) ∞ E, ∃ ψ ∈ maximalAtlas I2 ∞ M.carrier, ι x ∈ φ.source ∧
      x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧ ∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x'
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold 𝓘(ℝ, ℝ × C2) ∞ E) (π : E → ℝ) (ι₀ : X.carrier → E)
      (ι₁ : Y.carrier → E), IsProperMap π ∧
      (∀ p, ∃ φ ∈ maximalAtlas 𝓘(ℝ, ℝ × C2) ∞ E, p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib X E π 0 ι₀ ∧ IsFib Y E π 1 ι₁ := by
  have : IsManifold I2 ∞ X.carrier := closedComplexManifold_isManifoldReal X
  have : IsManifold I2 ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
  let hc : ChartedSpace (ℝ × C2) (ℝ × X.carrier) := prodChartedSpace ℝ ℝ C2 X.carrier
  have hprod : IsManifold 𝓘(ℝ, ℝ × C2) ∞ (ℝ × X.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod I2) ∞ (ℝ × X.carrier))
  refine ⟨ℝ × X.carrier, inferInstance, inferInstance, inferInstance, hc, hprod,
    Prod.fst, fun x => ((0 : ℝ), x), fun y => ((1 : ℝ), d.symm y),
    isProperMap_fst_of_compactSpace, ?_, ?_, ?_⟩
  · intro p
    refine ⟨hc.chartAt p, ?_, hc.mem_chart_source p, fun q _ => rfl⟩
    rw [modelWithCornersSelf_prod]
    exact chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ).prod I2) p
  · refine ⟨fun x₁ x₂ h => congr_arg Prod.snd h, by ext ⟨t, x⟩; simp [eq_comm], ?_, ?_⟩
    · rw [modelWithCornersSelf_prod]
      exact (contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id
    · intro x
      refine ⟨hc.chartAt ((0 : ℝ), x), ?_,
        chartAt C2 x, chart_mem_maximalAtlas _,
        hc.mem_chart_source ((0 : ℝ), x), mem_chart_source _ x,
        fun q _ => rfl, fun x' hx' => ⟨⟨trivial, hx'⟩, rfl⟩⟩
      rw [modelWithCornersSelf_prod]
      exact chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ).prod I2) ((0 : ℝ), x)
  · refine ⟨fun y₁ y₂ h => d.symm.injective (congr_arg Prod.snd h), ?_, ?_, ?_⟩
    · ext ⟨t, x⟩
      constructor
      · rintro ⟨y, hy⟩
        have ht : (1 : ℝ) = t := congr_arg Prod.fst hy
        exact ht.symm
      · intro ht
        have ht' : t = 1 := ht
        subst ht'
        exact ⟨d x, by simp⟩
    · rw [modelWithCornersSelf_prod]
      exact (contMDiff_const (c := (1 : ℝ))).prodMk d.symm.contMDiff
    · intro y
      let ψ := d.symm.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt C2 (d.symm y))
      refine ⟨hc.chartAt ((1 : ℝ), d.symm y), ?_,
        ψ, diffeomorph_pullback_chart_mem_maximalAtlas d y,
        hc.mem_chart_source ((1 : ℝ), d.symm y),
        ⟨trivial, mem_chart_source _ (d.symm y)⟩,
        fun q _ => rfl,
        fun y' hy' => ⟨⟨trivial, hy'.2⟩, rfl⟩⟩
      rw [modelWithCornersSelf_prod]
      exact chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ).prod I2) ((1 : ℝ), d.symm y)

/-! Part 3: Dual line bundle, dual Hermitian metric, and Chern curvature negation -/

private lemma invCoc_isCoc {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {g : Y.carrier → Y.carrier → C2 → ℂ}
    (hg_an : ∀ a b, AnalyticOnNhd ℂ (g a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hg_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → g a b z ≠ 0)
    (hg_id : ∀ a z, z ∈ (e a).target → g a a z = 1)
    (hg_coc : ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (e a).symm z ∈ (e d).source → g b d (e b ((e a).symm z)) * g a b z = g a d z) :
    (∀ a b, AnalyticOnNhd ℂ (fun z => (g a b z)⁻¹) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) ∧
    (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → (g a b z)⁻¹ ≠ 0) ∧
    (∀ a z, z ∈ (e a).target → (g a a z)⁻¹ = 1) ∧
    ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → (e a).symm z ∈ (e d).source →
      (g b d (e b ((e a).symm z)))⁻¹ * (g a b z)⁻¹ = (g a d z)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b z hz
    exact (hg_an a b z hz).inv (hg_ne a b z hz)
  · intro a b z hz
    exact inv_ne_zero (hg_ne a b z hz)
  · intro a z hz
    rw [hg_id a z hz, inv_one]
  · intro a b d z hab hd
    rw [← mul_inv, hg_coc a b d z hab hd]

private lemma invMet_isHerm {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {g : Y.carrier → Y.carrier → C2 → ℂ}
    {h : Y.carrier → C2 → ℝ}
    (hh_sm : ∀ a, ContDiffOn ℝ ∞ (h a) (e a).target)
    (hh_pos : ∀ a z, z ∈ (e a).target → 0 < h a z)
    (hh_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      h b (e b ((e a).symm z)) * ‖g a b z‖ ^ 2 = h a z) :
    (∀ a, ContDiffOn ℝ ∞ (fun z => (h a z)⁻¹) (e a).target) ∧
    (∀ a z, z ∈ (e a).target → 0 < (h a z)⁻¹) ∧
    ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (h b (e b ((e a).symm z)))⁻¹ * ‖(g a b z)⁻¹‖ ^ 2 = (h a z)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (hh_sm a).inv fun z hz => (hh_pos a z hz).ne'
  · intro a z hz
    exact inv_pos.mpr (hh_pos a z hz)
  · intro a b z hz
    rw [norm_inv, inv_pow, ← mul_inv, hh_tr a b z hz]

private lemma invMet_curv_neg {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {h : Y.carrier → C2 → ℝ}
    (a : Y.carrier) {z : C2} (hz : z ∈ (e a).target) :
    let J := (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => (h a u)⁻¹) w).comp J))) (e a).target z =
    - extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h a) w).comp J))) (e a).target z := by
  intro J
  have hlog : (Real.log ∘ fun u => (h a u)⁻¹) = -(Real.log ∘ h a) := by
    funext u
    exact Real.log_inv (h a u)
  have hform :
      (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (-((fderiv ℝ (Real.log ∘ fun u => (h a u)⁻¹) w).comp J))) =
      fun w => (-1 : ℝ) • ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (-((fderiv ℝ (Real.log ∘ h a) w).comp J)) := by
    funext w
    rw [hlog, fderiv_neg]
    ext v
    simp
  rw [hform, extDerivWithin_fun_smul (-1 : ℝ) _ ((e a).open_target.uniqueDiffWithinAt hz),
    neg_one_smul]

private lemma invMet_exact_curv_sq {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {h : Y.carrier → C2 → ℝ}
    {ξ : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ}
    (hex : let J := (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ
      let K a := extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (-((fderiv ℝ (Real.log ∘ h a) w).comp J))) (e a).target
      ∀ a z, z ∈ (e a).target → ∀ v : Fin 4 → C2, extDerivWithin (ξ a) (e a).target z v =
        K a z ![v 0, v 1] * K a z ![v 2, v 3] -
        K a z ![v 0, v 2] * K a z ![v 1, v 3] +
        K a z ![v 0, v 3] * K a z ![v 1, v 2]) :
    let J := (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ
    let K' a := extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => (h a u)⁻¹) w).comp J))) (e a).target
    ∀ a z, z ∈ (e a).target → ∀ v : Fin 4 → C2, extDerivWithin (ξ a) (e a).target z v =
      K' a z ![v 0, v 1] * K' a z ![v 2, v 3] -
      K' a z ![v 0, v 2] * K' a z ![v 1, v 3] +
      K' a z ![v 0, v 3] * K' a z ![v 1, v 2] := by
  intro J K' a z hz v
  have hneg := invMet_curv_neg (e := e) (h := h) a hz
  dsimp only at hneg hex
  dsimp only [K', J]
  rw [hex a z hz v, hneg]
  simp only [ContinuousAlternatingMap.neg_apply]
  ring

/-! Part 4: Base-point-free holomorphic pencil from two linearly independent sections -/

private lemma pencil_of_bpf_sections {Y : M2}
    (hY : IsHyperkahler Y)
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {c : Y.carrier → Y.carrier → C2 → ℂ}
    {s₀ s₁ : Y.carrier → C2 → ℂ}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source)
    (hc_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → c a b z ≠ 0)
    (hs0_an : ∀ a, AnalyticOnNhd ℂ (s₀ a) (e a).target)
    (hs0_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      s₀ b (e b ((e a).symm z)) = c a b z * s₀ a z)
    (hs1_an : ∀ a, AnalyticOnNhd ℂ (s₁ a) (e a).target)
    (hs1_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      s₁ b (e b ((e a).symm z)) = c a b z * s₁ a z)
    (hind : ∀ c₀ c₁ : ℂ, (∀ a z, z ∈ (e a).target → c₀ * s₀ a z + c₁ * s₁ a z = 0) → c₀ = 0 ∧ c₁ = 0)
    (hbpf : ∀ a z, z ∈ (e a).target → s₀ a z ≠ 0 ∨ s₁ a z ≠ 0) :
    ∃ (e' : Y.carrier → OpenPartialHomeomorph Y.carrier C2) (s : Y.carrier → C2 → ℂ × ℂ),
      (∀ x, e' x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e' x).source) ∧
      (∀ a, AnalyticOnNhd ℂ (s a) (e' a).target) ∧
      (∀ a b z, z ∈ (e' a).target → (e' a).symm z ∈ (e' b).source →
        ∃ k : ℂ, k ≠ 0 ∧ s b (e' b ((e' a).symm z)) = k • s a z) ∧
      (∀ a z, z ∈ (e' a).target → s a z ≠ 0) ∧
      ∃ a b z w, z ∈ (e' a).target ∧ w ∈ (e' b).target ∧
        (s a z).1 * (s b w).2 ≠ (s a z).2 * (s b w).1 := by
  refine ⟨e, fun a z => (s₀ a z, s₁ a z), he, ?_, ?_, ?_, ?_⟩
  · intro a z hz
    exact (hs0_an a z hz).prod (hs1_an a z hz)
  · intro a b z hza hzb
    refine ⟨c a b z, hc_ne a b z ⟨hza, hzb⟩, ?_⟩
    exact Prod.ext (hs0_tr a b z ⟨hza, hzb⟩) (hs1_tr a b z ⟨hza, hzb⟩)
  · intro a z hz hzero
    rcases hbpf a z hz with h0 | h1
    · exact h0 (congr_arg Prod.fst hzero)
    · exact h1 (congr_arg Prod.snd hzero)
  · have hneY : Nonempty Y.carrier := by
      have := hY.1
      exact PathConnectedSpace.nonempty
    rcases hneY with ⟨b₀⟩
    let w₀ : C2 := e b₀ b₀
    have hw₀ : w₀ ∈ (e b₀).target := (e b₀).map_source (he b₀).2
    by_contra hall
    push Not at hall
    have hlin : ∀ a z, z ∈ (e a).target → s₁ b₀ w₀ * s₀ a z + (-s₀ b₀ w₀) * s₁ a z = 0 := by
      intro a z hz
      have hdet := hall a b₀ z w₀ hz hw₀
      linear_combination hdet
    obtain ⟨h1z, h0z⟩ := hind (s₁ b₀ w₀) (-s₀ b₀ w₀) hlin
    have h0z' : s₀ b₀ w₀ = 0 := neg_eq_zero.mp h0z
    rcases hbpf b₀ w₀ hw₀ with h0 | h1
    · exact h0 h0z'
    · exact h1 h1z

end

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 X hX
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  dsimp only at h1 h2 h3
  refine ⟨22, k3Q, Set.univ, k3Q_symm, k3Q_nondeg, k3Q_pos3, k3Q_iso, isOpen_univ,
    k3Q_per_exists, ?_⟩
  intro _η _hηU _hηPer _hα
  rcases h1 X hX with
    ⟨Y, e, g, h, ξ, hY, ⟨d⟩, he, hg_coc, hg_nt, hg_ind, hgi_ind,
      hh_sm, hh_pos, hh_tr, hξ_sm, hξ_tr, hξ_ex⟩
  have he' : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source :=
    fun x => ⟨(he x).1, (he x).2.1⟩
  have hsec := h2 Y e g h ξ hY he hg_coc hg_nt hh_sm hh_pos hh_tr hξ_sm hξ_tr hξ_ex
  rcases hsec with ⟨s₀, s₁, hs0, hs1, hind⟩ | ⟨s₀, s₁, hs0, hs1, hind⟩
  · have hbpf := h3 Y e g h ξ s₀ s₁ hY he hg_coc hg_ind hh_sm hh_pos hh_tr
      hξ_sm hξ_tr hξ_ex hs0 hs1 hind
    exact ⟨Y, hY, EqvGen.rel X Y (diffeomorph_implies_step d),
      pencil_of_bpf_sections hY he' hg_coc.2.1 hs0.1 hs0.2 hs1.1 hs1.2 hind hbpf⟩
  · have hgi_coc := invCoc_isCoc hg_coc.1 hg_coc.2.1 hg_coc.2.2.1 hg_coc.2.2.2
    have hhi_herm := invMet_isHerm hh_sm hh_pos hh_tr
    have hξ_ex' := invMet_exact_curv_sq hξ_ex
    have hbpf := h3 Y e (fun a b z => (g a b z)⁻¹) (fun a z => (h a z)⁻¹) ξ s₀ s₁
      hY he hgi_coc hgi_ind hhi_herm.1 hhi_herm.2.1 hhi_herm.2.2
      hξ_sm hξ_tr hξ_ex' hs0 hs1 hind
    exact ⟨Y, hY, EqvGen.rel X Y (diffeomorph_implies_step d),
      pencil_of_bpf_sections hY he' hgi_coc.2.1 hs0.1 hs0.2 hs1.1 hs1.2 hind hbpf⟩

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1
