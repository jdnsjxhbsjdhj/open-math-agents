import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2

Formalizes the Bhargava-Shankar (2013) representation V_5 = 5 otimes Lambda^2(5) of
G5Tilde = {(g1, g2) in GL_5 x GL_5 : det(g1) * det(g2)^2 = 1} and reduces the positive-discriminant
congruence-class nontrivial 5-Selmer upper bound (4*A^3 + 27*B^2 < 0, real volume fraction 1/5)
to four independent pillars:
1. H1: Exact finite-field density of G5(Z/pZ) = SL_5(Z/pZ) x SL_5(Z/pZ) for every prime p.
2. H2: Exact Archimedean real volume integral of the positive-discriminant height locus
   {(A, B) : 4|A|^3 <= H, 27 B^2 <= H, 4 A^3 + 27 B^2 < 0} equals (1/5) * 2^(4/3) * 3^(-3/2) * H^(5/6).
3. H3: Bhargava-Shankar / Fisher 5-Selmer parametrization injecting nontrivial elements of
   the cohomological 5-Selmer group Sel_5(E) into nontrivial everywhere locally soluble
   G5Tilde(Q)-orbits in the G5Tilde(C)-orbit of the canonical Kostant 5-covering vStd(E.A, E.B).
4. H4: Finite-prime-sieve geometry-of-numbers orbit count up to height H with Tamagawa factor 5,
   positive-discriminant Archimedean volume integral, Siegel volume (zeta(2)*zeta(3)*zeta(4)*zeta(5))^2,
   and finite local density product over p < N.

Unconditionally proved inside this file:
- Exact group-action axioms (identity, associativity, equivalence relation, preservation of
  skew-symmetry and rank <= 2 local solubility over any characteristic-0 field K) for G5Tilde(Q)
  acting on V5(Q).
- Explicit Kostant / trivial 5-covering vStd(A, B) in V5(Q), proving unconditionally that its
  five 4x4 principal Pfaffians on x_0 = 1 characterize the affine Weierstrass curve
  y^2 = x^3 + A*x + B (with x_3 = x^2, x_4 = x*y), on x_0 = 0 have unique projective point
  O_E = [0 : 0 : 0 : 0 : 1], and that vStd(A, B) is soluble at O_E over every char-0 field K.
- Exact Tamagawa-Euler product convergence for SL_5 x SL_5:
  (zeta(2)*zeta(3)*zeta(4)*zeta(5))^2 * prod_{p < M} ((1-p^-2)(1-p^-3)(1-p^-4)(1-p^-5))^2 -> 1.
- main: combines H1, H2, H3, and H4 via the SL_5 x SL_5 Euler product limit to deduce the target.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Filter Finset Matrix
open ContinuousLinearMap (mk_apply)
open ConcreteCategory (ofHom)
open Field (absoluteGaloisGroup)
open LinearMap (ker)
open TopRep (res)
open Rat (castHom)
open scoped BigOperators Topology Classical

private def actV5 (R : Type) [CommRing R]
    (g : GL (Fin 5) R × GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) : Fin 5 → Matrix (Fin 5) (Fin 5) R :=
  fun i => ∑ j : Fin 5, (g.1 : Matrix (Fin 5) (Fin 5) R) i j •
    ((g.2 : Matrix (Fin 5) (Fin 5) R) * v j * (g.2 : Matrix (Fin 5) (Fin 5) R)ᵀ)

private lemma actV5_one (R : Type) [CommRing R] (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (1, 1) v = v := by
  funext i
  simp [actV5, Matrix.one_apply]

private lemma actV5_mul (R : Type) [CommRing R]
    (g h : GL (Fin 5) R × GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (g.1 * h.1, g.2 * h.2) v = actV5 R g (actV5 R h v) := by
  funext i
  dsimp only [actV5]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma actV5_preserves_skew (R : Type) [CommRing R]
    (g : GL (Fin 5) R × GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) (hv : ∀ i : Fin 5, (v i)ᵀ = -(v i)) :
    ∀ i : Fin 5, (actV5 R g v i)ᵀ = -(actV5 R g v i) := by
  intro i
  dsimp only [actV5]
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hv j]
  simp [Matrix.mul_assoc]

private lemma g5_orbRel_equiv :
    Equivalence (fun v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ =>
      ∃ g : GL (Fin 5) ℚ × GL (Fin 5) ℚ,
        GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2 ^ 2 = 1 ∧
        actV5 ℚ g v₁ = v₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact ⟨(1, 1), by simp, actV5_one ℚ v⟩
  · rintro v₁ v₂ ⟨g, hdet, rfl⟩
    refine ⟨(g.1⁻¹, g.2⁻¹), ?_, ?_⟩
    · simp only [map_inv, inv_pow]
      have h1 : (GeneralLinearGroup.det g.1)⁻¹ * (GeneralLinearGroup.det g.2 ^ 2)⁻¹ =
          (GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2 ^ 2)⁻¹ := by
        rw [_root_.mul_inv_rev, mul_comm]
      rw [h1, hdet, inv_one]
    · rw [← actV5_mul]
      simp [actV5_one]
  · rintro v₁ v₂ v₃ ⟨g, hdetg, rfl⟩ ⟨h, hdeth, rfl⟩
    refine ⟨(h.1 * g.1, h.2 * g.2), ?_, ?_⟩
    · simp only [map_mul, mul_pow]
      rw [mul_mul_mul_comm, hdeth, hdetg, one_mul]
    · exact actV5_mul ℚ h g v₁

private lemma actV5_preserves_sol (K : Type*) [Field K] [CharZero K]
    (g : GL (Fin 5) ℚ × GL (Fin 5) ℚ)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (hsol : ∃ x : Fin 5 → K, x ≠ 0 ∧
      (∑ i : Fin 5, x i • (v i).map (Rat.castHom K)).rank ≤ 2) :
    ∃ y : Fin 5 → K, y ≠ 0 ∧
      (∑ i : Fin 5, y i • (actV5 ℚ g v i).map (Rat.castHom K)).rank ≤ 2 := by
  rcases hsol with ⟨x, hxne, hrank⟩
  let f := Rat.castHom K
  let G1 : Matrix (Fin 5) (Fin 5) K := (g.1 : Matrix (Fin 5) (Fin 5) ℚ).map f
  let G1inv : Matrix (Fin 5) (Fin 5) K := ((g.1⁻¹ : GL (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℚ).map f
  let G2 : Matrix (Fin 5) (Fin 5) K := (g.2 : Matrix (Fin 5) (Fin 5) ℚ).map f
  have hG1_mul : G1inv * G1 = 1 := by
    have h1 : ((g.1⁻¹ : GL (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℚ) *
        (g.1 : Matrix (Fin 5) (Fin 5) ℚ) = 1 := by
      simp
    rw [← Matrix.map_mul, h1, Matrix.map_one f (map_zero f) (map_one f)]
  let y : Fin 5 → K := fun i => ∑ k : Fin 5, x k * G1inv k i
  have hre_all : ∀ j : Fin 5, ∑ i : Fin 5, y i * G1 i j = x j := by
    intro j
    calc ∑ i : Fin 5, y i * G1 i j
        = ∑ i : Fin 5, ∑ k : Fin 5, x k * (G1inv k i * G1 i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [y]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 5, x k * ∑ i : Fin 5, G1inv k i * G1 i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ = ∑ k : Fin 5, x k * (G1inv * G1) k j := by
          refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply]
      _ = x j := by
          rw [hG1_mul]
          simp [Matrix.one_apply]
  have hyne : y ≠ 0 := by
    intro hy0
    apply hxne
    funext j
    have hsum : ∑ i : Fin 5, y i * G1 i j = 0 := by
      simp [hy0]
    rw [hre_all j] at hsum
    exact hsum
  have hsum_eq :
      (∑ i : Fin 5, y i • (actV5 ℚ g v i).map f) =
        G2 * (∑ j : Fin 5, x j • (v j).map f) * G2ᵀ := by
    have hact_map : ∀ i : Fin 5,
        (actV5 ℚ g v i).map f = ∑ j : Fin 5, G1 i j • (G2 * (v j).map f * G2ᵀ) := by
      intro i
      dsimp only [actV5]
      ext a b
      simp [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, G1, G2, f]
    calc ∑ i : Fin 5, y i • (actV5 ℚ g v i).map f
        = ∑ i : Fin 5, y i • ∑ j : Fin 5, G1 i j • (G2 * (v j).map f * G2ᵀ) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hact_map i]
      _ = ∑ j : Fin 5, (∑ i : Fin 5, y i * G1 i j) • (G2 * (v j).map f * G2ᵀ) := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
      _ = ∑ j : Fin 5, x j • (G2 * (v j).map f * G2ᵀ) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hre_all j]
      _ = G2 * (∑ j : Fin 5, x j • (v j).map f) * G2ᵀ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine ⟨y, hyne, ?_⟩
  rw [hsum_eq]
  have h1 : (G2 * (∑ j : Fin 5, x j • (v j).map f) * G2ᵀ).rank ≤
      (G2 * (∑ j : Fin 5, x j • (v j).map f)).rank :=
    Matrix.rank_mul_le_left _ _
  have h2 : (G2 * (∑ j : Fin 5, x j • (v j).map f)).rank ≤
      (∑ j : Fin 5, x j • (v j).map f).rank :=
    Matrix.rank_mul_le_right _ _
  exact (h1.trans h2).trans hrank

private def elemSkew (p q : Fin 5) (c : ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0

private def vStdAux (A B : ℤ) : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ :=
  ![elemSkew 0 2 1 + elemSkew 2 4 (-A) + elemSkew 3 4 B,
    elemSkew 0 3 1 + elemSkew 1 2 1,
    elemSkew 0 4 1 + elemSkew 2 3 (-1),
    elemSkew 1 3 1 + elemSkew 2 4 (-1),
    elemSkew 1 4 1]

private lemma elemSkew_skew {p q : Fin 5} (hpq : p ≠ q) (c : ℚ) :
    (elemSkew p q c)ᵀ = -(elemSkew p q c) := by
  ext a b
  dsimp only [elemSkew, Matrix.transpose_apply, Matrix.neg_apply]
  split_ifs <;> simp_all

private lemma add_skew {M N : Matrix (Fin 5) (Fin 5) ℚ} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    (M + N)ᵀ = -(M + N) := by
  rw [Matrix.transpose_add, hM, hN, neg_add]

private lemma vStdAux_skew (A B : ℤ) (i : Fin 5) : (vStdAux A B i)ᵀ = -(vStdAux A B i) := by
  fin_cases i
  · exact add_skew (add_skew (elemSkew_skew (by decide) _) (elemSkew_skew (by decide) _))
      (elemSkew_skew (by decide) _)
  · exact add_skew (elemSkew_skew (by decide) _) (elemSkew_skew (by decide) _)
  · exact add_skew (elemSkew_skew (by decide) _) (elemSkew_skew (by decide) _)
  · exact add_skew (elemSkew_skew (by decide) _) (elemSkew_skew (by decide) _)
  · exact elemSkew_skew (by decide) _

private lemma vStdAux_pfaffian_weierstrass (A B : ℤ) (x y : ℚ) :
    let pt : Fin 5 → ℚ := ![1, x, y, x ^ 2, x * y]
    let M : Matrix (Fin 5) (Fin 5) ℚ := ∑ i : Fin 5, pt i • vStdAux A B i
    (M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3 = x * (x ^ 3 + (A : ℚ) * x + (B : ℚ) - y ^ 2)) ∧
    (M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3 = x ^ 3 + (A : ℚ) * x + (B : ℚ) - y ^ 2) ∧
    (M 0 1 * M 3 4 - M 0 3 * M 1 4 + M 0 4 * M 1 3 = 0) ∧
    (M 0 1 * M 2 4 - M 0 2 * M 1 4 + M 0 4 * M 1 2 = 0) ∧
    (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = 0) := by
  dsimp only
  simp [vStdAux, elemSkew, Fin.sum_univ_five]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma vStdAux_pfaffian_affine_iff (A B : ℤ) (x₁ x₂ x₃ x₄ : ℚ) :
    let pt : Fin 5 → ℚ := ![1, x₁, x₂, x₃, x₄]
    let M : Matrix (Fin 5) (Fin 5) ℚ := ∑ i : Fin 5, pt i • vStdAux A B i
    ((M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3 = 0) ∧
     (M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3 = 0) ∧
     (M 0 1 * M 3 4 - M 0 3 * M 1 4 + M 0 4 * M 1 3 = 0) ∧
     (M 0 1 * M 2 4 - M 0 2 * M 1 4 + M 0 4 * M 1 2 = 0) ∧
     (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = 0)) ↔
    (x₃ = x₁ ^ 2 ∧ x₄ = x₁ * x₂ ∧ x₂ ^ 2 = x₁ ^ 3 + (A : ℚ) * x₁ + (B : ℚ)) := by
  dsimp only
  simp only [vStdAux, elemSkew, Fin.sum_univ_five, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    add_zero, zero_add, mul_zero, mul_one, mul_neg, zero_mul, zero_sub]
  constructor
  · rintro ⟨_, h1, _, h3, h4⟩
    have hx3 : x₃ = x₁ ^ 2 := by linarith
    have hx4 : x₄ = x₁ * x₂ := by linarith
    refine ⟨hx3, hx4, ?_⟩
    rw [hx3] at h1
    linarith
  · rintro ⟨hx3, hx4, hweier⟩
    subst hx3 hx4
    refine ⟨by linear_combination -x₁ * hweier, by linear_combination -hweier,
      by ring, by ring, by ring⟩

private lemma vStdAux_pfaffian_at_inf_only (A B : ℤ) (x₁ x₂ x₃ x₄ : ℚ) :
    let pt : Fin 5 → ℚ := ![0, x₁, x₂, x₃, x₄]
    let M : Matrix (Fin 5) (Fin 5) ℚ := ∑ i : Fin 5, pt i • vStdAux A B i
    (M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3 = 0) →
    (M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3 = 0) →
    (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = 0) →
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  dsimp only
  simp only [vStdAux, elemSkew, Fin.sum_univ_five, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    add_zero, zero_add, mul_zero, mul_one, mul_neg, sub_zero, zero_mul, zero_sub]
  intro h0 h1 h4
  have hx1 : x₁ = 0 := by
    have hsq : x₁ * x₁ = 0 := by linarith
    exact mul_self_eq_zero.mp hsq
  subst hx1
  have hx2 : x₂ = 0 := by
    have hsq : x₂ * x₂ = 0 := by linarith
    exact mul_self_eq_zero.mp hsq
  subst hx2
  have hx3 : x₃ = 0 := by
    have hsq : x₃ * x₃ = 0 := by linarith
    exact mul_self_eq_zero.mp hsq
  exact ⟨rfl, rfl, hx3⟩

private lemma vStdAux_sol_at_inf (K : Type*) [Field K] [CharZero K] (A B : ℤ) :
    ∃ x : Fin 5 → K, x ≠ 0 ∧
      (∑ i : Fin 5, x i • (vStdAux A B i).map (Rat.castHom K)).rank ≤ 2 := by
  let x : Fin 5 → K := ![0, 0, 0, 0, 1]
  have hxne : x ≠ 0 := by
    intro h
    have h4 : x 4 = 0 := congrFun h 4
    simp [x] at h4
  refine ⟨x, hxne, ?_⟩
  let M : Matrix (Fin 5) (Fin 5) K := ∑ i : Fin 5, x i • (vStdAux A B i).map (Rat.castHom K)
  let U : Matrix (Fin 5) (Fin 2) K :=
    fun i j => if j = 0 then (if i = 1 then 1 else 0) else (if i = 4 then -1 else 0)
  let V : Matrix (Fin 2) (Fin 5) K :=
    fun j k => if j = 0 then (if k = 4 then 1 else 0) else (if k = 1 then 1 else 0)
  have hM : M = U * V := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [M, U, V, x, vStdAux, elemSkew, Fin.sum_univ_five]
  rw [show (∑ i : Fin 5, x i • (vStdAux A B i).map (Rat.castHom K)) = M from rfl, hM]
  calc (U * V).rank
      ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_width U
    _ = 2 := by simp

private lemma euler_factor_pos {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    0 < 1 - ((p : ℝ) ^ k)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ k := by
    calc (2 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ (2 : ℕ) := by gcongr
      _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hlt : ((p : ℝ) ^ k)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith [show (1 : ℝ) < (2 : ℝ) ^ (2 : ℕ) by norm_num]
  linarith

private lemma euler_prod_inv_ge_one (M k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))⁻¹ := by
  have hpos : 0 < ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) :=
    Finset.prod_pos fun p hp => euler_factor_pos (Nat.prime_of_mem_primesBelow hp) hk
  have hle : ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) ≤ 1 := by
    refine Finset.prod_le_one
      (fun p hp => (euler_factor_pos (Nat.prime_of_mem_primesBelow hp) hk).le)
      (fun p _ => ?_)
    have hnn : 0 ≤ ((p : ℝ) ^ k)⁻¹ := by positivity
    linarith
  exact one_le_inv_iff₀.mpr ⟨hpos, hle⟩

private lemma tendsto_prod_primesBelow_inv_to_zeta (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => (∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))⁻¹)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) := by
  have hs : 1 < ((k : ℂ)).re := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simpa using (show (1 : ℝ) < (k : ℝ) by linarith)
  have hc := riemannZeta_eulerProduct hs
  have hre : Tendsto (fun M : ℕ => (∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hc
  refine hre.congr fun M => ?_
  have hterm : ∀ p ∈ Nat.primesBelow M,
      (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹ = (((1 - ((p : ℝ) ^ k)⁻¹)⁻¹ : ℝ) : ℂ) := by
    intro p _
    have hcpow : (p : ℂ) ^ (-(k : ℂ)) = ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
      push_cast
      rfl
    rw [hcpow]
    push_cast
    rfl
  rw [Finset.prod_congr rfl hterm, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_inv_distrib]

private lemma riemannZeta_nat_re_ge_one (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (riemannZeta (k : ℂ)).re :=
  ge_of_tendsto' (tendsto_prod_primesBelow_inv_to_zeta k hk) (fun M => euler_prod_inv_ge_one M k hk)

private lemma tendsto_prod_primesBelow_inv_zeta (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))
      atTop (𝓝 ((riemannZeta (k : ℂ)).re)⁻¹) := by
  have hz : (riemannZeta (k : ℂ)).re ≠ 0 := by linarith [riemannZeta_nat_re_ge_one k hk]
  simpa only [inv_inv] using (tendsto_prod_primesBelow_inv_to_zeta k hk).inv₀ hz

private lemma tendsto_sl5_tamagawa_eulerProduct :
    Tendsto (fun M : ℕ =>
      ((riemannZeta 2).re * (riemannZeta 3).re *
        (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ∏ p ∈ Nat.primesBelow M,
        ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
         (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2)
      atTop (𝓝 1) := by
  have h2 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (2 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 2).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 2 (by decide)
  have h3 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 3).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 3 (by decide)
  have h4 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 4).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 4 (by decide)
  have h5 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 5).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 5 (by decide)
  have hprod4 := ((h2.mul h3).mul h4).mul h5
  have hsq := hprod4.pow 2
  have hmul := hsq.const_mul
    (((riemannZeta 2).re * (riemannZeta 3).re *
      (riemannZeta 4).re * (riemannZeta 5).re) ^ 2)
  have hz2 : (riemannZeta 2).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 2 (by decide)
    norm_num at this
    linarith
  have hz3 : (riemannZeta 3).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 3 (by decide)
    norm_num at this
    linarith
  have hz4 : (riemannZeta 4).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 4 (by decide)
    norm_num at this
    linarith
  have hz5 : (riemannZeta 5).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 5 (by decide)
    norm_num at this
    linarith
  have hlim_eq :
      ((riemannZeta 2).re * (riemannZeta 3).re *
        (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      (((riemannZeta 2).re)⁻¹ * ((riemannZeta 3).re)⁻¹ *
        ((riemannZeta 4).re)⁻¹ * ((riemannZeta 5).re)⁻¹) ^ 2 = 1 := by
    field_simp [hz2, hz3, hz4, hz5]
  rw [hlim_eq] at hmul
  refine hmul.congr fun M => ?_
  simp only [Finset.prod_pow, Finset.prod_mul_distrib]

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite :=
  OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H

/-- Exact finite-field density of G5(Z/pZ) = SL_5(Z/pZ) x SL_5(Z/pZ) for every prime p:
|G5(F_p)| / p^48 = ((1 - p^(-2)) * (1 - p^(-3)) * (1 - p^(-4)) * (1 - p^(-5)))^2. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p) ×
      SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ) =
      ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
       (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2

/-- Exact Archimedean volume of the positive-discriminant height locus
{(A, B) in R^2 : 4|A|^3 <= H, 27 B^2 <= H, 4 A^3 + 27 B^2 < 0}:
its 2D volume integral equals (1/5) * 2^(4/3) * 3^(-3/2) * H^(5/6). -/
def H2 : Prop :=
  ∀ H : ℕ, 1 ≤ H →
    (∫ A in (-((H : ℝ) / 4) ^ (1 / 3 : ℝ))..(0 : ℝ),
      2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) =
      (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) * (H : ℝ) ^ (5 / 6 : ℝ)

/-- Bhargava-Shankar / Fisher 5-Selmer parametrization (BS2013 Section 2, Fisher 2008):
for every positive-discriminant rational elliptic curve E (4*E.A^3 + 27*E.B^2 < 0),
the set of nontrivial everywhere locally soluble G5Tilde(Q)-orbits in the G5Tilde(C)-orbit
of the canonical Kostant model vStd(E.A, E.B) is finite and has cardinality at least
|Sel_5(E)| - 1. -/
def H3 : Prop :=
 let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
 let d1 {R} [CommRing R] (g : G5 R) := g.1.det*g.2.det^2 = 1
 let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1*v j*g.2.1ᵀ)
 let rel u v := ∃ g : G5 ℚ, d1 g ∧ act g u = v
 let e p q (c : ℚ) : M ℚ := single p q c-single q p c
 let v0 (a b : ℤ) := ![e 0 2 1+e 2 4 (-a)+e 3 4 b, e 0 3 1+e 1 2 1, e 0 4 1+e 2 3 (-1), e 1 3 1+e 2 4 (-1), e 1 4 1]
 let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (castHom K)
 let sol K [Field K] [CharZero K] v := ∃ x : F → K, x≠0 ∧ (∑ i, x i • mv K v i).rank≤2
 let orbs a b : Set (Quot rel) :=
  {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧ (∃ g : G5 ℂ, d1 g ∧ act g (mv ℂ (v0 a b)) = mv ℂ v) ∧
  ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v}
 ∀ E : RatEllipticCurve, 4*E.A^3+27*E.B^2 < 0 → let O := orbs E.A E.B; let W := E.toWeierstrass
 O.Finite ∧ ((fun (k : Type) [CommRing k] [TopologicalSpace k] (G : TopRep k (absoluteGaloisGroup ℚ)) (S : AddSubgroup (continuousCohomology 1 G)) =>
 (fun (E5 : Submodule k G) (h : ∀ σ (P : E5), G.ρ σ P.1 ∈ E5) =>
 let r : TopRep k (absoluteGaloisGroup ℚ) := .of (X := E5) (.ofMonoidHom {
  toFun σ := {
   toFun P := ⟨G.ρ σ P.1, h σ P⟩, map_add' _ _ := by ext; simp
   map_smul' _ _ := by ext; simp
   cont := by fun_prop }
  map_one' := by ext; simp [mk_apply]
  map_mul' _ _ := by ext; simp [mk_apply] })
 let ι : res (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G := ofHom (C := TopRep k (absoluteGaloisGroup ℚ)) {
  toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }
 Nat.card (S.comap (map (X := r) (.id _) ι 1).hom.toAddMonoidHom))
 (ker ((5 : k) • .id : G →ₗ[k] G))
 (fun σ P => by show (5 : k) • G.ρ σ P.1 = 0; rw [← map_smul, show (5 : k) • P.1 = 0 from P.2, map_zero]))
 ℤ W.galoisRepresentation W.tateShafarevich) - 1 ≤ O.ncard

/-- Bhargava-Shankar finite-prime-sieve geometry-of-numbers orbit count (BS2013 Sections 3 and 4):
for every positive-discriminant congruence box (Q_A, Q_B, a, b) and every finite prime cutoff N,
the sum of nontrivial everywhere locally soluble G5Tilde(Q)-orbits up to height H is
asymptotically bounded by 5 * Vol_{pos}(H) / (Q_A * Q_B) * (zeta(2)*zeta(3)*zeta(4)*zeta(5))^2 *
prod_{p < N} (|G5(F_p)| / p^48) + eps * H^(5/6). -/
def H4 : Prop :=
  let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let sol (K : Type) [Field K] [CharZero K] (v : F → M ℚ) := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • (v i).map (Rat.castHom K)).rank ≤ 2
  let orbs a b : Set (Quot rel) :=
    { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -(v i)) ∧
      (∃ g : G5 ℂ, d1 g ∧ act ℂ g (fun i => (v0 a b i).map (Rat.castHom ℂ)) = fun i => (v i).map (Rat.castHom ℂ)) ∧
      ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ (p : ℕ) [Fact p.Prime], sol (Padic p) v }
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧ (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
        ((orbs E.1.A E.1.B).ncard : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
      5 * ((∫ A in (-((H : ℝ) / 4) ^ (1 / 3 : ℝ))..(0 : ℝ),
        2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) *
        (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
        ∏ p ∈ Nat.primesBelow N,
          ((Nat.card (SpecialLinearGroup F (ZMod p) × SpecialLinearGroup F (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ))) + ε

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro hcard hvol hparam horbit Q_A Q_B hQA hQB a b ε hε
  let V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  let C : ℝ := V / ((Q_A : ℝ) * (Q_B : ℝ))
  have hQA_pos : (0 : ℝ) < (Q_A : ℝ) := by exact_mod_cast hQA
  have hQB_pos : (0 : ℝ) < (Q_B : ℝ) := by exact_mod_cast hQB
  have hV_pos : 0 < V := by positivity
  have hC_pos : 0 < C := div_pos hV_pos (mul_pos hQA_pos hQB_pos)
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlt1 : (1 : ℝ) < 1 + δ / C := by
    have : 0 < δ / C := div_pos hδ_pos hC_pos
    linarith
  have hM_ev : ∀ᶠ M : ℕ in atTop,
      ((riemannZeta 2).re * (riemannZeta 3).re *
        (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ∏ p ∈ Nat.primesBelow M,
        ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
         (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2 < 1 + δ / C :=
    tendsto_sl5_tamagawa_eulerProduct.eventually (gt_mem_nhds hlt1)
  obtain ⟨N, hN⟩ := hM_ev.exists
  have hprod_eq :
      ∏ p ∈ Nat.primesBelow N,
        ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p) ×
          SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ)) =
      ∏ p ∈ Nat.primesBelow N,
        ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
         (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    exact hcard p (Nat.prime_of_mem_primesBelow hp)
  filter_upwards [horbit Q_A Q_B hQA hQB a b N δ hδ_pos, eventually_ge_atTop 1] with H hH hH1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hH_pos _
  let S : Set RatEllipticCurve :=
    {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
      (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}
  have hS_fin : S.Finite := (heightLE_finite H).subset fun _ h => h.1
  let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let sol (K : Type) [Field K] [CharZero K] (v : F → M ℚ) := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • (v i).map (Rat.castHom K)).rank ≤ 2
  let locSolOrbits a b : Set (Quot rel) :=
    { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -(v i)) ∧
      (∃ g : G5 ℂ, d1 g ∧ act ℂ g (fun i => (v0 a b i).map (Rat.castHom ℂ)) = fun i => (v i).map (Rat.castHom ℂ)) ∧
      ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ (p : ℕ) [Fact p.Prime], sol (Padic p) v }
  have hsum_le :
      (∑ᶠ E : S,
        ((((fun (k : Type) [CommRing k] [TopologicalSpace k]
          (G : TopRep k (Field.absoluteGaloisGroup ℚ))
          (S' : AddSubgroup (continuousCohomology 1 G)) =>
        (fun (E5 : Submodule k G)
          (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
        let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
          toFun σ := {
            toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
            map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
            map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
            cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
          map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
          map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
        let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
          ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
            toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
            cont := continuous_subtype_val, isIntertwining' _ := by ext P; rfl }
        Nat.card (S'.comap
          (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
        (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
        (fun σ P => by
          have hP : (5 : k) • P.1 = 0 := P.2; change (5 : k) • G.ρ σ P.1 = 0
          rw [← map_smul, hP, map_zero]))
        ℤ E.1.toWeierstrass.galoisRepresentation E.1.toWeierstrass.tateShafarevich) - 1 : ℕ) : ℝ)) ≤
      (∑ᶠ E : S, ((locSolOrbits E.1.A E.1.B).ncard : ℝ)) := by
    have : Fintype S := hS_fin.fintype
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine Finset.sum_le_sum fun E _ => ?_
    exact Nat.cast_le.mpr (hparam E.1 E.2.2.1).2
  have hdiv_le :
      (∑ᶠ E : S,
        ((((fun (k : Type) [CommRing k] [TopologicalSpace k]
          (G : TopRep k (Field.absoluteGaloisGroup ℚ))
          (S' : AddSubgroup (continuousCohomology 1 G)) =>
        (fun (E5 : Submodule k G)
          (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
        let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
          toFun σ := {
            toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
            map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
            map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
            cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
          map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
          map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
        let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
          ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
            toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
            cont := continuous_subtype_val, isIntertwining' _ := by ext P; rfl }
        Nat.card (S'.comap
          (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
        (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
        (fun σ P => by
          have hP : (5 : k) • P.1 = 0 := P.2; change (5 : k) • G.ρ σ P.1 = 0
          rw [← map_smul, hP, map_zero]))
        ℤ E.1.toWeierstrass.galoisRepresentation E.1.toWeierstrass.tateShafarevich) - 1 : ℕ) : ℝ)) /
        (H : ℝ) ^ (5 / 6 : ℝ) ≤
      (∑ᶠ E : S, ((locSolOrbits E.1.A E.1.B).ncard : ℝ)) /
        (H : ℝ) ^ (5 / 6 : ℝ) :=
    div_le_div_of_nonneg_right hsum_le hD_pos.le
  have hvol_eq :
      5 * ((∫ A in (-((H : ℝ) / 4) ^ (1 / 3 : ℝ))..(0 : ℝ),
        2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ)) /
        ((Q_A : ℝ) * (Q_B : ℝ)) = C := by
    rw [hvol H hH1]
    dsimp only [C, V]
    field_simp [hD_pos.ne', hQA_pos.ne', hQB_pos.ne']
  rw [hprod_eq, hvol_eq] at hH
  have hC_mul :
      C * (((riemannZeta 2).re * (riemannZeta 3).re *
        (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ∏ p ∈ Nat.primesBelow N,
        ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
         (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2) + δ ≤
      C + ε := by
    have h1 := mul_lt_mul_of_pos_left hN hC_pos
    have h2 : C * (1 + δ / C) = C + δ := by
      field_simp [hC_pos.ne']
    dsimp only [δ] at h1 h2 ⊢
    linarith
  exact hdiv_le.trans (hH.trans hC_mul)

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1
