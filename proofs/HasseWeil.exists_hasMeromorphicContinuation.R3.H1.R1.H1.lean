-- Credit: @longvvy
-- Euler-product prime-fiber helpers adapted from
-- WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R1.H1
-- (credits: @longvvy, @flash631, @goncalomsdias).

import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R3_H1_R1
import Mathlib

open scoped nonZeroDivisors Polynomial.Bivariate BigOperators
open Polynomial Ideal WeierstrassCurve

/-! ### Pure `ℤ`-valued quadratic form Cauchy–Schwarz for any abelian group -/

namespace QuadCS

section Group

variable {G : Type*} [AddCommGroup G] (h : G → ℤ)
  (h0 : h 0 = 0)
  (hnonneg : ∀ P, 0 ≤ h P)
  (hneg : ∀ P, h (-P) = h P)
  (hpar : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q)

private def B (P Q : G) : ℤ := h (P + Q) - h P - h Q

include h0 hneg hpar in
private lemma B_symm (P Q : G) : B h P Q = B h Q P := by
  simp only [B, add_comm]; ring

include h0 in
private lemma B_zero_right (P : G) : B h P 0 = 0 := by
  simp [B, h0]

include hneg hpar in
private lemma B_neg_right (P Q : G) : B h P (-Q) = -B h P Q := by
  have hp := hpar P Q
  simp only [B, sub_eq_add_neg, hneg] at hp ⊢
  linarith

include hpar in
private lemma B_add_right (P Q₁ Q₂ : G) : B h P (Q₁ + Q₂) = B h P Q₁ + B h P Q₂ := by
  have h1 := hpar (P + Q₁) Q₂
  have h2 := hpar (P + Q₂) Q₁
  have h3 := hpar Q₁ Q₂
  have h4 := hpar P Q₁
  have h5 := hpar P Q₂
  have h6 := hpar P (Q₁ - Q₂)
  -- Classic 4-parallelogram identity:
  -- h(P + Q1 + Q2) + h(P + Q1 - Q2) = 2 h(P + Q1) + 2 h(Q2)
  -- h(P + Q2 + Q1) + h(P + Q2 - Q1) = 2 h(P + Q2) + 2 h(Q1)
  -- h(P + Q1 - Q2) + h(P - Q1 + Q2) = 2 h(P) + 2 h(Q1 - Q2)
  -- Note P + Q2 - Q1 = P - (Q1 - Q2)
  have heq1 : P + Q₁ + Q₂ = P + (Q₁ + Q₂) := by abel
  have heq2 : P + Q₂ + Q₁ = P + (Q₁ + Q₂) := by abel
  have heq3 : P + Q₂ - Q₁ = P - (Q₁ - Q₂) := by abel
  have heq4 : P + Q₁ - Q₂ = P + (Q₁ - Q₂) := by abel
  rw [heq1, heq4] at h1
  rw [heq2, heq3] at h2
  simp only [B]
  linarith

include h0 hneg hpar in
private lemma h_nsmul (P : G) : ∀ n : ℕ, h (n • P) = (n : ℤ) ^ 2 * h P
  | 0 => by simp [h0]
  | 1 => by simp
  | n + 2 => by
    have hp := hpar ((n + 1) • P) P
    have ha : (n + 1) • P + P = (n + 2) • P := by
      rw [show (n + 2) • P = (n + 1) • P + 1 • P from add_nsmul P (n + 1) 1, one_nsmul]
    have hs : (n + 1) • P - P = n • P := by
      rw [show (n + 1) • P = n • P + P by rw [add_nsmul, one_nsmul], add_sub_cancel_right]
    rw [ha, hs, h_nsmul P (n + 1), h_nsmul P n] at hp
    push_cast at hp ⊢
    linarith

include h0 hneg hpar in
private lemma h_zsmul (P : G) (n : ℤ) : h (n • P) = n ^ 2 * h P := by
  cases n with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast] using h_nsmul h h0 hneg hpar P k
  | negSucc k =>
    rw [negSucc_zsmul, hneg, h_nsmul h h0 hneg hpar P (k + 1), Int.negSucc_eq]
    push_cast; ring

include h0 hneg hpar in
private lemma B_zsmul_left (m : ℤ) (P Q : G) : B h (m • P) Q = m * B h P Q := by
  have hadd : ∀ P₁ P₂ : G, B h (P₁ + P₂) Q = B h P₁ Q + B h P₂ Q := fun P₁ P₂ => by
    rw [B_symm h h0 hneg hpar, B_add_right h hpar, B_symm h h0 hneg hpar Q P₁,
      B_symm h h0 hneg hpar Q P₂]
  have hns : ∀ k : ℕ, B h (k • P) Q = (k : ℤ) * B h P Q := by
    intro k; induction k with
    | zero => simp [B, h0]
    | succ k ih =>
      rw [add_nsmul, one_nsmul, hadd, ih]; push_cast; ring
  cases m with
  | ofNat k => simpa [Int.ofNat_eq_natCast] using hns k
  | negSucc k =>
    rw [negSucc_zsmul, B_symm h h0 hneg hpar, B_neg_right h hneg hpar,
      B_symm h h0 hneg hpar, hns (k + 1), Int.negSucc_eq]
    push_cast; ring

include h0 hnonneg hneg hpar in
/-- Cauchy–Schwarz inequality for any nonnegative quadratic form on an abelian group:
`(h (P + Q) - h P - h Q)^2 ≤ 4 * h P * h Q`. -/
theorem quad_cauchy_schwarz (P Q : G) :
    (h (P + Q) - h P - h Q) ^ 2 ≤ 4 * h P * h Q := by
  have hform : ∀ m n : ℤ,
      0 ≤ m ^ 2 * h P + m * n * B h P Q + n ^ 2 * h Q := by
    intro m n
    have h1 : h (m • P + n • Q) = h (m • P) + h (n • Q) + B h (m • P) (n • Q) := by
      simp [B]
    have h2 : B h (m • P) (n • Q) = m * n * B h P Q := by
      rw [B_zsmul_left h h0 hneg hpar, B_symm h h0 hneg hpar,
        B_zsmul_left h h0 hneg hpar, B_symm h h0 hneg hpar]
      ring
    rw [h_zsmul h h0 hneg hpar, h_zsmul h h0 hneg hpar, h2] at h1
    linarith [hnonneg (m • P + n • Q)]
  have hp_nn : 0 ≤ h P := hnonneg P
  have hq_nn : 0 ≤ h Q := hnonneg Q
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hB0 : B h P Q = 0 := by
      by_contra hne
      have htest := hform (-(B h P Q)) (1 : ℤ)
      rw [← hp0] at htest
      -- Choose m with m * B < -h Q
      have htest2 := hform (-(h Q + 1) * B h P Q) 1
      rw [← hp0] at htest2
      have hBsq : 1 ≤ B h P Q ^ 2 := by
        have : 0 < B h P Q ^ 2 := sq_pos_of_ne_zero hne
        omega
      nlinarith
    simp only [B] at hB0
    rw [hB0, ← hp0]; norm_num
  · have htest := hform (-(B h P Q)) (2 * h P)
    have hfac : h P * (4 * h P * h Q - B h P Q ^ 2) ≥ 0 := by
      nlinarith [htest]
    have : 0 ≤ 4 * h P * h Q - B h P Q ^ 2 :=
      nonneg_of_mul_nonneg_right hfac hp_pos
    simp only [B] at this
    linarith

end Group

end QuadCS

namespace HasseProof

/- ### Part A0: Universal 2-torsion non-vanishing (all characteristics) -/

lemma not_two_torsion_common_zero {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] (x : K) :
    ¬ (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 ∧
       x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ = 0) := by
  intro ⟨hpsi, hphi⟩
  let q : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    intro hd
    have h := congr_arg (fun p : K[X] => p.coeff 2) (Polynomial.eq_C_of_degree_le_zero hd.le)
    simp only [q, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
    norm_num at h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  have hEq : W.toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [q, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
    linear_combination hy
  have hNs : W.toAffine.Nonsingular x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hNs
  have heq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at hEq
    linear_combination hEq
  have hdWy_sq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
    have hrel : (2 * y + W.a₁ * x + W.a₃) ^ 2 -
        4 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) =
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      ring
    linear_combination hrel + hpsi + 4 * heq'
  have hdWy : 2 * y + W.a₁ * x + W.a₃ = 0 := sq_eq_zero_iff.mp hdWy_sq
  have hdWx : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 := by
    by_cases h2 : (2 : K) = 0
    · have hdWx_sq : (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 = 0 := by
        have hrel : (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) -
            (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 -
            W.a₁ ^ 2 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) -
            (W.a₁ * x + W.a₃) * (W.a₁ * x ^ 2 + W.a₂ * (W.a₁ * x + W.a₃) + W.a₁ * W.a₄ + W.a₁ ^ 2 * y) =
            2 * (-W.a₁ ^ 3 * x * y - W.a₁ ^ 2 * W.a₃ * y - W.a₁ ^ 2 * y ^ 2 -
              W.a₁ * W.a₂ * W.a₃ * x + 2 * W.a₁ * W.a₂ * x * y - W.a₁ * W.a₃ * x ^ 2 +
              W.a₁ * W.a₄ * y + 3 * W.a₁ * x ^ 2 * y - 2 * W.a₂ ^ 2 * x ^ 2 -
              W.a₂ * W.a₃ ^ 2 - 2 * W.a₂ * W.a₄ * x - 2 * W.a₂ * W.a₆ - 6 * W.a₂ * x ^ 3 -
              W.a₃ ^ 2 * x - 4 * W.a₄ * x ^ 2 - 4 * W.a₆ * x - 4 * x ^ 4) := by
          simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          ring
        have hwy2 : W.a₁ * x + W.a₃ = 0 := by linear_combination hdWy - h2 * y
        have hrel2 : (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) -
            (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 -
            W.a₁ ^ 2 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) -
            (W.a₁ * x + W.a₃) * (W.a₁ * x ^ 2 + W.a₂ * (W.a₁ * x + W.a₃) + W.a₁ * W.a₄ + W.a₁ ^ 2 * y) =
            2 * (-W.a₁ ^ 3 * x * y - W.a₁ ^ 2 * W.a₃ * y - W.a₁ ^ 2 * y ^ 2 -
              W.a₁ * W.a₂ * W.a₃ * x + 2 * W.a₁ * W.a₂ * x * y - W.a₁ * W.a₃ * x ^ 2 +
              W.a₁ * W.a₄ * y + 3 * W.a₁ * x ^ 2 * y - 2 * W.a₂ ^ 2 * x ^ 2 -
              W.a₂ * W.a₃ ^ 2 - 2 * W.a₂ * W.a₄ * x - 2 * W.a₂ * W.a₆ - 6 * W.a₂ * x ^ 3 -
              W.a₃ ^ 2 * x - 4 * W.a₄ * x ^ 2 - 4 * W.a₆ * x - 4 * x ^ 4) := by
          simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
        have h2a : (2 : K) * (-W.a₁ ^ 3 * x * y - W.a₁ ^ 2 * W.a₃ * y - W.a₁ ^ 2 * y ^ 2 -
              W.a₁ * W.a₂ * W.a₃ * x + 2 * W.a₁ * W.a₂ * x * y - W.a₁ * W.a₃ * x ^ 2 +
              W.a₁ * W.a₄ * y + 3 * W.a₁ * x ^ 2 * y - 2 * W.a₂ ^ 2 * x ^ 2 -
              W.a₂ * W.a₃ ^ 2 - 2 * W.a₂ * W.a₄ * x - 2 * W.a₂ * W.a₆ - 6 * W.a₂ * x ^ 3 -
              W.a₃ ^ 2 * x - 4 * W.a₄ * x ^ 2 - 4 * W.a₆ * x - 4 * x ^ 4) = 0 := by
          rw [h2, zero_mul]
        -- Even simpler: direct char-2 calculation after rw [CharP.cast_eq_zero]!
        haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
        have hzero : (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) -
            (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 -
            W.a₁ ^ 2 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) -
            (W.a₁ * x + W.a₃) * (W.a₁ * x ^ 2 + W.a₂ * (W.a₁ * x + W.a₃) + W.a₁ * W.a₄ + W.a₁ ^ 2 * y) = 0 := by
          rw [hrel2, h2a]
        rw [hphi, heq', hwy2] at hzero
        linear_combination -hzero
      exact sq_eq_zero_iff.mp hdWx_sq
    · have hhalf_sq : (6 * x ^ 2 + W.b₂ * x + W.b₄) ^ 2 = 0 := by
        have hrel : (6 * x ^ 2 + W.b₂ * x + W.b₄) ^ 2 -
            4 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) =
            (8 * x + W.b₂) * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          ring
        linear_combination hrel + 4 * hphi + (8 * x + W.b₂) * hpsi
      have hhalf : 6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 := sq_eq_zero_iff.mp hhalf_sq
      have h2dWx : 2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 0 := by
        have hrel : 2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) =
            W.a₁ * (2 * y + W.a₁ * x + W.a₃) - (6 * x ^ 2 + W.b₂ * x + W.b₄) := by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          ring
        linear_combination hrel + W.a₁ * hdWy - hhalf
      exact (mul_eq_zero.mp h2dWx).resolve_left h2
  rcases hNs.2 with h | h
  · exact h hdWx
  · exact h hdWy

/- ### Part A1: `W.toAffine.CoordinateRing` is a Dedekind domain -/

section Dedekind

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

private abbrev R (W : WeierstrassCurve K) := W.toAffine.CoordinateRing
private abbrev L (W : WeierstrassCurve K) := W.toAffine.FunctionField

instance : Module.Finite K[X] (R W) :=
  Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)

instance : Algebra.IsIntegral K[X] (R W) :=
  Algebra.IsIntegral.of_finite K[X] (R W)

instance : IsNoetherianRing (R W) :=
  Algebra.FiniteType.isNoetherianRing K[X] (R W)

private lemma algebraMap_K_eq (c : K) :
    algebraMap K (R W) c = Affine.CoordinateRing.mk W.toAffine (C (C c)) := rfl

private lemma algebraMap_KX_eq (p : K[X]) :
    algebraMap K[X] (R W) p = Affine.CoordinateRing.mk W.toAffine (C p) := rfl

private lemma norm_mem_ideal {p : Ideal (R W)} {r : R W} (hr : r ∈ p) :
    algebraMap K[X] (R W) (Algebra.norm K[X] r) ∈ p := by
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq r
  have hnorm : algebraMap K[X] (R W) (Algebra.norm K[X] (a • 1 + b • Affine.CoordinateRing.mk W.toAffine Y)) =
      (a • 1 + b • Affine.CoordinateRing.mk W.toAffine Y) *
      (a • 1 + b • Affine.CoordinateRing.mk W.toAffine (-(Y : K[X][Y]) - C (C W.a₁ * X + C W.a₃))) := by
    rw [Affine.CoordinateRing.norm_smul_basis, algebraMap_KX_eq]
    have hYsq : (Affine.CoordinateRing.mk W.toAffine Y) ^ 2 =
        Affine.CoordinateRing.mk W.toAffine (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) -
          Affine.CoordinateRing.mk W.toAffine (C (C W.a₁ * X + C W.a₃)) *
          Affine.CoordinateRing.mk W.toAffine Y := by
      have h : (Affine.CoordinateRing.mk W.toAffine Y) ^ 2 =
          Affine.CoordinateRing.mk W.toAffine (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) -
            C (C W.a₁ * X + C W.a₃) * Y) :=
        AdjoinRoot.mk_eq_mk.mpr ⟨1, by rw [WeierstrassCurve.Affine.polynomial]; ring⟩
      simpa only [map_sub, map_mul] using h
    simp only [Affine.CoordinateRing.smul, mul_one, map_sub, map_neg, map_mul, map_pow]
    linear_combination (Affine.CoordinateRing.mk W.toAffine (C b)) ^ 2 * hYsq
  rw [hnorm]
  exact p.mul_mem_right _ hr

private lemma comap_ne_bot_of_ne_bot {p : Ideal (R W)} (hp : p ≠ ⊥) :
    p.comap (algebraMap K[X] (R W)) ≠ ⊥ := by
  obtain ⟨r, hrp, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  intro hbot
  have hmem : Algebra.norm K[X] r ∈ p.comap (algebraMap K[X] (R W)) := norm_mem_ideal W hrp
  rw [hbot, Ideal.mem_bot] at hmem
  exact (Algebra.norm_ne_zero_iff.mpr hr0) hmem

private lemma eval_poly_eq_zero {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀) :
    (W.toAffine.polynomial.eval (C y₀)).eval x₀ = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  rw [WeierstrassCurve.Affine.polynomial]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination hEq

private lemma XYIdeal_isMaximal {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀) :
    (Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)).IsMaximal := by
  have e := Affine.CoordinateRing.quotientXYIdealEquiv (eval_poly_eq_zero W hEq)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (e.toRingEquiv.isField (Field.toIsField K))

private lemma XYIdeal_ne_bot (x₀ y₀ : K) :
    Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) ≠ ⊥ := by
  intro hbot
  have hmem : Affine.CoordinateRing.XClass W.toAffine x₀ ∈
      Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) := Ideal.subset_span (by simp)
  rw [hbot, Ideal.mem_bot] at hmem
  exact Affine.CoordinateRing.XClass_ne_zero x₀ hmem

private lemma taylor_identity {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀) :
    let u := Affine.CoordinateRing.XClass W.toAffine x₀
    let v := Affine.CoordinateRing.YClass W.toAffine (C y₀)
    v * (v + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) + algebraMap K (R W) W.a₁ * u) =
      u * (algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
           algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2) := by
  dsimp only
  simp only [Affine.CoordinateRing.XClass, Affine.CoordinateRing.YClass, algebraMap_K_eq,
    ← map_mul, ← map_add, ← map_pow]
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨1, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  rw [WeierstrassCurve.Affine.polynomial]
  have hEqC : C (C (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀)) =
      C (C (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) := congr_arg (C ∘ C) hEq
  simp only [C_add, C_sub, C_mul, C_pow, map_ofNat] at hEqC ⊢
  linear_combination -hEqC

section AlgClosed

variable [IsAlgClosed K] [W.IsElliptic]

private lemma isMaximal_eq_XYIdeal {m : Ideal (R W)} [hm : m.IsMaximal] :
    ∃ x₀ y₀ : K, W.toAffine.Equation x₀ y₀ ∧
      m = Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) := by
  have hm_ne_bot : m ≠ ⊥ := by
    intro hbot
    have hfield : IsField (R W) := by
      have := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm
      rw [hbot] at this
      exact (RingEquiv.quotientBot (R W)).symm.toMulEquiv.isField this
    have hnt : ∀ r : R W, r ≠ 0 → IsUnit r := fun r hr => isUnit_iff_exists_inv.mpr (hfield.mul_inv_cancel hr)
    have hu := hnt _ (Affine.CoordinateRing.XClass_ne_zero (W' := W.toAffine) 0)
    obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hu
    have hdeg := congr_arg (fun r : R W => (Algebra.norm K[X] r).natDegree) hinv
    rw [map_mul, map_one, Polynomial.natDegree_one] at hdeg
    have hne1 : Algebra.norm K[X] (Affine.CoordinateRing.XClass W.toAffine 0) ≠ 0 :=
      Algebra.norm_ne_zero_iff.mpr (Affine.CoordinateRing.XClass_ne_zero 0)
    have hne2 : Algebra.norm K[X] inv ≠ 0 :=
      Algebra.norm_ne_zero_iff.mpr (fun h0 => by rw [h0, mul_zero] at hinv; exact zero_ne_one hinv)
    rw [Polynomial.natDegree_mul hne1 hne2] at hdeg
    have hx_deg : (Algebra.norm K[X] (Affine.CoordinateRing.XClass W.toAffine 0)).natDegree = 2 := by
      have : Affine.CoordinateRing.XClass W.toAffine 0 =
          (X : K[X]) • (1 : R W) + (0 : K[X]) • Affine.CoordinateRing.mk W.toAffine Y := by
        simp [Affine.CoordinateRing.XClass, Affine.CoordinateRing.smul]
      rw [this, Affine.CoordinateRing.norm_smul_basis]
      simp [Polynomial.natDegree_pow]
    omega
  have hq_ne : m.comap (algebraMap K[X] (R W)) ≠ ⊥ := comap_ne_bot_of_ne_bot W hm_ne_bot
  have hq_max : (m.comap (algebraMap K[X] (R W))).IsMaximal :=
    (hm.isPrime.comap _).isMaximal hq_ne
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (m.comap (algebraMap K[X] (R W)))
  have hg_ne : g ≠ 0 := by
    intro h0; subst h0; simp only [Submodule.span_zero_singleton] at hg; exact hq_ne hg
  have hg_deg : g.degree ≠ 0 := by
    intro hd
    have hC := Polynomial.eq_C_of_degree_le_zero hd.le
    have hc0 : g.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hC; exact hg_ne hC
    have hunit : IsUnit g := hC ▸ (isUnit_iff_ne_zero.mpr hc0).map C
    exact hq_max.ne_top (by rw [hg, Ideal.span_singleton_eq_top]; exact hunit)
  obtain ⟨x₀, hx₀_root⟩ := IsAlgClosed.exists_root g hg_deg
  have hx₀_dvd : X - C x₀ ∣ g := dvd_iff_isRoot.mpr hx₀_root
  have hx₀_mem : X - C x₀ ∈ m.comap (algebraMap K[X] (R W)) := by
    have hle : m.comap (algebraMap K[X] (R W)) ≤ Ideal.span {X - C x₀} := by
      rw [hg, Ideal.span_singleton_le_span_singleton]; exact hx₀_dvd
    have hprime_x : (Ideal.span {X - C x₀} : Ideal K[X]).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime (irreducible_X_sub_C x₀).prime
    rw [hq_max.eq_of_le hprime_x.ne_top hle]
    exact Ideal.mem_span_singleton_self _
  have hX_mem : Affine.CoordinateRing.XClass W.toAffine x₀ ∈ m := hx₀_mem
  let q : K[X] := X ^ 2 + C (W.a₁ * x₀ + W.a₃) * X - C (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  have hq_deg : q.degree ≠ 0 := by
    intro hd
    have h := congr_arg (fun p : K[X] => p.coeff 2) (Polynomial.eq_C_of_degree_le_zero hd.le)
    simp only [q, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
    norm_num at h
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root q hq_deg
  let y₂ : K := -(y₁ + W.a₁ * x₀ + W.a₃)
  have hEq₁ : W.toAffine.Equation x₀ y₁ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [q, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy₁
    linear_combination hy₁
  have hEq₂ : W.toAffine.Equation x₀ y₂ := by
    rw [WeierstrassCurve.Affine.equation_iff] at hEq₁ ⊢
    dsimp [y₂]; linear_combination hEq₁
  have hprod_mem : Affine.CoordinateRing.YClass W.toAffine (C y₁) *
      Affine.CoordinateRing.YClass W.toAffine (C y₂) ∈ m := by
    have hid : Affine.CoordinateRing.YClass W.toAffine (C y₁) *
        Affine.CoordinateRing.YClass W.toAffine (C y₂) =
        Affine.CoordinateRing.XClass W.toAffine x₀ *
        Affine.CoordinateRing.mk W.toAffine
          (C (X ^ 2 + C (x₀ + W.a₂) * X + C (x₀ ^ 2 + W.a₂ * x₀ + W.a₄)) - C (C W.a₁) * Y) := by
      simp only [Affine.CoordinateRing.YClass, Affine.CoordinateRing.XClass, ← map_mul]
      apply AdjoinRoot.mk_eq_mk.mpr
      refine ⟨1, ?_⟩
      rw [WeierstrassCurve.Affine.equation_iff] at hEq₁
      have hEqC : C (C (y₁ ^ 2 + W.a₁ * x₀ * y₁ + W.a₃ * y₁)) =
          C (C (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) := congr_arg (C ∘ C) hEq₁
      simp only [C_add, C_mul, C_pow] at hEqC
      dsimp [y₂]
      rw [WeierstrassCurve.Affine.polynomial]
      simp only [C_neg, C_add, C_sub, C_mul, C_pow]
      linear_combination -hEqC
    rw [hid]
    exact m.mul_mem_right _ hX_mem
  have finish : ∀ y₀ : K, W.toAffine.Equation x₀ y₀ →
      Affine.CoordinateRing.YClass W.toAffine (C y₀) ∈ m →
      m = Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) := by
    intro y₀ hEq hY_mem
    have hle : Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) ≤ m := by
      rw [Affine.CoordinateRing.XYIdeal, Ideal.span_le]
      rintro z (rfl | rfl) <;> assumption
    exact ((XYIdeal_isMaximal W hEq).eq_of_le hm.ne_top hle).symm
  rcases hm.isPrime.mem_or_mem hprod_mem with h1 | h2
  · exact ⟨x₀, y₁, hEq₁, finish y₁ hEq₁ h1⟩
  · exact ⟨x₀, y₂, hEq₂, finish y₂ hEq₂ h2⟩

private lemma isDVR_at_XYIdeal {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀)
    [(Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀))) := by
  let m : Ideal (R W) := Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)
  have hm_ne_bot : m ≠ ⊥ := XYIdeal_ne_bot W x₀ y₀
  haveI : m.IsPrime := inferInstanceAs (Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)).IsPrime
  let S := Localization.AtPrime m
  have hnot_field : ¬ IsField S :=
    IsLocalization.AtPrime.not_isField (A := R W) (P := m) hm_ne_bot S
  have hTFAE := IsDiscreteValuationRing.TFAE S hnot_field
  have hprin : (IsLocalRing.maximalIdeal S).IsPrincipal := by
    have hmax_eq : IsLocalRing.maximalIdeal S =
        Ideal.span {algebraMap (R W) S (Affine.CoordinateRing.XClass W.toAffine x₀),
                    algebraMap (R W) S (Affine.CoordinateRing.YClass W.toAffine (C y₀))} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m S]
      change Ideal.map (algebraMap (R W) S) (Ideal.span {_, _}) = _
      rw [Ideal.map_span, Set.image_pair]
    set u : R W := Affine.CoordinateRing.XClass W.toAffine x₀
    set v : R W := Affine.CoordinateRing.YClass W.toAffine (C y₀)
    have hu_mem : u ∈ m := Ideal.subset_span (by simp [u])
    have hv_mem : v ∈ m := Ideal.subset_span (by simp [v])
    have htay := congr_arg (algebraMap (R W) S) (taylor_identity W hEq)
    simp only [map_mul, map_add, map_pow] at htay
    have hNs : W.toAffine.Nonsingular x₀ y₀ :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at hNs
    have hc_not_mem : ∀ c : K, c ≠ 0 → algebraMap K (R W) c ∉ m := by
      intro c hc hcm
      exact (Ideal.IsPrime.ne_top (inferInstance : m.IsPrime))
        (Ideal.eq_top_of_isUnit_mem m hcm ((isUnit_iff_ne_zero.mpr hc).map _))
    rcases hNs.2 with hx_ne | hy_ne
    · let w : R W := algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
        algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 - algebraMap K (R W) W.a₁ * v
      have hw_not_mem : w ∈ m.primeCompl := by
        intro hwm
        have hrest : algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 - algebraMap K (R W) W.a₁ * v ∈ m :=
          m.sub_mem (m.add_mem (m.mul_mem_left _ hu_mem) (m.pow_mem_of_mem hu_mem 2 (by norm_num)))
            (m.mul_mem_left _ hv_mem)
        have hc : algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) ∈ m := by
          convert m.sub_mem hwm hrest using 1; dsimp [w]; ring
        exact hc_not_mem _ (by intro h0; apply hx_ne; linear_combination -h0) hc
      obtain ⟨wi, hwi⟩ := IsLocalization.map_units S ⟨w, hw_not_mem⟩
      have hu_eq : algebraMap (R W) S u =
          algebraMap (R W) S v * (algebraMap (R W) S (v + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃)) * (wi⁻¹ : Sˣ)) := by
        have h1 : algebraMap (R W) S u * algebraMap (R W) S w =
            algebraMap (R W) S v * algebraMap (R W) S (v + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃)) := by
          simp only [w, map_sub, map_add, map_mul, map_pow] at htay ⊢
          linear_combination -htay
        calc algebraMap (R W) S u
            = algebraMap (R W) S u * (algebraMap (R W) S w * (wi⁻¹ : Sˣ)) := by
                rw [← hwi, Units.mul_inv, mul_one]
          _ = (algebraMap (R W) S u * algebraMap (R W) S w) * (wi⁻¹ : Sˣ) := by ring
          _ = _ := by rw [h1]; ring
      refine ⟨⟨algebraMap (R W) S v, ?_⟩⟩
      rw [hmax_eq]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · rw [hu_eq]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
        · exact Ideal.mem_span_singleton_self _
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
    · let w : R W := v + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) + algebraMap K (R W) W.a₁ * u
      have hw_not_mem : w ∈ m.primeCompl := by
        intro hwm
        have hrest : v + algebraMap K (R W) W.a₁ * u ∈ m :=
          m.add_mem hv_mem (m.mul_mem_left _ hu_mem)
        have hc : algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) ∈ m := by
          convert m.sub_mem hwm hrest using 1; dsimp [w]; ring
        exact hc_not_mem _ hy_ne hc
      obtain ⟨wi, hwi⟩ := IsLocalization.map_units S ⟨w, hw_not_mem⟩
      have hv_eq : algebraMap (R W) S v =
          algebraMap (R W) S u *
            (algebraMap (R W) S (algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
             algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2) * (wi⁻¹ : Sˣ)) := by
        have h1 : algebraMap (R W) S v * algebraMap (R W) S w =
            algebraMap (R W) S u *
              algebraMap (R W) S (algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
                algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2) := by
          simp only [w, map_add, map_mul, map_pow] at htay ⊢
          linear_combination htay
        calc algebraMap (R W) S v
            = algebraMap (R W) S v * (algebraMap (R W) S w * (wi⁻¹ : Sˣ)) := by
                rw [← hwi, Units.mul_inv, mul_one]
          _ = (algebraMap (R W) S v * algebraMap (R W) S w) * (wi⁻¹ : Sˣ) := by ring
          _ = _ := by rw [h1]; ring
      refine ⟨⟨algebraMap (R W) S u, ?_⟩⟩
      rw [hmax_eq]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact Ideal.mem_span_singleton_self _
        · rw [hv_eq]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
  exact (hTFAE.out 4 0 (by rfl) (by rfl)).mp hprin

instance isDedekindDomainDvr_coordinateRing : IsDedekindDomainDvr (R W) where
  is_dvr_at_nonzero_prime := by
    intro p hp0 hp
    have hq_ne : p.comap (algebraMap K[X] (R W)) ≠ ⊥ := comap_ne_bot_of_ne_bot W hp0
    have hq_max : (p.comap (algebraMap K[X] (R W))).IsMaximal :=
      (hp.comap _).isMaximal hq_ne
    have hp_max : p.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := K[X]) (S := R W) p hq_max
    let _ : p.IsMaximal := hp_max
    obtain ⟨x₀, y₀, hEq, rfl⟩ := isMaximal_eq_XYIdeal W (m := p)
    exact isDVR_at_XYIdeal W hEq

instance isDedekindDomain_coordinateRing : IsDedekindDomain (R W) := inferInstance

private noncomputable def placeOfPoint {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀) :
    IsDedekindDomain.HeightOneSpectrum (R W) where
  asIdeal := Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)
  isPrime := (XYIdeal_isMaximal W hEq).isPrime
  ne_bot := XYIdeal_ne_bot W x₀ y₀

/-- Direct evaluation homomorphism `R W →+* K` at a point `(x₀, y₀)` on `W`. -/
private noncomputable def evalPoint {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀) : R W →+* K :=
  AdjoinRoot.lift ((Polynomial.evalRingHom x₀)) y₀ (by
    rw [WeierstrassCurve.Affine.equation_iff] at hEq
    rw [WeierstrassCurve.Affine.polynomial]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      coe_evalRingHom, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination hEq)

private lemma evalPoint_eq_zero_of_mem {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀)
    {r : R W} (hr : r ∈ Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)) :
    evalPoint W hEq r = 0 := by
  have hle : Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) ≤ RingHom.ker (evalPoint W hEq) := by
    rw [Affine.CoordinateRing.XYIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · change evalPoint W hEq (Affine.CoordinateRing.mk W.toAffine (C (X - C x₀))) = 0
      simp [evalPoint]
    · change evalPoint W hEq (Affine.CoordinateRing.mk W.toAffine (Y - C (C y₀))) = 0
      simp [evalPoint]
  exact hle hr

private lemma placeOfPoint_injective {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (heq : placeOfPoint W h₁ = placeOfPoint W h₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hm : Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁) =
      Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂) :=
    congr_arg IsDedekindDomain.HeightOneSpectrum.asIdeal heq
  have hx := evalPoint_eq_zero_of_mem W h₁ (hm ▸ Ideal.subset_span (by simp) :
    Affine.CoordinateRing.XClass W.toAffine x₂ ∈ Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁))
  have hy := evalPoint_eq_zero_of_mem W h₁ (hm ▸ Ideal.subset_span (by simp) :
    Affine.CoordinateRing.YClass W.toAffine (C y₂) ∈ Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁))
  simp [Affine.CoordinateRing.XClass, Affine.CoordinateRing.YClass, evalPoint] at hx hy
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩

private lemma exists_point_of_place (v : IsDedekindDomain.HeightOneSpectrum (R W)) :
    ∃ x₀ y₀ : K, ∃ hEq : W.toAffine.Equation x₀ y₀, v = placeOfPoint W hEq := by
  haveI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨x₀, y₀, hEq, hm⟩ := isMaximal_eq_XYIdeal W (m := v.asIdeal)
  exact ⟨x₀, y₀, hEq, IsDedekindDomain.HeightOneSpectrum.ext hm⟩

/- ### Part A2: Valuation at `∞`, evaluation maps, and product formula -/

private noncomputable def ordInfNat (r : R W) : ℕ :=
  (Algebra.norm K[X] r).natDegree

private lemma ordInfNat_mul {a b : R W} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordInfNat W (a * b) = ordInfNat W a + ordInfNat W b := by
  unfold ordInfNat
  rw [map_mul, Polynomial.natDegree_mul (Algebra.norm_ne_zero_iff.mpr ha)
    (Algebra.norm_ne_zero_iff.mpr hb)]

private lemma ordInfNat_algebraMap_K (c : K) :
    ordInfNat W (algebraMap K (R W) c) = 0 := by
  unfold ordInfNat
  have : algebraMap K (R W) c = (C c : K[X]) • (1 : R W) + (0 : K[X]) • Affine.CoordinateRing.mk W.toAffine Y := by
    rw [zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one, algebraMap_K_eq]
  rw [this, Affine.CoordinateRing.norm_smul_basis]
  simp [Polynomial.natDegree_C]

private lemma ordInfNat_add_le (a b : R W) :
    ordInfNat W (a + b) ≤ max (ordInfNat W a) (ordInfNat W b) := by
  obtain ⟨pa, qa, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
  obtain ⟨pb, qb, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq b
  have hsum : (pa • (1 : R W) + qa • Affine.CoordinateRing.mk W.toAffine Y) +
      (pb • (1 : R W) + qb • Affine.CoordinateRing.mk W.toAffine Y) =
      (pa + pb) • (1 : R W) + (qa + qb) • Affine.CoordinateRing.mk W.toAffine Y := by module
  by_cases h0 : (pa + pb) • (1 : R W) + (qa + qb) • Affine.CoordinateRing.mk W.toAffine Y = 0
  · rw [hsum, h0, ordInfNat, show Algebra.norm K[X] (0 : R W) = 0 from
      Algebra.norm_eq_zero_iff.mpr rfl, natDegree_zero]
    exact Nat.zero_le _
  by_cases ha0 : pa • (1 : R W) + qa • Affine.CoordinateRing.mk W.toAffine Y = 0
  · rw [ha0, zero_add]; exact le_max_right _ _
  by_cases hb0 : pb • (1 : R W) + qb • Affine.CoordinateRing.mk W.toAffine Y = 0
  · rw [hb0, add_zero]; exact le_max_left _ _
  have hd_eq : ∀ r : R W, r ≠ 0 → (ordInfNat W r : WithBot ℕ) = (Algebra.norm K[X] r).degree :=
    fun r hr => (Polynomial.degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr hr)).symm
  have hdeg_le : (Algebra.norm K[X] ((pa + pb) • (1 : R W) + (qa + qb) • Affine.CoordinateRing.mk W.toAffine Y)).degree ≤
      max (Algebra.norm K[X] (pa • (1 : R W) + qa • Affine.CoordinateRing.mk W.toAffine Y)).degree
          (Algebra.norm K[X] (pb • (1 : R W) + qb • Affine.CoordinateRing.mk W.toAffine Y)).degree := by
    simp only [Affine.CoordinateRing.degree_norm_smul_basis]
    have hp : (pa + pb).degree ≤ max pa.degree pb.degree := degree_add_le pa pb
    have hq : (qa + qb).degree ≤ max qa.degree qb.degree := degree_add_le qa qb
    apply max_le
    · rcases le_max_iff.mp hp with h | h
      · exact le_trans (nsmul_le_nsmul_right h 2) (le_max_of_le_left (le_max_left _ _))
      · exact le_trans (nsmul_le_nsmul_right h 2) (le_max_of_le_right (le_max_left _ _))
    · rcases le_max_iff.mp hq with h | h
      · exact le_trans (add_le_add_left (nsmul_le_nsmul_right h 2) 3) (le_max_of_le_left (le_max_right _ _))
      · exact le_trans (add_le_add_left (nsmul_le_nsmul_right h 2) 3) (le_max_of_le_right (le_max_right _ _))
  rw [hsum]
  rw [← WithBot.coe_le_coe]
  rw [← hd_eq _ h0] at hdeg_le
  rw [← hd_eq _ ha0, ← hd_eq _ hb0] at hdeg_le
  exact hdeg_le

private noncomputable def valInf_fun (x : L W) : WithZero (Multiplicative ℤ) :=
  Localization.liftOn x
    (fun a b => if a = 0 then 0 else WithZero.exp ((ordInfNat W a : ℤ) - (ordInfNat W b : ℤ)))
    (by
      intro a₁ a₂ b₁ b₂ h
      have hb₁ : (b₁ : R W) ≠ 0 := nonZeroDivisors.ne_zero b₁.2
      have hb₂ : (b₂ : R W) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
      have heq : (a₁ : R W) * b₂ = a₂ * b₁ := by
        rw [Localization.r_iff_exists] at h
        obtain ⟨c, hc⟩ := h
        have hc0 : (c : R W) ≠ 0 := nonZeroDivisors.ne_zero c.2
        have h' : (c : R W) * (b₂ * a₁ - b₁ * a₂) = 0 := by linear_combination hc
        have := (mul_eq_zero.mp h').resolve_left hc0
        linear_combination this
      by_cases ha₁ : a₁ = 0
      · have ha₂ : a₂ = 0 := by
          rw [ha₁, zero_mul] at heq
          exact (mul_eq_zero.mp heq.symm).resolve_right hb₁
        simp [ha₁, ha₂]
      · have ha₂ : a₂ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at heq
          exact ha₁ ((mul_eq_zero.mp heq).resolve_right hb₂)
        simp only [ha₁, ha₂, ↓reduceIte, WithZero.exp_inj]
        have hdeg := congr_arg (ordInfNat W) heq
        rw [ordInfNat_mul W ha₁ hb₂, ordInfNat_mul W ha₂ hb₁] at hdeg
        omega)

private lemma valInf_fun_mk (a : R W) (b : (R W)⁰) :
    valInf_fun W (Localization.mk a b) =
      if a = 0 then 0 else WithZero.exp ((ordInfNat W a : ℤ) - (ordInfNat W b : ℤ)) :=
  Localization.liftOn_mk _ _ a b

private noncomputable def valInf : Valuation (L W) (WithZero (Multiplicative ℤ)) where
  toFun := valInf_fun W
  map_zero' := by
    rw [← Localization.mk_zero (1 : (R W)⁰), valInf_fun_mk]; simp
  map_one' := by
    rw [← Localization.mk_one, valInf_fun_mk]; simp
  map_mul' := by
    intro x y
    induction x using Localization.induction_on with | H p =>
    induction y using Localization.induction_on with | H q =>
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    have hb₁ : (b₁ : R W) ≠ 0 := nonZeroDivisors.ne_zero b₁.2
    have hb₂ : (b₂ : R W) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    dsimp only
    rw [Localization.mk_mul, valInf_fun_mk, valInf_fun_mk, valInf_fun_mk]
    by_cases ha₁ : a₁ = 0
    · simp [ha₁]
    by_cases ha₂ : a₂ = 0
    · simp [ha₂]
    have ha12 : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
    simp only [ha₁, ha₂, ha12, ↓reduceIte, ← WithZero.exp_add, WithZero.exp_inj]
    change (ordInfNat W (a₁ * a₂) : ℤ) - (ordInfNat W (b₁ * b₂) : ℤ) = _
    rw [ordInfNat_mul W ha₁ ha₂, ordInfNat_mul W hb₁ hb₂]
    push_cast; ring
  map_add_le_max' := by
    intro x y
    induction x using Localization.induction_on with | H p =>
    induction y using Localization.induction_on with | H q =>
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    have hb₁ : (b₁ : R W) ≠ 0 := nonZeroDivisors.ne_zero b₁.2
    have hb₂ : (b₂ : R W) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    dsimp only
    rw [Localization.add_mk, valInf_fun_mk, valInf_fun_mk, valInf_fun_mk]
    by_cases hsum : (b₁ : R W) * a₂ + b₂ * a₁ = 0
    · rw [if_pos hsum]; exact zero_le
    by_cases ha₁ : a₁ = 0
    · subst ha₁
      simp only [mul_zero, add_zero, ↓reduceIte] at hsum ⊢
      have ha₂ : a₂ ≠ 0 := fun h0 => hsum (by simp [h0])
      rw [if_neg hsum, if_neg ha₂, max_eq_right zero_le]
      change WithZero.exp ((ordInfNat W (b₁ * a₂) : ℤ) - (ordInfNat W (b₁ * b₂) : ℤ)) ≤ _
      rw [ordInfNat_mul W hb₁ ha₂, ordInfNat_mul W hb₁ hb₂]
      exact le_of_eq (by rw [WithZero.exp_inj]; push_cast; ring)
    by_cases ha₂ : a₂ = 0
    · subst ha₂
      simp only [mul_zero, zero_add, ↓reduceIte] at hsum ⊢
      rw [if_neg hsum, if_neg ha₁, max_eq_left zero_le]
      change WithZero.exp ((ordInfNat W (b₂ * a₁) : ℤ) - (ordInfNat W (b₁ * b₂) : ℤ)) ≤ _
      rw [ordInfNat_mul W hb₂ ha₁, ordInfNat_mul W hb₁ hb₂]
      exact le_of_eq (by rw [WithZero.exp_inj]; push_cast; ring)
    rw [if_neg hsum, if_neg ha₁, if_neg ha₂]
    have hle := ordInfNat_add_le W (b₁ * a₂) (b₂ * a₁)
    rw [ordInfNat_mul W hb₁ ha₂, ordInfNat_mul W hb₂ ha₁] at hle
    change WithZero.exp ((ordInfNat W (b₁ * a₂ + b₂ * a₁) : ℤ) - (ordInfNat W (b₁ * b₂) : ℤ)) ≤ _
    rw [ordInfNat_mul W hb₁ hb₂]
    rcases le_max_iff.mp hle with h | h
    · exact le_max_of_le_right (WithZero.exp_le_exp.mpr (by omega))
    · exact le_max_of_le_left (WithZero.exp_le_exp.mpr (by omega))

private lemma valInf_of_R {r : R W} (hr : r ≠ 0) :
    valInf W (algebraMap (R W) (L W) r) = WithZero.exp (ordInfNat W r : ℤ) := by
  change valInf_fun W (algebraMap (R W) (L W) r) = _
  rw [← Localization.mk_one_eq_algebraMap, valInf_fun_mk]
  simp only [hr, ↓reduceIte, Submonoid.coe_one, ordInfNat, map_one, natDegree_one, Nat.cast_zero,
    sub_zero]

private lemma valInf_of_K {c : K} (hc : c ≠ 0) :
    valInf W (algebraMap K (L W) c) = 1 := by
  change valInf W (algebraMap (R W) (L W) (algebraMap K (R W) c)) = 1
  have hne : algebraMap K (R W) c ≠ 0 := by
    intro h0; exact hc ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K (R W))).mp h0)
  rw [valInf_of_R W hne, ordInfNat_algebraMap_K W c, Nat.cast_zero, WithZero.exp_zero]

private lemma valInf_X :
    valInf W (algebraMap (R W) (L W) (Affine.CoordinateRing.mk W.toAffine (C X))) =
      WithZero.exp (2 : ℤ) := by
  have heq : Affine.CoordinateRing.mk W.toAffine (C (X : K[X])) =
      (X : K[X]) • (1 : R W) + (0 : K[X]) • Affine.CoordinateRing.mk W.toAffine Y := by
    rw [zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one]
  have hne : Affine.CoordinateRing.mk W.toAffine (C (X : K[X])) ≠ 0 := by
    rw [heq]; intro h0
    exact X_ne_zero (Affine.CoordinateRing.smul_basis_eq_zero (W' := W.toAffine) h0).1
  rw [valInf_of_R W hne, ordInfNat, heq, Affine.CoordinateRing.norm_smul_basis]
  simp [Polynomial.natDegree_pow]

private lemma valInf_Y :
    valInf W (algebraMap (R W) (L W) (Affine.CoordinateRing.mk W.toAffine Y)) =
      WithZero.exp (3 : ℤ) := by
  have heq : Affine.CoordinateRing.mk W.toAffine (Y : K[X][Y]) =
      (0 : K[X]) • (1 : R W) + (1 : K[X]) • Affine.CoordinateRing.mk W.toAffine Y := by
    rw [zero_smul, zero_add, one_smul]
  have hne : Affine.CoordinateRing.mk W.toAffine (Y : K[X][Y]) ≠ 0 := by
    rw [heq]; intro h0
    exact one_ne_zero (Affine.CoordinateRing.smul_basis_eq_zero (W' := W.toAffine) h0).2
  rw [valInf_of_R W hne, ordInfNat, heq, Affine.CoordinateRing.norm_smul_basis]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, zero_sub, one_pow, one_mul,
    Polynomial.natDegree_neg]
  have hd : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]).natDegree = 3 := by
    have := Polynomial.degree_cubic (a := (1 : K)) (b := W.a₂) (c := W.a₄) (d := W.a₆) one_ne_zero
    simp only [C_1, one_mul] at this
    exact Polynomial.natDegree_eq_of_degree_eq_some this
  rw [hd]; rfl

/-- Residue evaluation at `∞`: if `valInf f ≤ 1`, there exists `r : K` with `valInf (f - r) < 1`. -/
private lemma exists_evInf {f : L W} (hf : valInf W f ≤ 1) :
    ∃ r : K, valInf W (f - algebraMap K (L W) r) < 1 := by
  induction f using Localization.induction_on with | H p =>
  rcases p with ⟨a, b⟩
  have hb : (b : R W) ≠ 0 := nonZeroDivisors.ne_zero b.2
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    dsimp only; rw [ha, Localization.mk_zero, map_zero, sub_zero, map_zero]
    exact WithZero.zero_lt_coe _
  have hle_deg : ordInfNat W a ≤ ordInfNat W b := by
    change valInf_fun W (Localization.mk a b) ≤ 1 at hf
    rw [valInf_fun_mk, if_neg ha] at hf
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at hf
    exact_mod_cast (show (ordInfNat W a : ℤ) ≤ (ordInfNat W b : ℤ) by linarith)
  obtain ⟨pa, qa, ha_eq⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
  obtain ⟨pb, qb, hb_eq⟩ := Affine.CoordinateRing.exists_smul_basis_eq (b : R W)
  have hdeg_b : (ordInfNat W b : WithBot ℕ) = max (2 • pb.degree) (2 • qb.degree + 3) := by
    rw [ordInfNat, ← Polynomial.degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr hb),
      ← hb_eq, Affine.CoordinateRing.degree_norm_smul_basis]
  have hdeg_a : (ordInfNat W a : WithBot ℕ) = max (2 • pa.degree) (2 • qa.degree + 3) := by
    rw [ordInfNat, ← Polynomial.degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr ha),
      ← ha_eq, Affine.CoordinateRing.degree_norm_smul_basis]
  have finish : ∀ r : K, (a - algebraMap K (R W) r * b = 0 ∨
      ordInfNat W (a - algebraMap K (R W) r * b) < ordInfNat W b) →
      valInf W (Localization.mk a b - algebraMap K (L W) r) < 1 := by
    intro r hr
    have hsub : Localization.mk a b - algebraMap K (L W) r =
        Localization.mk (a - algebraMap K (R W) r * b) b := by
      rw [show algebraMap K (L W) r = Localization.mk (algebraMap K (R W) r) 1 from
          (Localization.mk_one_eq_algebraMap _).symm,
        sub_eq_add_neg, Localization.neg_mk, Localization.add_mk]
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [sub_eq_add_neg]; ring⟩)
    rw [hsub]
    change valInf_fun W (Localization.mk (a - algebraMap K (R W) r * b) b) < 1
    rw [valInf_fun_mk]
    rcases hr with h0 | hlt
    · simp [h0]
    · by_cases h0 : a - algebraMap K (R W) r * b = 0
      · simp [h0]
      · rw [if_neg h0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        exact sub_neg.mpr (by exact_mod_cast hlt)
  have ha_le_max : max (2 • pa.degree) (2 • qa.degree + 3) ≤ max (2 • pb.degree) (2 • qb.degree + 3) := by
    rw [← hdeg_a, ← hdeg_b]; exact WithBot.coe_le_coe.mpr hle_deg
  have hsub_eq : ∀ r : K, a - algebraMap K (R W) r * b =
      (pa - C r * pb) • (1 : R W) + (qa - C r * qb) • Affine.CoordinateRing.mk W.toAffine Y := by
    intro r
    rw [← ha_eq, ← hb_eq]
    have hsc : ∀ (p : K[X]) (z : R W), algebraMap K (R W) r * (p • z) = (C r * p) • z := by
      intro p z
      rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, ← mul_assoc, algebraMap_K_eq,
        ← map_mul, ← map_mul]
    rw [mul_add, hsc, hsc]
    module
  rcases le_or_gt (2 • pb.degree) (2 • qb.degree + 3) with hle | hgt
  · have hdb : (ordInfNat W b : WithBot ℕ) = 2 • qb.degree + 3 := by rw [hdeg_b, max_eq_right hle]
    have hqb_ne : qb ≠ 0 := by
      intro h0; rw [h0, degree_zero] at hdb
      have : (2 • (⊥ : WithBot ℕ) + 3) = ⊥ := rfl
      rw [this] at hdb; exact WithBot.coe_ne_bot hdb
    set d := qb.natDegree
    let r : K := qa.coeff d / qb.leadingCoeff
    refine ⟨r, finish r ?_⟩
    by_cases h0 : a - algebraMap K (R W) r * b = 0
    · exact Or.inl h0
    right
    have hsub_deg : (ordInfNat W (a - algebraMap K (R W) r * b) : WithBot ℕ) =
        (Algebra.norm K[X] (a - algebraMap K (R W) r * b)).degree :=
      (Polynomial.degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr h0)).symm
    have hlt_bot : (ordInfNat W (a - algebraMap K (R W) r * b) : WithBot ℕ) < (ordInfNat W b : WithBot ℕ) := by
      rw [hsub_deg, hsub_eq r, Affine.CoordinateRing.degree_norm_smul_basis, hdb]
      have hpb_lt : 2 • pb.degree < 2 • qb.degree + 3 := by
        rcases hle.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          rw [Polynomial.degree_eq_natDegree hqb_ne] at heq
          by_cases hpb0 : pb = 0
          · rw [hpb0, degree_zero] at heq; cases heq
          · rw [Polynomial.degree_eq_natDegree hpb0] at heq
            have hnat : pb.natDegree + pb.natDegree = qb.natDegree + qb.natDegree + 3 := by
              rw [two_nsmul, two_nsmul] at heq; exact_mod_cast heq
            omega
      have hpa_lt : 2 • pa.degree < 2 • qb.degree + 3 := by
        have hle' := le_trans (le_max_left _ _) (ha_le_max.trans_eq (max_eq_right hle))
        rcases hle'.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          rw [Polynomial.degree_eq_natDegree hqb_ne] at heq
          by_cases hpa0 : pa = 0
          · rw [hpa0, degree_zero] at heq; cases heq
          · rw [Polynomial.degree_eq_natDegree hpa0] at heq
            have hnat : pa.natDegree + pa.natDegree = qb.natDegree + qb.natDegree + 3 := by
              rw [two_nsmul, two_nsmul] at heq; exact_mod_cast heq
            omega
      have hqa_le : qa.degree ≤ qb.degree := by
        have hle' := le_trans (le_max_right _ _) (ha_le_max.trans_eq (max_eq_right hle))
        rw [Polynomial.degree_eq_natDegree hqb_ne] at hle' ⊢
        by_cases hqa0 : qa = 0
        · rw [hqa0, degree_zero]; exact bot_le
        · rw [Polynomial.degree_eq_natDegree hqa0] at hle' ⊢
          have hnat : qa.natDegree + qa.natDegree + 3 ≤ qb.natDegree + qb.natDegree + 3 := by
            rw [two_nsmul, two_nsmul] at hle'; exact_mod_cast hle'
          exact_mod_cast (show qa.natDegree ≤ qb.natDegree by omega)
      have hq_diff_lt : (qa - C r * qb).degree < qb.degree := by
        rw [Polynomial.degree_eq_natDegree hqb_ne, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, coeff_C_mul]
        by_cases hmeq : m = d
        · subst m
          have hlc : qb.coeff d = qb.leadingCoeff := rfl
          rw [hlc]
          dsimp [r]
          rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hqb_ne), sub_self]
        · have hgt' : d < m := lt_of_le_of_ne hm (Ne.symm hmeq)
          have h1 : qa.coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hqa_le
            (by rw [Polynomial.degree_eq_natDegree hqb_ne]; exact WithBot.coe_lt_coe.mpr hgt'))
          have h2 : qb.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt'
          simp [h1, h2]
      apply max_lt
      · have hp_diff_le : (pa - C r * pb).degree ≤ max pa.degree pb.degree :=
          (degree_sub_le _ _).trans (max_le_max le_rfl
            ((degree_mul_le _ _).trans (by simpa using add_le_add_left degree_C_le pb.degree)))
        rcases le_max_iff.mp hp_diff_le with h | h
        · exact lt_of_le_of_lt (nsmul_le_nsmul_right h 2) hpa_lt
        · exact lt_of_le_of_lt (nsmul_le_nsmul_right h 2) hpb_lt
      · rw [Polynomial.degree_eq_natDegree hqb_ne] at hq_diff_lt ⊢
        by_cases hd0 : qa - C r * qb = 0
        · rw [hd0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hd0] at hq_diff_lt ⊢
          have hnat : (qa - C r * qb).natDegree < d := by exact_mod_cast hq_diff_lt
          rw [two_nsmul, two_nsmul]
          exact_mod_cast (show (qa - C r * qb).natDegree + (qa - C r * qb).natDegree + 3 < d + d + 3 by omega)
    exact WithBot.coe_lt_coe.mp hlt_bot
  · have hdb : (ordInfNat W b : WithBot ℕ) = 2 • pb.degree := by rw [hdeg_b, max_eq_left hgt.le]
    have hpb_ne : pb ≠ 0 := by
      intro h0; rw [h0, degree_zero] at hdb; exact WithBot.coe_ne_bot hdb
    set d := pb.natDegree
    let r : K := pa.coeff d / pb.leadingCoeff
    refine ⟨r, finish r ?_⟩
    by_cases h0 : a - algebraMap K (R W) r * b = 0
    · exact Or.inl h0
    right
    have hsub_deg : (ordInfNat W (a - algebraMap K (R W) r * b) : WithBot ℕ) =
        (Algebra.norm K[X] (a - algebraMap K (R W) r * b)).degree :=
      (Polynomial.degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr h0)).symm
    have hlt_bot : (ordInfNat W (a - algebraMap K (R W) r * b) : WithBot ℕ) < (ordInfNat W b : WithBot ℕ) := by
      rw [hsub_deg, hsub_eq r, Affine.CoordinateRing.degree_norm_smul_basis, hdb]
      have hqa_lt : 2 • qa.degree + 3 < 2 • pb.degree := by
        have hle' := le_trans (le_max_right _ _) (ha_le_max.trans_eq (max_eq_left hgt.le))
        rcases hle'.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          rw [Polynomial.degree_eq_natDegree hpb_ne] at heq
          by_cases hqa0 : qa = 0
          · rw [hqa0, degree_zero] at heq; cases heq
          · rw [Polynomial.degree_eq_natDegree hqa0] at heq
            have hnat : qa.natDegree + qa.natDegree + 3 = pb.natDegree + pb.natDegree := by
              rw [two_nsmul, two_nsmul] at heq; exact_mod_cast heq
            omega
      have hpa_le : pa.degree ≤ pb.degree := by
        have hle' := le_trans (le_max_left _ _) (ha_le_max.trans_eq (max_eq_left hgt.le))
        rw [Polynomial.degree_eq_natDegree hpb_ne] at hle' ⊢
        by_cases hpa0 : pa = 0
        · rw [hpa0, degree_zero]; exact bot_le
        · rw [Polynomial.degree_eq_natDegree hpa0] at hle' ⊢
          have hnat : pa.natDegree + pa.natDegree ≤ pb.natDegree + pb.natDegree := by
            rw [two_nsmul, two_nsmul] at hle'; exact_mod_cast hle'
          exact_mod_cast (show pa.natDegree ≤ pb.natDegree by omega)
      have hp_diff_lt : (pa - C r * pb).degree < pb.degree := by
        rw [Polynomial.degree_eq_natDegree hpb_ne, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, coeff_C_mul]
        by_cases hmeq : m = d
        · subst m
          have hlc : pb.coeff d = pb.leadingCoeff := rfl
          rw [hlc]
          dsimp [r]
          rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hpb_ne), sub_self]
        · have hgt' : d < m := lt_of_le_of_ne hm (Ne.symm hmeq)
          have h1 : pa.coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hpa_le
            (by rw [Polynomial.degree_eq_natDegree hpb_ne]; exact WithBot.coe_lt_coe.mpr hgt'))
          have h2 : pb.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt'
          simp [h1, h2]
      apply max_lt
      · rw [Polynomial.degree_eq_natDegree hpb_ne] at hp_diff_lt ⊢
        by_cases hd0 : pa - C r * pb = 0
        · rw [hd0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hd0] at hp_diff_lt ⊢
          have hnat : (pa - C r * pb).natDegree < d := by exact_mod_cast hp_diff_lt
          rw [two_nsmul, two_nsmul]
          exact_mod_cast (show (pa - C r * pb).natDegree + (pa - C r * pb).natDegree < d + d by omega)
      · have hq_diff_le : (qa - C r * qb).degree ≤ max qa.degree qb.degree :=
          (degree_sub_le _ _).trans (max_le_max le_rfl
            ((degree_mul_le _ _).trans (by simpa using add_le_add_left degree_C_le qb.degree)))
        rcases le_max_iff.mp hq_diff_le with h | h
        · exact lt_of_le_of_lt (add_le_add_left (nsmul_le_nsmul_right h 2) 3) hqa_lt
        · exact lt_of_le_of_lt (add_le_add_left (nsmul_le_nsmul_right h 2) 3) hgt
    exact WithBot.coe_lt_coe.mp hlt_bot

/-- `finrank K (R W ⧸ v.asIdeal ^ e) = e` and `Module.Finite K (R W ⧸ v.asIdeal ^ e)`. -/
private lemma mem_ideal_pow_iff_intVal (v : IsDedekindDomain.HeightOneSpectrum (R W)) (x : R W) (k : ℕ) :
    x ∈ v.asIdeal ^ k ↔ v.intValuation x ≤ WithZero.exp (-(k : ℤ)) := by
  rw [← Ideal.dvd_span_singleton, ← v.intValuation_le_pow_iff_dvd]

private lemma finrank_and_finite_quotient_pow (v : IsDedekindDomain.HeightOneSpectrum (R W)) (e : ℕ) :
    Module.Finite K (R W ⧸ v.asIdeal ^ e) ∧ Module.finrank K (R W ⧸ v.asIdeal ^ e) = e := by
  haveI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨x₀, y₀, hEq, hm⟩ := isMaximal_eq_XYIdeal W (m := v.asIdeal)
  let e1 : (R W ⧸ v.asIdeal) ≃ₐ[K] K :=
    (Ideal.quotientEquivAlgOfEq K hm).trans (Affine.CoordinateRing.quotientXYIdealEquiv (eval_poly_eq_zero W hEq))
  have hfin1 : Module.Finite K (R W ⧸ v.asIdeal) := Module.Finite.equiv e1.symm.toLinearEquiv
  have hrank1 : Module.finrank K (R W ⧸ v.asIdeal) = 1 := by
    rw [e1.toLinearEquiv.finrank_eq, Module.finrank_self]
  induction e with
  | zero =>
    rw [pow_zero]
    have htop : (1 : Ideal (R W)) = ⊤ := Ideal.one_eq_top
    rw [htop]
    haveI : Subsingleton (R W ⧸ (⊤ : Ideal (R W))) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | succ e ih =>
    obtain ⟨ih_fin, ih_rank⟩ := ih
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    have hπ_mem : π ∈ v.asIdeal := by
      rw [← v.intValuation_lt_one_iff_mem, hπ]
      exact WithZero.exp_lt_exp.mpr (by omega)
    let Q := R W ⧸ v.asIdeal ^ (e + 1)
    let mkQ : R W →ₗ[K] Q := Submodule.mkQ ((v.asIdeal ^ (e + 1)).restrictScalars K)
    let φ : R W →ₗ[K] Q := mkQ.comp (LinearMap.mulRight K (π ^ e))
    have hker : LinearMap.ker φ = (v.asIdeal).restrictScalars K := by
      ext r
      rw [LinearMap.mem_ker]
      change Submodule.mkQ ((v.asIdeal ^ (e + 1)).restrictScalars K) (r * π ^ e) = 0 ↔ r ∈ v.asIdeal
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change r * π ^ e ∈ v.asIdeal ^ (e + 1) ↔ r ∈ v.asIdeal
      rw [mem_ideal_pow_iff_intVal W v, ← v.intValuation_lt_one_iff_mem, map_mul, map_pow, hπ]
      by_cases hr : r = 0
      · simp [hr]
      have hvr : v.intValuation r = WithZero.exp (-(Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {r})).factors : ℤ) := v.intValuation_if_neg hr
      rw [hvr, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_exp,
        ← WithZero.exp_zero, WithZero.exp_lt_exp]
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      omega
    let Ssub : Submodule K Q := LinearMap.range φ
    have hS_equiv : (R W ⧸ v.asIdeal) ≃ₗ[K] Ssub :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange φ)
    have hS_fin : Module.Finite K Ssub := Module.Finite.equiv hS_equiv
    have hS_rank : Module.finrank K Ssub = 1 := by
      rw [← hS_equiv.finrank_eq, hrank1]
    have hS_eq : Ssub = ((v.asIdeal ^ e).restrictScalars K).map mkQ := by
      ext q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r * π ^ e, Ideal.mul_mem_left _ r (Ideal.pow_mem_pow hπ_mem e), hr⟩
      · rintro ⟨y, hy, hyeq⟩
        have hmem_loc : ∃ r s : R W, s ∉ v.asIdeal ∧ s * y = r * π ^ e := by
          let Sloc := Localization.AtPrime v.asIdeal
          haveI : IsDiscreteValuationRing Sloc :=
            IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (R W) v.ne_bot Sloc
          have hπ_max : algebraMap (R W) Sloc π ∈ IsLocalRing.maximalIdeal Sloc := by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc]
            exact Ideal.mem_map_of_mem _ hπ_mem
          have hπ_not_sq : algebraMap (R W) Sloc π ∉ IsLocalRing.maximalIdeal Sloc ^ 2 := by
            intro hmem
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc, ← Ideal.map_pow,
              IsLocalization.mem_map_algebraMap_iff v.asIdeal.primeCompl Sloc] at hmem
            obtain ⟨⟨a, s⟩, hs⟩ := hmem
            have hseq : s.1 * π = a.1 := by
              apply IsLocalization.injective Sloc v.asIdeal.primeCompl_le_nonZeroDivisors
              rw [map_mul, mul_comm]; exact hs
            have hle : v.intValuation (s.1 * π) ≤ WithZero.exp (-(2 : ℤ)) :=
              (mem_ideal_pow_iff_intVal W v _ 2).mp (hseq ▸ a.2)
            rw [map_mul, v.intValuation_eq_one_iff.mpr s.2, one_mul, hπ, WithZero.exp_le_exp] at hle
            omega
          have hgen : IsLocalRing.maximalIdeal Sloc = Ideal.span {algebraMap (R W) Sloc π} := by
            obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Sloc
            have hmax_p : IsLocalRing.maximalIdeal Sloc = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
            rw [hmax_p] at hπ_max hπ_not_sq
            obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hπ_max
            have hu_unit : IsUnit u := by
              by_contra hnu
              have hu_m : u ∈ IsLocalRing.maximalIdeal Sloc :=
                (IsLocalRing.mem_maximalIdeal _).mpr hnu
              rw [hmax_p] at hu_m
              obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hu_m
              apply hπ_not_sq
              rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
              exact ⟨w, by rw [hu, hw]; ring⟩
            apply le_antisymm
            · rw [hmax_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
              exact ⟨(hu_unit.unit⁻¹ : Slocˣ), by rw [hu]; simp [mul_assoc]⟩
            · rw [Ideal.span_singleton_le_iff_mem, hmax_p]
              exact Ideal.mem_span_singleton.mpr ⟨u, hu⟩
          have hy_loc : algebraMap (R W) Sloc y ∈ IsLocalRing.maximalIdeal Sloc ^ e := by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc, ← Ideal.map_pow]
            exact Ideal.mem_map_of_mem _ hy
          rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy_loc
          obtain ⟨q, hq⟩ := hy_loc
          induction q using Localization.induction_on with | H pq =>
          rcases pq with ⟨r, ⟨s, hs⟩⟩
          refine ⟨r, s, hs, ?_⟩
          have hs_eq_loc : algebraMap (R W) Sloc (s * y) = algebraMap (R W) Sloc (r * π ^ e) := by
            simp only [map_mul, map_pow]
            rw [hq, show algebraMap (R W) Sloc s * (algebraMap (R W) Sloc π ^ e *
                Localization.mk r ⟨s, hs⟩) =
              algebraMap (R W) Sloc π ^ e * (algebraMap (R W) Sloc s *
                Localization.mk r ⟨s, hs⟩) by ring]
            rw [show algebraMap (R W) Sloc s * Localization.mk r ⟨s, hs⟩ =
                algebraMap (R W) Sloc r from by
              rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
                ← Localization.mk_one_eq_algebraMap]
              exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [sub_eq_add_neg]⟩)]
            ring
          exact IsLocalization.injective Sloc v.asIdeal.primeCompl_le_nonZeroDivisors hs_eq_loc
        obtain ⟨r, s, hs_not, hs_eq⟩ := hmem_loc
        set c : K := e1 (Ideal.Quotient.mk _ s)
        have hc_ne : c ≠ 0 := by
          intro h0
          have : Ideal.Quotient.mk v.asIdeal s = 0 := e1.injective (by simpa [c] using h0)
          exact hs_not (Ideal.Quotient.eq_zero_iff_mem.mp this)
        have hs_sub : s - algebraMap K (R W) c ∈ v.asIdeal := by
          have : e1 (Ideal.Quotient.mk _ (s - algebraMap K (R W) c)) = 0 := by
            simp [c, map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mp (e1.injective (by simpa using this))
        refine ⟨algebraMap K (R W) c⁻¹ * r, ?_⟩
        change mkQ (algebraMap K (R W) c⁻¹ * r * π ^ e) = mkQ x
        rw [show mkQ x = mkQ y from hyeq.symm]
        apply (Submodule.Quotient.eq ((v.asIdeal ^ (e + 1)).restrictScalars K)).mpr
        have hcalc : algebraMap K (R W) c⁻¹ * r * π ^ e - y =
            algebraMap K (R W) c⁻¹ * ((s - algebraMap K (R W) c) * y) := by
          rw [mul_assoc, ← hs_eq]
          simp only [sub_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
        rw [hcalc]
        refine Ideal.mul_mem_left _ _ ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hs_sub hy
    let p_e : Submodule K (R W) := (v.asIdeal ^ e).restrictScalars K
    let p_e1 : Submodule K (R W) := (v.asIdeal ^ (e + 1)).restrictScalars K
    have hp_le : p_e1 ≤ p_e := Ideal.pow_le_pow_right (Nat.le_succ e)
    have hQ_equiv : (Q ⧸ Ssub) ≃ₗ[K] (R W ⧸ p_e) := by
      rw [hS_eq]
      exact Submodule.quotientQuotientEquivQuotient p_e1 p_e hp_le
    haveI : Module.Finite K (R W ⧸ p_e) := ih_fin
    have hQ_fin : Module.Finite K (Q ⧸ Ssub) := Module.Finite.equiv hQ_equiv.symm
    have hQ_rank : Module.finrank K (Q ⧸ Ssub) = e := by
      rw [hQ_equiv.finrank_eq]; exact ih_rank
    have hfin_tot : Module.Finite K Q := Module.Finite.of_submodule_quotient Ssub
    refine ⟨hfin_tot, ?_⟩
    have hadd := Submodule.finrank_quotient_add_finrank Ssub
    rw [hQ_rank, hS_rank] at hadd
    exact hadd.symm

private lemma product_formula_R {r : R W} (hr : r ≠ 0) :
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W),
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors) =
    ordInfNat W r := by
  classical
  have hI0 : (Ideal.span {r} : Ideal (R W)) ≠ 0 := by simp [hr]
  have hfac := Ideal.finprod_heightOneSpectrum_factorization hI0
  have hfin := Ideal.hasFiniteMulSupport hI0
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (R W)) := hfin.toFinset
  let e : IsDedekindDomain.HeightOneSpectrum (R W) → ℕ :=
    fun v => (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors
  have hprod : Ideal.span {r} = ∏ v ∈ S, v.asIdeal ^ e v := by
    rw [← hfac, finprod_def, dif_pos hfin]
    rfl
  have hcop : Pairwise (fun u v : S => IsCoprime (u.1.asIdeal ^ e u.1) (v.1.asIdeal ^ e v.1)) := by
    intro u v huv
    apply IsCoprime.pow
    have hne : u.1.asIdeal ≠ v.1.asIdeal :=
      fun h => huv (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((u.1.isPrime.isMaximal u.1.ne_bot).coprime_of_ne (v.1.isPrime.isMaximal v.1.ne_bot) hne)
  have hinf : ∏ v ∈ S, v.asIdeal ^ e v = ⨅ v : S, v.1.asIdeal ^ e v.1 := by
    rw [← Finset.prod_coe_sort S]
    have hcop' : ((Finset.univ : Finset S) : Set S).Pairwise
        (Function.onFun IsCoprime (fun v : S => v.1.asIdeal ^ e v.1)) :=
      fun u _ v _ huv => hcop huv
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop'
  have hquot_equiv : (R W ⧸ Ideal.span {r}) ≃ₐ[K] ∀ v : S, R W ⧸ v.1.asIdeal ^ e v.1 := by
    rw [hprod, hinf]
    let f := Ideal.quotientInfRingEquivPiQuotient (fun v : S => v.1.asIdeal ^ e v.1) hcop
    refine AlgEquiv.ofRingEquiv (f := f) fun c => ?_
    ext v; rfl
  have hfin_sum : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), e v) = ∑ v ∈ S, e v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    rw [Function.mem_support] at hv
    exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr (by
      change v.asIdeal ^ e v ≠ 1
      intro h1
      rw [Ideal.one_eq_top] at h1
      exact v.isPrime.ne_top (top_le_iff.mp (h1.ge.trans (Ideal.pow_le_self hv)))))
  rw [show (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W),
    (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors) = ∑ v ∈ S, e v from hfin_sum]
  haveI : ∀ v : S, Module.Finite K (R W ⧸ v.1.asIdeal ^ e v.1) :=
    fun v => (finrank_and_finite_quotient_pow W v.1 (e v.1)).1
  calc ∑ v ∈ S, e v
      = ∑ v : S, Module.finrank K (R W ⧸ v.1.asIdeal ^ e v.1) := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun v _ => (finrank_and_finite_quotient_pow W v.1 (e v.1)).2.symm
    _ = Module.finrank K (∀ v : S, R W ⧸ v.1.asIdeal ^ e v.1) :=
          (Module.finrank_pi_fintype K).symm
    _ = Module.finrank K (R W ⧸ Ideal.span {r}) := hquot_equiv.toLinearEquiv.finrank_eq.symm
    _ = ordInfNat W r :=
          finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W.toAffine) hr

end AlgClosed

end Dedekind

end HasseProof

/- ### Part A3: Local `PlaceVal`, height `ht`, parallelogram law, and `hasse_bound` -/

namespace HasseProof

section Height

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]

private noncomputable def pole (v : Valuation (L W) (WithZero (Multiplicative ℤ))) (x : L W) : ℤ :=
  max 0 (WithZero.log (v x))

private lemma pole_eq_zero_of_le_one {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x : L W} (hx : v x ≤ 1) : pole W v x = 0 := by
  unfold pole
  by_cases h0 : x = 0
  · simp [h0]
  have hlog : WithZero.log (v x) ≤ 0 := by
    have := WithZero.exp_log (v.ne_zero_iff.mpr h0)
    rw [← this, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
    exact hx
  exact max_eq_left hlog

private lemma pole_eq_log_of_one_lt {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x : L W} (hx : 1 < v x) : pole W v x = WithZero.log (v x) := by
  unfold pole
  have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx
  have hlog : 0 < WithZero.log (v x) := by
    have := WithZero.exp_log (v.ne_zero_iff.mpr hx0)
    rw [← this, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact hx
  exact max_eq_right hlog.le

private lemma log_eq_zero_of_eq_one {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x : L W} (hx : v x = 1) : WithZero.log (v x) = 0 := by
  rw [hx, WithZero.log_one]

private lemma log_mul {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x y : L W} (hx : x ≠ 0) (hy : y ≠ 0) :
    WithZero.log (v (x * y)) = WithZero.log (v x) + WithZero.log (v y) := by
  rw [map_mul, WithZero.log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy)]

private lemma log_div {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x y : L W} (hx : x ≠ 0) (hy : y ≠ 0) :
    WithZero.log (v (x / y)) = WithZero.log (v x) - WithZero.log (v y) := by
  rw [map_div₀, WithZero.log_div (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy)]

private lemma log_pow {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    (x : L W) (n : ℕ) : WithZero.log (v (x ^ n)) = n * WithZero.log (v x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx]
    rw [pow_succ, log_mul W (pow_ne_zero n hx) hx, ih]; push_cast; ring

private lemma val_add_eq_max_of_lt {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x y : L W} (h : v x < v y) : v (x + y) = v y :=
  Valuation.map_add_eq_of_lt_right v h

private lemma val_add_eq_max_of_gt {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x y : L W} (h : v y < v x) : v (x + y) = v x := by
  rw [add_comm]; exact Valuation.map_add_eq_of_lt_right v h

private lemma val_le_one_of_K (v : Valuation (L W) (WithZero (Multiplicative ℤ)))
    (hK : ∀ c : K, c ≠ 0 → v (algebraMap K (L W) c) = 1) (c : K) :
    v (algebraMap K (L W) c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [hK c hc]

private lemma val_le_max_pow {v : Valuation (L W) (WithZero (Multiplicative ℤ))}
    {x y : L W} (h : v x ≤ v y) (n : ℕ) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

/-- Uniform abstraction of a discrete place of `L` over `K` with residue field `K`. -/
private structure PlaceVal (K : Type*) (L : Type*) [Field K] [Field L] [Algebra K L] where
  v : Valuation L (WithZero (Multiplicative ℤ))
  val_K : ∀ c : K, c ≠ 0 → v (algebraMap K L c) = 1
  ev : ∀ x : L, v x ≤ 1 → K
  ev_spec : ∀ x (hx : v x ≤ 1), v (x - algebraMap K L (ev x hx)) < 1

section PlaceValAPI

variable {K₀ L₀ : Type*} [Field K₀] [Field L₀] [Algebra K₀ L₀]

private lemma PlaceVal.val_const_le_one (pv : PlaceVal K₀ L₀) (c : K₀) :
    pv.v (algebraMap K₀ L₀ c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [pv.val_K c hc]

private lemma PlaceVal.ev_eq_of_lt (pv : PlaceVal K₀ L₀) {x : L₀} (hx : pv.v x ≤ 1) {c : K₀}
    (hc : pv.v (x - algebraMap K₀ L₀ c) < 1) : pv.ev x hx = c := by
  by_contra hne
  have hsub : pv.v (algebraMap K₀ L₀ (c - pv.ev x hx)) = 1 :=
    pv.val_K _ (sub_ne_zero.mpr (Ne.symm hne))
  have heq : algebraMap K₀ L₀ (c - pv.ev x hx) =
      (x - algebraMap K₀ L₀ (pv.ev x hx)) - (x - algebraMap K₀ L₀ c) := by
    rw [map_sub]; ring
  rw [heq] at hsub
  have hlt : pv.v ((x - algebraMap K₀ L₀ (pv.ev x hx)) - (x - algebraMap K₀ L₀ c)) < 1 :=
    lt_of_le_of_lt (pv.v.map_sub _ _) (max_lt (pv.ev_spec x hx) hc)
  exact hlt.ne hsub

private lemma PlaceVal.ev_add (pv : PlaceVal K₀ L₀) {x y : L₀} (hx : pv.v x ≤ 1) (hy : pv.v y ≤ 1) :
    pv.ev (x + y) ((pv.v.map_add x y).trans (max_le hx hy)) = pv.ev x hx + pv.ev y hy := by
  apply pv.ev_eq_of_lt
  have hring : x + y - algebraMap K₀ L₀ (pv.ev x hx + pv.ev y hy) =
      (x - algebraMap K₀ L₀ (pv.ev x hx)) + (y - algebraMap K₀ L₀ (pv.ev y hy)) := by
    rw [map_add]; ring
  rw [hring]
  exact lt_of_le_of_lt (pv.v.map_add _ _) (max_lt (pv.ev_spec x hx) (pv.ev_spec y hy))

private lemma PlaceVal.ev_mul (pv : PlaceVal K₀ L₀) {x y : L₀} (hx : pv.v x ≤ 1) (hy : pv.v y ≤ 1) :
    pv.ev (x * y) (by rw [map_mul]; exact mul_le_one₀ hx zero_le hy) =
      pv.ev x hx * pv.ev y hy := by
  apply pv.ev_eq_of_lt
  have hring : x * y - algebraMap K₀ L₀ (pv.ev x hx * pv.ev y hy) =
      (x - algebraMap K₀ L₀ (pv.ev x hx)) * y +
      algebraMap K₀ L₀ (pv.ev x hx) * (y - algebraMap K₀ L₀ (pv.ev y hy)) := by
    rw [map_mul]; ring
  rw [hring]
  refine lt_of_le_of_lt (pv.v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (by simpa using pv.ev_spec x hx)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pv.val_const_le_one _) zero_le)
      (by simpa using pv.ev_spec y hy)

private lemma PlaceVal.ev_const (pv : PlaceVal K₀ L₀) (c : K₀) :
    pv.ev (algebraMap K₀ L₀ c) (pv.val_const_le_one c) = c :=
  pv.ev_eq_of_lt _ (by
    rw [sub_self, map_zero, ← WithZero.exp_zero]; exact WithZero.exp_pos)

private lemma PlaceVal.ev_eq_zero_iff (pv : PlaceVal K₀ L₀) {x : L₀} (hx : pv.v x ≤ 1) :
    pv.ev x hx = 0 ↔ pv.v x < 1 := by
  constructor
  · intro h0
    have h := pv.ev_spec x hx
    rw [h0, map_zero, sub_zero] at h
    exact h
  · intro hlt
    exact pv.ev_eq_of_lt hx (by rw [map_zero, sub_zero]; exact hlt)

private noncomputable def PlaceVal.valSubring (pv : PlaceVal K₀ L₀) : Subring L₀ where
  carrier := {x | pv.v x ≤ 1}
  mul_mem' hx hy := by show pv.v (_ * _) ≤ 1; rw [map_mul]; exact mul_le_one₀ hx zero_le hy
  one_mem' := by show pv.v 1 ≤ 1; rw [map_one]
  add_mem' hx hy := (pv.v.map_add _ _).trans (max_le hx hy)
  zero_mem' := by show pv.v 0 ≤ 1; rw [map_zero]; exact zero_le
  neg_mem' hx := by show pv.v (-_) ≤ 1; rwa [Valuation.map_neg]

private noncomputable def PlaceVal.evHom (pv : PlaceVal K₀ L₀) : pv.valSubring →+* K₀ where
  toFun x := pv.ev x.1 x.2
  map_one' := by
    have h := pv.ev_const 1
    exact (by simpa only [map_one] using h : pv.ev (1 : L₀) _ = 1)
  map_mul' x y := pv.ev_mul x.2 y.2
  map_zero' := by
    have h := pv.ev_const 0
    exact (by simpa only [map_zero] using h : pv.ev (0 : L₀) _ = 0)
  map_add' x y := pv.ev_add x.2 y.2

private lemma PlaceVal.evHom_const (pv : PlaceVal K₀ L₀) (c : K₀) :
    pv.evHom ⟨algebraMap K₀ L₀ c, pv.val_const_le_one c⟩ = c :=
  pv.ev_const c

private lemma PlaceVal.evHom_eq_zero_iff (pv : PlaceVal K₀ L₀) (x : pv.valSubring) :
    pv.evHom x = 0 ↔ pv.v x.1 < 1 :=
  pv.ev_eq_zero_iff x.2

end PlaceValAPI

/-- Helper: if `v.valuation (L W) x ≤ 1`, then `x = algebraMap r / algebraMap s` with `s ∉ v.asIdeal`. -/
private lemma exists_rep_of_val_le_one (v : IsDedekindDomain.HeightOneSpectrum (R W))
    {x : L W} (hx : v.valuation (L W) x ≤ 1) :
    ∃ r s : R W, s ∉ v.asIdeal ∧
      x = algebraMap (R W) (L W) r / algebraMap (R W) (L W) s := by
  let Sloc := Localization.AtPrime v.asIdeal
  haveI : IsDiscreteValuationRing Sloc :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (R W) v.ne_bot Sloc
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπ_mem : π ∈ v.asIdeal := by
    rw [← v.intValuation_lt_one_iff_mem, hπ]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hπ_max : algebraMap (R W) Sloc π ∈ IsLocalRing.maximalIdeal Sloc := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc]
    exact Ideal.mem_map_of_mem _ hπ_mem
  have hπ_not_sq : algebraMap (R W) Sloc π ∉ IsLocalRing.maximalIdeal Sloc ^ 2 := by
    intro hmem
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc, ← Ideal.map_pow,
      IsLocalization.mem_map_algebraMap_iff v.asIdeal.primeCompl Sloc] at hmem
    obtain ⟨⟨a, s⟩, hs⟩ := hmem
    have hseq : s.1 * π = a.1 := by
      apply IsLocalization.injective Sloc v.asIdeal.primeCompl_le_nonZeroDivisors
      rw [map_mul, mul_comm]; exact hs
    have hle : v.intValuation (s.1 * π) ≤ WithZero.exp (-(2 : ℤ)) :=
      (mem_ideal_pow_iff_intVal W v _ 2).mp (hseq ▸ a.2)
    rw [map_mul, v.intValuation_eq_one_iff.mpr s.2, one_mul, hπ, WithZero.exp_le_exp] at hle
    omega
  have hgen : IsLocalRing.maximalIdeal Sloc = Ideal.span {algebraMap (R W) Sloc π} := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Sloc
    have hmax_p : IsLocalRing.maximalIdeal Sloc = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
    rw [hmax_p] at hπ_max hπ_not_sq
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hπ_max
    have hu_unit : IsUnit u := by
      by_contra hnu
      have hu_m : u ∈ IsLocalRing.maximalIdeal Sloc := (IsLocalRing.mem_maximalIdeal _).mpr hnu
      rw [hmax_p] at hu_m
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hu_m
      apply hπ_not_sq
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨w, by rw [hu, hw]; ring⟩
    apply le_antisymm
    · rw [hmax_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(hu_unit.unit⁻¹ : Slocˣ), by rw [hu]; simp [mul_assoc]⟩
    · rw [Ideal.span_singleton_le_iff_mem, hmax_p]
      exact Ideal.mem_span_singleton.mpr ⟨u, hu⟩
  have hdiv_mem : ∀ a b : R W, b ≠ 0 → v.intValuation a ≤ v.intValuation b →
      ∃ r s : R W, s ∉ v.asIdeal ∧ s * a = r * b := by
    intro a b hb hle
    by_cases ha : a = 0
    · exact ⟨0, 1, fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp [ha]⟩
    have hvb : v.intValuation b = WithZero.exp (-((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {b})).factors : ℤ)) := v.intValuation_if_neg hb
    set m := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {b})).factors
    have hbm : b ∈ v.asIdeal ^ m := (mem_ideal_pow_iff_intVal W v b m).mpr (by rw [hvb])
    have hb_not : b ∉ v.asIdeal ^ (m + 1) := by
      intro hmem; have := (mem_ideal_pow_iff_intVal W v b (m + 1)).mp hmem
      rw [hvb, WithZero.exp_le_exp] at this; omega
    have ham : a ∈ v.asIdeal ^ m := (mem_ideal_pow_iff_intVal W v a m).mpr (hle.trans_eq hvb)
    have hb_loc : algebraMap (R W) Sloc b ∈ IsLocalRing.maximalIdeal Sloc ^ m := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hbm
    have hb_not_loc : algebraMap (R W) Sloc b ∉ IsLocalRing.maximalIdeal Sloc ^ (m + 1) := by
      intro hmem
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc, ← Ideal.map_pow,
        IsLocalization.mem_map_algebraMap_iff v.asIdeal.primeCompl Sloc] at hmem
      obtain ⟨⟨c, s⟩, hs⟩ := hmem
      have hseq : s.1 * b = c.1 := by
        apply IsLocalization.injective Sloc v.asIdeal.primeCompl_le_nonZeroDivisors
        rw [map_mul, mul_comm]; exact hs
      have hle' := (mem_ideal_pow_iff_intVal W v _ (m + 1)).mp (hseq ▸ c.2)
      rw [map_mul, v.intValuation_eq_one_iff.mpr s.2, one_mul, hvb, WithZero.exp_le_exp] at hle'
      omega
    have ha_loc : algebraMap (R W) Sloc a ∈ IsLocalRing.maximalIdeal Sloc ^ m := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal Sloc, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ham
    rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb_loc hb_not_loc ha_loc
    obtain ⟨ub, hub⟩ := hb_loc
    obtain ⟨ua, hua⟩ := ha_loc
    have hub_unit : IsUnit ub := by
      by_contra hnu
      have hmem := (IsLocalRing.mem_maximalIdeal _).mpr hnu
      rw [hgen, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      exact hb_not_loc ⟨w, by rw [hub, hw, pow_succ]; ring⟩
    let q : Sloc := ua * (hub_unit.unit⁻¹ : Slocˣ)
    obtain ⟨⟨r, ⟨s, hs⟩⟩, hq_mk⟩ := IsLocalization.surj v.asIdeal.primeCompl q
    refine ⟨r, s, hs, ?_⟩
    have hq_eq : algebraMap (R W) Sloc a = q * algebraMap (R W) Sloc b := by
      rw [hua, hub]
      change _ = ua * (hub_unit.unit⁻¹ : Slocˣ) * (algebraMap (R W) Sloc π ^ m * ub)
      calc algebraMap (R W) Sloc π ^ m * ua
          = algebraMap (R W) Sloc π ^ m * ua * (ub * (hub_unit.unit⁻¹ : Slocˣ)) := by
              rw [show ub * (hub_unit.unit⁻¹ : Slocˣ) = 1 from hub_unit.mul_val_inv, mul_one]
        _ = _ := by ring
    have hs_eq_loc : algebraMap (R W) Sloc (s * a) = algebraMap (R W) Sloc (r * b) := by
      simp only [map_mul]
      rw [hq_eq, show algebraMap (R W) Sloc s * (q * algebraMap (R W) Sloc b) =
        (q * algebraMap (R W) Sloc s) * algebraMap (R W) Sloc b by ring, hq_mk]
    exact IsLocalization.injective Sloc v.asIdeal.primeCompl_le_nonZeroDivisors hs_eq_loc
  induction x using Localization.induction_on with | H pq =>
  rcases pq with ⟨a, b⟩
  have hb : (b : R W) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hmk : Localization.mk a b = algebraMap (R W) (L W) a / algebraMap (R W) (L W) b := by
    rw [eq_div_iff (fun h0 => hb ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0))]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
  have hle : v.intValuation a ≤ v.intValuation b := by
    rw [hmk, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap] at hx
    have hvb_pos : 0 < v.intValuation b := by
      rw [v.intValuation_if_neg hb]; exact WithZero.exp_pos
    exact (div_le_one₀ hvb_pos).mp hx
  obtain ⟨r, s, hs, hseq⟩ := hdiv_mem a b hb hle
  refine ⟨r, s, hs, ?_⟩
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
  have hbL : algebraMap (R W) (L W) b ≠ 0 :=
    fun h0 => hb ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0)
  have hsL : algebraMap (R W) (L W) s ≠ 0 :=
    fun h0 => hs0 ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0)
  rw [hmk, div_eq_div_iff hbL hsL]
  simpa [map_mul, mul_comm] using congr_arg (algebraMap (R W) (L W)) hseq

/-- Finite `PlaceVal` from a `HeightOneSpectrum`. -/
private noncomputable def placeValOfFin (v : IsDedekindDomain.HeightOneSpectrum (R W)) :
    PlaceVal K (L W) :=
  let p := exists_point_of_place W v
  let x₀ := p.choose
  let y₀ := p.choose_spec.choose
  let hEq := p.choose_spec.choose_spec.choose
  let hm : v.asIdeal = Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) :=
    congr_arg IsDedekindDomain.HeightOneSpectrum.asIdeal p.choose_spec.choose_spec.choose_spec
  let e1 : R W →+* K := evalPoint W hEq
  have he1_ker : ∀ r : R W, e1 r = 0 ↔ r ∈ v.asIdeal := by
    intro r
    constructor
    · intro h0
      haveI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
      have hconst : r - algebraMap K (R W) (e1 r) ∈ v.asIdeal := by
        rw [hm]
        -- Since R W / XYIdeal ≃ₐ[K] K and evalPoint agrees with it on K, X, Y!
        let eqv := Affine.CoordinateRing.quotientXYIdealEquiv (eval_poly_eq_zero W hEq)
        have hcomp : ∀ z : R W, eqv (Ideal.Quotient.mk _ z) = e1 z := by
          intro z
          obtain ⟨pa, qa, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
          have hker_eval : ∀ f : K[X], eqv (Ideal.Quotient.mk _ (Affine.CoordinateRing.mk W.toAffine (C f))) =
              e1 (Affine.CoordinateRing.mk W.toAffine (C f)) := by
            intro f
            induction f using Polynomial.induction_on' with
            | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
            | monomial n c =>
              rw [Polynomial.C_mul_X_pow_eq_monomial.symm]
              simp only [map_mul, map_pow]
              congr 1
              · change eqv (Ideal.Quotient.mk _ (algebraMap K (R W) c)) = e1 (Affine.CoordinateRing.mk W.toAffine (C (C c)))
                rw [show Ideal.Quotient.mk (Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)) (algebraMap K (R W) c) =
                    algebraMap K _ c from rfl, eqv.commutes c]; simp [e1, evalPoint, algebraMap_K_eq]
              · have hXsub : Affine.CoordinateRing.mk W.toAffine (C X) -
                    algebraMap K (R W) x₀ = Affine.CoordinateRing.XClass W.toAffine x₀ := by
                  simp [Affine.CoordinateRing.XClass, algebraMap_K_eq, map_sub]
                have hmemX : Affine.CoordinateRing.XClass W.toAffine x₀ ∈
                    Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) := Ideal.subset_span (by simp)
                have h0' : eqv (Ideal.Quotient.mk _ (Affine.CoordinateRing.XClass W.toAffine x₀)) = 0 := by
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemX, map_zero]
                rw [← hXsub, map_sub, map_sub,
                  show eqv (Ideal.Quotient.mk _ (algebraMap K (R W) x₀)) = x₀ from eqv.commutes x₀,
                  sub_eq_zero] at h0'
                have hXev : e1 (Affine.CoordinateRing.mk W.toAffine (C X)) = x₀ := by
                  change AdjoinRoot.lift (Polynomial.evalRingHom x₀) y₀ _ (AdjoinRoot.mk _ (C X)) = x₀
                  rw [AdjoinRoot.lift_mk]; simp
                rw [h0', hXev]
          have hY_eq : eqv (Ideal.Quotient.mk _ (Affine.CoordinateRing.mk W.toAffine Y)) =
              e1 (Affine.CoordinateRing.mk W.toAffine Y) := by
            have hYsub : Affine.CoordinateRing.mk W.toAffine Y -
                algebraMap K (R W) y₀ = Affine.CoordinateRing.YClass W.toAffine (C y₀) := by
              simp [Affine.CoordinateRing.YClass, algebraMap_K_eq, map_sub]
            have hmemY : Affine.CoordinateRing.YClass W.toAffine (C y₀) ∈
                Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) := Ideal.subset_span (by simp)
            have h0' : eqv (Ideal.Quotient.mk _ (Affine.CoordinateRing.YClass W.toAffine (C y₀))) = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemY, map_zero]
            rw [← hYsub, map_sub, map_sub,
              show eqv (Ideal.Quotient.mk _ (algebraMap K (R W) y₀)) = y₀ from eqv.commutes y₀,
              sub_eq_zero] at h0'
            have hYev : e1 (Affine.CoordinateRing.mk W.toAffine Y) = y₀ := by
              change AdjoinRoot.lift (Polynomial.evalRingHom x₀) y₀ _ (AdjoinRoot.mk _ Y) = y₀
              rw [AdjoinRoot.lift_mk]; simp
            rw [h0', hYev]
          simp only [Affine.CoordinateRing.smul, mul_one, map_add, map_mul, hker_eval, hY_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (eqv.injective (by
          rw [map_zero,
            show (Ideal.Quotient.mk (Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀))) (r - algebraMap K (R W) (e1 r)) =
              Ideal.Quotient.mk _ r - Ideal.Quotient.mk _ (algebraMap K (R W) (e1 r)) from map_sub _ _ _,
            map_sub, hcomp r,
            show eqv (Ideal.Quotient.mk _ (algebraMap K (R W) (e1 r))) = e1 r from eqv.commutes _,
            sub_self]))
      simpa [h0] using hconst
    · intro hr; rw [hm] at hr; exact evalPoint_eq_zero_of_mem W hEq hr
  have he1_K : ∀ c : K, e1 (algebraMap K (R W) c) = c := fun c => by simp [e1, evalPoint, algebraMap_K_eq]
  { v := v.valuation (L W)
    val_K := fun c hc => by
      change v.valuation (L W) (algebraMap (R W) (L W) (algebraMap K (R W) c)) = 1
      rw [v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
      intro hmem
      exact v.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_iff_ne_zero.mpr hc).map _))
    ev := fun x hx =>
      let hrep := exists_rep_of_val_le_one W v hx
      e1 hrep.choose / e1 hrep.choose_spec.choose
    ev_spec := fun x hx => by
      set hrep := exists_rep_of_val_le_one W v hx
      set r := hrep.choose
      set s := hrep.choose_spec.choose
      have hs_not : s ∉ v.asIdeal := hrep.choose_spec.choose_spec.1
      have hx_eq : x = algebraMap (R W) (L W) r / algebraMap (R W) (L W) s :=
        hrep.choose_spec.choose_spec.2
      have hes_ne : e1 s ≠ 0 := fun h0 => hs_not ((he1_ker s).mp h0)
      have hs0 : s ≠ 0 := fun h0 => hs_not (h0 ▸ v.asIdeal.zero_mem)
      have hsL_ne : algebraMap (R W) (L W) s ≠ 0 :=
        fun h0 => hs0 ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0)
      have hdiff_mem : r - algebraMap K (R W) (e1 r / e1 s) * s ∈ v.asIdeal := by
        rw [← he1_ker, map_sub, map_mul, he1_K, div_mul_cancel₀ _ hes_ne, sub_self]
      have hsub : x - algebraMap K (L W) (e1 r / e1 s) =
          algebraMap (R W) (L W) (r - algebraMap K (R W) (e1 r / e1 s) * s) /
          algebraMap (R W) (L W) s := by
        rw [hx_eq, div_sub' hsL_ne, map_sub, map_mul,
          show algebraMap K (L W) (e1 r / e1 s) =
            algebraMap (R W) (L W) (algebraMap K (R W) (e1 r / e1 s)) from rfl, mul_comm]
      rw [hsub, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
        v.intValuation_eq_one_iff.mpr hs_not, div_one]
      exact (v.intValuation_lt_one_iff_mem _).mpr hdiff_mem }

/-- `PlaceVal` at `∞`. -/
private noncomputable def placeValInf : PlaceVal K (L W) where
  v := valInf W
  val_K := fun c hc => valInf_of_K W hc
  ev := fun x hx => (exists_evInf W hx).choose
  ev_spec := fun x hx => (exists_evInf W hx).choose_spec

/-- Global product formula for `WithZero.log` on `L W \ {0}`. -/
private lemma product_formula_L {f : L W} (hf : f ≠ 0) :
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), WithZero.log (v.valuation (L W) f)) +
      WithZero.log (valInf W f) = 0 := by
  induction f using Localization.induction_on with | H p =>
  rcases p with ⟨a, b⟩
  have hb : (b : R W) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha : a ≠ 0 := by
    intro h0; subst h0; apply hf; simp [Localization.mk_zero]
  have hmk : Localization.mk a b = algebraMap (R W) (L W) a / algebraMap (R W) (L W) b := by
    rw [eq_div_iff (by
      intro h0; exact hb ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0))]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
  have hfin_supp : ∀ r : R W, r ≠ 0 →
      (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
        WithZero.log (v.valuation (L W) (algebraMap (R W) (L W) r))).Finite := by
    intro r hr
    have hI0 : (Ideal.span {r} : Ideal (R W)) ≠ 0 := by simp [hr]
    refine (Ideal.hasFiniteMulSupport hI0).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    rw [Function.mem_mulSupport]
    intro h1
    apply hv
    rw [v.valuation_of_algebraMap, v.intValuation_if_neg hr, WithZero.log_exp]
    have hcnt : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors = 0 := by
      by_contra hne
      have hne1 : v.asIdeal ^ (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {r})).factors ≠ 1 := by
        intro h1'; rw [Ideal.one_eq_top] at h1'
        exact v.isPrime.ne_top (top_le_iff.mp (h1'.ge.trans (Ideal.pow_le_self hne)))
      exact hne1 h1
    simp [hcnt]
  have hlog_R : ∀ r : R W, r ≠ 0 →
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W),
        WithZero.log (v.valuation (L W) (algebraMap (R W) (L W) r))) = -(ordInfNat W r : ℤ) := by
    intro r hr
    have hcongr : (fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
        WithZero.log (v.valuation (L W) (algebraMap (R W) (L W) r))) =
        (fun v => -((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {r})).factors : ℤ)) := by
      ext v; rw [v.valuation_of_algebraMap, v.intValuation_if_neg hr, WithZero.log_exp]
    rw [hcongr]
    have hcast := congr_arg (fun n : ℕ => -(n : ℤ)) (product_formula_R W hr)
    have hfin_nat : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors).Finite := by
      have hI0 : (Ideal.span {r} : Ideal (R W)) ≠ 0 := by simp [hr]
      refine (Ideal.hasFiniteMulSupport hI0).subset ?_
      intro v hv; rw [Function.mem_support] at hv; rw [Function.mem_mulSupport]
      intro h1; rw [Ideal.one_eq_top] at h1
      exact v.isPrime.ne_top (top_le_iff.mp (h1.ge.trans (Ideal.pow_le_self hv)))
    have hfin_neg : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
        -((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ)).Finite :=
      hfin_nat.subset fun v hv => by
        rw [Function.mem_support] at hv ⊢; omega
    rw [← hcast, finsum_eq_sum _ hfin_nat, finsum_eq_sum _ hfin_neg, Finset.sum_neg_distrib]
    have hset : hfin_neg.toFinset = hfin_nat.toFinset := by
      ext v
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Function.mem_support, Function.mem_support]
      exact ⟨fun h h0 => h (by simp [h0]), fun h h0 => h (by exact_mod_cast (neg_eq_zero.mp h0))⟩
    rw [hset]
    simp only [Nat.cast_sum]
  have haL : algebraMap (R W) (L W) a ≠ 0 :=
    fun h0 => ha ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0)
  have hbL : algebraMap (R W) (L W) b ≠ 0 :=
    fun h0 => hb ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0)
  rw [hmk]
  have hsplit : (fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
      WithZero.log (v.valuation (L W) (algebraMap (R W) (L W) a / algebraMap (R W) (L W) b))) =
      (fun v => WithZero.log (v.valuation (L W) (algebraMap (R W) (L W) a)) -
                WithZero.log (v.valuation (L W) (algebraMap (R W) (L W) b))) := by
    ext v; exact log_div W haL hbL
  rw [hsplit, finsum_sub_distrib (hfin_supp a ha) (hfin_supp b hb),
    hlog_R a ha, hlog_R b hb, log_div W haL hbL,
    valInf_of_R W ha, valInf_of_R W hb, WithZero.log_exp, WithZero.log_exp]
  ring

/-- Local parallelogram valuation identity at ANY `PlaceVal` (finite or `∞`, any char). -/
private lemma local_parallelogram_identity (pv : PlaceVal K (L W))
    {x₁ x₂ u₁ u₂ : L W}
    (hxne : x₁ ≠ x₂)
    (hsum : (x₁ - x₂) ^ 2 * (u₁ + u₂) =
      2 * x₁ * x₂ * (x₁ + x₂) +
        algebraMap K (L W) W.b₂ * x₁ * x₂ +
        algebraMap K (L W) W.b₄ * (x₁ + x₂) +
        algebraMap K (L W) W.b₆)
    (hprod : (x₁ - x₂) ^ 2 * (u₁ * u₂) =
      x₁ ^ 2 * x₂ ^ 2 -
        algebraMap K (L W) W.b₄ * x₁ * x₂ -
        algebraMap K (L W) W.b₆ * (x₁ + x₂) -
        algebraMap K (L W) W.b₈) :
    pole W pv.v u₁ + pole W pv.v u₂ =
      -WithZero.log (pv.v ((x₁ - x₂) ^ 2)) + 2 * pole W pv.v x₁ + 2 * pole W pv.v x₂ := by
  set D : L W := (x₁ - x₂) ^ 2
  set A : L W := 2 * x₁ * x₂ * (x₁ + x₂) +
    algebraMap K (L W) W.b₂ * x₁ * x₂ +
    algebraMap K (L W) W.b₄ * (x₁ + x₂) +
    algebraMap K (L W) W.b₆
  set B : L W := x₁ ^ 2 * x₂ ^ 2 -
    algebraMap K (L W) W.b₄ * x₁ * x₂ -
    algebraMap K (L W) W.b₆ * (x₁ + x₂) -
    algebraMap K (L W) W.b₈
  have hD_ne : D ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxne)
  -- Step 1: Quadratic Newton polygon: pole u₁ + pole u₂ = max 0 (log v(u₁+u₂)) (log v(u₁*u₂))
  have hquad : pole W pv.v u₁ + pole W pv.v u₂ =
      max 0 (max (if u₁ + u₂ = 0 then 0 else WithZero.log (pv.v (u₁ + u₂)))
                 (if u₁ * u₂ = 0 then 0 else WithZero.log (pv.v (u₁ * u₂)))) := by
    by_cases h1 : pv.v u₁ ≤ 1 <;> by_cases h2 : pv.v u₂ ≤ 1
    · rw [pole_eq_zero_of_le_one W h1, pole_eq_zero_of_le_one W h2, add_zero]
      have hs : pv.v (u₁ + u₂) ≤ 1 := (pv.v.map_add _ _).trans (max_le h1 h2)
      have hp : pv.v (u₁ * u₂) ≤ 1 := by rw [map_mul]; exact mul_le_one₀ h1 zero_le h2
      have hls : (if u₁ + u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ + u₂))) ≤ 0 := by
        split_ifs with h0
        · rfl
        · have := pole_eq_zero_of_le_one W hs; unfold pole at this; omega
      have hlp : (if u₁ * u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ * u₂))) ≤ 0 := by
        split_ifs with h0
        · rfl
        · have := pole_eq_zero_of_le_one W hp; unfold pole at this; omega
      exact (max_eq_left (max_le hls hlp)).symm
    · push Not at h2
      have hu2_ne : u₂ ≠ 0 := by intro h0; simp [h0] at h2
      rw [pole_eq_zero_of_le_one W h1, pole_eq_log_of_one_lt W h2, zero_add]
      have hs_eq : pv.v (u₁ + u₂) = pv.v u₂ := val_add_eq_max_of_lt W (lt_of_le_of_lt h1 h2)
      have hs_ne : u₁ + u₂ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hs_eq; exact (pv.v.ne_zero_iff.mpr hu2_ne) hs_eq.symm
      have hls_pos : 0 < WithZero.log (pv.v u₂) := by
        have := pole_eq_log_of_one_lt W h2
        have h := WithZero.exp_log (pv.v.ne_zero_iff.mpr hu2_ne)
        rw [← h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2; exact h2
      have hlp_le : (if u₁ * u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ * u₂))) ≤
          WithZero.log (pv.v u₂) := by
        split_ifs with h0
        · exact hls_pos.le
        · have hu1_ne : u₁ ≠ 0 := fun h => h0 (by simp [h])
          rw [log_mul W hu1_ne hu2_ne]
          have : WithZero.log (pv.v u₁) ≤ 0 := by
            have := pole_eq_zero_of_le_one W h1; unfold pole at this; omega
          omega
      rw [if_neg hs_ne, hs_eq, max_eq_left hlp_le, max_eq_right hls_pos.le]
    · push Not at h1
      have hu1_ne : u₁ ≠ 0 := by intro h0; simp [h0] at h1
      rw [pole_eq_log_of_one_lt W h1, pole_eq_zero_of_le_one W h2, add_zero]
      have hs_eq : pv.v (u₁ + u₂) = pv.v u₁ := val_add_eq_max_of_gt W (lt_of_le_of_lt h2 h1)
      have hs_ne : u₁ + u₂ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hs_eq; exact (pv.v.ne_zero_iff.mpr hu1_ne) hs_eq.symm
      have hls_pos : 0 < WithZero.log (pv.v u₁) := by
        have h := WithZero.exp_log (pv.v.ne_zero_iff.mpr hu1_ne)
        rw [← h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1; exact h1
      have hlp_le : (if u₁ * u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ * u₂))) ≤
          WithZero.log (pv.v u₁) := by
        split_ifs with h0
        · exact hls_pos.le
        · have hu2_ne : u₂ ≠ 0 := fun h => h0 (by simp [h])
          rw [log_mul W hu1_ne hu2_ne]
          have : WithZero.log (pv.v u₂) ≤ 0 := by
            have := pole_eq_zero_of_le_one W h2; unfold pole at this; omega
          omega
      rw [if_neg hs_ne, hs_eq, max_eq_left hlp_le, max_eq_right hls_pos.le]
    · push Not at h1 h2
      have hu1_ne : u₁ ≠ 0 := by intro h0; simp [h0] at h1
      have hu2_ne : u₂ ≠ 0 := by intro h0; simp [h0] at h2
      have hl1 : 0 < WithZero.log (pv.v u₁) := by
        have h := WithZero.exp_log (pv.v.ne_zero_iff.mpr hu1_ne)
        rw [← h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1; exact h1
      have hl2 : 0 < WithZero.log (pv.v u₂) := by
        have h := WithZero.exp_log (pv.v.ne_zero_iff.mpr hu2_ne)
        rw [← h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2; exact h2
      rw [pole_eq_log_of_one_lt W h1, pole_eq_log_of_one_lt W h2,
        if_neg (mul_ne_zero hu1_ne hu2_ne), log_mul W hu1_ne hu2_ne]
      have hls_le : (if u₁ + u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ + u₂))) ≤
          WithZero.log (pv.v u₁) + WithZero.log (pv.v u₂) := by
        split_ifs with h0
        · omega
        · have hmax : pv.v (u₁ + u₂) ≤ max (pv.v u₁) (pv.v u₂) := pv.v.map_add _ _
          rcases le_max_iff.mp hmax with h | h
          · have h' : WithZero.log (pv.v (u₁ + u₂)) ≤ WithZero.log (pv.v u₁) := by
              rw [← WithZero.exp_le_exp, WithZero.exp_log (pv.v.ne_zero_iff.mpr h0),
                WithZero.exp_log (pv.v.ne_zero_iff.mpr hu1_ne)]; exact h
            omega
          · have h' : WithZero.log (pv.v (u₁ + u₂)) ≤ WithZero.log (pv.v u₂) := by
              rw [← WithZero.exp_le_exp, WithZero.exp_log (pv.v.ne_zero_iff.mpr h0),
                WithZero.exp_log (pv.v.ne_zero_iff.mpr hu2_ne)]; exact h
            omega
      rw [max_eq_right hls_le, max_eq_right (by omega)]
  -- Step 2: Express in terms of v(D), v(A), v(B): max(v D, v A, v B) = exp(2*pole x₁ + 2*pole x₂)
  have hmax_DAB : max (max (pv.v D) (pv.v A)) (pv.v B) =
      WithZero.exp (2 * pole W pv.v x₁ + 2 * pole W pv.v x₂) := by
    have hcoeff_le : ∀ c : K, pv.v (algebraMap K (L W) c) ≤ 1 := val_le_one_of_K W pv.v pv.val_K
    have h2_le : pv.v (2 : L W) ≤ 1 := by
      simpa only [map_ofNat] using hcoeff_le (2 : K)
    -- Symmetric helper for the case v x₂ ≤ v x₁ and 1 < v x₁
    have hcase_mixed : ∀ {a b : L W}, 1 < pv.v a → pv.v b ≤ 1 →
        max (max (pv.v ((a - b) ^ 2))
                 (pv.v (2 * a * b * (a + b) + algebraMap K (L W) W.b₂ * a * b +
                        algebraMap K (L W) W.b₄ * (a + b) + algebraMap K (L W) W.b₆)))
            (pv.v (a ^ 2 * b ^ 2 - algebraMap K (L W) W.b₄ * a * b -
                   algebraMap K (L W) W.b₆ * (a + b) - algebraMap K (L W) W.b₈)) =
        WithZero.exp (2 * pole W pv.v a + 2 * pole W pv.v b) := by
      intro a b ha hb
      have hD_eq : pv.v ((a - b) ^ 2) = pv.v a ^ 2 := by
        rw [map_pow, sub_eq_add_neg, val_add_eq_max_of_gt W (by rw [Valuation.map_neg]; exact lt_of_le_of_lt hb ha)]
      have hadd_le : pv.v (a + b) ≤ pv.v a := (pv.v.map_add _ _).trans (max_le le_rfl (hb.trans ha.le))
      have hsq_ge : ∀ x, x ≤ pv.v a → x ≤ pv.v a ^ 2 := fun x hx =>
        hx.trans (le_self_pow₀ ha.le (by norm_num))
      have hA_le : pv.v (2 * a * b * (a + b) + algebraMap K (L W) W.b₂ * a * b +
          algebraMap K (L W) W.b₄ * (a + b) + algebraMap K (L W) W.b₆) ≤ pv.v a ^ 2 := by
        have ht1 : pv.v (2 * a * b * (a + b)) ≤ pv.v a ^ 2 := by
          simp only [map_mul]
          calc pv.v 2 * pv.v a * pv.v b * pv.v (a + b)
              ≤ 1 * pv.v a * 1 * pv.v a := by
                apply mul_le_mul _ hadd_le zero_le (zero_le)
                apply mul_le_mul _ hb zero_le (zero_le)
                exact mul_le_mul_of_nonneg_right h2_le zero_le
            _ = pv.v a ^ 2 := by rw [one_mul, mul_one, sq]
        have ht2 : pv.v (algebraMap K (L W) W.b₂ * a * b) ≤ pv.v a ^ 2 := by
          simp only [map_mul]
          refine hsq_ge _ ?_
          calc pv.v (algebraMap K (L W) W.b₂) * pv.v a * pv.v b
              ≤ 1 * pv.v a * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hcoeff_le _) zero_le) hb zero_le (zero_le)
            _ = pv.v a := by rw [one_mul, mul_one]
        have ht3 : pv.v (algebraMap K (L W) W.b₄ * (a + b)) ≤ pv.v a ^ 2 := by
          rw [map_mul]; refine hsq_ge _ ?_
          calc pv.v (algebraMap K (L W) W.b₄) * pv.v (a + b)
              ≤ 1 * pv.v a := mul_le_mul (hcoeff_le _) hadd_le zero_le zero_le_one
            _ = pv.v a := one_mul _
        have ht4 : pv.v (algebraMap K (L W) W.b₆) ≤ pv.v a ^ 2 :=
          (hcoeff_le _).trans (one_le_pow₀ ha.le)
        exact (pv.v.map_add _ _).trans (max_le ((pv.v.map_add _ _).trans (max_le
          ((pv.v.map_add _ _).trans (max_le ht1 ht2)) ht3)) ht4)
      have hB_le : pv.v (a ^ 2 * b ^ 2 - algebraMap K (L W) W.b₄ * a * b -
          algebraMap K (L W) W.b₆ * (a + b) - algebraMap K (L W) W.b₈) ≤ pv.v a ^ 2 := by
        have ht1 : pv.v (a ^ 2 * b ^ 2) ≤ pv.v a ^ 2 := by
          rw [map_mul, map_pow, map_pow]
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb)
        have ht2 : pv.v (algebraMap K (L W) W.b₄ * a * b) ≤ pv.v a ^ 2 := by
          simp only [map_mul]; refine hsq_ge _ ?_
          calc pv.v (algebraMap K (L W) W.b₄) * pv.v a * pv.v b
              ≤ 1 * pv.v a * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hcoeff_le _) zero_le) hb zero_le (zero_le)
            _ = pv.v a := by rw [one_mul, mul_one]
        have ht3 : pv.v (algebraMap K (L W) W.b₆ * (a + b)) ≤ pv.v a ^ 2 := by
          rw [map_mul]; refine hsq_ge _ ?_
          calc pv.v (algebraMap K (L W) W.b₆) * pv.v (a + b)
              ≤ 1 * pv.v a := mul_le_mul (hcoeff_le _) hadd_le zero_le zero_le_one
            _ = pv.v a := one_mul _
        have ht4 : pv.v (algebraMap K (L W) W.b₈) ≤ pv.v a ^ 2 :=
          (hcoeff_le _).trans (one_le_pow₀ ha.le)
        exact (pv.v.map_sub _ _).trans (max_le ((pv.v.map_sub _ _).trans (max_le
          ((pv.v.map_sub _ _).trans (max_le ht1 ht2)) ht3)) ht4)
      rw [hD_eq, max_eq_left hA_le, max_eq_left hB_le, pole_eq_log_of_one_lt W ha,
        pole_eq_zero_of_le_one W hb, mul_zero, add_zero,
        show (2 : ℤ) * WithZero.log (pv.v a) = WithZero.log (pv.v a) + WithZero.log (pv.v a) by ring,
        WithZero.exp_add, WithZero.exp_log (pv.v.ne_zero_iff.mpr (by intro h0; simp [h0] at ha)), sq]
    by_cases h1 : pv.v x₁ ≤ 1 <;> by_cases h2 : pv.v x₂ ≤ 1
    · -- Case 1: both regular (v x₁, v x₂ ≤ 1)
      rw [pole_eq_zero_of_le_one W h1, pole_eq_zero_of_le_one W h2]
      norm_num
      have hD_le : pv.v D ≤ 1 := by
        rw [show D = (x₁ - x₂) ^ 2 from rfl, map_pow]
        exact pow_le_one₀ zero_le ((pv.v.map_sub _ _).trans (max_le h1 h2))
      have hA_le : pv.v A ≤ 1 := by
        dsimp [A]
        refine (pv.v.map_add _ _).trans (max_le ((pv.v.map_add _ _).trans (max_le
          ((pv.v.map_add _ _).trans (max_le ?_ ?_)) ?_)) (hcoeff_le _))
        · simp only [map_mul]
          exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h2_le zero_le h1) zero_le h2) zero_le
            ((pv.v.map_add _ _).trans (max_le h1 h2))
        · simp only [map_mul]
          exact mul_le_one₀ (mul_le_one₀ (hcoeff_le _) zero_le h1) zero_le h2
        · rw [map_mul]
          exact mul_le_one₀ (hcoeff_le _) zero_le ((pv.v.map_add _ _).trans (max_le h1 h2))
      have hB_le : pv.v B ≤ 1 := by
        dsimp [B]
        refine (pv.v.map_sub _ _).trans (max_le ((pv.v.map_sub _ _).trans (max_le
          ((pv.v.map_sub _ _).trans (max_le ?_ ?_)) ?_)) (hcoeff_le _))
        · rw [map_mul, map_pow, map_pow]
          exact mul_le_one₀ (pow_le_one₀ zero_le h1) zero_le (pow_le_one₀ zero_le h2)
        · simp only [map_mul]
          exact mul_le_one₀ (mul_le_one₀ (hcoeff_le _) zero_le h1) zero_le h2
        · rw [map_mul]
          exact mul_le_one₀ (hcoeff_le _) zero_le ((pv.v.map_add _ _).trans (max_le h1 h2))
      apply le_antisymm (max_le (max_le hD_le hA_le) hB_le)
      by_contra hlt; push Not at hlt
      have hD_lt : pv.v D < 1 := lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hlt
      have hA_lt : pv.v A < 1 := lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) hlt
      have hB_lt : pv.v B < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
      let x1S : pv.valSubring := ⟨x₁, h1⟩
      let x2S : pv.valSubring := ⟨x₂, h2⟩
      let mkC : K → pv.valSubring := fun c => ⟨algebraMap K (L W) c, hcoeff_le c⟩
      set r₁ : K := pv.evHom x1S
      set r₂ : K := pv.evHom x2S
      have hD_ev : pv.evHom ((x1S - x2S) ^ 2) = 0 :=
        (pv.evHom_eq_zero_iff _).mpr hD_lt
      have hA_ev : pv.evHom (2 * x1S * x2S * (x1S + x2S) + mkC W.b₂ * x1S * x2S +
          mkC W.b₄ * (x1S + x2S) + mkC W.b₆) = 0 :=
        (pv.evHom_eq_zero_iff _).mpr hA_lt
      have hB_ev : pv.evHom (x1S ^ 2 * x2S ^ 2 - mkC W.b₄ * x1S * x2S -
          mkC W.b₆ * (x1S + x2S) - mkC W.b₈) = 0 :=
        (pv.evHom_eq_zero_iff _).mpr hB_lt
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hD_ev hA_ev hB_ev
      simp only [mkC, pv.evHom_const] at hA_ev hB_ev
      have hreq : r₁ = r₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hD_ev)
      have hpsi : 4 * r₁ ^ 3 + W.b₂ * r₁ ^ 2 + 2 * W.b₄ * r₁ + W.b₆ = 0 := by
        change 2 * r₁ * r₂ * (r₁ + r₂) + W.b₂ * r₁ * r₂ + W.b₄ * (r₁ + r₂) + W.b₆ = 0 at hA_ev
        rw [← hreq] at hA_ev; linear_combination hA_ev
      have hphi : r₁ ^ 4 - W.b₄ * r₁ ^ 2 - 2 * W.b₆ * r₁ - W.b₈ = 0 := by
        change r₁ ^ 2 * r₂ ^ 2 - W.b₄ * r₁ * r₂ - W.b₆ * (r₁ + r₂) - W.b₈ = 0 at hB_ev
        rw [← hreq] at hB_ev; linear_combination hB_ev
      exact not_two_torsion_common_zero W r₁ ⟨hpsi, hphi⟩
    · -- Case 2a: v x₁ ≤ 1 < v x₂
      push Not at h2
      have h := hcase_mixed h2 h1
      have hD : (x₁ - x₂) ^ 2 = (x₂ - x₁) ^ 2 := by ring
      have hA : A = 2 * x₂ * x₁ * (x₂ + x₁) + algebraMap K (L W) W.b₂ * x₂ * x₁ +
          algebraMap K (L W) W.b₄ * (x₂ + x₁) + algebraMap K (L W) W.b₆ := by dsimp [A]; ring
      have hB : B = x₂ ^ 2 * x₁ ^ 2 - algebraMap K (L W) W.b₄ * x₂ * x₁ -
          algebraMap K (L W) W.b₆ * (x₂ + x₁) - algebraMap K (L W) W.b₈ := by dsimp [B]; ring
      rw [show D = (x₂ - x₁) ^ 2 from hD, hA, hB, h, add_comm]
    · -- Case 2b: v x₂ ≤ 1 < v x₁
      push Not at h1
      exact hcase_mixed h1 h2
    · -- Case 3: both have poles (1 < v x₁ and 1 < v x₂)
      push Not at h1 h2
      have hx1_ne : x₁ ≠ 0 := by intro h0; simp [h0] at h1
      have hx2_ne : x₂ ≠ 0 := by intro h0; simp [h0] at h2
      have htarget : pv.v (x₁ ^ 2 * x₂ ^ 2) =
          WithZero.exp (2 * pole W pv.v x₁ + 2 * pole W pv.v x₂) := by
        rw [map_mul, map_pow, map_pow, pole_eq_log_of_one_lt W h1, pole_eq_log_of_one_lt W h2,
          WithZero.exp_add,
          show (2 : ℤ) * WithZero.log (pv.v x₁) = WithZero.log (pv.v x₁) + WithZero.log (pv.v x₁) by ring,
          show (2 : ℤ) * WithZero.log (pv.v x₂) = WithZero.log (pv.v x₂) + WithZero.log (pv.v x₂) by ring,
          WithZero.exp_add, WithZero.exp_add,
          WithZero.exp_log (pv.v.ne_zero_iff.mpr hx1_ne), WithZero.exp_log (pv.v.ne_zero_iff.mpr hx2_ne),
          sq, sq]
      have hprod_lt : ∀ {a b : L W}, 1 < pv.v a → 1 < pv.v b → pv.v a < pv.v a ^ 2 * pv.v b ^ 2 := by
        intro a b ha hb
        calc pv.v a = pv.v a * 1 := (mul_one _).symm
          _ < pv.v a * pv.v a := mul_lt_mul_of_pos_left ha (zero_lt_one.trans ha)
          _ ≤ pv.v a * pv.v a * pv.v b ^ 2 := le_mul_of_one_le_right zero_le (one_le_pow₀ hb.le)
          _ = pv.v a ^ 2 * pv.v b ^ 2 := by rw [← sq]
      have hprod_lt' : pv.v x₁ * pv.v x₂ < pv.v x₁ ^ 2 * pv.v x₂ ^ 2 := by
        calc pv.v x₁ * pv.v x₂ < pv.v x₁ ^ 2 * pv.v x₂ :=
              mul_lt_mul_of_pos_right (by simpa [sq] using lt_mul_of_one_lt_right (zero_lt_one.trans h1) h1)
                (zero_lt_one.trans h2)
          _ < pv.v x₁ ^ 2 * pv.v x₂ ^ 2 :=
              mul_lt_mul_of_pos_left (by simpa [sq] using lt_mul_of_one_lt_right (zero_lt_one.trans h2) h2)
                (pow_pos (zero_lt_one.trans h1) 2)
      have hB_eq : pv.v B = pv.v (x₁ ^ 2 * x₂ ^ 2) := by
        dsimp [B]
        have hlt_rest : pv.v (algebraMap K (L W) W.b₄ * x₁ * x₂ +
            algebraMap K (L W) W.b₆ * (x₁ + x₂) + algebraMap K (L W) W.b₈) < pv.v (x₁ ^ 2 * x₂ ^ 2) := by
          refine lt_of_le_of_lt (pv.v.map_add _ _) (max_lt (lt_of_le_of_lt (pv.v.map_add _ _) (max_lt ?_ ?_)) ?_)
          · simp only [map_mul]
            exact lt_of_le_of_lt (by
              calc pv.v (algebraMap K (L W) W.b₄) * pv.v x₁ * pv.v x₂
                  ≤ 1 * pv.v x₁ * pv.v x₂ := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hcoeff_le _) zero_le) zero_le
                _ = pv.v x₁ * pv.v x₂ := by rw [one_mul]) (by simpa only [map_pow] using hprod_lt')
          · rw [map_mul]
            have hadd := pv.v.map_add x₁ x₂
            refine lt_of_le_of_lt (mul_le_mul (hcoeff_le _) hadd zero_le zero_le_one) ?_
            rw [one_mul, map_mul, map_pow, map_pow]
            exact max_lt (hprod_lt h1 h2) (by rw [mul_comm (pv.v x₁ ^ 2)]; exact hprod_lt h2 h1)
          · rw [map_mul, map_pow, map_pow]
            exact lt_of_le_of_lt (hcoeff_le _) (one_lt_mul_of_lt_of_le (one_lt_pow₀ h1 (by norm_num))
              (one_le_pow₀ h2.le))
        rw [show x₁ ^ 2 * x₂ ^ 2 - algebraMap K (L W) W.b₄ * x₁ * x₂ -
            algebraMap K (L W) W.b₆ * (x₁ + x₂) - algebraMap K (L W) W.b₈ =
            -(algebraMap K (L W) W.b₄ * x₁ * x₂ + algebraMap K (L W) W.b₆ * (x₁ + x₂) +
              algebraMap K (L W) W.b₈) + x₁ ^ 2 * x₂ ^ 2 by ring]
        exact val_add_eq_max_of_lt W (by rwa [Valuation.map_neg])
      have hD_le : pv.v D ≤ pv.v (x₁ ^ 2 * x₂ ^ 2) := by
        rw [show D = (x₁ - x₂) ^ 2 from rfl, map_pow, map_mul, map_pow, map_pow]
        have hsub : pv.v (x₁ - x₂) ≤ max (pv.v x₁) (pv.v x₂) := pv.v.map_sub _ _
        rcases le_max_iff.mp hsub with h | h
        · calc pv.v (x₁ - x₂) ^ 2 ≤ pv.v x₁ ^ 2 := pow_le_pow_left' h 2
            _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 := le_mul_of_one_le_right zero_le (one_le_pow₀ h2.le)
        · calc pv.v (x₁ - x₂) ^ 2 ≤ pv.v x₂ ^ 2 := pow_le_pow_left' h 2
            _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 := le_mul_of_one_le_left zero_le (one_le_pow₀ h1.le)
      have hA_le : pv.v A ≤ pv.v (x₁ ^ 2 * x₂ ^ 2) := by
        dsimp [A]
        refine (pv.v.map_add _ _).trans (max_le ((pv.v.map_add _ _).trans (max_le
          ((pv.v.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)
        · simp only [map_mul, map_pow]
          have hadd : pv.v (x₁ + x₂) ≤ max (pv.v x₁) (pv.v x₂) := pv.v.map_add _ _
          have hle1 : pv.v 2 * pv.v x₁ * pv.v x₂ ≤ pv.v x₁ * pv.v x₂ := by
            simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le zero_le) zero_le
          calc pv.v 2 * pv.v x₁ * pv.v x₂ * pv.v (x₁ + x₂)
              ≤ (pv.v x₁ * pv.v x₂) * max (pv.v x₁) (pv.v x₂) :=
                mul_le_mul hle1 hadd zero_le (zero_le)
            _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 := by
                rcases max_choice (pv.v x₁) (pv.v x₂) with hm | hm
                · rw [hm]
                  calc pv.v x₁ * pv.v x₂ * pv.v x₁ = pv.v x₁ ^ 2 * pv.v x₂ := by
                        rw [mul_right_comm, ← sq]
                    _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 :=
                        mul_le_mul_of_nonneg_left (le_self_pow₀ h2.le (by norm_num)) zero_le
                · rw [hm]
                  calc pv.v x₁ * pv.v x₂ * pv.v x₂ = pv.v x₁ * pv.v x₂ ^ 2 := by
                        rw [mul_assoc, ← sq]
                    _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 :=
                        mul_le_mul_of_nonneg_right (le_self_pow₀ h1.le (by norm_num)) zero_le
        · simp only [map_mul, map_pow]
          calc pv.v (algebraMap K (L W) W.b₂) * pv.v x₁ * pv.v x₂
              ≤ 1 * pv.v x₁ * pv.v x₂ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hcoeff_le _) zero_le) zero_le
            _ = pv.v x₁ * pv.v x₂ := by rw [one_mul]
            _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 := hprod_lt'.le
        · rw [map_mul, map_mul, map_pow, map_pow]
          calc pv.v (algebraMap K (L W) W.b₄) * pv.v (x₁ + x₂)
              ≤ 1 * max (pv.v x₁) (pv.v x₂) := mul_le_mul (hcoeff_le _) (pv.v.map_add _ _) zero_le zero_le_one
            _ = max (pv.v x₁) (pv.v x₂) := one_mul _
            _ ≤ pv.v x₁ ^ 2 * pv.v x₂ ^ 2 := max_le (hprod_lt h1 h2).le
                (by rw [mul_comm (pv.v x₁ ^ 2)]; exact (hprod_lt h2 h1).le)
        · rw [map_mul, map_pow, map_pow]
          exact (hcoeff_le _).trans (mul_le_mul (one_le_pow₀ h1.le) (one_le_pow₀ h2.le) zero_le_one zero_le)
      rw [hB_eq]
      exact (le_antisymm
        (max_le (max_le hD_le hA_le) le_rfl)
        (le_max_right _ _)).trans htarget
  -- Step 3: Combine Step 1 and Step 2!
  rw [hquad]
  have hlog_eq : max 0 (max (if u₁ + u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ + u₂)))
                            (if u₁ * u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ * u₂)))) =
      -WithZero.log (pv.v D) + (2 * pole W pv.v x₁ + 2 * pole W pv.v x₂) := by
    have hD_pos : pv.v D ≠ 0 := pv.v.ne_zero_iff.mpr hD_ne
    have hlogD : WithZero.log (pv.v D) = WithZero.log (pv.v D) := rfl
    have heq_s : (if u₁ + u₂ = 0 then pv.v D else max (pv.v D) (pv.v A)) = max (pv.v D) (pv.v A) := by
      split_ifs with h0
      · have hA0 : A = 0 := by rw [← hsum, h0, mul_zero]
        simp [hA0]
      · rfl
    have hval_max : max (max (pv.v D) (pv.v A)) (pv.v B) =
        pv.v D * WithZero.exp (max 0 (max (if u₁ + u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ + u₂)))
                                          (if u₁ * u₂ = 0 then (0 : ℤ) else WithZero.log (pv.v (u₁ * u₂))))) := by
      have hmax_mul : ∀ (z : L W) (t : L W), pv.v t = pv.v D * pv.v z →
          max (pv.v D) (pv.v t) =
            pv.v D * WithZero.exp (max 0 (if z = 0 then (0 : ℤ) else WithZero.log (pv.v z))) := by
        intro z t htz
        by_cases h0 : z = 0
        · have ht0 : pv.v t = 0 := by rw [htz, h0, map_zero, mul_zero]
          simp [h0, ht0]
        · rw [if_neg h0, htz]
          by_cases hle : pv.v z ≤ 1
          · rw [max_eq_left (mul_le_of_le_one_right zero_le hle)]
            have : WithZero.log (pv.v z) ≤ 0 := by
              have := pole_eq_zero_of_le_one W hle; unfold pole at this; omega
            rw [max_eq_left this, WithZero.exp_zero, mul_one]
          · push Not at hle
            rw [max_eq_right (le_mul_of_one_le_right zero_le hle.le)]
            have hpos : 0 < WithZero.log (pv.v z) := by
              have h := WithZero.exp_log (pv.v.ne_zero_iff.mpr h0)
              rw [← h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hle; exact hle
            rw [max_eq_right hpos.le, WithZero.exp_log (pv.v.ne_zero_iff.mpr h0)]
      have hm1 := hmax_mul (u₁ + u₂) A (by rw [← hsum, map_mul])
      have hm2 := hmax_mul (u₁ * u₂) B (by rw [← hprod, map_mul])
      have hDmax : max (max (pv.v D) (pv.v A)) (pv.v B) =
          max (max (pv.v D) (pv.v A)) (max (pv.v D) (pv.v B)) := by
        apply le_antisymm
        · exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
        · exact max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _))
      have hmul_max : ∀ (c a b : WithZero (Multiplicative ℤ)), c * max a b = max (c * a) (c * b) := by
        intro c a b; rcases le_total a b with h | h
        · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
        · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
      rw [hDmax, hm1, hm2, ← hmul_max]
      congr 1
      have hexp_max : ∀ p q : ℤ, max (WithZero.exp p) (WithZero.exp q) = WithZero.exp (max p q) := by
        intro p q; rcases le_total p q with h | h
        · rw [max_eq_right (WithZero.exp_le_exp.mpr h), max_eq_right h]
        · rw [max_eq_left (WithZero.exp_le_exp.mpr h), max_eq_left h]
      rw [hexp_max, max_max_max_comm, max_self]
    rw [hmax_DAB, ← WithZero.exp_log hD_pos, ← WithZero.exp_add, WithZero.exp_inj] at hval_max
    omega
  omega

/-- Local duplication valuation identity at ANY `PlaceVal` (finite or `∞`, any char). -/
private lemma local_duplication_identity (pv : PlaceVal K (L W))
    {x u : L W}
    (hA_ne : 4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
      2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆ ≠ 0)
    (hdup : (4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
        2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆) * u =
      x ^ 4 - algebraMap K (L W) W.b₄ * x ^ 2 -
        2 * algebraMap K (L W) W.b₆ * x - algebraMap K (L W) W.b₈) :
    pole W pv.v u =
      -WithZero.log (pv.v (4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
        2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆)) + 4 * pole W pv.v x := by
  set A : L W := 4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
    2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆
  set B : L W := x ^ 4 - algebraMap K (L W) W.b₄ * x ^ 2 -
    2 * algebraMap K (L W) W.b₆ * x - algebraMap K (L W) W.b₈
  have hcoeff_le : ∀ c : K, pv.v (algebraMap K (L W) c) ≤ 1 := val_le_one_of_K W pv.v pv.val_K
  have h2_le : pv.v (2 : L W) ≤ 1 := by simpa only [map_ofNat] using hcoeff_le 2
  have h4_le : pv.v (4 : L W) ≤ 1 := by simpa only [map_ofNat] using hcoeff_le 4
  have hmax : max (pv.v A) (pv.v B) = WithZero.exp (4 * pole W pv.v x) := by
    by_cases hx : pv.v x ≤ 1
    · rw [pole_eq_zero_of_le_one W hx]; norm_num
      have hA_le : pv.v A ≤ 1 := by
        dsimp [A]
        refine (pv.v.map_add _ _).trans (max_le ((pv.v.map_add _ _).trans (max_le
          ((pv.v.map_add _ _).trans (max_le ?_ ?_)) ?_)) (hcoeff_le _))
        · rw [map_mul, map_pow]; exact mul_le_one₀ h4_le zero_le (pow_le_one₀ zero_le hx)
        · rw [map_mul, map_pow]; exact mul_le_one₀ (hcoeff_le _) zero_le (pow_le_one₀ zero_le hx)
        · simp only [map_mul]
          exact mul_le_one₀ (mul_le_one₀ h2_le zero_le (hcoeff_le _)) zero_le hx
      have hB_le : pv.v B ≤ 1 := by
        dsimp [B]
        refine (pv.v.map_sub _ _).trans (max_le ((pv.v.map_sub _ _).trans (max_le
          ((pv.v.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx) ?_)) ?_)) (hcoeff_le _))
        · rw [map_mul, map_pow]; exact mul_le_one₀ (hcoeff_le _) zero_le (pow_le_one₀ zero_le hx)
        · simp only [map_mul]
          exact mul_le_one₀ (mul_le_one₀ h2_le zero_le (hcoeff_le _)) zero_le hx
      apply le_antisymm (max_le hA_le hB_le)
      by_contra hlt; push Not at hlt
      have hA_lt : pv.v A < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
      have hB_lt : pv.v B < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
      let xS : pv.valSubring := ⟨x, hx⟩
      let mkC : K → pv.valSubring := fun c => ⟨algebraMap K (L W) c, hcoeff_le c⟩
      set r : K := pv.evHom xS
      have hA_ev : pv.evHom (4 * xS ^ 3 + mkC W.b₂ * xS ^ 2 + 2 * mkC W.b₄ * xS + mkC W.b₆) = 0 :=
        (pv.evHom_eq_zero_iff _).mpr hA_lt
      have hB_ev : pv.evHom (xS ^ 4 - mkC W.b₄ * xS ^ 2 - 2 * mkC W.b₆ * xS - mkC W.b₈) = 0 :=
        (pv.evHom_eq_zero_iff _).mpr hB_lt
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hA_ev hB_ev
      simp only [mkC, pv.evHom_const] at hA_ev hB_ev
      exact not_two_torsion_common_zero W r ⟨hA_ev, hB_ev⟩
    · push Not at hx
      have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx
      have hB_eq : pv.v B = pv.v x ^ 4 := by
        dsimp [B]
        have hlt_rest : pv.v (algebraMap K (L W) W.b₄ * x ^ 2 +
            2 * algebraMap K (L W) W.b₆ * x + algebraMap K (L W) W.b₈) < pv.v (x ^ 4) := by
          rw [map_pow]
          have hp2 : pv.v x ^ 2 < pv.v x ^ 4 := pow_lt_pow_right₀ hx (by norm_num)
          have hp1 : pv.v x < pv.v x ^ 4 := lt_self_pow₀ hx (by norm_num)
          refine lt_of_le_of_lt (pv.v.map_add _ _) (max_lt (lt_of_le_of_lt (pv.v.map_add _ _) (max_lt ?_ ?_)) ?_)
          · rw [map_mul, map_pow]
            exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hcoeff_le _)) hp2
          · simp only [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (mul_le_one₀ h2_le zero_le (hcoeff_le _))) hp1
          · exact lt_of_le_of_lt (hcoeff_le _) (one_lt_pow₀ hx (by norm_num))
        rw [show x ^ 4 - algebraMap K (L W) W.b₄ * x ^ 2 -
            2 * algebraMap K (L W) W.b₆ * x - algebraMap K (L W) W.b₈ =
            -(algebraMap K (L W) W.b₄ * x ^ 2 + 2 * algebraMap K (L W) W.b₆ * x +
              algebraMap K (L W) W.b₈) + x ^ 4 by ring]
        rw [val_add_eq_max_of_lt W (by rwa [Valuation.map_neg]), map_pow]
      have hA_le : pv.v A ≤ pv.v x ^ 4 := by
        dsimp [A]
        refine (pv.v.map_add _ _).trans (max_le ((pv.v.map_add _ _).trans (max_le
          ((pv.v.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)
        · rw [map_mul, map_pow]
          exact (mul_le_of_le_one_left zero_le h4_le).trans (pow_le_pow_right₀ hx.le (by norm_num))
        · rw [map_mul, map_pow]
          exact (mul_le_of_le_one_left zero_le (hcoeff_le _)).trans (pow_le_pow_right₀ hx.le (by norm_num))
        · simp only [map_mul]
          exact (mul_le_of_le_one_left zero_le (mul_le_one₀ h2_le zero_le (hcoeff_le _))).trans
            (le_self_pow₀ hx.le (by norm_num))
        · exact (hcoeff_le _).trans (one_le_pow₀ hx.le)
      rw [hB_eq, max_eq_right hA_le, pole_eq_log_of_one_lt W hx,
        show (4 : ℤ) * WithZero.log (pv.v x) =
          (WithZero.log (pv.v x) + WithZero.log (pv.v x)) +
          (WithZero.log (pv.v x) + WithZero.log (pv.v x)) by ring,
        WithZero.exp_add, WithZero.exp_add, WithZero.exp_log (pv.v.ne_zero_iff.mpr hx0)]
      have hsq2 : pv.v x * pv.v x * (pv.v x * pv.v x) = pv.v x ^ 4 := by
        rw [← sq (pv.v x), ← pow_add]
      exact hsq2.symm
  have hm : max (pv.v A) (pv.v B) = pv.v A * WithZero.exp (pole W pv.v u) := by
    by_cases hu : u = 0
    · have hB0 : B = 0 := by rw [← hdup, hu, mul_zero]
      simp [hu, hB0, pole]
    · have hB_eq : pv.v B = pv.v A * pv.v u := by rw [← hdup, map_mul]
      rw [hB_eq]
      by_cases hle : pv.v u ≤ 1
      · rw [max_eq_left (mul_le_of_le_one_right zero_le hle), pole_eq_zero_of_le_one W hle,
          WithZero.exp_zero, mul_one]
      · push Not at hle
        rw [max_eq_right (le_mul_of_one_le_right zero_le hle.le), pole_eq_log_of_one_lt W hle,
          WithZero.exp_log (pv.v.ne_zero_iff.mpr hu)]
  rw [hmax, ← WithZero.exp_log (pv.v.ne_zero_iff.mpr hA_ne), ← WithZero.exp_add, WithZero.exp_inj] at hm
  omega

/-- The `x`-height of an `L W`-rational point on `W.baseChange L`. -/
private noncomputable def ht (P : (W.baseChange (L W)).toAffine.Point) : ℤ :=
  match P with
  | 0 => 0
  | .some x _ _ =>
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) x) +
      pole W (valInf W) x

private lemma finite_support_pole (x : L W) :
    (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
      pole W (v.valuation (L W)) x).Finite := by
  induction x using Localization.induction_on with | H p =>
  rcases p with ⟨a, b⟩
  have hb : (b : R W) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hI0 : (Ideal.span {(b : R W)} : Ideal (R W)) ≠ 0 := by simp [hb]
  refine (Ideal.hasFiniteMulSupport hI0).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  rw [Function.mem_mulSupport]
  intro h1
  apply hv
  have hvb : v.intValuation (b : R W) = 1 := by
    rw [v.intValuation_if_neg hb]
    have hcnt : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(b : R W)})).factors = 0 := by
      by_contra hne
      rw [Ideal.one_eq_top] at h1
      exact v.isPrime.ne_top (top_le_iff.mp (h1.ge.trans (Ideal.pow_le_self hne)))
    change WithZero.exp (-(((Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {(b : R W)})).factors : ℕ) : ℤ)) = 1
    rw [hcnt]; simp
  have hle : v.valuation (L W) (Localization.mk a b) ≤ 1 := by
    have hmk : Localization.mk a b = algebraMap (R W) (L W) a / algebraMap (R W) (L W) b := by
      rw [eq_div_iff (fun h0 => hb ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0))]
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
    rw [hmk, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hvb, div_one]
    exact v.intValuation_le_one a
  exact pole_eq_zero_of_le_one W hle

private lemma finite_support_log (x : L W) :
    (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
      WithZero.log (v.valuation (L W) x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  induction x using Localization.induction_on with | H p =>
  rcases p with ⟨a, b⟩
  have hb : (b : R W) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha : a ≠ 0 := fun h0 => hx (by simp [h0, Localization.mk_zero])
  have hI0 : (Ideal.span {a * (b : R W)} : Ideal (R W)) ≠ 0 := by simp [mul_ne_zero ha hb]
  refine (Ideal.hasFiniteMulSupport hI0).subset ?_
  intro v hv; rw [Function.mem_support] at hv; rw [Function.mem_mulSupport]
  intro h1; apply hv
  have hmul : v.intValuation (a * (b : R W)) = 1 := by
    rw [v.intValuation_if_neg (mul_ne_zero ha hb)]
    have hcnt : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a * (b : R W)})).factors = 0 := by
      by_contra hne; rw [Ideal.one_eq_top] at h1
      exact v.isPrime.ne_top (top_le_iff.mp (h1.ge.trans (Ideal.pow_le_self hne)))
    simp [hcnt]
  rw [map_mul] at hmul
  have hva : v.intValuation a = 1 := le_antisymm (v.intValuation_le_one a) (by
    calc 1 = v.intValuation a * v.intValuation b := hmul.symm
      _ ≤ v.intValuation a * 1 := mul_le_mul_of_nonneg_left (v.intValuation_le_one b) zero_le
      _ = v.intValuation a := mul_one _)
  have hvb : v.intValuation b = 1 := by rwa [hva, one_mul] at hmul
  have hmk : Localization.mk a b = algebraMap (R W) (L W) a / algebraMap (R W) (L W) b := by
    rw [eq_div_iff (fun h0 => hb ((map_eq_zero_iff _ (IsFractionRing.injective (R W) (L W))).mp h0))]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
  rw [hmk, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hva, hvb, div_one,
    WithZero.log_one]

private lemma ht_zero : ht W 0 = 0 := rfl

private lemma ht_nonneg (P : (W.baseChange (L W)).toAffine.Point) : 0 ≤ ht W P := by
  cases P with
  | zero => exact le_rfl
  | some x y h =>
    unfold ht
    exact add_nonneg (finsum_nonneg fun v => le_max_left 0 _) (le_max_left 0 _)

private lemma ht_neg (P : (W.baseChange (L W)).toAffine.Point) : ht W (-P) = ht W P := by
  cases P <;> rfl

/-- Universal Weierstrass parallelogram identities in any field (for `x₁ ≠ x₂`). -/
private lemma weierstrass_par_identities {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F)
    {x₁ y₁ x₂ y₂ : F} (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hx : x₁ ≠ x₂) :
    let u₁ := E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)
    let u₂ := E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))
    (x₁ - x₂) ^ 2 * (u₁ + u₂) =
      2 * x₁ * x₂ * (x₁ + x₂) + E.b₂ * x₁ * x₂ + E.b₄ * (x₁ + x₂) + E.b₆ ∧
    (x₁ - x₂) ^ 2 * (u₁ * u₂) =
      x₁ ^ 2 * x₂ ^ 2 - E.b₄ * x₁ * x₂ - E.b₆ * (x₁ + x₂) - E.b₈ := by
  dsimp only
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hs1 : E.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
    WeierstrassCurve.Affine.slope_of_X_ne hx
  have hs2 : E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂) =
      (y₁ + y₂ + E.a₁ * x₂ + E.a₃) / (x₁ - x₂) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.negY]; ring
  rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
  rw [hs1, hs2]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  constructor
  · field_simp [hne]
    change y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ = x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ at h₁
    change y₂ ^ 2 + E.a₁ * x₂ * y₂ + E.a₃ * y₂ = x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆ at h₂
    linear_combination 2 * h₁ + 2 * h₂
  · field_simp [hne]
    -- Reduce y₁², y₂² step by step via polynomial identity!
    have e1 : y₁ ^ 2 = x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ - (E.a₁ * x₁ + E.a₃) * y₁ := by
      linear_combination h₁
    have e2 : y₂ ^ 2 = x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆ - (E.a₁ * x₂ + E.a₃) * y₂ := by
      linear_combination h₂
    -- Direct algebraic reduction (degree 4 in y₁, y₂)
    have hD_eq : ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
        ((y₁ + y₂ + E.a₁ * x₂ + E.a₃) ^ 2 + E.a₁ * (y₁ + y₂ + E.a₁ * x₂ + E.a₃) * (x₁ - x₂) -
         (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) =
        (x₁ - x₂) ^ 2 * (x₁ ^ 2 * x₂ ^ 2 - (2 * E.a₄ + E.a₁ * E.a₃) * x₁ * x₂ -
          (E.a₃ ^ 2 + 4 * E.a₆) * (x₁ + x₂) -
          (E.a₁ ^ 2 * E.a₆ + 4 * E.a₂ * E.a₆ - E.a₁ * E.a₃ * E.a₄ + E.a₂ * E.a₃ ^ 2 - E.a₄ ^ 2)) := by
      set f1 := x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆
      set f2 := x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆
      set A1 := E.a₁ * x₁ + E.a₃
      set A2 := E.a₁ * x₂ + E.a₃
      set W1 := y₁ ^ 2 + A1 * y₁ - f1
      set W2 := y₂ ^ 2 + A2 * y₂ - f2
      set D := (x₁ - x₂) ^ 2
      set T := 2 * y₂ + A2
      set M0 := f1 + f2 - (E.a₂ + x₁ + x₂) * D - A1 * y₂
      have hW1 : W1 = 0 := by dsimp [W1, A1, f1]; linear_combination h₁
      have hW2 : W2 = 0 := by dsimp [W2, A2, f2]; linear_combination h₂
      have hp : (y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * D =
          M0 - y₁ * T + W1 + W2 := by dsimp [M0, T, W1, W2, A1, A2, f1, f2, D]; ring
      have hm : (y₁ + y₂ + E.a₁ * x₂ + E.a₃) ^ 2 + E.a₁ * (y₁ + y₂ + E.a₁ * x₂ + E.a₃) * (x₁ - x₂) -
          (E.a₂ + x₁ + x₂) * D =
          M0 + (y₁ + A1) * T + W1 + W2 := by dsimp [M0, T, W1, W2, A1, A2, f1, f2, D]; ring
      have hmain : (M0 - y₁ * T) * (M0 + (y₁ + A1) * T) + W1 * T ^ 2 + (4 * f1 + A1 ^ 2) * W2 =
          D * (x₁ ^ 2 * x₂ ^ 2 - (2 * E.a₄ + E.a₁ * E.a₃) * x₁ * x₂ -
            (E.a₃ ^ 2 + 4 * E.a₆) * (x₁ + x₂) -
            (E.a₁ ^ 2 * E.a₆ + 4 * E.a₂ * E.a₆ - E.a₁ * E.a₃ * E.a₄ + E.a₂ * E.a₃ ^ 2 - E.a₄ ^ 2)) := by
        dsimp [M0, T, W1, W2, A1, A2, f1, f2, D]; ring
      rw [hp, hm, hW1, hW2]; simp only [add_zero]
      linear_combination hmain - T ^ 2 * hW1 - (4 * f1 + A1 ^ 2) * hW2
    have hlhs : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + E.a₁ * ((y₁ - y₂) / (x₁ - x₂)) - E.a₂ - x₁ - x₂ =
        ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 := by
      field_simp [hne]; ring
    have hrhs : ((y₁ + y₂ + E.a₁ * x₂ + E.a₃) / (x₁ - x₂)) ^ 2 +
        E.a₁ * ((y₁ + y₂ + E.a₁ * x₂ + E.a₃) / (x₁ - x₂)) - E.a₂ - x₁ - x₂ =
        ((y₁ + y₂ + E.a₁ * x₂ + E.a₃) ^ 2 + E.a₁ * (y₁ + y₂ + E.a₁ * x₂ + E.a₃) * (x₁ - x₂) -
         (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 := by
      field_simp [hne]; ring
    -- Apply hD_eq
    have := congr_arg (fun z => z / (x₁ - x₂) ^ 2) hD_eq
    have hmul_div : ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
        ((y₁ + y₂ + E.a₁ * x₂ + E.a₃) ^ 2 + E.a₁ * (y₁ + y₂ + E.a₁ * x₂ + E.a₃) * (x₁ - x₂) -
         (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 =
        (x₁ - x₂) ^ 2 * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 + E.a₁ * ((y₁ - y₂) / (x₁ - x₂)) - E.a₂ - x₁ - x₂) *
          (((y₁ + y₂ + E.a₁ * x₂ + E.a₃) / (x₁ - x₂)) ^ 2 +
            E.a₁ * ((y₁ + y₂ + E.a₁ * x₂ + E.a₃) / (x₁ - x₂)) - E.a₂ - x₁ - x₂)) := by
      rw [hlhs, hrhs]; field_simp [hne]
    have hcancel := mul_div_cancel_left₀
      (x₁ ^ 2 * x₂ ^ 2 - (2 * E.a₄ + E.a₁ * E.a₃) * x₁ * x₂ -
        (E.a₃ ^ 2 + 4 * E.a₆) * (x₁ + x₂) -
        (E.a₁ ^ 2 * E.a₆ + 4 * E.a₂ * E.a₆ - E.a₁ * E.a₃ * E.a₄ + E.a₂ * E.a₃ ^ 2 - E.a₄ ^ 2))
      (pow_ne_zero 2 hne)
    rw [hcancel] at this
    linear_combination hD_eq

/-- Universal Weierstrass duplication identity (when `y ≠ negY x y`). -/
private lemma weierstrass_dup_identity {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F)
    {x y : F} (h : E.toAffine.Equation x y) (hy : y ≠ E.toAffine.negY x y) :
    (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆) *
      E.toAffine.addX x x (E.toAffine.slope x x y y) =
    x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈ := by
  have hd : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := by
    intro h0; apply hy; rw [WeierstrassCurve.Affine.negY]
    have h0' : 2 * y + E.a₁ * x + E.a₃ = 0 := h0
    have hy' : y = -y - E.a₁ * x - E.a₃ := by linear_combination h0'
    exact hy'
  have hs : E.toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    congr 1; rw [WeierstrassCurve.Affine.negY]; ring
  rw [WeierstrassCurve.Affine.equation_iff] at h
  rw [hs, WeierstrassCurve.Affine.addX]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hpsi : 4 * x ^ 3 + (E.a₁ ^ 2 + 4 * E.a₂) * x ^ 2 + 2 * (2 * E.a₄ + E.a₁ * E.a₃) * x +
      (E.a₃ ^ 2 + 4 * E.a₆) = (2 * y + E.a₁ * x + E.a₃) ^ 2 := by
    linear_combination -4 * h
  rw [hpsi]
  field_simp [hd]
  change y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ at h
  linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 8 * x) * h

private lemma ht_parallelogram (P₁ P₂ : (W.baseChange (L W)).toAffine.Point) :
    ht W (P₁ + P₂) + ht W (P₁ - P₂) = 2 * ht W P₁ + 2 * ht W P₂ := by
  classical
  cases P₁ with
  | zero =>
    change ht W (0 + P₂) + ht W (0 - P₂) = 2 * ht W 0 + 2 * ht W P₂
    rw [zero_add, zero_sub, ht_zero, ht_neg]; ring
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      change ht W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) +
        ht W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - 0) =
        2 * ht W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 2 * ht W 0
      rw [add_zero, sub_zero, ht_zero]; ring
    | some x₂ y₂ h₂ =>
      have hdup_case : ∀ (x y : L W) (h : (W.baseChange (L W)).toAffine.Nonsingular x y),
          ht W (WeierstrassCurve.Affine.Point.some x y h +
                WeierstrassCurve.Affine.Point.some x y h) =
          4 * ht W (WeierstrassCurve.Affine.Point.some x y h) := by
        intro x y h
        by_cases hy : y = (W.baseChange (L W)).toAffine.negY x y
        · -- 2-torsion: 2P = 0 AND ht P = 0!
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy, ht_zero]
          have hpsi : 4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
              2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆ = 0 := by
            have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            have hwy : 2 * y + algebraMap K (L W) W.a₁ * x + algebraMap K (L W) W.a₃ = 0 := by
              rw [WeierstrassCurve.Affine.negY] at hy
              have h1 : (W.baseChange (L W)).toAffine.a₁ = algebraMap K (L W) W.a₁ := rfl
              have h3 : (W.baseChange (L W)).toAffine.a₃ = algebraMap K (L W) W.a₃ := rfl
              rw [h1, h3] at hy
              linear_combination hy
            have hb2 : (W.baseChange (L W)).b₂ = algebraMap K (L W) W.b₂ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₂ W (algebraMap K (L W))
            have hb4 : (W.baseChange (L W)).b₄ = algebraMap K (L W) W.b₄ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₄ W (algebraMap K (L W))
            have hb6 : (W.baseChange (L W)).b₆ = algebraMap K (L W) W.b₆ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₆ W (algebraMap K (L W))
            have hrel : 4 * x ^ 3 + (W.baseChange (L W)).b₂ * x ^ 2 +
                2 * (W.baseChange (L W)).b₄ * x + (W.baseChange (L W)).b₆ =
                (2 * y + (W.baseChange (L W)).a₁ * x + (W.baseChange (L W)).a₃) ^ 2 -
                4 * (y ^ 2 + (W.baseChange (L W)).a₁ * x * y + (W.baseChange (L W)).a₃ * y -
                     (x ^ 3 + (W.baseChange (L W)).a₂ * x ^ 2 + (W.baseChange (L W)).a₄ * x +
                      (W.baseChange (L W)).a₆)) := by
              simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
                map_add, map_mul, map_pow, map_ofNat]; ring
            rw [hb2, hb4, hb6] at hrel
            change y ^ 2 + (W.baseChange (L W)).a₁ * x * y + (W.baseChange (L W)).a₃ * y =
              x ^ 3 + (W.baseChange (L W)).a₂ * x ^ 2 + (W.baseChange (L W)).a₄ * x + (W.baseChange (L W)).a₆ at heq
            have ha1 : (W.baseChange (L W)).a₁ = algebraMap K (L W) W.a₁ := rfl
            have ha3 : (W.baseChange (L W)).a₃ = algebraMap K (L W) W.a₃ := rfl
            rw [ha1, ha3] at hrel heq
            linear_combination hrel + (2 * y + algebraMap K (L W) W.a₁ * x + algebraMap K (L W) W.a₃) * hwy - 4 * heq
          have hp_zero : ∀ pv : PlaceVal K (L W), pole W pv.v x = 0 := by
            intro pv
            by_contra hne
            have hx_gt : 1 < pv.v x := by
              by_contra hle; push Not at hle; exact hne (pole_eq_zero_of_le_one W hle)
            by_cases h2 : (2 : K) = 0
            · -- Char 2: a₁ * x + a₃ = 0; if a₁ = 0 then a₃ = 0 contradicting IsElliptic!
              have hwy : algebraMap K (L W) W.a₁ * x + algebraMap K (L W) W.a₃ = 0 := by
                have := h.1; rw [WeierstrassCurve.Affine.negY] at hy
                have h2L : (2 : L W) = 0 := by
                  have h2m : algebraMap K (L W) (2 : K) = (2 : L W) := map_ofNat _ 2
                  rw [← h2m, h2, map_zero]
                have ha1 : (W.baseChange (L W)).a₁ = algebraMap K (L W) W.a₁ := rfl
                have ha3 : (W.baseChange (L W)).a₃ = algebraMap K (L W) W.a₃ := rfl
                rw [ha1, ha3] at hy
                linear_combination hy - h2L * y
              by_cases ha1 : W.a₁ = 0
              · have ha3 : W.a₃ = 0 := by
                  rw [ha1, map_zero, zero_mul, zero_add] at hwy
                  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K (L W))).mp hwy
                have hΔ : W.Δ = 0 := by
                  have hchar : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
                  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
                    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha3]
                  have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h2, zero_mul]
                  have h8 : (8 : K) = 0 := by rw [show (8 : K) = 2 * 4 by norm_num, h2, zero_mul]
                  simp only [h4, h8, zero_mul, mul_zero]; ring
                exact (isUnit_iff_ne_zero.mp (W.isElliptic_iff.mp inferInstance)) hΔ
              · have hx_eq : x = algebraMap K (L W) (-W.a₃ / W.a₁) := by
                  have ha1L : algebraMap K (L W) W.a₁ ≠ 0 :=
                    fun h0 => ha1 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K (L W))).mp h0)
                  rw [map_div₀, map_neg, eq_div_iff ha1L]
                  linear_combination hwy
                rw [hx_eq] at hx_gt
                exact hx_gt.not_ge (val_le_one_of_K W pv.v pv.val_K _)
            · -- Char ≠ 2: 4 ≠ 0, so v(4 x³) = v x³ > max(v(b₂ x²), v(2 b₄ x), v b₆)!
              have h4L : pv.v (4 : L W) = 1 := by
                have h4K : (4 : K) ≠ 0 := by
                  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
                simpa only [map_ofNat] using pv.val_K 4 h4K
              have hlt : pv.v (algebraMap K (L W) W.b₂ * x ^ 2 +
                  2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆) < pv.v (4 * x ^ 3) := by
                rw [map_mul, h4L, one_mul, map_pow]
                refine lt_of_le_of_lt (pv.v.map_add _ _) (max_lt (lt_of_le_of_lt (pv.v.map_add _ _) (max_lt ?_ ?_)) ?_)
                · rw [map_mul, map_pow]
                  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (val_le_one_of_K W pv.v pv.val_K _))
                    (pow_lt_pow_right₀ hx_gt (by norm_num))
                · simp only [map_mul]
                  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
                    (mul_le_one₀ (by simpa only [map_ofNat] using val_le_one_of_K W pv.v pv.val_K 2) zero_le (val_le_one_of_K W pv.v pv.val_K _)))
                    (lt_self_pow₀ hx_gt (by norm_num))
                · exact lt_of_le_of_lt (val_le_one_of_K W pv.v pv.val_K _) (one_lt_pow₀ hx_gt (by norm_num))
              have hzero : pv.v (4 * x ^ 3 + (algebraMap K (L W) W.b₂ * x ^ 2 +
                  2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆)) = 0 := by
                rw [show 4 * x ^ 3 + (algebraMap K (L W) W.b₂ * x ^ 2 +
                    2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆) = (0 : L W) by linear_combination hpsi, map_zero]
              rw [val_add_eq_max_of_gt W hlt, map_mul, h4L, one_mul, map_pow] at hzero
              exact (pow_pos (zero_lt_one.trans hx_gt) 3).ne' hzero
          unfold ht
          simp only [show ∀ v : IsDedekindDomain.HeightOneSpectrum (R W),
              pole W (v.valuation (L W)) x = 0 from fun v => hp_zero (placeValOfFin W v),
            show pole W (valInf W) x = 0 from hp_zero (placeValInf W),
            finsum_zero, add_zero, mul_zero]
        · -- 2P ≠ 0: apply local_duplication_identity + product_formula_L!
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
          have hdup : (4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
              2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆) *
              ((W.baseChange (L W)).toAffine.addX x x ((W.baseChange (L W)).toAffine.slope x x y y)) =
            x ^ 4 - algebraMap K (L W) W.b₄ * x ^ 2 -
              2 * algebraMap K (L W) W.b₆ * x - algebraMap K (L W) W.b₈ := by
            have h := weierstrass_dup_identity (W.baseChange (L W)) h.1 hy
            have hb2 : (W.baseChange (L W)).b₂ = algebraMap K (L W) W.b₂ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₂ W (algebraMap K (L W))
            have hb4 : (W.baseChange (L W)).b₄ = algebraMap K (L W) W.b₄ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₄ W (algebraMap K (L W))
            have hb6 : (W.baseChange (L W)).b₆ = algebraMap K (L W) W.b₆ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₆ W (algebraMap K (L W))
            have hb8 : (W.baseChange (L W)).b₈ = algebraMap K (L W) W.b₈ := by
              simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₈ W (algebraMap K (L W))
            rwa [hb2, hb4, hb6, hb8] at h
          have hA_ne : 4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
              2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆ ≠ 0 := by
            have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            have hwy : 2 * y + algebraMap K (L W) W.a₁ * x + algebraMap K (L W) W.a₃ ≠ 0 := by
              intro h0; apply hy; rw [WeierstrassCurve.Affine.negY]
              have h1 : (W.baseChange (L W)).toAffine.a₁ = algebraMap K (L W) W.a₁ := rfl
              have h3 : (W.baseChange (L W)).toAffine.a₃ = algebraMap K (L W) W.a₃ := rfl
              rw [h1, h3]
              have h0' : 2 * y + algebraMap K (L W) W.a₁ * x + algebraMap K (L W) W.a₃ = 0 := h0
              exact (by linear_combination h0' : y = -y - algebraMap K (L W) W.a₁ * x - algebraMap K (L W) W.a₃)
            have hrel : 4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
                2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆ =
                (2 * y + algebraMap K (L W) W.a₁ * x + algebraMap K (L W) W.a₃) ^ 2 := by
              simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
                map_add, map_mul, map_pow, map_ofNat]
              have ha1 : (W.baseChange (L W)).toAffine.a₁ = algebraMap K (L W) W.a₁ := rfl
              have ha2 : (W.baseChange (L W)).toAffine.a₂ = algebraMap K (L W) W.a₂ := rfl
              have ha3 : (W.baseChange (L W)).toAffine.a₃ = algebraMap K (L W) W.a₃ := rfl
              have ha4 : (W.baseChange (L W)).toAffine.a₄ = algebraMap K (L W) W.a₄ := rfl
              have ha6 : (W.baseChange (L W)).toAffine.a₆ = algebraMap K (L W) W.a₆ := rfl
              rw [ha1, ha2, ha3, ha4, ha6] at heq
              have heq' : y ^ 2 + algebraMap K (L W) W.a₁ * x * y + algebraMap K (L W) W.a₃ * y =
                x ^ 3 + algebraMap K (L W) W.a₂ * x ^ 2 + algebraMap K (L W) W.a₄ * x + algebraMap K (L W) W.a₆ := heq
              linear_combination -4 * heq'
            rw [hrel]; exact pow_ne_zero 2 hwy
          set A : L W := 4 * x ^ 3 + algebraMap K (L W) W.b₂ * x ^ 2 +
            2 * algebraMap K (L W) W.b₄ * x + algebraMap K (L W) W.b₆
          set u : L W := (W.baseChange (L W)).toAffine.addX x x
            ((W.baseChange (L W)).toAffine.slope x x y y)
          have hfin_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum (R W),
              pole W (v.valuation (L W)) u =
                -WithZero.log (v.valuation (L W) A) + 4 * pole W (v.valuation (L W)) x := fun v =>
            local_duplication_identity W (placeValOfFin W v) hA_ne hdup
          have hinf_eq : pole W (valInf W) u =
              -WithZero.log (valInf W A) + 4 * pole W (valInf W) x :=
            local_duplication_identity W (placeValInf W) hA_ne hdup
          unfold ht
          change (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) u) +
            pole W (valInf W) u = _
          simp_rw [hfin_eq, hinf_eq]
          have hnegA : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
              -WithZero.log (v.valuation (L W) A)).Finite :=
            (finite_support_log W A).subset fun v hv => by
              rw [Function.mem_support] at hv ⊢; exact fun h0 => hv (by simp [h0])
          have hmul4 : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
              4 * pole W (v.valuation (L W)) x).Finite :=
            (finite_support_pole W x).subset fun v hv => by
              rw [Function.mem_support] at hv ⊢; exact fun h0 => hv (by simp [h0])
          rw [finsum_add_distrib hnegA hmul4, finsum_neg_distrib, ← mul_finsum]
          have hpf := product_formula_L W hA_ne
          linarith
      by_cases hx : x₁ = x₂
      · rcases WeierstrassCurve.Affine.Point.X_eq_iff.mp hx with heq | hne
        · have heq' : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := heq
          rw [heq', sub_self, ht_zero, add_zero, hdup_case]; ring
        · rw [hne, show (-WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) + .some x₂ y₂ h₂ = 0 from neg_add_cancel _,
            ht_zero, zero_add,
            show (-WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) - .some x₂ y₂ h₂ =
              -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ + -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ from sub_eq_add_neg _ _,
            show -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ + -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
              -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ + .some x₂ y₂ h₂) from (neg_add _ _).symm,
            ht_neg, ht_neg, hdup_case]; ring
      · -- x₁ ≠ x₂: apply local_parallelogram_identity + product_formula_L!
        have hsum_add : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h => hx h.1)) :=
          WeierstrassCurve.Affine.Point.add_of_X_ne hx
        have hsum_sub : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h₁
              ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr h₂) (fun h => hx h.1)) := by
          rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
        obtain ⟨hpar_sum', hpar_prod'⟩ := weierstrass_par_identities (W.baseChange (L W)) h₁.1 h₂.1 hx
        have hD_ne : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
        set D := (x₁ - x₂) ^ 2
        set u₁ := (W.baseChange (L W)).toAffine.addX x₁ x₂ ((W.baseChange (L W)).toAffine.slope x₁ x₂ y₁ y₂)
        set u₂ := (W.baseChange (L W)).toAffine.addX x₁ x₂
          ((W.baseChange (L W)).toAffine.slope x₁ x₂ y₁ ((W.baseChange (L W)).toAffine.negY x₂ y₂))
        have hb2 : (W.baseChange (L W)).b₂ = algebraMap K (L W) W.b₂ := by
          simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₂ W (algebraMap K (L W))
        have hb4 : (W.baseChange (L W)).b₄ = algebraMap K (L W) W.b₄ := by
          simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₄ W (algebraMap K (L W))
        have hb6 : (W.baseChange (L W)).b₆ = algebraMap K (L W) W.b₆ := by
          simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₆ W (algebraMap K (L W))
        have hb8 : (W.baseChange (L W)).b₈ = algebraMap K (L W) W.b₈ := by
          simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₈ W (algebraMap K (L W))
        have hpar_sum : D * (u₁ + u₂) =
          2 * x₁ * x₂ * (x₁ + x₂) + algebraMap K (L W) W.b₂ * x₁ * x₂ +
          algebraMap K (L W) W.b₄ * (x₁ + x₂) + algebraMap K (L W) W.b₆ := by
          rwa [hb2, hb4, hb6] at hpar_sum'
        have hpar_prod : D * (u₁ * u₂) =
          x₁ ^ 2 * x₂ ^ 2 - algebraMap K (L W) W.b₄ * x₁ * x₂ -
          algebraMap K (L W) W.b₆ * (x₁ + x₂) - algebraMap K (L W) W.b₈ := by
          rwa [hb4, hb6, hb8] at hpar_prod'
        have hfin_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum (R W),
            pole W (v.valuation (L W)) u₁ + pole W (v.valuation (L W)) u₂ =
              -WithZero.log (v.valuation (L W) D) + 2 * pole W (v.valuation (L W)) x₁ +
                2 * pole W (v.valuation (L W)) x₂ := fun v =>
          local_parallelogram_identity W (placeValOfFin W v) hx hpar_sum hpar_prod
        have hinf_eq : pole W (valInf W) u₁ + pole W (valInf W) u₂ =
            -WithZero.log (valInf W D) + 2 * pole W (valInf W) x₁ + 2 * pole W (valInf W) x₂ :=
          local_parallelogram_identity W (placeValInf W) hx hpar_sum hpar_prod
        rw [hsum_add, hsum_sub]
        unfold ht
        have h1f := finite_support_pole W u₁
        have h2f := finite_support_pole W u₂
        have hx1f := finite_support_pole W x₁
        have hx2f := finite_support_pole W x₂
        have hDf := finite_support_log W D
        have hsum_f : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) u₁) +
            (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) u₂) =
            -(∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), WithZero.log (v.valuation (L W) D)) +
              2 * (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) x₁) +
              2 * (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) x₂) := by
          rw [← finsum_add_distrib h1f h2f]
          simp_rw [hfin_eq]
          have hnegD : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
              -WithZero.log (v.valuation (L W) D)).Finite :=
            hDf.subset fun v hv => by rw [Function.mem_support] at hv ⊢; exact fun h0 => hv (by simp [h0])
          have h2x1 : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
              2 * pole W (v.valuation (L W)) x₁).Finite :=
            hx1f.subset fun v hv => by rw [Function.mem_support] at hv ⊢; exact fun h0 => hv (by simp [h0])
          have h2x2 : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
              2 * pole W (v.valuation (L W)) x₂).Finite :=
            hx2f.subset fun v hv => by rw [Function.mem_support] at hv ⊢; exact fun h0 => hv (by simp [h0])
          have hadd12 : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (R W) =>
              -WithZero.log (v.valuation (L W) D) + 2 * pole W (v.valuation (L W)) x₁).Finite :=
            (hnegD.union h2x1).subset fun v hv => by
              rw [Function.mem_support] at hv
              rw [Set.mem_union]; by_contra hnot
              rw [not_or] at hnot; apply hv
              have ha : -WithZero.log (v.valuation (L W) D) = 0 := by
                by_contra h; exact hnot.1 (Function.mem_support.mpr h)
              have hb : 2 * pole W (v.valuation (L W)) x₁ = 0 := by
                by_contra h; exact hnot.2 (Function.mem_support.mpr h)
              rw [ha, hb, add_zero]
          rw [finsum_add_distrib hadd12 h2x2,
              finsum_add_distrib hnegD h2x1,
              finsum_neg_distrib, ← mul_finsum, ← mul_finsum]
        have hpf := product_formula_L W hD_ne
        linarith

end Height

end HasseProof

/- ### Part A4–A5: Exact height evaluations and Hasse's Theorem (all characteristics) -/

namespace HasseProof

/-- Exact uniformizer orders of `X - x₀` and `Y - y₀` at a finite place `v = placeOfPoint W hEq`. -/
private lemma ord_XY_at_point {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {x₀ y₀ : K} (hEq : W.toAffine.Equation x₀ y₀) :
    let v := placeOfPoint W hEq
    let u : R W := Affine.CoordinateRing.XClass W.toAffine x₀
    let t : R W := Affine.CoordinateRing.YClass W.toAffine (C y₀)
    (2 * y₀ + W.a₁ * x₀ + W.a₃ ≠ 0 →
      v.intValuation u = WithZero.exp (-1 : ℤ) ∧ v.intValuation t < 1) ∧
    (2 * y₀ + W.a₁ * x₀ + W.a₃ = 0 →
      v.intValuation t = WithZero.exp (-1 : ℤ) ∧ v.intValuation u = WithZero.exp (-2 : ℤ)) := by
  intro v u t
  have hu_mem : u ∈ v.asIdeal := Ideal.subset_span (by simp [u, v, placeOfPoint, Affine.CoordinateRing.XYIdeal])
  have ht_mem : t ∈ v.asIdeal := Ideal.subset_span (by simp [t, v, placeOfPoint, Affine.CoordinateRing.XYIdeal])
  have hu_lt : v.intValuation u < 1 := (v.intValuation_lt_one_iff_mem _).mpr hu_mem
  have ht_lt : v.intValuation t < 1 := (v.intValuation_lt_one_iff_mem _).mpr ht_mem
  have htay : t * (t + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) + algebraMap K (R W) W.a₁ * u) =
      u * (algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
           algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2) := taylor_identity W hEq
  have hval_const : ∀ c : K, c ≠ 0 → v.intValuation (algebraMap K (R W) c) = 1 := fun c hc =>
    v.intValuation_eq_one_iff.mpr fun hmem =>
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_iff_ne_zero.mpr hc).map _))
  have hNs : W.toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hNs
  have hmax_eq : ∀ z₁ z₂ : R W, z₁ ∈ v.asIdeal → z₂ ∈ v.asIdeal →
      v.intValuation z₁ ≤ v.intValuation z₂ →
      v.asIdeal = Ideal.span {z₁, z₂} →
      v.intValuation z₂ = WithZero.exp (-1 : ℤ) := by
    intro z₁ z₂ hz1 hz2 hle hspan
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    have hπ_mem : π ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem _).mp (by rw [hπ]; exact WithZero.exp_lt_exp.mpr (by omega))
    rw [hspan] at hπ_mem
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hπ_mem
    have hval_le : v.intValuation π ≤ v.intValuation z₂ := by
      rw [← hab]
      refine (v.intValuation.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (v.intValuation_le_one a)).trans hle
      · rw [map_mul]; exact mul_le_of_le_one_left zero_le (v.intValuation_le_one b)
    have hlt2 : v.intValuation z₂ < 1 := (v.intValuation_lt_one_iff_mem _).mpr hz2
    have hne2 : z₂ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_le
      rw [hπ] at hval_le; exact (WithZero.exp_ne_zero) (le_antisymm hval_le zero_le)
    have hv2 := v.intValuation_if_neg hne2
    rw [hv2, hπ, WithZero.exp_le_exp] at hval_le
    rw [hv2, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt2
    rw [hv2, WithZero.exp_inj]; omega
  constructor
  · intro hy_ne
    have hw_val : v.intValuation (t + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) +
        algebraMap K (R W) W.a₁ * u) = 1 := by
      rw [show t + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) + algebraMap K (R W) W.a₁ * u =
          (t + algebraMap K (R W) W.a₁ * u) + algebraMap K (R W) (2 * y₀ + W.a₁ * x₀ + W.a₃) by ring]
      have hrest_lt : v.intValuation (t + algebraMap K (R W) W.a₁ * u) < 1 :=
        (v.intValuation.map_add _ _).trans_lt (max_lt ht_lt
          (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (v.intValuation_le_one _)) hu_lt))
      rw [Valuation.map_add_eq_of_lt_right _ (by rwa [hval_const _ hy_ne]), hval_const _ hy_ne]
    have hle : v.intValuation t ≤ v.intValuation u := by
      have hmul := congr_arg v.intValuation htay
      simp only [map_mul, hw_val, mul_one] at hmul
      rw [hmul]
      exact mul_le_of_le_one_right zero_le (v.intValuation_le_one _)
    have hspan : v.asIdeal = Ideal.span {t, u} := by
      change Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) = _
      rw [Affine.CoordinateRing.XYIdeal, Set.pair_comm]
    exact ⟨hmax_eq t u ht_mem hu_mem hle hspan, ht_lt⟩
  · intro hy0
    have hx_ne : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ ≠ 0 := by
      rcases hNs.2 with h | h
      · intro h0; apply h; linear_combination -h0
      · exact (h hy0).elim
    have hw_val : v.intValuation (algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
        algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 - algebraMap K (R W) W.a₁ * t) = 1 := by
      have hrest_lt : v.intValuation (algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 -
          algebraMap K (R W) W.a₁ * t) < 1 := by
        refine (v.intValuation.map_sub _ _).trans_lt (max_lt ((v.intValuation.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (v.intValuation_le_one _)) hu_lt
        · rw [map_pow]; exact pow_lt_one₀ zero_le hu_lt (by norm_num)
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (v.intValuation_le_one _)) ht_lt
      rw [show algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
          algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 - algebraMap K (R W) W.a₁ * t =
          (algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 - algebraMap K (R W) W.a₁ * t) +
          algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) by ring]
      rw [Valuation.map_add_eq_of_lt_right _ (by rwa [hval_const _ hx_ne]), hval_const _ hx_ne]
    have hrel2 : t ^ 2 = u * (algebraMap K (R W) (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) +
        algebraMap K (R W) (3 * x₀ + W.a₂) * u + u ^ 2 - algebraMap K (R W) W.a₁ * t) := by
      rw [hy0, map_zero, add_zero] at htay
      linear_combination htay
    have hu_eq_tsq : v.intValuation u = v.intValuation t ^ 2 := by
      have hmul := congr_arg v.intValuation hrel2
      rw [map_pow, map_mul, hw_val, mul_one] at hmul
      exact hmul.symm
    have hle : v.intValuation u ≤ v.intValuation t := by
      rw [hu_eq_tsq]; exact pow_le_of_le_one zero_le ht_lt.le (by norm_num)
    have hspan : v.asIdeal = Ideal.span {u, t} := rfl
    have ht_val : v.intValuation t = WithZero.exp (-1 : ℤ) :=
      hmax_eq u t hu_mem ht_mem hle hspan
    refine ⟨ht_val, ?_⟩
    rw [hu_eq_tsq, ht_val, sq, ← WithZero.exp_add]
    norm_num

private lemma lam_pole2_aux {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (V : Valuation (L W) (WithZero (Multiplicative ℤ)))
    (a1 a2 xL lam : L W) (q : ℕ)
    (ha1_le : V a1 ≤ 1) (ha2_le : V a2 ≤ 1) (hxL_le : V xL ≤ 1)
    (hlv : V lam = WithZero.exp 1) :
    V (lam ^ 2 + a1 * lam - a2 - xL ^ q - xL) = WithZero.exp 2 := by
  have hlsq : V (lam ^ 2) = WithZero.exp 2 := by
    rw [map_pow, hlv, ← WithZero.exp_nsmul]; norm_num
  have hlt1 : V (a1 * lam) < WithZero.exp 2 := by
    rw [map_mul, hlv]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha1_le) (WithZero.exp_lt_exp.mpr (by omega))
  have hlt2 : V a2 < WithZero.exp 2 :=
    lt_of_le_of_lt ha2_le (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hlt3 : V (xL ^ q) < WithZero.exp 2 := by
    rw [map_pow]
    exact lt_of_le_of_lt (pow_le_one₀ zero_le hxL_le) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hlt4 : V xL < WithZero.exp 2 :=
    lt_of_le_of_lt hxL_le (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hrest : V (a1 * lam - a2 - xL ^ q - xL) < V (lam ^ 2) := by
    rw [hlsq]
    exact (V.map_sub _ _).trans_lt (max_lt ((V.map_sub _ _).trans_lt (max_lt
      ((V.map_sub _ _).trans_lt (max_lt hlt1 hlt2)) hlt3)) hlt4)
  rw [show lam ^ 2 + a1 * lam - a2 - xL ^ q - xL = (a1 * lam - a2 - xL ^ q - xL) + lam ^ 2 by ring,
    Valuation.map_add_eq_of_lt_right V hrest, hlsq]

private lemma intVal_pow_sub_self {R' : Type*} [CommRing R']
    (V : Valuation R' (WithZero (Multiplicative ℤ))) (u : R') (q : ℕ)
    (hq : 2 ≤ q) (h1 : V u < 1) (h0 : V u ≠ 0) :
    V (u ^ q - u) = V u := by
  rw [sub_eq_add_neg, add_comm]
  have hlt : V (u ^ q) < V (-u) := by
    rw [Valuation.map_neg, map_pow]
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.mpr h0) h1 (by omega)
  rw [Valuation.map_add_eq_of_lt_left V hlt, Valuation.map_neg]

set_option maxHeartbeats 800000 in
/-- **Hasse's Theorem** over any finite field `F` of ANY characteristic (including char 2 and 3):
`(q + 1 - |W₀(F)|)² ≤ 4q`. -/
theorem hasse_bound {F : Type*} [Field F] [Finite F]
    (W₀ : WeierstrassCurve F) [W₀.IsElliptic] :
    ((Nat.card F : ℤ) + 1 - (Nat.card W₀.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (Nat.card F : ℤ) := by
  classical
  letI := Fintype.ofFinite F
  set q : ℕ := Nat.card F
  have hq_ge : 2 ≤ q := Finite.one_lt_card
  have hpow_q : ∀ c : F, c ^ q = c := fun c => by
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card]
    exact FiniteField.pow_card c
  -- Base change to algebraic closure K := AlgebraicClosure F
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  let W : WeierstrassCurve K := W₀.baseChange K
  haveI : W.IsElliptic := by
    refine ⟨?_⟩
    change IsUnit (W₀.baseChange K).Δ
    rw [show (W₀.baseChange K).Δ = ι W₀.Δ from WeierstrassCurve.map_Δ W₀ ι]
    exact (W₀.isElliptic_iff.mp inferInstance).map ι
  have hpow_K : ∀ c : K, c ^ q = c ↔ ∃ a : F, ι a = c := by
    intro c
    constructor
    · intro hc
      let f : F[X] := X ^ q - X
      have hcard_roots : f.roots.card ≤ q := by
        have hf_ne : f ≠ 0 := by
          intro h0
          have := congr_arg (fun p : F[X] => p.coeff q) h0
          simp only [f, coeff_sub, coeff_X_pow, coeff_X, if_pos rfl, coeff_zero] at this
          have h1 : (if 1 = q then (1 : F) else 0) = 0 := if_neg (by omega)
          simp only [if_true, h1, sub_zero] at this
          exact one_ne_zero this
        have hdeg : f.natDegree = q := by
          dsimp [f]
          rw [natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp; omega
        exact (Polynomial.card_roots' f).trans_eq hdeg
      let S : Finset K := Finset.univ.image ι
      have hS_card : S.card = q := by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ← Nat.card_eq_fintype_card]
      have hS_sub : S ⊆ (f.map ι).roots.toFinset := by
        intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simp [f, ← map_pow, hpow_q a]
        · intro h0
          have := congr_arg (fun p : K[X] => p.coeff q) h0
          simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            coeff_sub, coeff_X_pow, coeff_X, if_pos rfl, coeff_zero] at this
          rw [if_neg (by omega : 1 ≠ q), sub_zero] at this; exact one_ne_zero this
      have hroots_card : (f.map ι).roots.toFinset.card ≤ q := by
        refine (Multiset.toFinset_card_le _).trans ?_
        have hdeg : (f.map ι).natDegree = q := by
          dsimp [f]; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp; omega
        exact (Polynomial.card_roots' _).trans_eq hdeg
      have heq_set : S = (f.map ι).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub (hroots_card.trans_eq hS_card.symm)
      have hmem : c ∈ (f.map ι).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simp [f, hc]
        · intro h0
          have := congr_arg (fun p : K[X] => p.coeff q) h0
          simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            coeff_sub, coeff_X_pow, coeff_X, if_pos rfl, coeff_zero] at this
          rw [if_neg (by omega : 1 ≠ q), sub_zero] at this; exact one_ne_zero this
      rw [← heq_set] at hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      rw [← map_pow, hpow_q a]
  -- Define generic point P_gen = (x, y) and Frobenius point P_frob = (x^q, y^q) on W.baseChange (L W)
  let xR : R W := Affine.CoordinateRing.mk W.toAffine (C X)
  let yR : R W := Affine.CoordinateRing.mk W.toAffine Y
  let xL : L W := algebraMap (R W) (L W) xR
  let yL : L W := algebraMap (R W) (L W) yR
  have hEq_R : yR ^ 2 + algebraMap K (R W) W.a₁ * xR * yR + algebraMap K (R W) W.a₃ * yR =
      xR ^ 3 + algebraMap K (R W) W.a₂ * xR ^ 2 + algebraMap K (R W) W.a₄ * xR +
      algebraMap K (R W) W.a₆ := by
    have h : yR ^ 2 = Affine.CoordinateRing.mk W.toAffine
        (C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) - C (C W.a₁ * X + C W.a₃) * Y) :=
      AdjoinRoot.mk_eq_mk.mpr ⟨1, by rw [WeierstrassCurve.Affine.polynomial]; ring⟩
    simp only [xR, yR, algebraMap_K_eq] at h ⊢
    simp only [map_sub, map_add, map_mul, map_pow] at h
    linear_combination h
  have hEq_gen : (W.baseChange (L W)).toAffine.Equation xL yL := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have h := congr_arg (algebraMap (R W) (L W)) hEq_R
    simp only [map_add, map_mul, map_pow] at h
    exact h
  have hprime_char : (ringChar F).Prime := by
    have h0 : ringChar F ≠ 0 := CharP.ringChar_ne_zero_of_finite F
    exact (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right h0
  haveI : Fact (ringChar F).Prime := ⟨hprime_char⟩
  have hq_pow : ∃ r : ℕ, q = ringChar F ^ r := by
    obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
    exact ⟨n, by simpa [q, Nat.card_eq_fintype_card] using hn⟩
  have hfrob_add_K : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q := by
    obtain ⟨r, hr⟩ := hq_pow
    intro a b; rw [hr]
    haveI : CharP K (ringChar F) :=
      charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F K) (ringChar F)
    exact add_pow_char_pow a b (ringChar F) r
  have hfrob_sub_K : ∀ a b : K, (a - b) ^ q = a ^ q - b ^ q := fun a b => by
    have := hfrob_add_K (a - b) b
    rw [sub_add_cancel] at this; linear_combination -this
  have hfrob_add_R : ∀ a b : R W, (a + b) ^ q = a ^ q + b ^ q := by
    obtain ⟨r, hr⟩ := hq_pow
    intro a b; rw [hr]
    haveI : CharP (R W) (ringChar F) :=
      charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F (R W)) (ringChar F)
    exact add_pow_char_pow a b (ringChar F) r
  have hfrob_sub_R : ∀ a b : R W, (a - b) ^ q = a ^ q - b ^ q := fun a b => by
    have := hfrob_add_R (a - b) b
    rw [sub_add_cancel] at this; linear_combination -this
  have hEq_frob : (W.baseChange (L W)).toAffine.Equation (xL ^ q) (yL ^ q) := by
    have hfrob_add : ∀ a b : L W, (a + b) ^ q = a ^ q + b ^ q := by
      obtain ⟨r, hr⟩ := hq_pow
      intro a b; rw [hr]
      haveI : CharP (L W) (ringChar F) :=
        charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F (L W)) (ringChar F)
      exact add_pow_char_pow a b (ringChar F) r
    have hfix_a : ∀ c : F, (algebraMap K (L W) (ι c)) ^ q = algebraMap K (L W) (ι c) := fun c => by
      rw [← map_pow, (hpow_K (ι c)).mpr ⟨c, rfl⟩]
    rw [WeierstrassCurve.Affine.equation_iff] at hEq_gen ⊢
    have h := congr_arg (fun z : L W => z ^ q) hEq_gen
    have hW1 : (W.baseChange (L W)).a₁ = algebraMap K (L W) (ι W₀.a₁) := rfl
    have hW2 : (W.baseChange (L W)).a₂ = algebraMap K (L W) (ι W₀.a₂) := rfl
    have hW3 : (W.baseChange (L W)).a₃ = algebraMap K (L W) (ι W₀.a₃) := rfl
    have hW4 : (W.baseChange (L W)).a₄ = algebraMap K (L W) (ι W₀.a₄) := rfl
    have hW6 : (W.baseChange (L W)).a₆ = algebraMap K (L W) (ι W₀.a₆) := rfl
    rw [hW1, hW2, hW3, hW4, hW6] at h ⊢
    simp only [hfrob_add, mul_pow, hfix_a] at h
    have hpow_comm : ∀ (z : L W) (m : ℕ), (z ^ m) ^ q = (z ^ q) ^ m := fun z m => by rw [← pow_mul, mul_comm, pow_mul]
    simp only [hpow_comm] at h
    exact h
  haveI : (W.baseChange (L W)).IsElliptic := by
    refine ⟨?_⟩
    change IsUnit (W.baseChange (L W)).Δ
    rw [show (W.baseChange (L W)).Δ = algebraMap K (L W) W.Δ from WeierstrassCurve.map_Δ W (algebraMap K (L W))]
    exact (W.isElliptic_iff.mp inferInstance).map (algebraMap K (L W))
  haveI : (W.baseChange (L W)).toAffine.IsElliptic := inferInstance
  let P_gen : (W.baseChange (L W)).toAffine.Point :=
    .some xL yL (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq_gen)
  let P_frob : (W.baseChange (L W)).toAffine.Point :=
    .some (xL ^ q) (yL ^ q) (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq_frob)
  -- Evaluation 1: ht P_gen = 2
  have hht_gen : ht W P_gen = 2 := by
    unfold ht
    have hfin0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (R W),
        pole W (v.valuation (L W)) xL = 0 := fun v =>
      pole_eq_zero_of_le_one W (by rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one xR)
    have hsum0 : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) xL) = 0 := by
      simp [hfin0]
    change (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) xL) +
      pole W (valInf W) xL = 2
    rw [hsum0, zero_add]
    have hinf := valInf_X W
    rw [pole_eq_log_of_one_lt W (by rw [hinf, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega),
      hinf, WithZero.log_exp]
  -- Evaluation 2: ht P_frob = 2 * q
  have hht_frob : ht W P_frob = 2 * (q : ℤ) := by
    unfold ht
    have hfin0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (R W),
        pole W (v.valuation (L W)) (xL ^ q) = 0 := fun v =>
      pole_eq_zero_of_le_one W (by
        rw [map_pow, v.valuation_of_algebraMap]
        exact pow_le_one₀ zero_le (v.intValuation_le_one xR))
    have hsum0 : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) (xL ^ q)) = 0 := by
      simp [hfin0]
    change (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) (xL ^ q)) +
      pole W (valInf W) (xL ^ q) = 2 * (q : ℤ)
    rw [hsum0, zero_add]
    have hinf : valInf W (xL ^ q) = WithZero.exp (2 * (q : ℤ)) := by
      rw [map_pow, valInf_X W, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring
    rw [pole_eq_log_of_one_lt W (by rw [hinf, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega),
      hinf, WithZero.log_exp]
  -- Evaluation 3: ht (P_frob - P_gen) = 2 * Nat.card W₀.toAffine.Point
  have hx_ne : xL ^ q ≠ xL := by
    intro heq
    have := congr_arg (valInf W) heq
    rw [map_pow, valInf_X W, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at this
    omega
  set P_diff := P_frob - P_gen
  set x_d : L W := (W.baseChange (L W)).toAffine.addX (xL ^ q) xL
    ((W.baseChange (L W)).toAffine.slope (xL ^ q) xL (yL ^ q)
      ((W.baseChange (L W)).toAffine.negY xL yL))
  set x_s : L W := (W.baseChange (L W)).toAffine.addX (xL ^ q) xL
    ((W.baseChange (L W)).toAffine.slope (xL ^ q) xL (yL ^ q) yL)
  have hdiff_eq : P_diff = .some x_d _ (WeierstrassCurve.Affine.nonsingular_add
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq_frob)
      ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq_gen))
      (fun h => hx_ne h.1)) := by
    dsimp [P_diff, P_frob, P_gen]
    rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne
  obtain ⟨hpar_sum, hpar_prod⟩ := weierstrass_par_identities (W.baseChange (L W)) hEq_frob hEq_gen hx_ne
  have hpar_sum' : ((xL ^ q - xL) ^ 2) * (x_s + x_d) =
    2 * xL ^ q * xL * (xL ^ q + xL) + algebraMap K (L W) W.b₂ * xL ^ q * xL +
    algebraMap K (L W) W.b₄ * (xL ^ q + xL) + algebraMap K (L W) W.b₆ := by
    have hb2 : (W.baseChange (L W)).b₂ = algebraMap K (L W) W.b₂ := by
      simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₂ W (algebraMap K (L W))
    have hb4 : (W.baseChange (L W)).b₄ = algebraMap K (L W) W.b₄ := by
      simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₄ W (algebraMap K (L W))
    have hb6 : (W.baseChange (L W)).b₆ = algebraMap K (L W) W.b₆ := by
      simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₆ W (algebraMap K (L W))
    rwa [hb2, hb4, hb6] at hpar_sum
  have hpar_prod' : ((xL ^ q - xL) ^ 2) * (x_s * x_d) =
    (xL ^ q) ^ 2 * xL ^ 2 - algebraMap K (L W) W.b₄ * xL ^ q * xL -
    algebraMap K (L W) W.b₆ * (xL ^ q + xL) - algebraMap K (L W) W.b₈ := by
    have hb4 : (W.baseChange (L W)).b₄ = algebraMap K (L W) W.b₄ := by
      simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₄ W (algebraMap K (L W))
    have hb6 : (W.baseChange (L W)).b₆ = algebraMap K (L W) W.b₆ := by
      simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₆ W (algebraMap K (L W))
    have hb8 : (W.baseChange (L W)).b₈ = algebraMap K (L W) W.b₈ := by
      simpa [WeierstrassCurve.baseChange] using WeierstrassCurve.map_b₈ W (algebraMap K (L W))
    rwa [hb4, hb6, hb8] at hpar_prod
  clear hpar_sum hpar_prod
  rename_i _ _
  have hpar_sum := hpar_sum'
  have hpar_prod := hpar_prod'
  -- Note: x_s = u₁, x_d = u₂!
  -- (a) At ∞: pole x_d = 2
  have hpole_inf_d : pole W (valInf W) x_d = 2 := by
    have hD_val : valInf W ((xL ^ q - xL) ^ 2) = WithZero.exp (4 * (q : ℤ)) := by
      rw [map_pow, sub_eq_add_neg, val_add_eq_max_of_gt W (by
        rw [Valuation.map_neg, map_pow, valInf_X W, ← WithZero.exp_nsmul, WithZero.exp_lt_exp, nsmul_eq_mul]; omega),
        map_pow, valInf_X W, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      congr 1; ring
    have hcoeff_le : ∀ c : K, valInf W (algebraMap K (L W) c) ≤ 1 :=
      val_le_one_of_K W (valInf W) (fun _ hc => valInf_of_K W hc)
    have hB_val : valInf W ((xL ^ q) ^ 2 * xL ^ 2 -
        algebraMap K (L W) W.b₄ * xL ^ q * xL -
        algebraMap K (L W) W.b₆ * (xL ^ q + xL) -
        algebraMap K (L W) W.b₈) = WithZero.exp (4 * (q : ℤ) + 4) := by
      have htop : valInf W ((xL ^ q) ^ 2 * xL ^ 2) = WithZero.exp (4 * (q : ℤ) + 4) := by
        rw [map_mul, map_pow, map_pow, map_pow, valInf_X W, ← WithZero.exp_nsmul,
          ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
          nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
        congr 1; push_cast; ring
      have hlt : valInf W (algebraMap K (L W) W.b₄ * xL ^ q * xL +
          algebraMap K (L W) W.b₆ * (xL ^ q + xL) +
          algebraMap K (L W) W.b₈) < valInf W ((xL ^ q) ^ 2 * xL ^ 2) := by
        rw [htop]
        refine (valInf W |>.map_add _ _).trans_lt (max_lt ((valInf W |>.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · simp only [map_mul, map_pow]
          calc valInf W (algebraMap K (L W) W.b₄) * valInf W xL ^ q * valInf W xL
              ≤ 1 * (WithZero.exp 2) ^ q * WithZero.exp 2 := by
                rw [valInf_X W]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff_le _) zero_le) zero_le
            _ = WithZero.exp (2 * (q : ℤ) + 2) := by
                rw [one_mul, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
            _ < WithZero.exp (4 * (q : ℤ) + 4) := WithZero.exp_lt_exp.mpr (by omega)
        · rw [map_mul]
          have hadd : valInf W (xL ^ q + xL) ≤ WithZero.exp (2 * (q : ℤ)) :=
            (valInf W |>.map_add _ _).trans (max_le
              (by rw [map_pow, valInf_X W, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring; rfl)
              (by rw [valInf_X W, WithZero.exp_le_exp]; omega))
          calc valInf W (algebraMap K (L W) W.b₆) * valInf W (xL ^ q + xL)
              ≤ 1 * WithZero.exp (2 * (q : ℤ)) := mul_le_mul (hcoeff_le _) hadd zero_le zero_le_one
            _ < WithZero.exp (4 * (q : ℤ) + 4) := by rw [one_mul]; exact WithZero.exp_lt_exp.mpr (by omega)
        · exact lt_of_le_of_lt (hcoeff_le _) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
      rw [show (xL ^ q) ^ 2 * xL ^ 2 - algebraMap K (L W) W.b₄ * xL ^ q * xL -
          algebraMap K (L W) W.b₆ * (xL ^ q + xL) - algebraMap K (L W) W.b₈ =
          -(algebraMap K (L W) W.b₄ * xL ^ q * xL + algebraMap K (L W) W.b₆ * (xL ^ q + xL) +
            algebraMap K (L W) W.b₈) + (xL ^ q) ^ 2 * xL ^ 2 by ring,
        val_add_eq_max_of_lt W (by rwa [Valuation.map_neg]), htop]
    have hA_le : valInf W (2 * xL ^ q * xL * (xL ^ q + xL) +
        algebraMap K (L W) W.b₂ * xL ^ q * xL +
        algebraMap K (L W) W.b₄ * (xL ^ q + xL) +
        algebraMap K (L W) W.b₆) ≤ WithZero.exp (4 * (q : ℤ) + 2) := by
      have h2_le : valInf W (2 : L W) ≤ 1 := by
        simpa only [map_ofNat] using hcoeff_le 2
      have hadd_le : valInf W (xL ^ q + xL) ≤ WithZero.exp (2 * (q : ℤ)) :=
        (valInf W |>.map_add _ _).trans (max_le
          (by rw [map_pow, valInf_X W, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; ring; rfl)
          (by rw [valInf_X W, WithZero.exp_le_exp]; omega))
      refine (valInf W |>.map_add _ _).trans (max_le ((valInf W |>.map_add _ _).trans (max_le
        ((valInf W |>.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · simp only [map_mul, map_pow]
        calc valInf W 2 * valInf W xL ^ q * valInf W xL * valInf W (xL ^ q + xL)
            ≤ 1 * (WithZero.exp 2) ^ q * WithZero.exp 2 * WithZero.exp (2 * (q : ℤ)) := by
              rw [valInf_X W]
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2_le zero_le) zero_le) hadd_le zero_le (zero_le)
          _ = WithZero.exp (4 * (q : ℤ) + 2) := by
              rw [one_mul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add, nsmul_eq_mul]
              congr 1; ring
      · simp only [map_mul, map_pow]
        calc valInf W (algebraMap K (L W) W.b₂) * valInf W xL ^ q * valInf W xL
            ≤ 1 * (WithZero.exp 2) ^ q * WithZero.exp 2 := by
              rw [valInf_X W]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff_le _) zero_le) zero_le
          _ = WithZero.exp (2 * (q : ℤ) + 2) := by
              rw [one_mul, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ WithZero.exp (4 * (q : ℤ) + 2) := WithZero.exp_le_exp.mpr (by omega)
      · rw [map_mul]
        calc valInf W (algebraMap K (L W) W.b₄) * valInf W (xL ^ q + xL)
            ≤ 1 * WithZero.exp (2 * (q : ℤ)) := mul_le_mul (hcoeff_le _) hadd_le zero_le zero_le_one
          _ ≤ WithZero.exp (4 * (q : ℤ) + 2) := by rw [one_mul]; exact WithZero.exp_le_exp.mpr (by omega)
      · exact (hcoeff_le _).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    have hprod_val : valInf W x_s * valInf W x_d = WithZero.exp 4 := by
      have h := congr_arg (valInf W) hpar_prod
      rw [map_mul, hD_val, hB_val, map_mul] at h
      have hD_pos : WithZero.exp (4 * (q : ℤ)) ≠ 0 := WithZero.exp_ne_zero
      rw [show WithZero.exp (4 * (q : ℤ) + 4) = WithZero.exp (4 * (q : ℤ)) * WithZero.exp 4 by
        rw [← WithZero.exp_add]] at h
      exact mul_left_cancel₀ hD_pos h
    have hsum_val : valInf W (x_s + x_d) ≤ WithZero.exp 2 := by
      have h := congr_arg (valInf W) hpar_sum
      rw [map_mul, hD_val] at h
      have hle : WithZero.exp (4 * (q : ℤ)) * valInf W (x_s + x_d) ≤
          WithZero.exp (4 * (q : ℤ)) * WithZero.exp 2 := by
        rw [← WithZero.exp_add, show 4 * (q : ℤ) + 2 = 4 * (q : ℤ) + 2 from rfl]
        exact h.le.trans hA_le
      exact le_of_mul_le_mul_left hle WithZero.exp_pos
    have hxd_val : valInf W x_d = WithZero.exp 2 := by
      rcases lt_trichotomy (valInf W x_s) (valInf W x_d) with hlt | heq | hgt
      · have := val_add_eq_max_of_lt W hlt
        rw [this] at hsum_val
        have hlt4 : valInf W x_s * valInf W x_d < WithZero.exp 4 := by
          calc valInf W x_s * valInf W x_d < valInf W x_d * valInf W x_d :=
                mul_lt_mul_of_pos_right hlt (by
                  by_contra h0; push Not at h0
                  have := le_antisymm h0 zero_le; rw [this, mul_zero] at hprod_val
                  exact WithZero.exp_ne_zero hprod_val.symm)
            _ ≤ WithZero.exp 2 * WithZero.exp 2 := mul_le_mul' hsum_val hsum_val
            _ = WithZero.exp 4 := by rw [← WithZero.exp_add]; norm_num
        exact (hlt4.ne hprod_val).elim
      · rw [heq, ← sq] at hprod_val
        have hpos : valInf W x_d ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at hprod_val
          exact WithZero.exp_ne_zero hprod_val.symm
        rw [← WithZero.exp_log hpos, sq, ← WithZero.exp_add, WithZero.exp_inj] at hprod_val
        rw [← WithZero.exp_log hpos, WithZero.exp_inj]; omega
      · have := val_add_eq_max_of_gt W hgt
        rw [this] at hsum_val
        have hlt4 : valInf W x_s * valInf W x_d < WithZero.exp 4 := by
          calc valInf W x_s * valInf W x_d < valInf W x_s * valInf W x_s :=
                mul_lt_mul_of_pos_left hgt (by
                  by_contra h0; push Not at h0
                  have := le_antisymm h0 zero_le; rw [this, zero_mul] at hprod_val
                  exact WithZero.exp_ne_zero hprod_val.symm)
            _ ≤ WithZero.exp 2 * WithZero.exp 2 := mul_le_mul' hsum_val hsum_val
            _ = WithZero.exp 4 := by rw [← WithZero.exp_add]; norm_num
        exact (hlt4.ne hprod_val).elim
    rw [pole_eq_log_of_one_lt W (by rw [hxd_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega),
      hxd_val, WithZero.log_exp]
  -- (b) At finite place v = placeOfPoint W hEq: pole = 2 iff (x₀, y₀) ∈ E(F), else 0!
  have hpole_fin_d : ∀ v : IsDedekindDomain.HeightOneSpectrum (R W),
      pole W (v.valuation (L W)) x_d =
        if ∃ (x₀ y₀ : F) (hxy : W₀.toAffine.Equation x₀ y₀),
            v = placeOfPoint W (show W.toAffine.Equation (ι x₀) (ι y₀) by
              rw [WeierstrassCurve.Affine.equation_iff]
              have := (WeierstrassCurve.Affine.equation_iff x₀ y₀).mp hxy
              simpa [W, WeierstrassCurve.baseChange, ι, map_add, map_mul, map_pow] using congr_arg ι this)
        then 2 else 0 := by
    intro v
    obtain ⟨x₀, y₀, hEq, rfl⟩ := exists_point_of_place W v
    set pv := placeOfPoint W hEq
    set uR : R W := Affine.CoordinateRing.XClass W.toAffine x₀
    set tR : R W := Affine.CoordinateRing.YClass W.toAffine (C y₀)
    have hu_def : xR - algebraMap K (R W) x₀ = uR := by
      simp [xR, uR, Affine.CoordinateRing.XClass, algebraMap_K_eq, map_sub]
    have ht_def : yR - algebraMap K (R W) y₀ = tR := by
      simp [yR, tR, Affine.CoordinateRing.YClass, algebraMap_K_eq, map_sub]
    have hxq_sub : xR ^ q - xR = uR ^ q - uR + algebraMap K (R W) (x₀ ^ q - x₀) := by
      have hx_add : xR = uR + algebraMap K (R W) x₀ := by linear_combination hu_def
      rw [hx_add, hfrob_add_R, map_sub, ← map_pow]; ring
    have hyq_add : yR ^ q + yR + algebraMap K (R W) W.a₁ * xR + algebraMap K (R W) W.a₃ =
        tR ^ q + tR + algebraMap K (R W) W.a₁ * uR +
        algebraMap K (R W) (y₀ ^ q + y₀ + W.a₁ * x₀ + W.a₃) := by
      have hx_add : xR = uR + algebraMap K (R W) x₀ := by linear_combination hu_def
      have hy_add : yR = tR + algebraMap K (R W) y₀ := by linear_combination ht_def
      rw [hx_add, hy_add, hfrob_add_R]
      simp only [map_add, map_mul, map_pow]; ring
    have hval_const : ∀ c : K, c ≠ 0 → pv.intValuation (algebraMap K (R W) c) = 1 := fun c hc =>
      pv.intValuation_eq_one_iff.mpr fun hmem =>
        pv.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_iff_ne_zero.mpr hc).map _))
    have hu_lt : pv.intValuation uR < 1 :=
      (pv.intValuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp [uR, pv, placeOfPoint, Affine.CoordinateRing.XYIdeal]))
    have ht_lt : pv.intValuation tR < 1 :=
      (pv.intValuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp [tR, pv, placeOfPoint, Affine.CoordinateRing.XYIdeal]))
    have hxd_formula : x_d = ((algebraMap (R W) (L W) (yR ^ q + yR + algebraMap K (R W) W.a₁ * xR + algebraMap K (R W) W.a₃)) /
        (algebraMap (R W) (L W) (xR ^ q - xR))) ^ 2 +
        algebraMap K (L W) W.a₁ * ((algebraMap (R W) (L W) (yR ^ q + yR + algebraMap K (R W) W.a₁ * xR + algebraMap K (R W) W.a₃)) /
        (algebraMap (R W) (L W) (xR ^ q - xR))) -
        algebraMap K (L W) W.a₂ - xL ^ q - xL := by
      dsimp [x_d]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      have h1 : (W.baseChange (L W)).toAffine.a₁ = algebraMap K (L W) W.a₁ := rfl
      have h2 : (W.baseChange (L W)).toAffine.a₂ = algebraMap K (L W) W.a₂ := rfl
      have h3 : (W.baseChange (L W)).toAffine.a₃ = algebraMap K (L W) W.a₃ := rfl
      rw [h1, h2, h3]
      have hnum : algebraMap (R W) (L W) (yR ^ q + yR + algebraMap K (R W) W.a₁ * xR + algebraMap K (R W) W.a₃) =
          yL ^ q - (-yL - algebraMap K (L W) W.a₁ * xL - algebraMap K (L W) W.a₃) := by
        simp only [xL, yL, map_add, map_mul, map_pow]
        change _ = _
        rw [show algebraMap (R W) (L W) (algebraMap K (R W) W.a₁) = algebraMap K (L W) W.a₁ from rfl,
          show algebraMap (R W) (L W) (algebraMap K (R W) W.a₃) = algebraMap K (L W) W.a₃ from rfl]
        ring
      have hden : algebraMap (R W) (L W) (xR ^ q - xR) = xL ^ q - xL := by
        simp only [xL, map_sub, map_pow]
      rw [hnum, hden]
    have hxs_formula : x_s = ((algebraMap (R W) (L W) (yR ^ q - yR)) /
        (algebraMap (R W) (L W) (xR ^ q - xR))) ^ 2 +
        algebraMap K (L W) W.a₁ * ((algebraMap (R W) (L W) (yR ^ q - yR)) /
        (algebraMap (R W) (L W) (xR ^ q - xR))) -
        algebraMap K (L W) W.a₂ - xL ^ q - xL := by
      dsimp [x_s]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      simp only [xL, yL, map_sub, map_add, map_mul, map_pow]
      have h1 : (W.baseChange (L W)).toAffine.a₁ = algebraMap K (L W) W.a₁ := rfl
      have h2 : (W.baseChange (L W)).toAffine.a₂ = algebraMap K (L W) W.a₂ := rfl
      rw [h1, h2]
    have hcoeff_le : ∀ c : K, pv.valuation (L W) (algebraMap K (L W) c) ≤ 1 := fun c => by
      by_cases hc : c = 0
      · simp [hc]
      · rw [show algebraMap K (L W) c = algebraMap (R W) (L W) (algebraMap K (R W) c) from rfl,
          pv.valuation_of_algebraMap, hval_const c hc]
    have hlam_pole2 : ∀ (lam : L W),
        pv.valuation (L W) lam = WithZero.exp 1 →
        pv.valuation (L W) (lam ^ 2 + algebraMap K (L W) W.a₁ * lam -
          algebraMap K (L W) W.a₂ - xL ^ q - xL) = WithZero.exp 2 := fun lam hlv =>
      lam_pole2_aux W (pv.valuation (L W)) (algebraMap K (L W) W.a₁) (algebraMap K (L W) W.a₂)
        xL lam q (hcoeff_le _) (hcoeff_le _)
        (by rw [pv.valuation_of_algebraMap]; exact pv.intValuation_le_one xR) hlv
    have hxq_ne : xR ^ q - xR ≠ 0 := by
      intro h0; apply hx_ne
      have h1 : (algebraMap (R W) (L W)) xR ^ q - (algebraMap (R W) (L W)) xR = 0 := by
        calc (algebraMap (R W) (L W)) xR ^ q - (algebraMap (R W) (L W)) xR
            = (algebraMap (R W) (L W)) (xR ^ q) - (algebraMap (R W) (L W)) xR := by
                rw [RingHom.map_pow]
          _ = (algebraMap (R W) (L W)) (xR ^ q - xR) := (RingHom.map_sub _ _ _).symm
          _ = 0 := by rw [h0, RingHom.map_zero]
      exact sub_eq_zero.mp h1
    by_cases hfix_x : x₀ ^ q = x₀
    · have hxq_val : pv.intValuation (xR ^ q - xR) = pv.intValuation uR := by
        rw [hxq_sub, hfix_x, sub_self, map_zero, add_zero]
        have hu_ne : pv.intValuation uR ≠ 0 := by
          rw [pv.intValuation_if_neg (Affine.CoordinateRing.XClass_ne_zero x₀)]
          exact WithZero.exp_ne_zero
        exact intVal_pow_sub_self pv.intValuation uR q hq_ge hu_lt hu_ne
      by_cases hfix_y : y₀ ^ q = y₀
      · -- Case Q ∈ E(F): pole = 2!
        obtain ⟨a, ha⟩ := (hpow_K x₀).mp hfix_x
        obtain ⟨b, hb⟩ := (hpow_K y₀).mp hfix_y
        have hab_eq : W₀.toAffine.Equation a b := by
          rw [WeierstrassCurve.Affine.equation_iff]
          apply ι.injective
          have := (WeierstrassCurve.Affine.equation_iff x₀ y₀).mp hEq
          simpa [W, WeierstrassCurve.baseChange, ← ha, ← hb, map_add, map_mul, map_pow] using this
        have hpos : ∃ (a' b' : F) (hab' : W₀.toAffine.Equation a' b'),
            pv = placeOfPoint W (show W.toAffine.Equation (ι a') (ι b') by
              rw [WeierstrassCurve.Affine.equation_iff]
              have := (WeierstrassCurve.Affine.equation_iff a' b').mp hab'
              simpa [W, WeierstrassCurve.baseChange, ι, map_add, map_mul, map_pow] using congr_arg ι this) := by
          refine ⟨a, b, hab_eq, ?_⟩
          apply IsDedekindDomain.HeightOneSpectrum.ext
          change Affine.CoordinateRing.XYIdeal W.toAffine x₀ (C y₀) =
            Affine.CoordinateRing.XYIdeal W.toAffine (ι a) (C (ι b))
          rw [ha, hb]
        rw [if_pos hpos]
        obtain ⟨hcase1, hcase2⟩ := ord_XY_at_point W hEq
        have hval_xd : pv.valuation (L W) x_d = WithZero.exp 2 := by
          rw [hxd_formula]
          apply hlam_pole2
          rw [map_div₀, pv.valuation_of_algebraMap, pv.valuation_of_algebraMap, hxq_val, hyq_add]
          by_cases hwy : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0
          · obtain ⟨ht_val, hu_val⟩ := hcase2 hwy
            rw [hfix_y, show y₀ + y₀ + W.a₁ * x₀ + W.a₃ = 0 by linear_combination hwy,
              map_zero, add_zero, hu_val]
            have hnum_val : pv.intValuation (tR ^ q + tR + algebraMap K (R W) W.a₁ * uR) =
                WithZero.exp (-1 : ℤ) := by
              have hlt1 : pv.intValuation (tR ^ q + algebraMap K (R W) W.a₁ * uR) < WithZero.exp (-1 : ℤ) := by
                refine (pv.intValuation.map_add _ _).trans_lt (max_lt ?_ ?_)
                · rw [map_pow, ht_val, ← WithZero.exp_nsmul, WithZero.exp_lt_exp, nsmul_eq_mul]; omega
                · rw [map_mul, hu_val]
                  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pv.intValuation_le_one _))
                    (WithZero.exp_lt_exp.mpr (by omega))
              rw [show tR ^ q + tR + algebraMap K (R W) W.a₁ * uR =
                  (tR ^ q + algebraMap K (R W) W.a₁ * uR) + tR by ring,
                Valuation.map_add_eq_of_lt_right _ (by rwa [ht_val]), ht_val]
            rw [hnum_val, ← WithZero.exp_sub]; norm_num
          · obtain ⟨hu_val, ht_lt'⟩ := hcase1 hwy
            rw [hfix_y, show y₀ + y₀ + W.a₁ * x₀ + W.a₃ = 2 * y₀ + W.a₁ * x₀ + W.a₃ by ring, hu_val]
            have hrest_lt : pv.intValuation (tR ^ q + tR + algebraMap K (R W) W.a₁ * uR) < 1 := by
              refine (pv.intValuation.map_add _ _).trans_lt (max_lt
                ((pv.intValuation.map_add _ _).trans_lt (max_lt ?_ ht_lt')) ?_)
              · rw [map_pow]; exact pow_lt_one₀ zero_le ht_lt' (by omega)
              · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pv.intValuation_le_one _))
                  (by rw [hu_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
            rw [Valuation.map_add_eq_of_lt_right _ (by rwa [hval_const _ hwy]),
              hval_const _ hwy, ← WithZero.exp_zero, ← WithZero.exp_sub]
            norm_num
        rw [pole_eq_log_of_one_lt W (by rw [hval_xd, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega),
          hval_xd, WithZero.log_exp]
      · -- Case x₀^q = x₀, y₀^q ≠ y₀: Q ∉ E(F), pole x_s = 2 so pole x_d = 0!
        have hneg : ¬ ∃ (a b : F) (hab : W₀.toAffine.Equation a b),
            pv = placeOfPoint W (show W.toAffine.Equation (ι a) (ι b) by
              rw [WeierstrassCurve.Affine.equation_iff]
              have := (WeierstrassCurve.Affine.equation_iff a b).mp hab
              simpa [W, WeierstrassCurve.baseChange, ι, map_add, map_mul, map_pow] using congr_arg ι this) := by
          rintro ⟨a, b, _, heq⟩
          obtain ⟨_, hy⟩ := placeOfPoint_injective W hEq _ heq
          exact hfix_y ((hpow_K y₀).mpr ⟨b, hy.symm⟩)
        rw [if_neg hneg]
        have hyq_eq_neg : y₀ ^ q = W.toAffine.negY x₀ y₀ := by
          have hEq_q : W.toAffine.Equation (x₀ ^ q) (y₀ ^ q) := by
            rw [WeierstrassCurve.Affine.equation_iff] at hEq ⊢
            have h := congr_arg (fun z : K => z ^ q) hEq
            have hfa : ∀ c : F, (ι c) ^ q = ι c := fun c => (hpow_K (ι c)).mpr ⟨c, rfl⟩
            change _ = _ at h
            have hpow_comm : ∀ (z : K) (m : ℕ), (z ^ m) ^ q = (z ^ q) ^ m := fun z m => by
              rw [← pow_mul, mul_comm, pow_mul]
            simp only [hfrob_add_K, mul_pow, hpow_comm,
              show W.a₁ = ι W₀.a₁ from rfl, show W.a₂ = ι W₀.a₂ from rfl,
              show W.a₃ = ι W₀.a₃ from rfl, show W.a₄ = ι W₀.a₄ from rfl,
              show W.a₆ = ι W₀.a₆ from rfl, hfa] at h ⊢
            exact h
          rw [hfix_x] at hEq_q
          rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hEq_q hEq rfl with he | hn
          · exact (hfix_y he).elim
          · exact hn
        have hwy_ne : 2 * y₀ + W.a₁ * x₀ + W.a₃ ≠ 0 := by
          intro h0; apply hfix_y; rw [hyq_eq_neg, WeierstrassCurve.Affine.negY]; linear_combination -h0
        have hu_val : pv.intValuation uR = WithZero.exp (-1 : ℤ) :=
          ((ord_XY_at_point W hEq).1 hwy_ne).1
        have hval_xs : pv.valuation (L W) x_s = WithZero.exp 2 := by
          rw [hxs_formula]
          apply hlam_pole2
          rw [map_div₀, pv.valuation_of_algebraMap, pv.valuation_of_algebraMap, hxq_val, hu_val]
          have hnum_sub : yR ^ q - yR = tR ^ q - tR + algebraMap K (R W) (y₀ ^ q - y₀) := by
            have hy_add : yR = tR + algebraMap K (R W) y₀ := by linear_combination ht_def
            rw [hy_add, hfrob_add_R, map_sub, ← map_pow]; ring
          have hrest_lt : pv.intValuation (tR ^ q - tR) < 1 :=
            (pv.intValuation.map_sub _ _).trans_lt
              (max_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le ht_lt (by omega)) ht_lt)
          have hdiff_ne : y₀ ^ q - y₀ ≠ 0 := sub_ne_zero.mpr hfix_y
          rw [hnum_sub, Valuation.map_add_eq_of_lt_right _ (by rwa [hval_const _ hdiff_ne]),
            hval_const _ hdiff_ne, ← WithZero.exp_zero, ← WithZero.exp_sub]
          norm_num
        have hD_val : pv.valuation (L W) ((xL ^ q - xL) ^ 2) = WithZero.exp (-2 : ℤ) := by
          rw [show xL ^ q - xL = algebraMap (R W) (L W) (xR ^ q - xR) from by simp [xL],
            map_pow, pv.valuation_of_algebraMap, hxq_val, hu_val, sq, ← WithZero.exp_add]
          norm_num
        have hB_le : pv.valuation (L W) ((xL ^ q) ^ 2 * xL ^ 2 -
            algebraMap K (L W) W.b₄ * xL ^ q * xL -
            algebraMap K (L W) W.b₆ * (xL ^ q + xL) -
            algebraMap K (L W) W.b₈) ≤ 1 := by
          have hx_le : pv.valuation (L W) xL ≤ 1 := by
            rw [pv.valuation_of_algebraMap]; exact pv.intValuation_le_one xR
          have hxq_le : pv.valuation (L W) (xL ^ q) ≤ 1 := by
            rw [map_pow]; exact pow_le_one₀ zero_le hx_le
          refine (pv.valuation (L W) |>.map_sub _ _).trans (max_le
            ((pv.valuation (L W) |>.map_sub _ _).trans (max_le
              ((pv.valuation (L W) |>.map_sub _ _).trans (max_le ?_ ?_)) ?_)) (hcoeff_le _))
          · rw [map_mul, map_pow, map_pow, map_pow]
            exact mul_le_one₀ (pow_le_one₀ zero_le (pow_le_one₀ zero_le hx_le))
              zero_le (pow_le_one₀ zero_le hx_le)
          · simp only [map_mul]
            exact mul_le_one₀ (mul_le_one₀ (hcoeff_le _) zero_le hxq_le) zero_le hx_le
          · rw [map_mul]
            exact mul_le_one₀ (hcoeff_le _) zero_le ((pv.valuation (L W) |>.map_add _ _).trans (max_le hxq_le hx_le))
        have hxd_le : pv.valuation (L W) x_d ≤ 1 := by
          have h := congr_arg (pv.valuation (L W)) hpar_prod
          rw [map_mul, hD_val, map_mul, hval_xs] at h
          have hle : WithZero.exp (-2 : ℤ) * (WithZero.exp 2 * pv.valuation (L W) x_d) ≤ 1 := by
            rw [h]; exact hB_le
          rw [← mul_assoc, ← WithZero.exp_add] at hle
          simpa using hle
        exact pole_eq_zero_of_le_one W hxd_le
    · -- Case x₀^q ≠ x₀: Q ∉ E(F), v(x^q - x) = 1, so v(x_d) ≤ 1, pole = 0!
      have hneg : ¬ ∃ (a b : F) (hab : W₀.toAffine.Equation a b),
          pv = placeOfPoint W (show W.toAffine.Equation (ι a) (ι b) by
            rw [WeierstrassCurve.Affine.equation_iff]
            have := (WeierstrassCurve.Affine.equation_iff a b).mp hab
            simpa [W, WeierstrassCurve.baseChange, ι, map_add, map_mul, map_pow] using congr_arg ι this) := by
        rintro ⟨a, b, _, heq⟩
        obtain ⟨hx, _⟩ := placeOfPoint_injective W hEq _ heq
        exact hfix_x ((hpow_K x₀).mpr ⟨a, hx.symm⟩)
      rw [if_neg hneg]
      have hxq_val : pv.intValuation (xR ^ q - xR) = 1 := by
        rw [hxq_sub]
        have hrest_lt : pv.intValuation (uR ^ q - uR) < 1 :=
          (pv.intValuation.map_sub _ _).trans_lt
            (max_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hu_lt (by omega)) hu_lt)
        rw [Valuation.map_add_eq_of_lt_right _ (by rwa [hval_const _ (sub_ne_zero.mpr hfix_x)]),
          hval_const _ (sub_ne_zero.mpr hfix_x)]
      have hlam_le : pv.valuation (L W)
          (algebraMap (R W) (L W) (yR ^ q + yR + algebraMap K (R W) W.a₁ * xR + algebraMap K (R W) W.a₃) /
           algebraMap (R W) (L W) (xR ^ q - xR)) ≤ 1 := by
        rw [map_div₀, pv.valuation_of_algebraMap, pv.valuation_of_algebraMap, hxq_val, div_one]
        exact pv.intValuation_le_one _
      have hxd_le : pv.valuation (L W) x_d ≤ 1 := by
        rw [hxd_formula]
        have hx_le : pv.valuation (L W) xL ≤ 1 := by
          rw [pv.valuation_of_algebraMap]; exact pv.intValuation_le_one xR
        refine (pv.valuation (L W) |>.map_sub _ _).trans (max_le
          ((pv.valuation (L W) |>.map_sub _ _).trans (max_le
            ((pv.valuation (L W) |>.map_sub _ _).trans (max_le
              ((pv.valuation (L W) |>.map_add _ _).trans (max_le
                (by rw [map_pow]; exact pow_le_one₀ zero_le hlam_le)
                (by rw [map_mul]; exact mul_le_one₀ (hcoeff_le _) zero_le hlam_le)))
              (hcoeff_le _)))
            (by rw [map_pow]; exact pow_le_one₀ zero_le hx_le)))
          hx_le)
      exact pole_eq_zero_of_le_one W hxd_le
  -- Sum over all finite places using bijection with {xy : F × F // W₀.toAffine.Equation xy.1 xy.2}!
  have hht_diff : ht W P_diff = 2 * (Nat.card W₀.toAffine.Point : ℤ) := by
    rw [hdiff_eq]
    unfold ht
    change (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) x_d) +
      pole W (valInf W) x_d = 2 * (Nat.card W₀.toAffine.Point : ℤ)
    rw [hpole_inf_d]
    let toPlace : {xy : F × F // W₀.toAffine.Equation xy.1 xy.2} →
        IsDedekindDomain.HeightOneSpectrum (R W) := fun xy =>
      placeOfPoint W (show W.toAffine.Equation (ι xy.1.1) (ι xy.1.2) by
        rw [WeierstrassCurve.Affine.equation_iff]
        have := (WeierstrassCurve.Affine.equation_iff xy.1.1 xy.1.2).mp xy.2
        simpa [W, WeierstrassCurve.baseChange, ι, map_add, map_mul, map_pow] using congr_arg ι this)
    have hinj : Function.Injective toPlace := by
      intro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
      obtain ⟨hx, hy⟩ := placeOfPoint_injective W _ _ heq
      exact Subtype.ext (Prod.ext (ι.injective hx) (ι.injective hy))
    letI := Fintype.ofFinite {xy : F × F // W₀.toAffine.Equation xy.1 xy.2}
    let Sfin : Finset (IsDedekindDomain.HeightOneSpectrum (R W)) := Finset.univ.image toPlace
    have hsum_fin : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (R W), pole W (v.valuation (L W)) x_d) =
        ∑ _v ∈ Sfin, (2 : ℤ) := by
      rw [finsum_eq_sum_of_support_subset]
      · refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨⟨⟨x₀, y₀⟩, hxy⟩, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hpole_fin_d]
        rw [if_pos ⟨x₀, y₀, hxy, rfl⟩]
      · intro v hv
        rw [Function.mem_support] at hv
        rw [hpole_fin_d] at hv
        split_ifs at hv with hex
        · obtain ⟨x₀, y₀, hxy, rfl⟩ := hex
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨⟨x₀, y₀⟩, hxy⟩, Finset.mem_univ _, rfl⟩)
        · exact (hv rfl).elim
    rw [hsum_fin, Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injective _ hinj,
      Finset.card_univ]
    have hcard_pts : Nat.card W₀.toAffine.Point =
        Fintype.card {xy : F × F // W₀.toAffine.Equation xy.1 xy.2} + 1 := by
      let e : W₀.toAffine.Point ≃ Option {xy : F × F // W₀.toAffine.Equation xy.1 xy.2} :=
        { toFun := fun P => match P with
            | .zero => none
            | .some x y h => some ⟨(x, y), h.1⟩
          invFun := fun o => match o with
            | none => .zero
            | some ⟨⟨x, y⟩, h⟩ => .some x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h)
          left_inv := fun P => by cases P <;> rfl
          right_inv := fun o => by cases o <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
    rw [hcard_pts]; push_cast; ring
  -- Apply QuadCS.quad_cauchy_schwarz to (P_frob, -P_gen)!
  have hcs := QuadCS.quad_cauchy_schwarz (ht W) (ht_zero W) (ht_nonneg W) (ht_neg W)
    (ht_parallelogram W) P_frob (-P_gen)
  rw [← sub_eq_add_neg, ht_neg W P_gen, hht_diff, hht_frob, hht_gen] at hcs
  nlinarith

end HasseProof

namespace HasseBound

/- ### Part B: Quadratic recurrence bound via Chebyshev / trig identity -/

private lemma abs_sin_nat_mul_le (θ : ℝ) : ∀ m : ℕ,
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ|
  | 0 => by simp
  | m + 1 => by
    have hadd : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
    rw [hadd, Real.sin_add]
    calc |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((m : ℝ) * θ) * Real.cos θ| + |Real.cos ((m : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ = |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| := by
          simp only [abs_mul]
      _ ≤ |Real.sin ((m : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (m : ℝ) * |Real.sin θ| + |Real.sin θ| := by
          simp only [mul_one, one_mul]; gcongr; exact abs_sin_nat_mul_le θ m
      _ = ((m + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

private def chebU (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * t
  | k + 2 => 2 * t * chebU t (k + 1) - chebU t k

private lemma abs_chebU_le (t : ℝ) (ht : |t| ≤ 1) : ∀ k : ℕ, |chebU t k| ≤ (k : ℝ) + 1 := by
  have hle : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht
  rcases hle.2.eq_or_lt with rfl | ht_lt
  · have hval : ∀ k, chebU 1 k = (k : ℝ) + 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simp [chebU]
        | 1 => simp [chebU]; norm_num
        | k + 2 =>
          simp only [chebU, ih (k + 1) (by omega), ih k (by omega)]
          push_cast; ring
    intro k; rw [hval k, abs_of_nonneg (by positivity)]
  rcases hle.1.eq_or_lt with rfl | ht_gt
  · have hval : ∀ k, chebU (-1) k = (-1 : ℝ) ^ k * ((k : ℝ) + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simp [chebU]
        | 1 => simp [chebU]; norm_num
        | k + 2 =>
          simp only [chebU, ih (k + 1) (by omega), ih k (by omega)]
          push_cast; ring
    intro k; rw [hval k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  -- |t| < 1
  set θ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos hle.1 hle.2
  have hsin_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact Real.arccos_pos.mpr ht_lt
    · exact Real.arccos_lt_pi.mpr ht_gt
  have hmul : ∀ k : ℕ, chebU t k * Real.sin θ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [chebU]
      | 1 =>
        simp only [chebU, ← hcos]
        have : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
        rw [this, Real.sin_two_mul]; ring
      | k + 2 =>
        simp only [chebU, sub_mul, mul_assoc]
        rw [ih (k + 1) (by omega), ih k (by omega), ← hcos]
        have h1 : ((k + 2 + 1 : ℕ) : ℝ) * θ = ((k + 1 + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℝ) * θ = ((k + 1 + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
  intro k
  have hle' : |chebU t k| * Real.sin θ ≤ ((k : ℝ) + 1) * Real.sin θ := by
    rw [← abs_of_pos hsin_pos, ← abs_mul, hmul k]
    simpa [Nat.cast_add, Nat.cast_one] using abs_sin_nat_mul_le θ (k + 1)
  exact le_of_mul_le_mul_right hle' hsin_pos

theorem abs_coeff_invOfUnit_quadratic_le (a q : ℤ) (hq : 1 ≤ q) (ha : a ^ 2 ≤ 4 * q) (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ) (1 : ℤˣ)) : ℤ) : ℝ)| ≤
      ((k : ℝ) + 1) * (q : ℝ) ^ ((k : ℝ) / 2) := by
  set p : ℤ[X] := 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
  set f : PowerSeries ℤ := PowerSeries.invOfUnit (p : PowerSeries ℤ) 1
  have hmul : (p : PowerSeries ℤ) * f = 1 := PowerSeries.mul_invOfUnit (p : PowerSeries ℤ) (1 : ℤˣ) (by simp [p])
  have hc_coeff : ∀ n : ℕ, PowerSeries.coeff n ((p : PowerSeries ℤ) * f) =
      PowerSeries.coeff n f - a * (if n = 0 then 0 else PowerSeries.coeff (n - 1) f) +
      q * (if n < 2 then 0 else PowerSeries.coeff (n - 2) f) := by
    intro n
    have hcoeC : ∀ c : ℤ, ((Polynomial.C c : ℤ[X]) : PowerSeries ℤ) = PowerSeries.C c := fun c => by
      ext m; cases m with
      | zero => simp
      | succ k =>
        rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k), Polynomial.coeff_coe,
          Polynomial.coeff_C, if_neg (Nat.succ_ne_zero k)]
    have hp_eq : (p : PowerSeries ℤ) = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
      dsimp [p]
      rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
        Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_X,
        hcoeC a, hcoeC q]
    rw [hp_eq, add_mul, sub_mul, one_mul, map_add, map_sub]
    congr 1
    · congr 1
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      cases n with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ m => simp [PowerSeries.coeff_succ_X_mul]
    · rw [mul_assoc, PowerSeries.coeff_C_mul, sq, mul_assoc]
      match n with
      | 0 => simp [PowerSeries.coeff_zero_X_mul]
      | 1 => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      | m + 2 => simp [PowerSeries.coeff_succ_X_mul]
  have hc0 : PowerSeries.coeff 0 f = 1 := by
    have := congr_arg (PowerSeries.coeff 0) hmul
    rw [hc_coeff 0] at this; simpa using this
  have hc1 : PowerSeries.coeff 1 f = a := by
    have := congr_arg (PowerSeries.coeff 1) hmul
    rw [hc_coeff 1] at this; simp [hc0] at this; linarith
  have hcrec : ∀ n : ℕ, PowerSeries.coeff (n + 2) f =
      a * PowerSeries.coeff (n + 1) f - q * PowerSeries.coeff n f := by
    intro n
    have := congr_arg (PowerSeries.coeff (n + 2)) hmul
    rw [hc_coeff (n + 2)] at this
    simp [PowerSeries.coeff_one] at this
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set sq : ℝ := Real.sqrt (q : ℝ)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq_pos
  have hsq_sq : sq ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  set t : ℝ := (a : ℝ) / (2 * sq)
  have ht_abs : |t| ≤ 1 := by
    rw [abs_le]
    have hsq_bound : (a : ℝ) ^ 2 ≤ (2 * sq) ^ 2 := by
      rw [mul_pow, hsq_sq]; norm_num; exact_mod_cast ha
    have := abs_le_of_sq_le_sq' hsq_bound (by positivity)
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [this.1]),
           (div_le_iff₀ (by positivity)).mpr (by linarith [this.2])⟩
  have hform : ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) = sq ^ n * chebU t n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [hc0, chebU]
      | 1 =>
        simp only [hc1, chebU, pow_one]
        dsimp [t]; field_simp [hsq_pos.ne']
      | n + 2 =>
        rw [hcrec n]
        push_cast
        rw [ih (n + 1) (by omega), ih n (by omega)]
        simp only [chebU]
        have ha_eq : (a : ℝ) = 2 * sq * t := by dsimp [t]; field_simp [hsq_pos.ne']
        rw [ha_eq, ← hsq_sq]
        ring
  rw [hform k, abs_mul, abs_of_nonneg (pow_nonneg hsq_pos.le k), mul_comm]
  have hpow : sq ^ k = (q : ℝ) ^ ((k : ℝ) / 2) := by
    rw [show sq = (q : ℝ) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow (q : ℝ),
      ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (abs_chebU_le t ht_abs k) (by positivity)

/- ### Part D: Prime-splitting bound for summability at `σ > 3/2` -/

lemma exists_prime_pow_rpow_bound (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, n ≠ 0 →
      ∀ f : ℕ → ℝ,
        (∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) →
        (f 1 = 1) →
        (∀ (p j : ℕ), p.Prime → |f (p ^ j)| ≤ ((j : ℝ) + 1) ^ (2 * d) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) →
        |f n| ≤ M * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hex_P : ∃ P : ℕ, 2 ≤ P ∧ (2 : ℝ) ^ (2 * d) ≤ (P : ℝ) ^ ε := by
    have htend : Filter.Tendsto (fun P : ℕ => (P : ℝ) ^ ε) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    obtain ⟨P, hP⟩ := (htend.eventually_ge_atTop ((2 : ℝ) ^ (2 * d)) |>.and (Filter.eventually_ge_atTop 2)).exists
    exact ⟨P, hP.2, hP.1⟩
  obtain ⟨P, _, hP_bound⟩ := hex_P
  -- Large primes: for p ≥ P and all j : ℕ, (j + 1)^(2d) ≤ (p^j)^ε
  have hlarge : ∀ p j : ℕ, P ≤ p → ((j : ℝ) + 1) ^ (2 * d) ≤ ((p ^ j : ℕ) : ℝ) ^ ε := by
    intro p j hp
    have hp_eps : (2 : ℝ) ^ (2 * d) ≤ (p : ℝ) ^ ε :=
      hP_bound.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) hε.le)
    induction j with
    | zero => simp
    | succ j ih =>
      have hratio : ((j : ℝ) + 1 + 1) ≤ 2 * ((j : ℝ) + 1) := by linarith
      calc (((j + 1 : ℕ) : ℝ) + 1) ^ (2 * d)
          = ((j : ℝ) + 1 + 1) ^ (2 * d) := by push_cast; ring
        _ ≤ (2 * ((j : ℝ) + 1)) ^ (2 * d) := by gcongr
        _ = (2 : ℝ) ^ (2 * d) * ((j : ℝ) + 1) ^ (2 * d) := by rw [mul_pow]
        _ ≤ (p : ℝ) ^ ε * ((p ^ j : ℕ) : ℝ) ^ ε := by
            gcongr
        _ = ((p ^ (j + 1) : ℕ) : ℝ) ^ ε := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            push_cast; ring_nf
  -- Small primes: for each p < P with p.Prime, ∃ C_p ≥ 1, ∀ j, (j + 1)^(2d) ≤ C_p * (p^j)^ε
  have hsmall : ∀ p : ℕ, p.Prime → ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ,
      ((j : ℝ) + 1) ^ (2 * d) ≤ C * ((p ^ j : ℕ) : ℝ) ^ ε := by
    intro p hp
    have hpe : (1 : ℝ) < (p : ℝ) ^ ε :=
      Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hε
    have hlim : Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ (2 * d) * ((p : ℝ) ^ ε)⁻¹ ^ j)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ ?_ (a := fun j : ℕ => (2 : ℝ) ^ (2 * d) * ((j : ℝ) ^ (2 * d) * ((p : ℝ) ^ ε)⁻¹ ^ j))
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with j hj
        rw [Real.norm_of_nonneg (by positivity)]
        have hj1 : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          linarith
        calc ((j : ℝ) + 1) ^ (2 * d) * ((p : ℝ) ^ ε)⁻¹ ^ j
            ≤ (2 * (j : ℝ)) ^ (2 * d) * ((p : ℝ) ^ ε)⁻¹ ^ j := by gcongr
          _ = (2 : ℝ) ^ (2 * d) * ((j : ℝ) ^ (2 * d) * ((p : ℝ) ^ ε)⁻¹ ^ j) := by
              rw [mul_pow, mul_assoc]
      · simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (2 * d) (by positivity)
          (inv_lt_one_of_one_lt₀ hpe)).const_mul ((2 : ℝ) ^ (2 * d))
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
    let C : ℝ := max 1 (∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (2 * d))
    refine ⟨C, le_max_left _ _, fun j => ?_⟩
    have hpow_eq : ((p ^ j : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ j := by
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow_eq]
    by_cases hj : j < J
    · calc ((j : ℝ) + 1) ^ (2 * d)
          ≤ ∑ i ∈ Finset.range J, ((i : ℝ) + 1) ^ (2 * d) :=
            Finset.single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) ^ (2 * d))
              (fun _ _ => by positivity) (Finset.mem_range.mpr hj)
        _ ≤ C := le_max_right _ _
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * ((p : ℝ) ^ ε) ^ j := by gcongr; exact one_le_pow₀ hpe.le
    · have hlt := hJ j (by omega)
      have hpos : 0 < ((p : ℝ) ^ ε) ^ j := by positivity
      have h1 : ((j : ℝ) + 1) ^ (2 * d) ≤ ((p : ℝ) ^ ε) ^ j := by
        have := mul_le_mul_of_nonneg_right hlt.le hpos.le
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, mul_one, one_mul] at this
        exact this
      exact h1.trans (le_mul_of_one_le_left hpos.le (le_max_left _ _))
  -- Product over all primes p < P
  let S : Finset ℕ := (Finset.range P).filter Nat.Prime
  choose Cfun hCge hCbound using fun p (hp : p ∈ S) => hsmall p (Finset.mem_filter.mp hp).2
  let M : ℕ → ℝ := fun p => if hp : p ∈ S then Cfun p hp else 1
  have hM_ge : ∀ p, 1 ≤ M p := fun p => by
    dsimp [M]; split_ifs with hp
    · exact hCge p hp
    · exact le_rfl
  have hM_bound : ∀ p j : ℕ, p.Prime →
      ((j : ℝ) + 1) ^ (2 * d) ≤ M p * ((p ^ j : ℕ) : ℝ) ^ ε := by
    intro p j hp
    dsimp [M]; split_ifs with hmem
    · exact hCbound p hmem j
    · rw [one_mul]
      have hge : P ≤ p := by
        by_contra hlt; push Not at hlt
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
      exact hlarge p j hge
  refine ⟨∏ p ∈ S, M p, Finset.one_le_prod fun p _ => hM_ge p, ?_⟩
  intro n hn f hmul h1 hfb
  have hrec : ∀ k : ℕ, k ≠ 0 →
      |f k| ≤ (∏ p ∈ S.filter (fun p => p ∣ k), M p) * (k : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    intro k hk
    induction k using Nat.recOnPrimeCoprime with
    | zero => exact (hk rfl).elim
    | prime_pow p j hp =>
      by_cases hj : j = 0
      · subst j; simp [h1, Finset.one_le_prod fun q _ => hM_ge q]
      have hdiv_self : p ∣ p ^ j := dvd_pow_self p hj
      have hM_le : M p ≤ ∏ q ∈ S.filter (fun q => q ∣ p ^ j), M q := by
        by_cases hmem : p ∈ S
        · calc M p
              = M p * 1 := (mul_one _).symm
            _ ≤ M p * ∏ q ∈ (S.filter (fun q => q ∣ p ^ j)).erase p, M q :=
                mul_le_mul_of_nonneg_left (Finset.one_le_prod fun q _ => hM_ge q)
                  (zero_le_one.trans (hM_ge p))
            _ = ∏ q ∈ S.filter (fun q => q ∣ p ^ j), M q :=
                Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨hmem, hdiv_self⟩)
        · have : M p = 1 := by simp [M, hmem]
          rw [this]; exact Finset.one_le_prod fun q _ => hM_ge q
      calc |f (p ^ j)|
          ≤ ((j : ℝ) + 1) ^ (2 * d) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := hfb p j hp
        _ ≤ (M p * ((p ^ j : ℕ) : ℝ) ^ ε) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
            gcongr; exact hM_bound p j hp
        _ = M p * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
            rw [mul_assoc, mul_comm (((p ^ j : ℕ) : ℝ) ^ ε),
              ← Real.rpow_add (by exact_mod_cast pow_pos hp.pos j)]
        _ ≤ (∏ q ∈ S.filter (fun q => q ∣ p ^ j), M q) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
            gcongr
    | coprime a b ha hb hab iha ihb =>
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [hmul a b hab, abs_mul]
      have hdisj : Disjoint (S.filter (fun p => p ∣ a)) (S.filter (fun p => p ∣ b)) := by
        rw [Finset.disjoint_filter]
        intro p hp hpa hpb
        exact (Finset.mem_filter.mp hp).2.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hunion : S.filter (fun p => p ∣ a * b) =
          S.filter (fun p => p ∣ a) ∪ S.filter (fun p => p ∣ b) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hp, hdvd⟩
          rcases (Finset.mem_filter.mp hp).2.dvd_mul.mp hdvd with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
          · exact ⟨hp, dvd_mul_of_dvd_left h b⟩
          · exact ⟨hp, dvd_mul_of_dvd_right h a⟩
      calc |f a| * |f b|
          ≤ ((∏ p ∈ S.filter (fun p => p ∣ a), M p) * (a : ℝ) ^ ((1 : ℝ) / 2 + ε)) *
            ((∏ p ∈ S.filter (fun p => p ∣ b), M p) * (b : ℝ) ^ ((1 : ℝ) / 2 + ε)) :=
            mul_le_mul (iha ha0) (ihb hb0) (abs_nonneg _)
              (mul_nonneg (Finset.prod_nonneg fun p _ => zero_le_one.trans (hM_ge p)) (by positivity))
        _ = (∏ p ∈ S.filter (fun p => p ∣ a * b), M p) * ((a * b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
            rw [hunion, Finset.prod_union hdisj, Nat.cast_mul,
              Real.mul_rpow (by positivity) (by positivity)]
            ring
  have hsub : ∏ p ∈ S.filter (fun p => p ∣ n), M p ≤ ∏ p ∈ S, M p := by
    have hsplit := (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ n) M).symm
    rw [hsplit]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => (zero_le_one.trans (hM_ge p)))
      (Finset.one_le_prod fun p _ => hM_ge p)
  exact (hrec n hn).trans (mul_le_mul_of_nonneg_right hsub (by positivity))

end HasseBound

/- ### Part C–D: Local Euler factor Hasse bound, prime-fiber convolution, and summability -/

namespace HasseEuler

open ArithmeticFunction IsDedekindDomain NumberField Filter
open scoped BigOperators Topology

/- Adapted from `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R1.H1`
(credits: @longvvy, @flash631, @goncalomsdias). -/

section ResidueFieldHelpers

open scoped algebraMap

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

private theorem residueMap_eq_zero_iff (x : R) :
    IsLocalRing.residue (v.adicCompletionIntegers K)
      (algebraMap R (v.adicCompletionIntegers K) x) = 0 ↔ x ∈ v.asIdeal := by
  rw [← not_iff_not]
  change IsLocalRing.residue (v.adicCompletionIntegers K)
    (algebraMap R (v.adicCompletionIntegers K) x) ≠ 0 ↔ x ∉ v.asIdeal
  rw [IsLocalRing.residue_ne_zero_iff_isUnit,
    IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v ((algebraMap R K x : K) : v.adicCompletion K) = 1 ↔ x ∉ v.asIdeal
  have hv : Valued.v ((algebraMap R K x : K) : v.adicCompletion K) =
      v.valuation K (algebraMap R K x) :=
    v.valuedAdicCompletion_eq_valuation' (algebraMap R K x)
  rw [hv]
  exact v.valuation_eq_one_iff_notMem

private theorem ker_adicCompletionResidueMap :
    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) = v.asIdeal := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, residueMap_eq_zero_iff (v := v) (K := K)]

private theorem liesOver_span_of_charP {p : ℕ}
    [CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) p] :
    v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  let A := v.adicCompletionIntegers K
  let ρ := (IsLocalRing.residue A).comp (algebraMap R A)
  refine ⟨?_⟩
  ext z
  rw [Ideal.mem_span_singleton, Ideal.mem_under,
    ← residueMap_eq_zero_iff (v := v) (K := K) (algebraMap ℤ R z)]
  rw [algebraMap_int_eq]
  change (p : ℤ) ∣ z ↔ ρ (z : R) = 0
  rw [map_intCast, CharP.intCast_eq_zero_iff]

private theorem exists_residue_card_eq_prime_pow_liesOver
    [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))] :
    ∃ (p : ℕ) (f : ℕ+), p.Prime ∧
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = p ^ (f : ℕ) ∧
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
  let := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  let := hp
  obtain ⟨f, hp', hf⟩ := FiniteField.card k p
  refine ⟨p, f, hp', ?_, liesOver_span_of_charP (v := v) (K := K)⟩
  rw [← Nat.card_eq_fintype_card] at hf
  exact hf

private theorem adicCompletionResidueMap_surjective :
    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) := by
  classical
  let A := v.adicCompletionIntegers K
  let ρ := (IsLocalRing.residue A).comp (algebraMap R A)
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := A) y
  have hnbhd : {z : v.adicCompletion K | Valued.v (z - a.1) < 1} ∈ 𝓝 a.1 := by
    refine Valued.mem_nhds.2 ⟨1, ?_⟩
    intro z hz
    simpa only [Set.mem_ofPred_eq, Units.val_one, Valuation.restrict_lt_one_iff] using hz
  obtain ⟨x, hx⟩ := (v.denseRange_algebraMap (K := K)).mem_nhds hnbhd
  change Valued.v (algebraMap K (v.adicCompletion K) x - a.1) < 1 at hx
  have hva : Valued.v a.1 ≤ 1 := a.2
  have hvx : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1 := by
    calc _ = Valued.v ((algebraMap K (v.adicCompletion K) x - a.1) + a.1) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - a.1)) (Valued.v a.1) :=
        Valued.v.map_add _ _
      _ ≤ 1 := max_le hx.le hva
  let b : A := ⟨algebraMap K (v.adicCompletion K) x, hvx⟩
  have hab : IsLocalRing.residue A b = IsLocalRing.residue A a := by
    rw [← sub_eq_zero, ← map_sub]
    by_contra h
    have hu : IsUnit (b - a) := (IsLocalRing.residue_ne_zero_iff_isUnit (R := A) (b - a)).1 h
    have hv : Valued.v (b - a).1 = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
        (K := K) (v := v)).1 hu
    exact hx.ne hv
  have hvx' : v.valuation K x ≤ 1 := by
    have hval : Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
      v.valuedAdicCompletion_eq_valuation' x
    rwa [← hval]
  obtain ⟨n, d, hxd⟩ := v.exists_primeCompl_mul_eq_of_integer x hvx'
  have hbd : b * algebraMap R A d.1 = algebraMap R A n := by
    apply Subtype.ext
    have h := congrArg (algebraMap K (v.adicCompletion K)) hxd
    rw [map_mul] at h
    exact h
  have hres : IsLocalRing.residue A b * ρ d.1 = ρ n := by
    change IsLocalRing.residue A b * IsLocalRing.residue A (algebraMap R A d.1) =
      IsLocalRing.residue A (algebraMap R A n)
    rw [← map_mul, hbd]
  let := Ideal.Quotient.field v.asIdeal
  have hdq : Ideal.Quotient.mk v.asIdeal d.1 ≠ 0 :=
    fun hz ↦ d.2 (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal d.1)⁻¹
  let φ := Ideal.Quotient.lift v.asIdeal ρ fun z hz ↦
    (residueMap_eq_zero_iff (v := v) (K := K) z).2 hz
  have hde : ρ d.1 * ρ e = 1 := by
    change φ (Ideal.Quotient.mk v.asIdeal d.1) * φ (Ideal.Quotient.mk v.asIdeal e) = 1
    rw [← map_mul, he, mul_inv_cancel₀ hdq, map_one]
  use n * e
  change ρ (n * e) = IsLocalRing.residue A a
  rw [map_mul, ← hres, mul_assoc, hde, mul_one, hab]

private theorem completionResidueEquiv :
    Nonempty ((R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  rw [← ker_adicCompletionResidueMap (v := v) (K := K)]
  exact ⟨RingHom.quotientKerEquivOfSurjective (adicCompletionResidueMap_surjective (v := v) (K := K))⟩

private theorem finite_adicCompletionResidueField {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  obtain ⟨e⟩ := completionResidueEquiv (v := v) (K := K)
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv

end ResidueFieldHelpers

private theorem localEulerFactor_isMultiplicative
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  have h₁ : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  change (ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
    (W.localPowerSeries R)).IsMultiplicative
  rcases finite_or_infinite (IsLocalRing.ResidueField R) with h | h
  · let : Finite (IsLocalRing.ResidueField R) := h
    let := Fintype.ofFinite (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (by simpa only [Nat.card_eq_fintype_card] using
        FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)) _ h₁
  · let : Infinite (IsLocalRing.ResidueField R) := h
    rw [Nat.card_eq_zero_of_infinite]
    have hunit : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      simp [ArithmeticFunction.ofPowerSeries, h₁]
    rw [hunit]
    exact ArithmeticFunction.isMultiplicative_one

private theorem abs_coeff_invOfUnit_one_sub_X (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - Polynomial.X : ℤ[X]) : PowerSeries ℤ) (1 : ℤˣ)) : ℤ) : ℝ)| = 1 := by
  set p : ℤ[X] := 1 - Polynomial.X
  set f := PowerSeries.invOfUnit (p : PowerSeries ℤ) (1 : ℤˣ)
  have hmul : ((1 - PowerSeries.X : PowerSeries ℤ)) * f = 1 := by
    have h := PowerSeries.mul_invOfUnit (p : PowerSeries ℤ) 1 (by
      change Polynomial.coeff p 0 = 1; simp [p])
    have hp_eq : (p : PowerSeries ℤ) = 1 - PowerSeries.X := by
      dsimp [p]
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact (congr_arg (· * f) hp_eq.symm).trans h
  have hc : ∀ n, PowerSeries.coeff n f = 1 := by
    intro n; induction n with
    | zero =>
      have := congr_arg (PowerSeries.coeff 0) hmul
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
        PowerSeries.coeff_one, if_true] at this
      exact this
    | succ n ih =>
      have := congr_arg (PowerSeries.coeff (n + 1)) hmul
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)] at this
      linarith
  simp [hc k]

private theorem abs_coeff_invOfUnit_one_add_X (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) (1 : ℤˣ)) : ℤ) : ℝ)| = 1 := by
  set p : ℤ[X] := 1 + Polynomial.X
  set f := PowerSeries.invOfUnit (p : PowerSeries ℤ) (1 : ℤˣ)
  have hmul : ((1 + PowerSeries.X : PowerSeries ℤ)) * f = 1 := by
    have h := PowerSeries.mul_invOfUnit (p : PowerSeries ℤ) 1 (by
      change Polynomial.coeff p 0 = 1; simp [p])
    have hp_eq : (p : PowerSeries ℤ) = 1 + PowerSeries.X := by
      dsimp [p]
      rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
    exact (congr_arg (· * f) hp_eq.symm).trans h
  have hc : ∀ n, PowerSeries.coeff n f = (-1 : ℤ) ^ n := by
    intro n; induction n with
    | zero =>
      have := congr_arg (PowerSeries.coeff 0) hmul
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
        PowerSeries.coeff_one, if_true] at this
      simpa using this
    | succ n ih =>
      have := congr_arg (PowerSeries.coeff (n + 1)) hmul
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)] at this
      rw [pow_succ]; linarith
  simp [hc k]

private theorem localEulerFactor_abs_le_hasse_of_pow
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    [Finite (IsLocalRing.ResidueField R)] {p : ℕ} (hp : p.Prime)
    (he : ∃ f : ℕ, 1 ≤ f ∧ Nat.card (IsLocalRing.ResidueField R) = p ^ f) (j : ℕ) :
    |((W.localEulerFactor R (p ^ j) : ℤ) : ℝ)| ≤
      ((j : ℝ) + 1) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  set κ := IsLocalRing.ResidueField R
  set q : ℕ := Nat.card κ
  obtain ⟨f, hf1, hqf⟩ := he
  have hq : 1 < q := Finite.one_lt_card
  have hcoeff : ∀ k : ℕ, |((PowerSeries.coeff k (W.localPowerSeries R) : ℤ) : ℝ)| ≤
      ((k : ℝ) + 1) * (q : ℝ) ^ ((k : ℝ) / 2) := by
    intro k
    unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
    split_ifs with hgood hsplit hmult
    · haveI : (W.minimal R |>.reduction R).IsElliptic :=
        (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
      exact HasseBound.abs_coeff_invOfUnit_quadratic_le _ (q : ℤ)
        (by exact_mod_cast hq.le) (HasseProof.hasse_bound (W.minimal R |>.reduction R)) k
    · have h := abs_coeff_invOfUnit_one_sub_X k
      have hge : (1 : ℝ) ≤ ((k : ℝ) + 1) * (q : ℝ) ^ ((k : ℝ) / 2) :=
        one_le_mul_of_one_le_of_one_le (by linarith)
          (Real.one_le_rpow (by exact_mod_cast hq.le) (by positivity))
      exact h.le.trans hge
    · have h := abs_coeff_invOfUnit_one_add_X k
      have hge : (1 : ℝ) ≤ ((k : ℝ) + 1) * (q : ℝ) ^ ((k : ℝ) / 2) :=
        one_le_mul_of_one_le_of_one_le (by linarith)
          (Real.one_le_rpow (by exact_mod_cast hq.le) (by positivity))
      exact h.le.trans hge
    · have h1 : PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) (1 : ℤˣ) = 1 := by
        have hmul := PowerSeries.mul_invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1 (by
          show Polynomial.coeff (1 : ℤ[X]) 0 = 1; simp)
        have hone : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by
          ext n; cases n with | zero => simp | succ m => simp
        rw [hone, one_mul] at hmul
        rw [hone]; exact hmul
      change |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ _
      rw [h1]
      cases k with
      | zero => simp
      | succ k => simp; positivity
  change |(ArithmeticFunction.ofPowerSeries q (W.localPowerSeries R) (p ^ j) : ℝ)| ≤ _
  by_cases hex : ∃ k : ℕ, q ^ k = p ^ j
  · obtain ⟨k, hk⟩ := hex
    have hfk : f * k = j := by
      have : p ^ (f * k) = p ^ j := by rw [pow_mul, ← hqf]; exact hk
      exact Nat.pow_right_injective hp.two_le this
    have hk_le : k ≤ j := by nlinarith
    have hpow_eq' : (q : ℝ) ^ ((k : ℝ) / 2) = ((q ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [← hk, ArithmeticFunction.ofPowerSeries_apply_pow hq]
    have h := hcoeff k
    rw [hpow_eq'] at h
    exact h.trans (by gcongr)
  · rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hex,
      Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity

private theorem abs_prod_apply_le_hasse {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (S : Finset ι) {p : ℕ} (hp : p.Prime)
    (h : ∀ i ∈ S, ∀ j : ℕ, |((F i (p ^ j) : ℤ) : ℝ)| ≤
      ((j : ℝ) + 1) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :
    ∀ j : ℕ, |(((∏ i ∈ S, F i) (p ^ j) : ℤ) : ℝ)| ≤
      ((j : ℝ) + 1) ^ (2 * S.card) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j
    cases j with
    | zero => simp [ArithmeticFunction.one_apply]
    | succ j =>
      simp [ArithmeticFunction.one_apply_ne (one_lt_pow' hp.one_lt (Nat.succ_ne_zero j)).ne']
      positivity
  | @insert i S hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, ArithmeticFunction.mul_apply]
    simp only [Int.cast_sum, Int.cast_mul]
    have hcard : ((p ^ j).divisorsAntidiagonal.card : ℝ) ≤ (j : ℝ) + 1 := by
      have hsub : (p ^ j).divisorsAntidiagonal.card = j + 1 := by
        rw [← Nat.map_div_right_divisors, Finset.card_map, Nat.divisors_prime_pow hp,
          Finset.card_map, Finset.card_range]
      rw [hsub]; push_cast; rfl
    calc |∑ a ∈ (p ^ j).divisorsAntidiagonal, (F i a.1 : ℝ) * (((∏ k ∈ S, F k) a.2 : ℤ) : ℝ)|
        ≤ ∑ a ∈ (p ^ j).divisorsAntidiagonal, |(F i a.1 : ℝ) * (((∏ k ∈ S, F k) a.2 : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ (p ^ j).divisorsAntidiagonal,
            ((j : ℝ) + 1) ^ (2 * S.card + 1) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          apply Finset.sum_le_sum
          intro a ha
          have hab := (Nat.mem_divisorsAntidiagonal.mp ha).1
          obtain ⟨r, hr, h1⟩ := (Nat.dvd_prime_pow hp).mp ⟨a.2, hab.symm⟩
          obtain ⟨s, hs, h2⟩ := (Nat.dvd_prime_pow hp).mp ⟨a.1, by rw [mul_comm, hab]⟩
          have hrs : r + s = j := by
            apply Nat.pow_right_injective hp.two_le
            change p ^ (r + s) = p ^ j
            rw [pow_add, ← h1, ← h2, hab]
          rw [abs_mul, h1, h2]
          have hb1 := h i (Finset.mem_insert_self _ _) r
          have hb2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) s
          calc |(F i (p ^ r) : ℝ)| * |(((∏ k ∈ S, F k) (p ^ s) : ℤ) : ℝ)|
              ≤ (((r : ℝ) + 1) * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
                (((s : ℝ) + 1) ^ (2 * S.card) * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
            _ = ((r : ℝ) + 1) * ((s : ℝ) + 1) ^ (2 * S.card) *
                (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            _ ≤ ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (2 * S.card) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                have hpow : ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
                    ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul, ← pow_add, hrs]
                rw [hpow]
                have hr_le : (r : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hr 1)
                have hs_le : (s : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hs 1)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hr_le (pow_le_pow_left₀ (by positivity) hs_le _) (by positivity) (by positivity))
                  (by positivity)
            _ = ((j : ℝ) + 1) ^ (2 * S.card + 1) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [pow_succ']
      _ = ((p ^ j).divisorsAntidiagonal.card : ℝ) *
            (((j : ℝ) + 1) ^ (2 * S.card + 1) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((j : ℝ) + 1) *
            (((j : ℝ) + 1) ^ (2 * S.card + 1) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((j : ℝ) + 1) ^ (2 * (S.card + 1)) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [show 2 * (S.card + 1) = (2 * S.card + 1) + 1 by omega]
          ring

private theorem prod_apply_eq_one_on_dvd {ι : Type*} {F : ι → ArithmeticFunction ℤ}
    (S : Finset ι) (n : ℕ)
    (h : ∀ i ∈ S, ∀ m : ℕ, m ∣ n → F i m = (1 : ArithmeticFunction ℤ) m) :
    (∏ i ∈ S, F i) n = (1 : ArithmeticFunction ℤ) n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ← one_mul (1 : ArithmeticFunction ℤ), mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hleft := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)
    have hright := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)
    rw [h i (Finset.mem_insert_self _ _) a.1 hleft,
      ih a.2 fun j hj m hm ↦ h j (Finset.mem_insert_of_mem hj) m (hm.trans hright)]

private theorem prod_apply_eq_prod_subset_on_dvd {ι : Type*} {F : ι → ArithmeticFunction ℤ}
    {S T : Finset ι} (hST : S ⊆ T) (n : ℕ)
    (h : ∀ i ∈ T, i ∉ S → ∀ m : ℕ, m ∣ n → F i m = (1 : ArithmeticFunction ℤ) m) :
    (∏ i ∈ T, F i) n = (∏ i ∈ S, F i) n := by
  classical
  calc (∏ i ∈ T, F i) n = ((∏ i ∈ T \ S, F i) * (∏ i ∈ S, F i)) n := by
        rw [Finset.prod_sdiff hST]
    _ = ((1 : ArithmeticFunction ℤ) * (∏ i ∈ S, F i)) n := by
        simp only [mul_apply]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hadvd := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)
        rw [prod_apply_eq_one_on_dvd _ a.1 fun i hi m hm ↦
          h i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2 m (hm.trans hadvd)]
    _ = _ := by rw [one_mul]

private theorem exists_rationalPrimeFiber {K : Type*} [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ Module.finrank ℚ K ∧
      ∀ v, v ∈ S ↔ v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  classical
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP0 : P ≠ ⊥ := by simp [P, hp.ne_zero]
  let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  let : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hP0
  let toPlace (q : P.primesOver (𝓞 K)) : HeightOneSpectrum (𝓞 K) :=
    ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver hP0 q.2⟩
  refine ⟨Finset.univ.image toPlace, ?_, ?_⟩
  · calc (Finset.univ.image toPlace).card ≤ (Finset.univ : Finset (P.primesOver (𝓞 K))).card :=
          Finset.card_image_le
      _ = ∑ _q : P.primesOver (𝓞 K), (1 : ℕ) := Finset.card_eq_sum_ones _
      _ ≤ ∑ q : P.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
          apply Finset.sum_le_sum; intro q _
          exact Nat.succ_le_of_lt (Nat.mul_pos (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ))
      _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
      _ = Module.finrank ℚ K := RingOfIntegers.rank K
  · intro v
    change v ∈ Finset.univ.image toPlace ↔ v.asIdeal.LiesOver P
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, _, rfl⟩; exact q.2.2
    · intro hv
      let q : P.primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
      exact ⟨q, Finset.mem_univ q, HeightOneSpectrum.ext rfl⟩

private theorem eulerFactor_eq_one_of_not_liesOver {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : ¬v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) (j : ℕ) :
    ((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) (p ^ j) =
      (1 : ArithmeticFunction ℤ) (p ^ j) := by
  let κ := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
  let : Finite κ := finite_adicCompletionResidueField v
  let f := (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  change ArithmeticFunction.ofPowerSeries (Nat.card κ) f (p ^ j) = _
  by_cases hj : j = 0
  · subst j; simp [f, WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  have hpj : p ^ j ≠ 1 := (one_lt_pow' hp.one_lt hj).ne'
  have hq : 1 < Nat.card κ := Finite.one_lt_card
  obtain ⟨l, e, hl, hcard, hover⟩ := exists_residue_card_eq_prime_pow_liesOver (v := v) (K := K)
  have hnot : ¬∃ k : ℕ, (Nat.card κ) ^ k = p ^ j := by
    rintro ⟨k, hk⟩
    rw [hcard, ← pow_mul] at hk
    have he : (e : ℕ) * k ≠ 0 := by
      intro h; apply hpj; simpa only [h, pow_zero] using hk.symm
    have hdiv : l ∣ p ^ j := by rw [← hk]; exact dvd_pow_self l he
    have heq : l = p := Nat.prime_eq_prime_of_dvd_pow hl hp hdiv
    exact hv (by simpa only [heq] using hover)
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hnot,
    Pi.zero_apply, ArithmeticFunction.one_apply_ne hpj]

private theorem LFunction_abs_prime_pow_le {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    |((E.LFunction (p ^ j) : ℤ) : ℝ)| ≤
      ((j : ℝ) + 1) ^ (2 * Module.finrank ℚ K) * ((p ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v => (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have hM : ∀ v, (F v).IsMultiplicative :=
    fun v => localEulerFactor_isMultiplicative (v.adicCompletionIntegers K) _
  have hpoint (n : ℕ) : ∀ᶠ v in cofinite, F v n = (1 : ArithmeticFunction ℤ) n := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow q k hq =>
      obtain ⟨S, _, hmem⟩ := exists_rationalPrimeFiber (K := K) q hq
      have hOutside : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
      exact hOutside.mono fun v hv =>
        eulerFactor_eq_one_of_not_liesOver E v hq (fun h => hv ((hmem v).mpr h)) k
    | coprime a b _ _ hab iha ihb =>
      filter_upwards [iha, ihb] with v ha hb
      rw [(hM v).map_mul_of_coprime hab, isMultiplicative_one.map_mul_of_coprime hab, ha, hb]
  obtain ⟨S, hScard, hmem⟩ := exists_rationalPrimeFiber (K := K) p hp
  obtain ⟨T, hT, hST⟩ :=
    ((tendsTo_eulerProduct_of_tendsTo F hpoint (p ^ j)).and (eventually_ge_atTop S)).exists
  have hEq : (∏ v ∈ T, F v) (p ^ j) = (∏ v ∈ S, F v) (p ^ j) := by
    apply prod_apply_eq_prod_subset_on_dvd hST
    intro v _ hv m hm
    obtain ⟨s, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
    exact eulerFactor_eq_one_of_not_liesOver E v hp (fun h => hv ((hmem v).mpr h)) s
  have hfib_bound : ∀ v ∈ S, ∀ k : ℕ,
      |((F v (p ^ k) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    intro v hv k
    let : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      finite_adicCompletionResidueField v
    obtain ⟨l, e, hl, hcard, hover⟩ := exists_residue_card_eq_prime_pow_liesOver (v := v) (K := K)
    have hP_l : Ideal.span ({(l : ℤ)} : Set ℤ) = v.asIdeal.comap (algebraMap ℤ (𝓞 K)) :=
      hover.over
    have hP_p : Ideal.span ({(p : ℤ)} : Set ℤ) = v.asIdeal.comap (algebraMap ℤ (𝓞 K)) :=
      ((hmem v).mp hv).over
    have hlp : l = p := by
      have hdvd : (p : ℤ) ∣ (l : ℤ) := by
        rw [← Ideal.mem_span_singleton, hP_p, ← hP_l]; exact Ideal.mem_span_singleton_self _
      exact (Nat.prime_dvd_prime_iff_eq hp hl).mp (Int.natCast_dvd_natCast.mp hdvd) |>.symm
    subst l
    exact localEulerFactor_abs_le_hasse_of_pow (v.adicCompletionIntegers K) _ hp
      ⟨e, e.pos, hcard⟩ k
  have hlim : eulerProduct F (p ^ j) = (∏ v ∈ S, F v) (p ^ j) := by
    rw [← hEq]; exact hT.symm
  change |((eulerProduct F (p ^ j) : ℤ) : ℝ)| ≤ _
  rw [hlim]
  refine (abs_prod_apply_le_hasse F S hp hfib_bound j).trans ?_
  have hbase : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (Nat.mul_le_mul_left 2 hScard))
    (by positivity)

end HasseEuler

theorem OMA.solution : OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R3_H1_R1.H1 := by
  intro K _ _ E _ σ hσ
  set ε : ℝ := (σ - 3 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hσ_eq : σ = (1 / 2 + ε) + (1 + ε) := by dsimp [ε]; ring
  set d : ℕ := Module.finrank ℚ K
  obtain ⟨M, hM, hbound⟩ := HasseBound.exists_prime_pow_rpow_bound d ε hε
  have hmult : ∀ a b : ℕ, Nat.Coprime a b →
      ((E.LFunction (a * b) : ℤ) : ℝ) = ((E.LFunction a : ℤ) : ℝ) * ((E.LFunction b : ℤ) : ℝ) := by
    intro a b hab
    have hM : (E.LFunction).IsMultiplicative := by
      unfold WeierstrassCurve.LFunction
      exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p =>
        HasseEuler.localEulerFactor_isMultiplicative (p.adicCompletionIntegers K) _
    exact_mod_cast hM.map_mul_of_coprime hab
  have h1 : ((E.LFunction 1 : ℤ) : ℝ) = 1 := by
    have hM : (E.LFunction).IsMultiplicative := by
      unfold WeierstrassCurve.LFunction
      exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p =>
        HasseEuler.localEulerFactor_isMultiplicative (p.adicCompletionIntegers K) _
    exact_mod_cast hM.map_one
  have hsumm : Summable (fun n : ℕ => M * (1 / (n : ℝ) ^ (1 + ε))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε)).mul_left M
  refine hsumm.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  by_cases hn : n = 0
  · subst n
    have hne : σ ≠ 0 := by linarith
    have hne2 : 1 + ε ≠ 0 := by linarith
    simp [Real.zero_rpow hne, Real.zero_rpow hne2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfn := hbound n hn (fun k => ((E.LFunction k : ℤ) : ℝ)) hmult h1
    (fun p j hp => HasseEuler.LFunction_abs_prime_pow_le E hp j)
  rw [Complex.norm_intCast]
  calc |((E.LFunction n : ℤ) : ℝ)| / (n : ℝ) ^ σ
      ≤ (M * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right hfn (by positivity)
    _ = M * ((n : ℝ) ^ ((1 : ℝ) / 2 + ε) / (n : ℝ) ^ σ) := by rw [mul_div_assoc]
    _ = M * (1 / (n : ℝ) ^ (1 + ε)) := by
        congr 1
        have hp1 : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hdenom : (n : ℝ) ^ σ = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) * (n : ℝ) ^ (1 + ε) := by
          rw [hσ_eq, Real.rpow_add hn_pos]
        calc (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / (n : ℝ) ^ σ
            = ((n : ℝ) ^ ((1 : ℝ) / 2 + ε) * 1) / ((n : ℝ) ^ ((1 : ℝ) / 2 + ε) * (n : ℝ) ^ (1 + ε)) := by
                rw [mul_one, hdenom]
          _ = 1 / (n : ℝ) ^ (1 + ε) := mul_div_mul_left _ _ hp1
