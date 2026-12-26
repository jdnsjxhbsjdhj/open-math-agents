import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

open Polynomial
open scoped Classical

section FieldThreeTorsion

variable {K : Type*} [Field K]

private lemma derivative_Ψ₃ (E : WeierstrassCurve K) :
    Polynomial.derivative E.Ψ₃ = C (3 : K) * E.Ψ₂Sq := by
  rw [WeierstrassCurve.Ψ₃, WeierstrassCurve.Ψ₂Sq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    derivative_ofNat, zero_mul, mul_zero, add_zero, zero_add, mul_one,
    Nat.cast_ofNat, map_ofNat, map_mul]
  ring

private lemma bezout_Ψ₃_Ψ₂Sq (E : WeierstrassCurve K) :
    (C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
      (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
        C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq = C E.Δ := by
  rw [WeierstrassCurve.Ψ₃, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Δ]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma separable_Ψ₃ (E : WeierstrassCurve K) (h3 : (3 : K) ≠ 0) (hΔ : E.Δ ≠ 0) :
    E.Ψ₃.Separable := by
  refine ⟨C (E.Δ⁻¹) * (C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)),
    C (E.Δ⁻¹ * (3 : K)⁻¹) * (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 +
      C (E.b₂ ^ 2 - 42 * E.b₄) * X + C (E.b₂ * E.b₄ - 27 * E.b₆)), ?_⟩
  rw [derivative_Ψ₃]
  have hbez := bezout_Ψ₃_Ψ₂Sq E
  have hmul : C E.Δ⁻¹ *
      ((C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
        (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
          C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq) = 1 := by
    rw [hbez, ← map_mul, inv_mul_cancel₀ hΔ, map_one]
  have h3inv : C ((3 : K)⁻¹) * C (3 : K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h3, map_one]
  have hsplit : C (E.Δ⁻¹ * (3 : K)⁻¹) = C E.Δ⁻¹ * C ((3 : K)⁻¹) := map_mul C _ _
  calc
    C E.Δ⁻¹ * (C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
        C (E.Δ⁻¹ * (3 : K)⁻¹) *
          (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
            C (E.b₂ * E.b₄ - 27 * E.b₆)) * (C 3 * E.Ψ₂Sq)
      = C E.Δ⁻¹ * ((C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃) +
          C E.Δ⁻¹ * ((C (3 : K)⁻¹ * C (3 : K)) *
            ((C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
              C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq)) := by
        rw [hsplit]; ring
    _ = C E.Δ⁻¹ *
        ((C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
          (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
            C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq) := by
        rw [h3inv, one_mul]; ring
    _ = 1 := hmul

private lemma Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero (E : WeierstrassCurve K) (hΔ : E.Δ ≠ 0)
    {x : K} (hx : E.Ψ₃.eval x = 0) : E.Ψ₂Sq.eval x ≠ 0 := by
  intro h0
  have h := congrArg (Polynomial.eval x) (bezout_Ψ₃_Ψ₂Sq E)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hx, h0, mul_zero,
    add_zero] at h
  exact hΔ h.symm

private lemma psi2_sq_eq_Ψ₂Sq_eval (E : WeierstrassCurve K) {x y : K}
    (heq : E.toAffine.Equation x y) :
    (2 * y + E.a₁ * x + E.a₃) ^ 2 = E.Ψ₂Sq.eval x := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  rw [WeierstrassCurve.Ψ₂Sq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination 4 * heq

private lemma Ψ₃_eq_three_mul_prod (E : WeierstrassCurve K) (h3 : (3 : K) ≠ 0)
    (xs : Fin 4 → K) (hinj : Function.Injective xs) (hroots : ∀ i, E.Ψ₃.eval (xs i) = 0) :
    E.Ψ₃ = C (3 : K) * ∏ i : Fin 4, (X - C (xs i)) := by
  have hdeg : E.Ψ₃.natDegree = 4 := E.natDegree_Ψ₃ h3
  have hlc : E.Ψ₃.leadingCoeff = 3 := E.leadingCoeff_Ψ₃ h3
  have hne : E.Ψ₃ ≠ 0 := E.Ψ₃_ne_zero h3
  have hprod_dvd : (∏ i : Fin 4, (X - C (xs i))) ∣ E.Ψ₃ := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hroots i)
    intro i _ j _ hij
    exact Polynomial.pairwise_coprime_X_sub_C hinj hij
  obtain ⟨q, hq⟩ := hprod_dvd
  have hprod_monic : (∏ i : Fin 4, (X - C (xs i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (xs i)
  have hprod_deg : (∏ i : Fin 4, (X - C (xs i))).natDegree = 4 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (xs i)]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne hq
  have hq_deg : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [hdeg, Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg] at this
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq
  have hlc_eq := congrArg Polynomial.leadingCoeff hq
  rw [hlc, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_C] at hlc_eq
  rw [hq, ← hlc_eq, mul_comm]

private lemma three_smul_some_eq_zero_iff [DecidableEq K] (E : WeierstrassCurve K) (hΔ : E.Δ ≠ 0)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ E.Ψ₃.eval x = 0 := by
  set P : E.toAffine.Point := .some x y h
  have h3P : (3 : ℕ) • P = 0 ↔ P + P = -P := by
    have : (3 : ℕ) • P = P + P + P := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
    rw [this, add_eq_zero_iff_eq_neg]
  rw [h3P]
  by_cases hy : y = E.toAffine.negY x y
  · have hPP : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    have hPne : P ≠ 0 := by simp [P]
    have h2 : E.Ψ₂Sq.eval x = 0 := by
      rw [← psi2_sq_eq_Ψ₂Sq_eval E h.1]
      rw [WeierstrassCurve.Affine.negY] at hy
      have h0 : 2 * y + E.a₁ * x + E.a₃ = 0 := by linear_combination hy
      rw [h0, zero_pow two_ne_zero]
    constructor
    · intro hneg
      rw [hPP] at hneg
      exact absurd (neg_eq_zero.mp hneg.symm) hPne
    · intro hpsi
      exact absurd h2 (Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero E hΔ hpsi)
  · have hden : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := by
      intro h0
      apply hy
      rw [WeierstrassCurve.Affine.negY]
      linear_combination h0
    have hPP := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    set x' : K := E.toAffine.addX x x (E.toAffine.slope x x y y)
    have hx'_eq : x' = x ↔ E.Ψ₃.eval x = 0 := by
      have hslope : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) := by
        rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hy]
        have : y - E.toAffine.negY x y = 2 * y + E.a₁ * x + E.a₃ := by
          rw [WeierstrassCurve.Affine.negY]; ring
        rw [this]
      have haddX : x' = (E.toAffine.slope x x y y) ^ 2 + E.a₁ * (E.toAffine.slope x x y y) -
          E.a₂ - x - x := rfl
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      have hident : (2 * y + E.a₁ * x + E.a₃) ^ 2 * (x' - x) = -E.Ψ₃.eval x := by
        rw [haddX, hslope]
        field_simp [hden]
        rw [WeierstrassCurve.Ψ₃]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination (-E.a₁ ^ 2 - 4 * E.a₂ - 12 * x) * heq
      constructor
      · intro hx'
        have h0 : (2 * y + E.a₁ * x + E.a₃) ^ 2 * (x' - x) = 0 := by rw [hx', sub_self, mul_zero]
        rw [hident] at h0
        exact neg_eq_zero.mp h0
      · intro hpsi
        rw [hpsi, neg_zero] at hident
        have hsub : x' - x = 0 := (mul_eq_zero.mp hident).resolve_left (pow_ne_zero 2 hden)
        exact sub_eq_zero.mp hsub
    constructor
    · intro hneg
      rw [hPP, WeierstrassCurve.Affine.Point.neg_some] at hneg
      have hx' : x' = x := (WeierstrassCurve.Affine.Point.some.inj hneg).1
      exact hx'_eq.mp hx'
    · intro hpsi
      have hx' : x' = x := hx'_eq.mpr hpsi
      have hXiff := (WeierstrassCurve.Affine.Point.X_eq_iff
        (h₁ := WeierstrassCurve.Affine.nonsingular_add h h fun hxy => hy hxy.2)
        (h₂ := h)).mp hx'
      rw [← hPP] at hXiff
      rcases hXiff with hsame | hneg
      · have hP0 : P = 0 := add_left_cancel (a := P) (by rw [add_zero]; exact hsame)
        exact absurd hP0 (by simp [P])
      · exact hneg

private lemma exists_three_torsion_basis [DecidableEq K] (E : WeierstrassCurve K)
    (h3 : (3 : K) ≠ 0) (hΔ : E.Δ ≠ 0)
    (xs : Fin 4 → K) (ys : Fin 4 → K)
    (hinj : Function.Injective xs)
    (hroots : ∀ i, E.Ψ₃.eval (xs i) = 0)
    (heq : ∀ i, E.toAffine.Equation (xs i) (ys i)) :
    ∃ e : (Fin 2 → ZMod 3) → E.toAffine.Point,
      Function.Injective e ∧
      (∀ u v, e (u + v) = e u + e v) ∧
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) := by
  have hns : ∀ i, E.toAffine.Nonsingular (xs i) (ys i) := fun i =>
    (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (heq i)
  let P₁ : E.toAffine.Point := .some (xs 0) (ys 0) (hns 0)
  let P₂ : E.toAffine.Point := .some (xs 1) (ys 1) (hns 1)
  have h3P₁ : (3 : ℕ) • P₁ = 0 :=
    (three_smul_some_eq_zero_iff E hΔ (hns 0)).mpr (hroots 0)
  have h3P₂ : (3 : ℕ) • P₂ = 0 :=
    (three_smul_some_eq_zero_iff E hΔ (hns 1)).mpr (hroots 1)
  have hsmul_add : ∀ (P : E.toAffine.Point), (3 : ℕ) • P = 0 →
      ∀ a b : ZMod 3, (a + b).val • P = a.val • P + b.val • P := by
    intro P h3P a b
    have hmod : ∀ n : ℕ, (n % 3) • P = n • P := by
      intro n
      have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
      have hmul0 : (3 * (n / 3)) • P = 0 := by
        rw [mul_nsmul, h3P, smul_zero]
      calc (n % 3) • P = (3 * (n / 3)) • P + (n % 3) • P := by rw [hmul0, zero_add]
        _ = (3 * (n / 3) + n % 3) • P := (add_nsmul _ _ _).symm
        _ = n • P := by rw [hdiv]
    rw [ZMod.val_add, hmod, add_nsmul]
  let e : (Fin 2 → ZMod 3) → E.toAffine.Point :=
    fun v => (v 0).val • P₁ + (v 1).val • P₂
  have he_add : ∀ u v, e (u + v) = e u + e v := by
    intro u v
    simp only [e, Pi.add_apply, hsmul_add P₁ h3P₁, hsmul_add P₂ h3P₂]
    abel
  have he_3 : ∀ v, (3 : ℕ) • e v = 0 := by
    intro v
    dsimp only [e]
    have h1 : (3 : ℕ) • (v 0).val • P₁ = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, h3P₁, smul_zero]
    have h2 : (3 : ℕ) • (v 1).val • P₂ = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, h3P₂, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  have hP₁_ne : P₁ ≠ 0 := by simp [P₁]
  have hP₂_ne : P₂ ≠ 0 := by simp [P₂]
  have h2P₁ : (2 : ℕ) • P₁ = -P₁ := by
    have : (2 : ℕ) • P₁ + P₁ = 0 := by
      rw [show (2 : ℕ) • P₁ + P₁ = (2 + 1) • P₁ by rw [add_nsmul, one_nsmul]]
      exact h3P₁
    exact eq_neg_of_add_eq_zero_left this
  have h2P₂ : (2 : ℕ) • P₂ = -P₂ := by
    have : (2 : ℕ) • P₂ + P₂ = 0 := by
      rw [show (2 : ℕ) • P₂ + P₂ = (2 + 1) • P₂ by rw [add_nsmul, one_nsmul]]
      exact h3P₂
    exact eq_neg_of_add_eq_zero_left this
  have hP₁_ne_P₂ : P₁ ≠ P₂ := by
    intro h
    exact absurd (hinj (WeierstrassCurve.Affine.Point.some.inj h).1) (by decide)
  have hP₁_ne_negP₂ : P₁ ≠ -P₂ := by
    intro h
    rw [WeierstrassCurve.Affine.Point.neg_some] at h
    exact absurd (hinj (WeierstrassCurve.Affine.Point.some.inj h).1) (by decide)
  have hval0 : (0 : ZMod 3).val = 0 := rfl
  have hval1 : (1 : ZMod 3).val = 1 := rfl
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  have he_inj : Function.Injective e := by
    have hker : ∀ v, e v = 0 → v = 0 := by
      intro v hv
      have hz3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases hz3 (v 0) with h0 | h0 | h0 <;> rcases hz3 (v 1) with h1 | h1 | h1
      · ext i; fin_cases i <;> assumption
      · simp [e, h0, h1, hval0, hval1, hP₂_ne] at hv
      · simp [e, h0, h1, hval0, hval2, h2P₂, hP₂_ne] at hv
      · simp [e, h0, h1, hval1, hval0, hP₁_ne] at hv
      · simp [e, h0, h1, hval1] at hv
        exact absurd (eq_neg_of_add_eq_zero_left hv) hP₁_ne_negP₂
      · simp [e, h0, h1, hval1, hval2, h2P₂] at hv
        exact absurd (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hv)) hP₁_ne_P₂
      · simp [e, h0, h1, hval2, hval0, h2P₁, hP₁_ne] at hv
      · simp [e, h0, h1, hval2, hval1, h2P₁] at hv
        have : P₁ = P₂ := neg_inj.mp (eq_neg_of_add_eq_zero_left hv)
        exact absurd this hP₁_ne_P₂
      · simp [e, h0, h1, hval2, h2P₁, h2P₂] at hv
        have : P₁ = -P₂ := by simpa using neg_inj.mp (eq_neg_of_add_eq_zero_left hv)
        exact absurd this hP₁_ne_negP₂
    intro u v huv
    have hsub : e (u - v) = 0 := by
      have : e (u - v) + e v = e u := by rw [← he_add, sub_add_cancel]
      rw [huv] at this
      exact add_right_cancel (b := e v) (by rw [zero_add]; exact this)
    exact sub_eq_zero.mp (hker (u - v) hsub)
  have hΨ₃_prod := Ψ₃_eq_three_mul_prod E h3 xs hinj hroots
  let S_all : Finset E.toAffine.Point :=
    insert 0 ((Finset.univ.image fun i : Fin 4 =>
        WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)) ∪
      (Finset.univ.image fun i : Fin 4 =>
        -(WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i))))
  have hS_card : S_all.card ≤ 9 := by
    calc S_all.card ≤ ((Finset.univ.image fun i : Fin 4 =>
            WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)) ∪
          (Finset.univ.image fun i : Fin 4 =>
            -(WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((Finset.univ.image fun i : Fin 4 =>
            WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)).card +
          (Finset.univ.image fun i : Fin 4 =>
            -(WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i))).card) + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ (4 + 4) + 1 := by
          gcongr <;> exact (Finset.card_image_le.trans (by simp))
      _ = 9 := by norm_num
  have hmem_S : ∀ Q : E.toAffine.Point, (3 : ℕ) • Q = 0 → Q ∈ S_all := by
    intro Q hQ
    rcases Q with _ | ⟨x, y, hQns⟩
    · exact Finset.mem_insert_self 0 _
    · have hpsi : E.Ψ₃.eval x = 0 := (three_smul_some_eq_zero_iff E hΔ hQns).mp hQ
      rw [hΨ₃_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hpsi
      have hprod0 : ∏ i : Fin 4, (x - xs i) = 0 := by
        have := (mul_eq_zero.mp hpsi).resolve_left h3
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using this
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hxi : x = xs i := sub_eq_zero.mp hi
      have hX := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hQns) (h₂ := hns i)).mp hxi
      refine Finset.mem_insert_of_mem ?_
      rcases hX with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hpos.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hneg.symm⟩)
  have himg_sub : Finset.univ.image e ⊆ S_all := by
    intro Q hQ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
    exact hmem_S (e v) (he_3 v)
  have himg_card : (Finset.univ.image e).card = 9 := by
    rw [Finset.card_image_of_injective _ he_inj]
    decide
  have himg_eq : Finset.univ.image e = S_all :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  refine ⟨e, he_inj, he_add, fun Q => ?_⟩
  constructor
  · intro hQ
    have hmem : Q ∈ Finset.univ.image e := himg_eq.symm ▸ hmem_S Q hQ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact he_3 v

end FieldThreeTorsion

section GL2LinePerm

private def lineRep : Fin 4 → (Fin 2 → ZMod 3)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]

private def linePerm4 (a b c d : ZMod 3) (i : Fin 4) : Fin 4 :=
  let x := a * lineRep i 0 + b * lineRep i 1
  let y := c * lineRep i 0 + d * lineRep i 1
  if x = 0 then 1
  else if y = 0 then 0
  else if x = y then 2
  else 3

private def linePerm (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (i : Fin 4) : Fin 4 :=
  linePerm4 (M 0 0) (M 0 1) (M 1 0) (M 1 1) i

private def vand4 {R : Type*} [CommRing R] (f : Fin 4 → R) : R :=
  (f 1 - f 0) * (f 2 - f 0) * (f 3 - f 0) * (f 2 - f 1) * (f 3 - f 1) * (f 3 - f 2)

private lemma lineRep_ne_zero (i : Fin 4) : lineRep i ≠ 0 := by
  revert i
  decide +kernel

private lemma lineRep_independent (i j : Fin 4) (hij : i ≠ j) :
    lineRep i ≠ lineRep j ∧ lineRep i ≠ -(lineRep j) := by
  revert i j hij
  decide +kernel

private lemma linePerm4_spec :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 → ∀ i : Fin 4,
      let x := a * lineRep i 0 + b * lineRep i 1
      let y := c * lineRep i 0 + d * lineRep i 1
      let j := linePerm4 a b c d i
      (x = lineRep j 0 ∧ y = lineRep j 1) ∨ (x = -(lineRep j 0) ∧ y = -(lineRep j 1)) := by
  decide +kernel

private lemma linePerm_spec (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) (i : Fin 4) :
    M.mulVec (lineRep i) = lineRep (linePerm M i) ∨
      M.mulVec (lineRep i) = -(lineRep (linePerm M i)) := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  rcases linePerm4_spec (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext k; fin_cases k
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h1
  · right; ext k; fin_cases k
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h1

private lemma linePerm4_injective :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 → ∀ i j : Fin 4,
      linePerm4 a b c d i = linePerm4 a b c d j → i = j := by
  decide +kernel

private lemma linePerm_injective (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) :
    Function.Injective (linePerm M) := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  exact linePerm4_injective (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd

private lemma vand4_linePerm4_int :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
      vand4 (fun i : Fin 4 => ((linePerm4 a b c d i : Fin 4).val : ℤ)) =
        if a * d - b * c = 1 then 12 else -12 := by
  decide +kernel

private lemma vand4_linePerm_int (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) :
    vand4 (fun i : Fin 4 => ((linePerm M i : Fin 4).val : ℤ)) =
      if M.det = 1 then 12 else -12 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  simpa [Matrix.det_fin_two, linePerm] using vand4_linePerm4_int (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd

private lemma det_vandermonde_fin4 {R : Type*} [CommRing R] (f : Fin 4 → R) :
    Matrix.det (Matrix.vandermonde f) = vand4 f := by
  rw [Matrix.det_vandermonde]
  simp only [vand4, Fin.prod_univ_four]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [h0, h1, h2, h3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma vand4_comp_perm {R : Type*} [CommRing R] (f : Fin 4 → R) (π : Equiv.Perm (Fin 4)) :
    vand4 (f ∘ π) = ((Equiv.Perm.sign π : ℤ) : R) * vand4 f := by
  rw [← det_vandermonde_fin4, ← det_vandermonde_fin4]
  have hsub : Matrix.vandermonde (f ∘ π) = (Matrix.vandermonde f).submatrix π id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute]

private lemma sign_linePerm (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    let hdet : g.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (linePerm g.1)
        ⟨linePerm_injective g.1 hdet, Finite.injective_iff_surjective.mp (linePerm_injective g.1 hdet)⟩
    (Equiv.Perm.sign π : ℤ) = if g.1.det = 1 then 1 else -1 := by
  intro hdet π
  have h := vand4_comp_perm (R := ℤ) (fun i : Fin 4 => (i.val : ℤ)) π
  have hv12 : vand4 (fun i : Fin 4 => (i.val : ℤ)) = 12 := by decide
  have hπval : (fun i : Fin 4 => (i.val : ℤ)) ∘ π =
      fun i : Fin 4 => ((linePerm g.1 i : Fin 4).val : ℤ) := rfl
  rw [hπval, hv12, vand4_linePerm_int g.1 hdet, Int.cast_id] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
  · rw [h1] at h ⊢
    simp only [Units.val_one] at h ⊢
    split_ifs at h ⊢ <;> omega
  · rw [h1] at h ⊢
    simp only [Units.val_neg, Units.val_one] at h ⊢
    split_ifs at h ⊢ <;> omega

private lemma vand4_sq_eq_neg_three_mul_Δ_sq {K : Type*} [Field K] (E : WeierstrassCurve K)
    (h3 : (3 : K) ≠ 0) (xs : Fin 4 → K)
    (hprod : E.Ψ₃ = C (3 : K) * ∏ i : Fin 4, (X - C (xs i))) :
    27 * (vand4 xs) ^ 2 + E.Δ ^ 2 = 0 := by
  set x0 := xs 0
  set x1 := xs 1
  set x2 := xs 2
  set x3 := xs 3
  set e1 := x0 + x1 + x2 + x3
  set e2 := x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
  set e3 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
  set e4 := x0 * x1 * x2 * x3
  have hpoly : C (3 : K) * X ^ 4 + C E.b₂ * X ^ 3 + C (3 * E.b₄) * X ^ 2 +
      C (3 * E.b₆) * X + C E.b₈ =
      C (3 : K) * X ^ 4 + C (-3 * e1) * X ^ 3 + C (3 * e2) * X ^ 2 +
      C (-3 * e3) * X + C (3 * e4) := by
    have h1 : E.Ψ₃ = C (3 : K) * X ^ 4 + C E.b₂ * X ^ 3 + C (3 * E.b₄) * X ^ 2 +
        C (3 * E.b₆) * X + C E.b₈ := by
      rw [WeierstrassCurve.Ψ₃]
      simp only [map_mul, map_ofNat]
    rw [← h1, hprod, Fin.prod_univ_four]
    simp only [x0, x1, x2, x3, e1, e2, e3, e4, map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hc3 : E.b₂ = -3 * e1 := by
    have h := congrArg (fun p => Polynomial.coeff p 3) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc2 : 3 * E.b₄ = 3 * e2 := by
    have h := congrArg (fun p => Polynomial.coeff p 2) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc1 : 3 * E.b₆ = -3 * e3 := by
    have h := congrArg (fun p => Polynomial.coeff p 1) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc0 : E.b₈ = 3 * e4 := by
    have h := congrArg (fun p => Polynomial.coeff p 0) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hb4 : E.b₄ = e2 := mul_left_cancel₀ h3 hc2
  have hb6 : E.b₆ = -e3 := mul_left_cancel₀ h3 (by linear_combination hc1)
  have hrel : E.b₂ * E.b₆ - E.b₄ ^ 2 - 4 * E.b₈ = 0 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hc3, hb4, hb6, hc0] at hrel
  rw [WeierstrassCurve.Δ, hc3, hb4, hb6, hc0]
  set u : K := (x0 - x1) * (x2 - x3)
  set v : K := (x0 - x2) * (x3 - x1)
  set w : K := (x0 - x3) * (x1 - x2)
  have hsum : u + v + w = 0 := by dsimp [u, v, w]; ring
  have hprod_uvw : u * v * w = -vand4 xs := by dsimp [u, v, w, vand4, x0, x1, x2, x3]; ring
  have hI : u ^ 2 + u * v + v ^ 2 = 0 := by
    have h1 : u ^ 2 + u * v + v ^ 2 = -((-3 * e1) * (-e3) - e2 ^ 2 - 4 * (3 * e4)) := by
      dsimp [u, v, e1, e2, e3, e4]; ring
    rw [h1, hrel, neg_zero]
  have hJ : (u - v) * (v - w) * (w - u) =
      -(-3 * e1) ^ 2 * (3 * e4) - 8 * e2 ^ 3 - 27 * (-e3) ^ 2 +
        9 * (-3 * e1) * e2 * (-e3) := by
    have h1 : (u - v) * (v - w) * (w - u) -
        (-(-3 * e1) ^ 2 * (3 * e4) - 8 * e2 ^ 3 - 27 * (-e3) ^ 2 +
          9 * (-3 * e1) * e2 * (-e3)) =
        -6 * ((-3 * e1) * (-e3) - e2 ^ 2 - 4 * (3 * e4)) * e2 := by
      dsimp [u, v, w, e1, e2, e3, e4]; ring
    rw [hrel] at h1
    linear_combination h1
  rw [← hJ]
  have hw_eq : w = -(u + v) := by linear_combination hsum
  have hD_eq : vand4 xs = -u * v * w := by linear_combination -hprod_uvw.symm
  rw [hD_eq, hw_eq]
  have hfinal : 27 * (-u * v * -(u + v)) ^ 2 +
      ((u - v) * (v - -(u + v)) * (-(u + v) - u)) ^ 2 =
      4 * (u ^ 2 + u * v + v ^ 2) ^ 3 := by ring
  rw [hfinal, hI]
  ring

end GL2LinePerm

section IntegralityAndReduction

private lemma prime_dvd_rad_iff {Δ : ℤ} (hΔ : Δ ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ Δ.natAbs.primeFactors, q) ↔ (p : ℤ) ∣ Δ := by
  have hne : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [Int.natCast_dvd]
  constructor
  · intro h
    rw [hp.prime.dvd_finsetProd_iff] at h
    obtain ⟨q, hq, hpq⟩ := h
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    subst heq
    exact Nat.dvd_of_mem_primeFactors hq
  · intro h
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hne⟩)

private lemma isIntegral_three_mul_root_Ψ₃ {L : Type*} [Field L] [CharZero L]
    (W : WeierstrassCurve ℤ) {x : L} (hx : (W.baseChange L).Ψ₃.eval x = 0) :
    IsIntegral ℤ (3 * x) := by
  refine ⟨X ^ 4 + (C W.b₂ * X ^ 3 + (C (9 * W.b₄) * X ^ 2 + (C (27 * W.b₆) * X + C (27 * W.b₈)))),
    ?_, ?_⟩
  · exact (Polynomial.monic_X_pow 4).add_of_left (by compute_degree!)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
    simp only [eq_intCast]
    rw [WeierstrassCurve.Ψ₃] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_b₈, eq_intCast] at hx
    push_cast
    linear_combination 27 * hx

private lemma isIntegral_nine_mul_y {L : Type*} [Field L] [CharZero L]
    (W : WeierstrassCurve ℤ) {x y : L} (hx : (W.baseChange L).Ψ₃.eval x = 0)
    (heq : (W.baseChange L).toAffine.Equation x y) :
    IsIntegral ℤ (9 * y) := by
  have hx_int : IsIntegral ℤ (3 * x) := isIntegral_three_mul_root_Ψ₃ W hx
  let O := integralClosure ℤ L
  let x' : O := ⟨3 * x, hx_int⟩
  have hy_O : IsIntegral O (9 * y) := by
    let c1 : O := ((3 * W.a₁ : ℤ) : O) * x' + ((9 * W.a₃ : ℤ) : O)
    let c0 : O := -(((3 : ℤ) : O) * x' ^ 3 + ((9 * W.a₂ : ℤ) : O) * x' ^ 2 +
      ((27 * W.a₄ : ℤ) : O) * x' + ((81 * W.a₆ : ℤ) : O))
    refine ⟨X ^ 2 + (C c1 * X + C c0), ?_, ?_⟩
    · exact (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      change (9 * y) ^ 2 + ((c1 : L) * (9 * y) + (c0 : L)) = 0
      have hc1 : (c1 : L) = ((3 * W.a₁ : ℤ) : L) * (3 * x) + ((9 * W.a₃ : ℤ) : L) := by
        change O.val c1 = _
        simp [c1, x']
        push_cast; rfl
      have hc0 : (c0 : L) = -(((3 : ℤ) : L) * (3 * x) ^ 3 + ((9 * W.a₂ : ℤ) : L) * (3 * x) ^ 2 +
          ((27 * W.a₄ : ℤ) : L) * (3 * x) + ((81 * W.a₆ : ℤ) : L)) := by
        change O.val c0 = _
        simp [c0, x']
        push_cast; rfl
      rw [hc1, hc0]
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast] at heq
      push_cast
      linear_combination 81 * heq
  exact isIntegral_trans (R := ℤ) (A := O) (9 * y) hy_O

private lemma exists_frobenius_lift (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) :
    let O := integralClosure ℤ L
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    ∃ (P : Ideal O), P.IsMaximal ∧ P.LiesOver pI ∧ ((p : ℤ) : O) ∈ P ∧
      ∃ σ : L ≃ₐ[ℚ] L, ∀ x : O, ∃ y : O, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P := by
  intro O pI
  have : Fact p.Prime := ⟨hp⟩
  have hpI_max : pI.IsMaximal := by
    apply PrincipalIdealRing.isMaximal_of_irreducible
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  have : pI.IsMaximal := hpI_max
  have hinj : Function.Injective (algebraMap ℤ O) := by
    intro a b h
    have hL : ((algebraMap ℤ O a : O) : L) = ((algebraMap ℤ O b : O) : L) := congrArg Subtype.val h
    simpa using hL
  have hker : RingHom.ker (algebraMap ℤ O) ≤ pI := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨P, hP_max, hP_comap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) pI hker
  have hP_over : P.LiesOver pI := ⟨hP_comap.symm⟩
  have : P.IsMaximal := hP_max
  have : P.LiesOver pI := hP_over
  have : IsFractionRing O L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L O
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ O := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ O ℚ L
  have : Module.Finite ℤ O := IsIntegralClosure.finite ℤ ℚ L O
  letI : Field (O ⧸ P) := Ideal.Quotient.field P
  have hp_mem : ((p : ℤ) : O) ∈ P := by
    rw [Ideal.liesOver_iff] at hP_over
    have : (p : ℤ) ∈ pI := Ideal.subset_span rfl
    rw [hP_over] at this
    exact this
  have hchar : CharP (O ⧸ P) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
    change Ideal.Quotient.mk P ((p : ℕ) : O) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using hp_mem
  have : CharP (O ⧸ P) p := hchar
  have : Finite (ℤ ⧸ pI) := by
    have e : (ℤ ⧸ pI) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    exact Finite.of_equiv (ZMod p) e.symm.toEquiv
  have : Module.Finite ℤ (O ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (ℤ ⧸ pI) (O ⧸ P) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pI) (O ⧸ P)
  have : Finite (O ⧸ P) := Module.finite_of_finite (ℤ ⧸ pI)
  have hfrob_bij : Function.Bijective (frobenius (O ⧸ P) p) :=
    ⟨(frobenius (O ⧸ P) p).injective,
      Finite.injective_iff_surjective.mp (frobenius (O ⧸ P) p).injective⟩
  let frobRing : (O ⧸ P) ≃+* (O ⧸ P) := RingEquiv.ofBijective (frobenius (O ⧸ P) p) hfrob_bij
  let frobAlg : (O ⧸ P) ≃ₐ[ℤ ⧸ pI] (O ⧸ P) :=
    { frobRing with
      commutes' := fun r => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
        change (algebraMap (ℤ ⧸ pI) (O ⧸ P) (Ideal.Quotient.mk pI z)) ^ p = _
        have heq : algebraMap (ℤ ⧸ pI) (O ⧸ P) (Ideal.Quotient.mk pI z) = (z : O ⧸ P) := by
          rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          simp
        rw [heq]
        have hz : ZMod.castHom dvd_rfl (O ⧸ P) (z : ZMod p) = (z : O ⧸ P) := by simp
        rw [← hz, ← map_pow, ZMod.pow_card] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective (G := L ≃ₐ[ℚ] L) pI P frobAlg
  refine ⟨P, hP_max, hP_over, hp_mem, σ.val, fun x => ?_⟩
  refine ⟨σ.val • x, rfl, ?_⟩
  have hmk : Ideal.Quotient.mk P (σ.val • x) = (Ideal.Quotient.mk P x) ^ p :=
    AlgEquiv.congr_fun hσ (Ideal.Quotient.mk P x)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hmk, sub_self]

private lemma red_Ψ₃_prod_and_inj
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ)
    (rxL : Fin 4 → L)
    (hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0)
    (hΨ₃L_prod : (W.baseChange L).Ψ₃ = C (3 : L) * ∏ i : Fin 4, (X - C (rxL i)))
    (k : Type) [Field k]
    (mkP : integralClosure ℤ L →+* k)
    (h3k : (3 : k) ≠ 0)
    (hΔk : (W.map (Int.castRingHom k)).Δ ≠ 0) :
    let rxK : Fin 4 → k := fun i =>
      (3 : k)⁻¹ * mkP ⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩
    (W.map (Int.castRingHom k)).Ψ₃ = C (3 : k) * ∏ i : Fin 4, (X - C (rxK i)) ∧
      Function.Injective rxK := by
  intro rxK
  let O := integralClosure ℤ L
  have h3L : (3 : L) ≠ 0 := by norm_num
  have h27k : (27 : k) ≠ 0 := by
    have : (27 : k) = (3 : k) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3k
  have hmk_int : ∀ z : ℤ, mkP (z : O) = (z : k) := fun z => map_intCast mkP z
  have hO_poly : (∏ i : Fin 4, (X - C (⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩ : O))) =
      X ^ 4 + C (W.b₂ : O) * X ^ 3 + C ((9 * W.b₄ : ℤ) : O) * X ^ 2 +
        C ((27 * W.b₆ : ℤ) : O) * X + C ((27 * W.b₈ : ℤ) : O) := by
    apply Polynomial.map_injective (algebraMap O L) Subtype.val_injective
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have h1 := congrArg (fun f : L[X] => C (27 : L) * f.comp (C (3 : L)⁻¹ * X)) hΨ₃L_prod
    rw [WeierstrassCurve.Ψ₃] at h1
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp, Polynomial.ofNat_comp, Polynomial.sub_comp, Fin.prod_univ_four] at h1
    have hC3 : C (3 : L) * C (3 : L)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h3L, map_one]
    have hC27 : C (27 : L) = C (3 : L) ^ 3 := by rw [← map_pow]; norm_num
    have hC9 : C (9 : L) = C (3 : L) ^ 2 := by rw [← map_pow]; norm_num
    have h3C : (3 : L[X]) = C (3 : L) := (map_ofNat C 3).symm
    have hfac : ∀ r : L, C (3 : L) * (C (3 : L)⁻¹ * X - C r) = X - C (3 * r) := fun r => by
      rw [mul_sub, ← mul_assoc, hC3, one_mul, ← map_mul]
    have hrhs : C (27 : L) * (C (3 : L) *
        ((C (3 : L)⁻¹ * X - C (rxL 0)) * (C (3 : L)⁻¹ * X - C (rxL 1)) *
          (C (3 : L)⁻¹ * X - C (rxL 2)) * (C (3 : L)⁻¹ * X - C (rxL 3)))) =
        (X - C (3 * rxL 0)) * (X - C (3 * rxL 1)) *
          (X - C (3 * rxL 2)) * (X - C (3 * rxL 3)) := by
      rw [hC27]
      calc C (3 : L) ^ 3 * (C (3 : L) *
            ((C (3 : L)⁻¹ * X - C (rxL 0)) * (C (3 : L)⁻¹ * X - C (rxL 1)) *
              (C (3 : L)⁻¹ * X - C (rxL 2)) * (C (3 : L)⁻¹ * X - C (rxL 3))))
          = (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 0))) *
              (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 1))) *
              (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 2))) *
              (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 3))) := by ring
        _ = _ := by simp only [hfac]
    have hlhs : C (27 : L) * (3 * (C (3 : L)⁻¹ * X) ^ 4 +
        C (W.baseChange L).b₂ * (C (3 : L)⁻¹ * X) ^ 3 +
        3 * C (W.baseChange L).b₄ * (C (3 : L)⁻¹ * X) ^ 2 +
        3 * C (W.baseChange L).b₆ * (C (3 : L)⁻¹ * X) +
        C (W.baseChange L).b₈) =
        X ^ 4 + C (W.baseChange L).b₂ * X ^ 3 + C (9 : L) * C (W.baseChange L).b₄ * X ^ 2 +
          C (27 : L) * C (W.baseChange L).b₆ * X + C (27 : L) * C (W.baseChange L).b₈ := by
      rw [hC27, hC9, h3C]
      calc C (3 : L) ^ 3 * (C (3 : L) * (C (3 : L)⁻¹ * X) ^ 4 +
            C (W.baseChange L).b₂ * (C (3 : L)⁻¹ * X) ^ 3 +
            C (3 : L) * C (W.baseChange L).b₄ * (C (3 : L)⁻¹ * X) ^ 2 +
            C (3 : L) * C (W.baseChange L).b₆ * (C (3 : L)⁻¹ * X) +
            C (W.baseChange L).b₈)
          = (C (3 : L) * C (3 : L)⁻¹) ^ 4 * X ^ 4 +
            (C (3 : L) * C (3 : L)⁻¹) ^ 3 * C (W.baseChange L).b₂ * X ^ 3 +
            (C (3 : L) * C (3 : L)⁻¹) ^ 2 * C (3 : L) ^ 2 * C (W.baseChange L).b₄ * X ^ 2 +
            (C (3 : L) * C (3 : L)⁻¹) * C (3 : L) ^ 3 * C (W.baseChange L).b₆ * X +
            C (3 : L) ^ 3 * C (W.baseChange L).b₈ := by ring
        _ = _ := by rw [hC3]; ring
    have hres : (X - C (3 * rxL 0)) * (X - C (3 * rxL 1)) *
        (X - C (3 * rxL 2)) * (X - C (3 * rxL 3)) =
        X ^ 4 + C (W.baseChange L).b₂ * X ^ 3 + C (9 : L) * C (W.baseChange L).b₄ * X ^ 2 +
          C (27 : L) * C (W.baseChange L).b₆ * X + C (27 : L) * C (W.baseChange L).b₈ := by
      rw [← hrhs]
      trans (C (27 : L) * (3 * (C (3 : L)⁻¹ * X) ^ 4 +
        C (W.baseChange L).b₂ * (C (3 : L)⁻¹ * X) ^ 3 +
        3 * C (W.baseChange L).b₄ * (C (3 : L)⁻¹ * X) ^ 2 +
        3 * C (W.baseChange L).b₆ * (C (3 : L)⁻¹ * X) +
        C (W.baseChange L).b₈))
      · exact h1.symm
      · exact hlhs
    rw [Fin.prod_univ_four]
    have halg_int : ∀ z : ℤ, algebraMap O L (z : O) = (z : L) := fun z =>
      map_intCast (algebraMap O L) z
    have halg_rx : ∀ i : Fin 4,
        algebraMap O L (⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩ : O) =
          3 * rxL i := fun _ => rfl
    simp only [halg_int, halg_rx, Int.cast_mul, Int.cast_ofNat]
    simp only [← map_mul, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at hres
    exact hres
  have hk_poly := congrArg (Polynomial.map mkP) hO_poly
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hmk_int] at hk_poly
  have hk_comp := congrArg (fun f : k[X] => C ((27 : k)⁻¹) * f.comp (C (3 : k) * X)) hk_poly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Fin.prod_univ_four] at hk_comp
  have h27eq : (27 : k) = (3 : k) ^ 3 := by norm_num
  have hC27k : C (27 : k)⁻¹ * C (3 : k) ^ 3 = 1 := by
    rw [← map_pow, ← h27eq, ← map_mul, inv_mul_cancel₀ h27k, map_one]
  have hC9k : C (9 : k) = C (3 : k) ^ 2 := by rw [← map_pow]; norm_num
  have hC27k' : C (27 : k) = C (3 : k) ^ 3 := by rw [← map_pow]; norm_num
  have h3Ck : (3 : k[X]) = C (3 : k) := (map_ofNat C 3).symm
  have hlhs : C (27 : k)⁻¹ *
      ((C (3 : k) * X - C (mkP ⟨3 * rxL 0, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 0)⟩)) *
       (C (3 : k) * X - C (mkP ⟨3 * rxL 1, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 1)⟩)) *
       (C (3 : k) * X - C (mkP ⟨3 * rxL 2, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 2)⟩)) *
       (C (3 : k) * X - C (mkP ⟨3 * rxL 3, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 3)⟩))) =
      C (3 : k) * ((X - C (rxK 0)) * (X - C (rxK 1)) * (X - C (rxK 2)) * (X - C (rxK 3))) := by
    have hfac : ∀ i : Fin 4,
        C (3 : k) * X - C (mkP ⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩) =
          C (3 : k) * (X - C (rxK i)) := fun i => by
      simp only [rxK, mul_sub, ← map_mul, mul_inv_cancel_left₀ h3k]
    simp only [hfac]
    calc C (27 : k)⁻¹ * ((C (3 : k) * (X - C (rxK 0))) * (C (3 : k) * (X - C (rxK 1))) *
          (C (3 : k) * (X - C (rxK 2))) * (C (3 : k) * (X - C (rxK 3))))
        = (C (27 : k)⁻¹ * C (3 : k) ^ 3) * (C (3 : k) *
            ((X - C (rxK 0)) * (X - C (rxK 1)) * (X - C (rxK 2)) * (X - C (rxK 3)))) := by ring
      _ = _ := by rw [hC27k, one_mul]
  have hrhs : C (27 : k)⁻¹ *
      ((C (3 : k) * X) ^ 4 + C (W.b₂ : k) * (C (3 : k) * X) ^ 3 +
        C ((9 * W.b₄ : ℤ) : k) * (C (3 : k) * X) ^ 2 +
        C ((27 * W.b₆ : ℤ) : k) * (C (3 : k) * X) +
        C ((27 * W.b₈ : ℤ) : k)) = (W.map (Int.castRingHom k)).Ψ₃ := by
    rw [WeierstrassCurve.Ψ₃]
    simp only [WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_b₈, eq_intCast, Int.cast_mul, Int.cast_ofNat, map_mul]
    rw [hC9k, hC27k', h3Ck]
    calc C (27 : k)⁻¹ * ((C (3 : k) * X) ^ 4 + C (W.b₂ : k) * (C (3 : k) * X) ^ 3 +
          C (3 : k) ^ 2 * C (W.b₄ : k) * (C (3 : k) * X) ^ 2 +
          C (3 : k) ^ 3 * C (W.b₆ : k) * (C (3 : k) * X) +
          C (3 : k) ^ 3 * C (W.b₈ : k))
        = (C (27 : k)⁻¹ * C (3 : k) ^ 3) *
            (C (3 : k) * X ^ 4 + C (W.b₂ : k) * X ^ 3 + C (3 : k) * C (W.b₄ : k) * X ^ 2 +
              C (3 : k) * C (W.b₆ : k) * X + C (W.b₈ : k)) := by ring
      _ = _ := by rw [hC27k, one_mul]
  have hprod : (W.map (Int.castRingHom k)).Ψ₃ = C (3 : k) * ∏ i : Fin 4, (X - C (rxK i)) := by
    rw [Fin.prod_univ_four, ← hlhs, hk_comp, hrhs]
  refine ⟨hprod, ?_⟩
  have hsepK := separable_Ψ₃ (W.map (Int.castRingHom k)) h3k hΔk
  rw [hprod] at hsepK
  have hnodup : (C (3 : k) * ∏ i : Fin 4, (X - C (rxK i))).roots.Nodup :=
    Polynomial.nodup_roots hsepK
  have hroots_eq : (C (3 : k) * ∏ i : Fin 4, (X - C (rxK i))).roots =
      (Finset.univ : Finset (Fin 4)).val.map rxK := by
    rw [Polynomial.roots_C_mul _ h3k, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (rxK i)
  rw [hroots_eq] at hnodup
  intro i j hij
  have hpair := (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin 4)).nodup).mp hnodup
  exact hpair i (Finset.mem_univ i) j (Finset.mem_univ j) hij

private lemma red_add_coords_of_X_ne
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ)
    (k : Type) [Field k]
    (mkP : integralClosure ℤ L →+* k)
    (h3k : (3 : k) ≠ 0)
    (x₁ y₁ x₂ y₂ : L)
    (h₁ : (W.baseChange L).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange L).toAffine.Nonsingular x₂ y₂)
    (hx₁ : (W.baseChange L).Ψ₃.eval x₁ = 0)
    (hx₂ : (W.baseChange L).Ψ₃.eval x₂ = 0)
    (hx_ne : x₁ ≠ x₂)
    (hsum_tor : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = 0)
    (hΔL : (W.baseChange L).Δ ≠ 0)
    (hrx_ne : (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩ ≠
      (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩) :
    let ℓL := (W.baseChange L).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := (W.baseChange L).toAffine.addX x₁ x₂ ℓL
    let y₃ := (W.baseChange L).toAffine.addY x₁ x₂ y₁ ℓL
    let h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hx_ne hxy.1)
    let hx₃ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₃).mp
      (by rw [← WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx_ne]; exact hsum_tor)
    let rx₁ : k := (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩
    let rx₂ : k := (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩
    let rx₃ : k := (3 : k)⁻¹ * mkP ⟨3 * x₃, isIntegral_three_mul_root_Ψ₃ W hx₃⟩
    let ry₁ : k := (9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩
    let ry₂ : k := (9 : k)⁻¹ * mkP ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩
    let ry₃ : k := (9 : k)⁻¹ * mkP ⟨9 * y₃, isIntegral_nine_mul_y W hx₃ h₃.1⟩
    let Ek := W.map (Int.castRingHom k)
    rx₃ = Ek.toAffine.addX rx₁ rx₂ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) ∧
      ry₃ = Ek.toAffine.addY rx₁ rx₂ ry₁ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) := by
  intro ℓL x₃ y₃ h₃ hx₃ rx₁ rx₂ rx₃ ry₁ ry₂ ry₃ Ek
  let O := integralClosure ℤ L
  have h9k : (9 : k) ≠ 0 := by
    have : (9 : k) = (3 : k) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3k
  have h27k : (27 : k) ≠ 0 := by
    have : (27 : k) = (3 : k) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3k
  have h81k : (81 : k) ≠ 0 := by
    have : (81 : k) = (3 : k) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h3k
  have hmk_int : ∀ z : ℤ, mkP (z : O) = (z : k) := fun z => map_intCast mkP z
  have hℓL : ℓL = (y₁ - y₂) / (x₁ - x₂) := by
    simp only [ℓL, WeierstrassCurve.Affine.slope, if_neg hx_ne]
  have hx₃_def : x₃ = ℓL ^ 2 + (W.a₁ : L) * ℓL - (W.a₂ : L) - x₁ - x₂ := by
    simp [x₃, WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
  have hy₃_def : y₃ = -(ℓL * (x₃ - x₁) + y₁) - (W.a₁ : L) * x₃ - (W.a₃ : L) := by
    simp [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
    rw [hx₃_def]
  set A₁ : O := ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩
  set A₂ : O := ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩
  set A₃ : O := ⟨3 * x₃, isIntegral_three_mul_root_Ψ₃ W hx₃⟩
  set B₁ : O := ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩
  set B₂ : O := ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩
  set B₃ : O := ⟨9 * y₃, isIntegral_nine_mul_y W hx₃ h₃.1⟩
  have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
  have hO_x₃ : ((3 : ℤ) : O) * (A₁ - A₂) ^ 2 * A₃ =
      (B₁ - B₂) ^ 2 + ((3 * W.a₁ : ℤ) : O) * (B₁ - B₂) * (A₁ - A₂) -
        ((9 * W.a₂ : ℤ) : O) * (A₁ - A₂) ^ 2 - ((3 : ℤ) : O) * (A₁ - A₂) ^ 2 * (A₁ + A₂) := by
    apply Subtype.ext
    change ((3 : ℤ) : L) * (3 * x₁ - 3 * x₂) ^ 2 * (3 * x₃) =
      (9 * y₁ - 9 * y₂) ^ 2 + ((3 * W.a₁ : ℤ) : L) * (9 * y₁ - 9 * y₂) * (3 * x₁ - 3 * x₂) -
        ((9 * W.a₂ : ℤ) : L) * (3 * x₁ - 3 * x₂) ^ 2 -
        ((3 : ℤ) : L) * (3 * x₁ - 3 * x₂) ^ 2 * (3 * x₁ + 3 * x₂)
    rw [hx₃_def, hℓL]
    push_cast
    field_simp [hsub_ne]
    ring
  have hO_y₃ : (A₁ - A₂) * B₃ =
      -(A₁ - A₂) * B₁ - (B₁ - B₂) * (A₃ - A₁) -
        ((3 * W.a₁ : ℤ) : O) * (A₁ - A₂) * A₃ - ((9 * W.a₃ : ℤ) : O) * (A₁ - A₂) := by
    apply Subtype.ext
    change (3 * x₁ - 3 * x₂) * (9 * y₃) =
      -(3 * x₁ - 3 * x₂) * (9 * y₁) - (9 * y₁ - 9 * y₂) * (3 * x₃ - 3 * x₁) -
        ((3 * W.a₁ : ℤ) : L) * (3 * x₁ - 3 * x₂) * (3 * x₃) -
        ((9 * W.a₃ : ℤ) : L) * (3 * x₁ - 3 * x₂)
    rw [hy₃_def, hℓL]
    push_cast
    field_simp [hsub_ne]
    ring
  have hA₁ : mkP A₁ = 3 * rx₁ := by simp [rx₁, A₁, mul_inv_cancel_left₀ h3k]
  have hA₂ : mkP A₂ = 3 * rx₂ := by simp [rx₂, A₂, mul_inv_cancel_left₀ h3k]
  have hA₃ : mkP A₃ = 3 * rx₃ := by simp [rx₃, A₃, mul_inv_cancel_left₀ h3k]
  have hB₁ : mkP B₁ = 9 * ry₁ := by simp [ry₁, B₁, mul_inv_cancel_left₀ h9k]
  have hB₂ : mkP B₂ = 9 * ry₂ := by simp [ry₂, B₂, mul_inv_cancel_left₀ h9k]
  have hB₃ : mkP B₃ = 9 * ry₃ := by simp [ry₃, B₃, mul_inv_cancel_left₀ h9k]
  have hsub_k_ne : rx₁ - rx₂ ≠ 0 := sub_ne_zero.mpr hrx_ne
  have hkx₃ : rx₃ = Ek.toAffine.addX rx₁ rx₂ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) := by
    have hk := congrArg mkP hO_x₃
    simp only [map_sub, map_add, map_mul, map_pow, hmk_int,
      hA₁, hA₂, hA₃, hB₁, hB₂] at hk
    push_cast at hk
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, if_neg hrx_ne]
    simp only [Ek, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, eq_intCast]
    field_simp [hsub_k_ne]
    apply mul_left_cancel₀ h81k
    linear_combination hk
  have hky₃ : ry₃ = Ek.toAffine.addY rx₁ rx₂ ry₁ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) := by
    have hk := congrArg mkP hO_y₃
    simp only [map_sub, map_add, map_mul, map_neg, hmk_int,
      hA₁, hA₂, hA₃, hB₁, hB₂, hB₃] at hk
    push_cast at hk
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ← hkx₃, WeierstrassCurve.Affine.slope, if_neg hrx_ne]
    simp only [Ek, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, eq_intCast]
    field_simp [hsub_k_ne]
    apply mul_left_cancel₀ h27k
    linear_combination hk
  exact ⟨hkx₃, hky₃⟩

private lemma good_reduction_core
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (eL : (Fin 2 → ZMod 3) → (W.baseChange L).toAffine.Point)
    (heL_inj : Function.Injective eL)
    (heL_add : ∀ u v, eL (u + v) = eL u + eL v)
    (heL_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, eL v = Q)
    (hact : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      eL ((ρbar σ).1.mulVec v) = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v))
    (hfix_gen : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ v : Fin 2 → ZMod 3, WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = eL v) → τ = 1)
    (rxL : Fin 4 → L)
    (hrxL_eq : ∀ i : Fin 4, ∃ y h, eL (lineRep i) = .some (rxL i) y h)
    (hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0)
    (hΨ₃L_prod : (W.baseChange L).Ψ₃ = C (3 : L) * ∏ i : Fin 4, (X - C (rxL i)))
    (hΔL : (W.baseChange L).Δ ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpΔ : ¬ ((p : ℤ) ∣ W.Δ))
    (P : Ideal (integralClosure ℤ L))
    (σ : L ≃ₐ[ℚ] L)
    (hσ_frob : ∀ x : integralClosure ℤ L,
      ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P)
    (k : Type) [Field k] [CharP k p]
    (mkP : integralClosure ℤ L →+* k)
    (hmk_zero : ∀ x : integralClosure ℤ L, x ∈ P → mkP x = 0) :
    (∀ τ : L ≃ₐ[ℚ] L,
      (∀ x : integralClosure ℤ L,
        ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
    ∃ (ι : ZMod p →+* k)
      (e : (Fin 2 → ZMod 3) → ((W.map (Int.castRingHom (ZMod p))).map ι).toAffine.Point),
      Function.Injective e ∧
      (∀ u v, e (u + v) = e u + e v) ∧
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) ∧
      (∀ v x y h, e v = .some x y h →
        ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h') := by
  let O := integralClosure ℤ L
  have : Fact p.Prime := ⟨hp⟩
  let ι : ZMod p →+* k := ZMod.castHom dvd_rfl k
  let Ek : WeierstrassCurve k := (W.map (Int.castRingHom (ZMod p))).map ι
  have hEk_eq : Ek = W.map (Int.castRingHom k) := by
    dsimp [Ek]
    rw [WeierstrassCurve.map_map]
    congr 1
    exact RingHom.eq_intCast' _
  have h3L : (3 : L) ≠ 0 := by norm_num
  have h3k : (3 : k) ≠ 0 := by
    intro h0
    have hdiv : p ∣ 3 := (CharP.cast_eq_zero_iff k p 3).mp (by exact_mod_cast h0)
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
    exact hp3 this
  have h9k : (9 : k) ≠ 0 := by
    have : (9 : k) = (3 : k) * (3 : k) := by norm_num
    rw [this]
    exact mul_ne_zero h3k h3k
  have h27k : (27 : k) ≠ 0 := by
    have : (27 : k) = (3 : k) * (9 : k) := by norm_num
    rw [this]
    exact mul_ne_zero h3k h9k
  have h81k : (81 : k) ≠ 0 := by
    have : (81 : k) = (9 : k) * (9 : k) := by norm_num
    rw [this]
    exact mul_ne_zero h9k h9k
  have hΔk : Ek.Δ ≠ 0 := by
    rw [hEk_eq, WeierstrassCurve.map_Δ]
    intro h0
    have h0' : (W.Δ : k) = 0 := h0
    have hdiv : (p : ℤ) ∣ W.Δ := (CharP.intCast_eq_zero_iff k p W.Δ).mp h0'
    exact hpΔ hdiv
  have hmk_int : ∀ z : ℤ, mkP (z : O) = (z : k) := fun z => map_intCast mkP z
  have hmk_eq_of_sub : ∀ a b : O, a - b ∈ P → mkP a = mkP b := by
    intro a b hab
    have h0 : mkP (a - b) = 0 := hmk_zero (a - b) hab
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hred_pt : ∀ (x y : L) (hns : (W.baseChange L).toAffine.Nonsingular x y)
      (hx : (W.baseChange L).Ψ₃.eval x = 0),
      let rx : k := (3 : k)⁻¹ * mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩
      let ry : k := (9 : k)⁻¹ * mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩
      Ek.toAffine.Nonsingular rx ry ∧ Ek.Ψ₃.eval rx = 0 := by
    intro x y hns hx rx ry
    have hrx_mul : (3 : k) * rx = mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ := by
      simp [rx, mul_inv_cancel_left₀ h3k]
    have hry_mul : (9 : k) * ry = mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ := by
      simp [ry, mul_inv_cancel_left₀ h9k]
    have hpsi_k : Ek.Ψ₃.eval rx = 0 := by
      have hO : (⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ : O) ^ 4 +
          (W.b₂ : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 3 +
          ((9 * W.b₄ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 2 +
          ((27 * W.b₆ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ +
          ((27 * W.b₈ : ℤ) : O) = 0 := by
        apply Subtype.ext
        rw [WeierstrassCurve.Ψ₃] at hx
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at hx
        change (3 * x) ^ 4 + (W.b₂ : L) * (3 * x) ^ 3 + ((9 * W.b₄ : ℤ) : L) * (3 * x) ^ 2 +
            ((27 * W.b₆ : ℤ) : L) * (3 * x) + ((27 * W.b₈ : ℤ) : L) = 0
        push_cast
        linear_combination 27 * hx
      have hk0 := congrArg mkP hO
      simp only [map_add, map_mul, map_pow, map_zero, hmk_int, ← hrx_mul] at hk0
      push_cast at hk0
      have h27 : (27 : k) * Ek.Ψ₃.eval rx = 0 := by
        rw [hEk_eq, WeierstrassCurve.Ψ₃]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
          WeierstrassCurve.map_b₈, eq_intCast]
        linear_combination hk0
      exact (mul_eq_zero.mp h27).resolve_left h27k
    have heq_k : Ek.toAffine.Equation rx ry := by
      have hO : (⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ : O) ^ 2 +
          ((3 * W.a₁ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ *
            ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ +
          ((9 * W.a₃ : ℤ) : O) * ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ -
          (((3 : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 3 +
            ((9 * W.a₂ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 2 +
            ((27 * W.a₄ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ +
            ((81 * W.a₆ : ℤ) : O)) = 0 := by
        apply Subtype.ext
        have heqL := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          eq_intCast] at heqL
        change (9 * y) ^ 2 + ((3 * W.a₁ : ℤ) : L) * (3 * x) * (9 * y) +
            ((9 * W.a₃ : ℤ) : L) * (9 * y) -
            (((3 : ℤ) : L) * (3 * x) ^ 3 + ((9 * W.a₂ : ℤ) : L) * (3 * x) ^ 2 +
              ((27 * W.a₄ : ℤ) : L) * (3 * x) + ((81 * W.a₆ : ℤ) : L)) = 0
        push_cast
        linear_combination 81 * heqL
      have hk0 := congrArg mkP hO
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, hmk_int,
        ← hrx_mul, ← hry_mul] at hk0
      push_cast at hk0
      rw [hEk_eq, WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
      have hsub : (81 : k) * (ry ^ 2 + (W.a₁ : k) * rx * ry + (W.a₃ : k) * ry -
          (rx ^ 3 + (W.a₂ : k) * rx ^ 2 + (W.a₄ : k) * rx + (W.a₆ : k))) = 0 := by
        linear_combination hk0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h81k)
    exact ⟨(Ek.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔk).mp heq_k, hpsi_k⟩
  let redPt (Q : (W.baseChange L).toAffine.Point) (hQ : (3 : ℕ) • Q = 0) : Ek.toAffine.Point :=
    match Q, hQ with
    | 0, _ => 0
    | .some x y hns, hQ =>
      let hx := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ
      .some ((3 : k)⁻¹ * mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩)
        ((9 : k)⁻¹ * mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩)
        (hred_pt x y hns hx).1
  have hred_zero : ∀ h, redPt 0 h = 0 := fun _ => rfl
  have hred_congr : ∀ {Q₁ Q₂ : (W.baseChange L).toAffine.Point} (h₁ : (3 : ℕ) • Q₁ = 0)
      (h₂ : (3 : ℕ) • Q₂ = 0), Q₁ = Q₂ → redPt Q₁ h₁ = redPt Q₂ h₂ := by
    rintro Q _ h₁ h₂ rfl; rfl
  have hred_3 : ∀ Q hQ, (3 : ℕ) • redPt Q hQ = 0 := by
    intro Q hQ
    rcases Q with _ | ⟨x, y, hns⟩
    · exact (congrArg ((3 : ℕ) • ·) (hred_zero hQ)).trans (smul_zero _)
    · exact (three_smul_some_eq_zero_iff Ek hΔk _).mpr
        (hred_pt x y hns ((three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ)).2
  have hred_neg : ∀ Q hQ, redPt (-Q) (by rw [smul_neg, hQ, neg_zero]) = -(redPt Q hQ) := by
    intro Q hQ
    rcases Q with _ | ⟨x, y, hns⟩
    · have h0 : -(WeierstrassCurve.Affine.Point.zero : (W.baseChange L).toAffine.Point) = 0 := neg_zero
      exact (hred_congr (by rw [smul_neg, hQ, neg_zero]) hQ h0).trans (by rw [hred_zero hQ, neg_zero])
    · simp only [WeierstrassCurve.Affine.Point.neg_some, redPt,
        WeierstrassCurve.Affine.Point.some.injEq, true_and]
      have hx := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ
      have hnegO : (⟨9 * (W.baseChange L).toAffine.negY x y,
            isIntegral_nine_mul_y W hx ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hns).1⟩ : O) =
          -⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ -
            ((3 * W.a₁ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ -
            ((9 * W.a₃ : ℤ) : O) := by
        apply Subtype.ext
        change 9 * (W.baseChange L).toAffine.negY x y =
          -(9 * y) - ((3 * W.a₁ : ℤ) : L) * (3 * x) - ((9 * W.a₃ : ℤ) : L)
        rw [WeierstrassCurve.Affine.negY]
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
          eq_intCast]
        push_cast
        ring
      have hk := congrArg mkP hnegO
      simp only [map_sub, map_neg, map_mul, hmk_int] at hk
      push_cast at hk
      rw [hk, hEk_eq, WeierstrassCurve.Affine.negY]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, eq_intCast]
      field_simp [h3k, h9k]
      ring
  let rxK : Fin 4 → k := fun i =>
    (3 : k)⁻¹ * mkP ⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩
  have hEk_Ψ₃_and_inj := red_Ψ₃_prod_and_inj W L rxL hrxL_root hΨ₃L_prod k mkP h3k (hEk_eq ▸ hΔk)
  have hEk_Ψ₃_prod : Ek.Ψ₃ = C (3 : k) * ∏ i : Fin 4, (X - C (rxK i)) := by
    rw [hEk_eq]; exact hEk_Ψ₃_and_inj.1
  have hrxK_inj : Function.Injective rxK := hEk_Ψ₃_and_inj.2
  have hred_x_ne : ∀ {x₁ y₁ x₂ y₂ : L}
      (h₁ : (W.baseChange L).toAffine.Nonsingular x₁ y₁)
      (h₂ : (W.baseChange L).toAffine.Nonsingular x₂ y₂)
      (hx₁ : (W.baseChange L).Ψ₃.eval x₁ = 0)
      (hx₂ : (W.baseChange L).Ψ₃.eval x₂ = 0),
      x₁ ≠ x₂ →
      (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩ ≠
        (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩ := by
    intro x₁ y₁ x₂ y₂ _ _ hx₁ hx₂ hne
    have hmem_rx : ∀ x : L, (W.baseChange L).Ψ₃.eval x = 0 → ∃ i : Fin 4, x = rxL i := by
      intro x hx
      rw [hΨ₃L_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hx
      have h0 := (mul_eq_zero.mp hx).resolve_left h3L
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hmem_rx x₁ hx₁
    obtain ⟨j, rfl⟩ := hmem_rx x₂ hx₂
    have hij : i ≠ j := fun h => hne (congrArg rxL h)
    exact fun h => hij (hrxK_inj h)
  have hred_inj : ∀ Q₁ hQ₁ Q₂ hQ₂, redPt Q₁ hQ₁ = redPt Q₂ hQ₂ → Q₁ = Q₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [redPt] at hEq
    · simp [redPt] at hEq
    · have hx₁ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₁).mp hQ₁
      have hx₂ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₂).mp hQ₂
      have hrx_eq : (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩ =
          (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩ :=
        (WeierstrassCurve.Affine.Point.some.inj hEq).1
      have hx_eq : x₁ = x₂ := by
        by_contra hne
        exact hred_x_ne h₁ h₂ hx₁ hx₂ hne hrx_eq
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx_eq with hsame | hneg
      · exact hsame
      · exfalso
        have hred_eq_neg : redPt (.some x₁ y₁ h₁) hQ₁ = -(redPt (.some x₁ y₁ h₁) hQ₁) := by
          calc redPt (.some x₁ y₁ h₁) hQ₁
              = redPt (-(.some x₂ y₂ h₂)) (by rw [smul_neg, hQ₂, neg_zero]) :=
                hred_congr hQ₁ (by rw [smul_neg, hQ₂, neg_zero]) hneg
            _ = -(redPt (.some x₂ y₂ h₂) hQ₂) := hred_neg (.some x₂ y₂ h₂) hQ₂
            _ = -(redPt (.some x₁ y₁ h₁) hQ₁) := by rw [hEq]
        have h2zero : redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁ = 0 :=
          add_eq_zero_iff_eq_neg.mpr hred_eq_neg
        have h3zero := hred_3 (.some x₁ y₁ h₁) hQ₁
        have hzero : redPt (.some x₁ y₁ h₁) hQ₁ = 0 := by
          have : (3 : ℕ) • redPt (.some x₁ y₁ h₁) hQ₁ =
              (redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁) +
                redPt (.some x₁ y₁ h₁) hQ₁ := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
          rw [this, h2zero, zero_add] at h3zero
          exact h3zero
        simp [redPt] at hzero
  have hred_add : ∀ Q₁ hQ₁ Q₂ hQ₂,
      redPt (Q₁ + Q₂) (by rw [smul_add, hQ₁, hQ₂, add_zero]) = redPt Q₁ hQ₁ + redPt Q₂ hQ₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂
    rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩
    · exact (hred_congr (by rw [smul_add, smul_zero, hQ₂, add_zero]) hQ₂ (zero_add Q₂)).trans
        (by rw [hred_zero hQ₁, zero_add])
    rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
    · exact (hred_congr (by rw [smul_add, hQ₁, smul_zero, add_zero]) hQ₁ (add_zero _)).trans
        (by rw [hred_zero hQ₂, add_zero])
    by_cases hneg : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
    · have hsum0 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 := by
        rw [hneg, neg_add_cancel]
      have hlhs : redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) (by rw [smul_add, hQ₁, hQ₂, add_zero]) = 0 :=
        (hred_congr (by rw [smul_add, hQ₁, hQ₂, add_zero]) (smul_zero 3) hsum0).trans
          (hred_zero (smul_zero 3))
      rw [hlhs]
      have hr : redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) hQ₁ =
          -(redPt (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hQ₂) :=
        (hred_congr hQ₁ (by rw [smul_neg, hQ₂, neg_zero]) hneg).trans
          (hred_neg (.some x₂ y₂ h₂) hQ₂)
      rw [hr, neg_add_cancel]
    by_cases hsame : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
    · have hP2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
          -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by
        have : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
            (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
        rw [this] at hQ₁
        exact eq_neg_of_add_eq_zero_left hQ₁
      have hR2 : redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁ =
          -(redPt (.some x₁ y₁ h₁) hQ₁) := by
        have h3R := hred_3 (.some x₁ y₁ h₁) hQ₁
        have : (3 : ℕ) • redPt (.some x₁ y₁ h₁) hQ₁ =
            (redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁) +
              redPt (.some x₁ y₁ h₁) hQ₁ := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
        rw [this] at h3R
        exact eq_neg_of_add_eq_zero_left h3R
      have hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by
        rw [← hsame]; exact hP2
      calc redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) (by rw [smul_add, hQ₁, hQ₂, add_zero])
          = redPt (-(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁))
              (by rw [smul_neg, hQ₁, neg_zero]) :=
            hred_congr (by rw [smul_add, hQ₁, hQ₂, add_zero]) (by rw [smul_neg, hQ₁, neg_zero]) hsum
        _ = -(redPt (.some x₁ y₁ h₁) hQ₁) := hred_neg (.some x₁ y₁ h₁) hQ₁
        _ = redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁ := hR2.symm
        _ = redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₂ y₂ h₂) hQ₂ := by
            rw [hred_congr hQ₁ hQ₂ hsame]
    have hx_ne : x₁ ≠ x₂ := by
      intro hxeq
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hxeq with h | h
      · exact hsame h
      · exact hneg h
    have hx₁ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₁).mp hQ₁
    have hx₂ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₂).mp hQ₂
    have hrx_ne := hred_x_ne h₁ h₂ hx₁ hx₂ hx_ne
    have hsumL := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx_ne
    set ℓL : L := (W.baseChange L).toAffine.slope x₁ x₂ y₁ y₂
    set x₃ : L := (W.baseChange L).toAffine.addX x₁ x₂ ℓL
    set y₃ : L := (W.baseChange L).toAffine.addY x₁ x₂ y₁ ℓL
    set h₃ : (W.baseChange L).toAffine.Nonsingular x₃ y₃ :=
      WeierstrassCurve.Affine.nonsingular_add h₁ h₂ fun hxy => hx_ne hxy.1
    have hQ₃ : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 := by
      rw [← hsumL, smul_add, hQ₁, hQ₂, add_zero]
    have hcoords := red_add_coords_of_X_ne W L k mkP h3k x₁ y₁ x₂ y₂ h₁ h₂ hx₁ hx₂ hx_ne
      (by rw [smul_add, hQ₁, hQ₂, add_zero]) hΔL hrx_ne
    have hkx₃ : (3 : k)⁻¹ * mkP ⟨3 * x₃, isIntegral_three_mul_root_Ψ₃ W
          ((three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₃).mp hQ₃)⟩ =
        Ek.toAffine.addX ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
          ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
          (Ek.toAffine.slope ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
            ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩)) := by
      rw [hEk_eq]; exact hcoords.1
    have hky₃ : (9 : k)⁻¹ * mkP ⟨9 * y₃, isIntegral_nine_mul_y W
          ((three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₃).mp hQ₃) h₃.1⟩ =
        Ek.toAffine.addY ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
          ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
          ((9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩)
          (Ek.toAffine.slope ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
            ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩)) := by
      rw [hEk_eq]; exact hcoords.2
    have hlhs : redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) (by rw [smul_add, hQ₁, hQ₂, add_zero]) =
        redPt (WeierstrassCurve.Affine.Point.some x₃ y₃ h₃) hQ₃ :=
      hred_congr (by rw [smul_add, hQ₁, hQ₂, add_zero]) hQ₃ hsumL
    rw [hlhs]
    have hrhs := WeierstrassCurve.Affine.Point.add_of_X_ne
      (h₁ := (hred_pt x₁ y₁ h₁ hx₁).1) (h₂ := (hred_pt x₂ y₂ h₂ hx₂).1) hrx_ne
    simp only [redPt] at hrhs ⊢
    rw [hrhs, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hkx₃, hky₃⟩
  have hinertia : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ x : O, ∃ y : O, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1 := by
    intro τ hτ
    apply hfix_gen τ
    intro v
    have hQ₁ : (3 : ℕ) • WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = 0 := by
      rw [← map_nsmul, (heL_tor (eL v)).mpr ⟨v, rfl⟩, map_zero]
    have hQ₂ : (3 : ℕ) • eL v = 0 := (heL_tor (eL v)).mpr ⟨v, rfl⟩
    apply hred_inj _ hQ₁ _ hQ₂
    revert hQ₁ hQ₂
    generalize hP : eL v = P₀
    rcases P₀ with _ | ⟨x, y, hns⟩ <;> intro hQ₁ hQ₂
    · exact hred_congr hQ₁ hQ₂ (WeierstrassCurve.Affine.Point.map_zero _)
    · have hns' : (W.baseChange L).toAffine.Nonsingular (τ x) (τ y) :=
        (W.toAffine.baseChange_nonsingular τ.toAlgHom.injective ..).mpr hns
      have hmap_some : WeierstrassCurve.Affine.Point.map τ.toAlgHom
          (WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some (τ x) (τ y) hns' := rfl
      have hQ₁' : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (τ x) (τ y) hns' = 0 := by
        rw [← hmap_some]; exact hQ₁
      rw [hred_congr hQ₁ hQ₁' hmap_some]
      simp only [redPt, WeierstrassCurve.Affine.Point.some.injEq]
      have hx := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ₂
      have hx' := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns').mp hQ₁'
      have hτx_eq : mkP ⟨3 * τ x, isIntegral_three_mul_root_Ψ₃ W hx'⟩ =
          mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ := by
        obtain ⟨y', hy'_val, hy'_mem⟩ := hτ ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩
        have hy'_eq : y' = ⟨3 * τ x, isIntegral_three_mul_root_Ψ₃ W hx'⟩ := by
          apply Subtype.ext
          rw [hy'_val, map_mul, map_ofNat]
        rw [← hy'_eq]
        exact hmk_eq_of_sub _ _ hy'_mem
      have hτy_eq : mkP ⟨9 * τ y, isIntegral_nine_mul_y W hx' hns'.1⟩ =
          mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ := by
        obtain ⟨y', hy'_val, hy'_mem⟩ := hτ ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩
        have hy'_eq : y' = ⟨9 * τ y, isIntegral_nine_mul_y W hx' hns'.1⟩ := by
          apply Subtype.ext
          rw [hy'_val, map_mul, map_ofNat]
        rw [← hy'_eq]
        exact hmk_eq_of_sub _ _ hy'_mem
      exact ⟨congrArg ((3 : k)⁻¹ * ·) hτx_eq, congrArg ((9 : k)⁻¹ * ·) hτy_eq⟩
  let e : (Fin 2 → ZMod 3) → Ek.toAffine.Point :=
    fun v => redPt (eL v) ((heL_tor (eL v)).mpr ⟨v, rfl⟩)
  have he_inj : Function.Injective e := fun u v h => heL_inj (hred_inj _ _ _ _ h)
  have he_add : ∀ u v, e (u + v) = e u + e v := by
    intro u v
    dsimp [e]
    rw [← hred_add]
    congr 1
    exact heL_add u v
  have he_tor : ∀ Q : Ek.toAffine.Point, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q := by
    have hysK_ex : ∀ i : Fin 4, ∃ y : k, Ek.toAffine.Equation (rxK i) y := by
      intro i
      obtain ⟨yi, hi, _hpi⟩ := hrxL_eq i
      exact ⟨(9 : k)⁻¹ * mkP ⟨9 * yi, isIntegral_nine_mul_y W (hrxL_root i) hi.1⟩,
        (hred_pt (rxL i) yi hi (hrxL_root i)).1.1⟩
    let ysK : Fin 4 → k := fun i => (hysK_ex i).choose
    have hysK_eq : ∀ i : Fin 4, Ek.toAffine.Equation (rxK i) (ysK i) :=
      fun i => (hysK_ex i).choose_spec
    have hrxK_root : ∀ i : Fin 4, Ek.Ψ₃.eval (rxK i) = 0 := by
      intro i
      rw [hEk_Ψ₃_prod, Polynomial.eval_mul, Polynomial.eval_prod]
      have : ∏ j : Fin 4, (X - C (rxK j)).eval (rxK i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [this, mul_zero]
    obtain ⟨e', he'_inj, _, he'_tor⟩ :=
      exists_three_torsion_basis Ek h3k hΔk rxK ysK hrxK_inj hrxK_root hysK_eq
    have he_maps_to : ∀ v, ∃ w, e' w = e v := fun v => (he'_tor (e v)).mp (hred_3 _ _)
    let f : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) := fun v => (he_maps_to v).choose
    have hf_spec : ∀ v, e' (f v) = e v := fun v => (he_maps_to v).choose_spec
    have hf_inj : Function.Injective f := fun u v huv =>
      he_inj (by rw [← hf_spec u, ← hf_spec v, huv])
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    intro Q
    rw [he'_tor Q]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := hf_surj w
      exact ⟨v, (hf_spec v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨f v, hf_spec v⟩
  have he_frob : ∀ v x y h, e v = .some x y h →
      ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h' := by
    intro v rx ry h hev
    rcases hP : eL v with _ | ⟨xL, yL, hnsL⟩
    · have h0 : e v = 0 :=
        (hred_congr ((heL_tor (eL v)).mpr ⟨v, rfl⟩) (smul_zero 3) hP).trans (hred_zero (smul_zero 3))
      rw [h0] at hev
      cases hev
    · have hQ : (3 : ℕ) • eL v = 0 := (heL_tor (eL v)).mpr ⟨v, rfl⟩
      have hxL := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsL).mp (hP ▸ hQ)
      rcases hP' : eL ((ρbar σ).1.mulVec v) with _ | ⟨xL', yL', hnsL'⟩
      · have hmap : eL ((ρbar σ).1.mulVec v) =
            WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := hact σ v
        rw [hP, hP', WeierstrassCurve.Affine.Point.map_some] at hmap
        cases hmap
      · have hmap : eL ((ρbar σ).1.mulVec v) =
            WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := hact σ v
        rw [hP, hP', WeierstrassCurve.Affine.Point.map_some] at hmap
        rcases WeierstrassCurve.Affine.Point.some.inj hmap with ⟨rfl, rfl⟩
        have hQ' : (3 : ℕ) • eL ((ρbar σ).1.mulVec v) = 0 :=
          (heL_tor _).mpr ⟨(ρbar σ).1.mulVec v, rfl⟩
        have hxL' := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsL').mp (hP' ▸ hQ')
        have hrx_val : rx = (3 : k)⁻¹ * mkP ⟨3 * xL, isIntegral_three_mul_root_Ψ₃ W hxL⟩ := by
          have h1 : redPt (.some xL yL hnsL) (hP ▸ hQ) = .some rx ry h := by
            simpa [e, hP] using hev
          exact (WeierstrassCurve.Affine.Point.some.inj h1).1.symm
        have hry_val : ry = (9 : k)⁻¹ * mkP ⟨9 * yL, isIntegral_nine_mul_y W hxL hnsL.1⟩ := by
          have h1 : redPt (.some xL yL hnsL) (hP ▸ hQ) = .some rx ry h := by
            simpa [e, hP] using hev
          exact (WeierstrassCurve.Affine.Point.some.inj h1).2.symm
        have h3p : (3 : k) ^ p = (3 : k) := by
          have hz : ZMod.castHom dvd_rfl k (3 : ZMod p) = (3 : k) := map_ofNat _ 3
          rw [← hz, ← map_pow, ZMod.pow_card]
        have h9p : (9 : k) ^ p = (9 : k) := by
          have hz : ZMod.castHom dvd_rfl k (9 : ZMod p) = (9 : k) := map_ofNat _ 9
          rw [← hz, ← map_pow, ZMod.pow_card]
        have hmk_x : mkP ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩ =
            (mkP ⟨3 * xL, isIntegral_three_mul_root_Ψ₃ W hxL⟩) ^ p := by
          obtain ⟨y', hy'_val, hy'_mem⟩ := hσ_frob ⟨3 * xL, isIntegral_three_mul_root_Ψ₃ W hxL⟩
          have hy'_eq : y' = ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩ := by
            apply Subtype.ext
            rw [hy'_val, map_mul, map_ofNat]
          rw [← hy'_eq, ← map_pow]
          exact hmk_eq_of_sub _ _ hy'_mem
        have hmk_y : mkP ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩ =
            (mkP ⟨9 * yL, isIntegral_nine_mul_y W hxL hnsL.1⟩) ^ p := by
          obtain ⟨y', hy'_val, hy'_mem⟩ := hσ_frob ⟨9 * yL, isIntegral_nine_mul_y W hxL hnsL.1⟩
          have hy'_eq : y' = ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩ := by
            apply Subtype.ext
            rw [hy'_val, map_mul, map_ofNat]
          rw [← hy'_eq, ← map_pow]
          exact hmk_eq_of_sub _ _ hy'_mem
        have hrx_pow : (3 : k)⁻¹ * mkP ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩ = rx ^ p := by
          rw [hmk_x, hrx_val, mul_pow, inv_pow, h3p]
        have hry_pow : (9 : k)⁻¹ * mkP ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩ = ry ^ p := by
          rw [hmk_y, hry_val, mul_pow, inv_pow, h9p]
        have hev' : e ((ρbar σ).1.mulVec v) =
            .some ((3 : k)⁻¹ * mkP ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩)
              ((9 : k)⁻¹ * mkP ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩)
              (hred_pt (σ xL) (σ yL) hnsL' hxL').1 := by
          dsimp [e]
          exact (hred_congr hQ' (hP' ▸ hQ') hP').trans rfl
        refine ⟨by rw [← hrx_pow, ← hry_pow]; exact (hred_pt (σ xL) (σ yL) hnsL' hxL').1, ?_⟩
        rw [hev']
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hrx_pow, hry_pow⟩
  exact ⟨hinertia, ι, e, he_inj, he_add, he_tor, he_frob⟩

private lemma good_reduction_at_prime
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (eL : (Fin 2 → ZMod 3) → (W.baseChange L).toAffine.Point)
    (heL_inj : Function.Injective eL)
    (heL_add : ∀ u v, eL (u + v) = eL u + eL v)
    (heL_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, eL v = Q)
    (hact : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      eL ((ρbar σ).1.mulVec v) = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v))
    (hfix_gen : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ v : Fin 2 → ZMod 3, WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = eL v) → τ = 1)
    (rxL : Fin 4 → L)
    (hrxL_eq : ∀ i : Fin 4, ∃ y h, eL (lineRep i) = .some (rxL i) y h)
    (hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0)
    (hΨ₃L_prod : (W.baseChange L).Ψ₃ = C (3 : L) * ∏ i : Fin 4, (X - C (rxL i)))
    (hΔL : (W.baseChange L).Δ ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpΔ : ¬ ((p : ℤ) ∣ W.Δ)) :
    ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
      ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
      (∀ τ : L ≃ₐ[ℚ] L,
        (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
      ∃ σ : L ≃ₐ[ℚ] L,
        (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
        ∃ (k : Type) (_ : Field k) (ι : ZMod p →+* k)
          (e : (Fin 2 → ZMod 3) → ((W.map (Int.castRingHom (ZMod p))).map ι).toAffine.Point),
          Function.Injective e ∧
          (∀ u v, e (u + v) = e u + e v) ∧
          (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) ∧
          (∀ v x y h, e v = .some x y h →
            ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h') := by
  let O := integralClosure ℤ L
  obtain ⟨P, hP_max, _hP_over, hp_mem, σ, hσ_frob⟩ := exists_frobenius_lift L p hp
  have : P.IsMaximal := hP_max
  letI : Field (O ⧸ P) := Ideal.Quotient.field P
  have hchar : CharP (O ⧸ P) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
    change Ideal.Quotient.mk P ((p : ℕ) : O) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using hp_mem
  have : CharP (O ⧸ P) p := hchar
  obtain ⟨hinertia, ι, e, he_inj, he_add, he_tor, he_frob⟩ :=
    good_reduction_core W L ρbar eL heL_inj heL_add heL_tor hact hfix_gen
      rxL hrxL_eq hrxL_root hΨ₃L_prod hΔL p hp hp3 hpΔ P σ hσ_frob
      (O ⧸ P) (Ideal.Quotient.mk P) (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  exact ⟨P, hP_max, hp_mem, hinertia, σ, hσ_frob, O ⧸ P, inferInstance, ι, e,
    he_inj, he_add, he_tor, he_frob⟩

end IntegralityAndReduction


theorem proof_H1 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro W hΔ _hcop hpsi
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  have hΔC : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h3C : (3 : ℂ) ≠ 0 := by norm_num
  have hsepC : (W.baseChange ℂ).Ψ₃.Separable := separable_Ψ₃ (W.baseChange ℂ) h3C hΔC
  have hdegC : (W.baseChange ℂ).Ψ₃.natDegree = 4 := (W.baseChange ℂ).natDegree_Ψ₃ h3C
  have hsplitsC : ((W.baseChange ℂ).Ψ₃).Splits := IsAlgClosed.splits _
  have hcard_rootsC : (W.baseChange ℂ).Ψ₃.roots.card = 4 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplitsC] at hdegC
    exact hdegC
  have hnodupC : (W.baseChange ℂ).Ψ₃.roots.Nodup := Polynomial.nodup_roots hsepC
  let rootsFinsetC : Finset ℂ := (W.baseChange ℂ).Ψ₃.roots.toFinset
  have hrootsFinset_card : rootsFinsetC.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hnodupC, hcard_rootsC]
  let equiv4 : Fin 4 ≃ rootsFinsetC :=
    (Fintype.equivFinOfCardEq (by simp [hrootsFinset_card])).symm
  let xsC : Fin 4 → ℂ := fun i => (equiv4 i).1
  have hxsC_inj : Function.Injective xsC := fun i j h =>
    equiv4.injective (Subtype.ext h)
  have hxsC_root : ∀ i : Fin 4, (W.baseChange ℂ).Ψ₃.eval (xsC i) = 0 := by
    intro i
    have hmem : xsC i ∈ (W.baseChange ℂ).Ψ₃.roots :=
      Multiset.mem_toFinset.mp (equiv4 i).2
    exact (Polynomial.mem_roots ((W.baseChange ℂ).Ψ₃_ne_zero h3C)).mp hmem
  have hysC_ex : ∀ i : Fin 4, ∃ y : ℂ, (W.baseChange ℂ).toAffine.Equation (xsC i) y := by
    intro i
    let q : ℂ[X] := X ^ 2 + C ((W.baseChange ℂ).a₁ * xsC i + (W.baseChange ℂ).a₃) * X -
      C (xsC i ^ 3 + (W.baseChange ℂ).a₂ * xsC i ^ 2 + (W.baseChange ℂ).a₄ * xsC i +
        (W.baseChange ℂ).a₆)
    have hq_deg : q.degree ≠ 0 := by
      have hqd : q.natDegree = 2 := by
        rw [show q = X ^ 2 + (C ((W.baseChange ℂ).a₁ * xsC i + (W.baseChange ℂ).a₃) * X -
            C (xsC i ^ 3 + (W.baseChange ℂ).a₂ * xsC i ^ 2 + (W.baseChange ℂ).a₄ * xsC i +
              (W.baseChange ℂ).a₆)) by ring]
        have hlt : (C ((W.baseChange ℂ).a₁ * xsC i + (W.baseChange ℂ).a₃) * X -
            C (xsC i ^ 3 + (W.baseChange ℂ).a₂ * xsC i ^ 2 + (W.baseChange ℂ).a₄ * xsC i +
              (W.baseChange ℂ).a₆)).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
          compute_degree!
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hqd; norm_num at hqd), hqd]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hq_deg
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [q, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hy
    linear_combination hy
  let ysC : Fin 4 → ℂ := fun i => (hysC_ex i).choose
  have hysC_eq : ∀ i : Fin 4, (W.baseChange ℂ).toAffine.Equation (xsC i) (ysC i) :=
    fun i => (hysC_ex i).choose_spec
  let S : Finset ℂ := (Finset.univ.image xsC) ∪ (Finset.univ.image ysC)
  let K_int : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hS_int : ∀ z ∈ (S : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : IsIntegral ℤ (3 * xsC i) := isIntegral_three_mul_root_Ψ₃ W (hxsC_root i)
      have hq : IsIntegral ℚ (3 * xsC i) := IsIntegral.tower_top (R := ℤ) hi
      have h3inv : IsIntegral ℚ ((3 : ℂ)⁻¹) := by
        simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (3⁻¹ : ℚ)))
      simpa using h3inv.mul hq
    · have hi : IsIntegral ℤ (9 * ysC i) := isIntegral_nine_mul_y W (hxsC_root i) (hysC_eq i)
      have hq : IsIntegral ℚ (9 * ysC i) := IsIntegral.tower_top (R := ℤ) hi
      have h9inv : IsIntegral ℚ ((9 : ℂ)⁻¹) := by
        simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (9⁻¹ : ℚ)))
      simpa using h9inv.mul hq
  have : Finite (S : Set ℂ) := Set.toFinite (S : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K_int :=
    IntermediateField.finiteDimensional_adjoin hS_int
  have hxsC_mem : ∀ i : Fin 4, xsC i ∈ K_int := fun i =>
    IntermediateField.subset_adjoin ℚ (S : Set ℂ)
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem xsC (Finset.mem_univ i))))
  have hysC_mem : ∀ i : Fin 4, ysC i ∈ K_int := fun i =>
    IntermediateField.subset_adjoin ℚ (S : Set ℂ)
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem ysC (Finset.mem_univ i))))
  have hΨ₃C_prod := Ψ₃_eq_three_mul_prod (W.baseChange ℂ) h3C xsC hxsC_inj hxsC_root
  have hring_preserves_K : ∀ (φ : K_int →ₐ[ℚ] ℂ), ∀ z : K_int, φ z ∈ K_int := by
    intro φ
    have hphi_xs : ∀ i : Fin 4, ∃ j : Fin 4, φ ⟨xsC i, hxsC_mem i⟩ = xsC j := by
      intro i
      have h0K : (3 : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 4 +
          (W.b₂ : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 3 +
          (3 : K_int) * (W.b₄ : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 2 +
          (3 : K_int) * (W.b₆ : K_int) * ⟨xsC i, hxsC_mem i⟩ + (W.b₈ : K_int) = 0 := by
        apply Subtype.ext
        have h1 := hxsC_root i
        rw [WeierstrassCurve.Ψ₃] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at h1
        change 3 * xsC i ^ 4 + (W.b₂ : ℂ) * xsC i ^ 3 + 3 * (W.b₄ : ℂ) * xsC i ^ 2 +
          3 * (W.b₆ : ℂ) * xsC i + (W.b₈ : ℂ) = 0
        exact h1
      have hroot_φ : (W.baseChange ℂ).Ψ₃.eval (φ ⟨xsC i, hxsC_mem i⟩) = 0 := by
        have h2 := congrArg φ h0K
        simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] at h2
        rw [WeierstrassCurve.Ψ₃]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast]
        exact h2
      rw [hΨ₃C_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hroot_φ
      have hprod0 := (mul_eq_zero.mp hroot_φ).resolve_left h3C
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      exact ⟨j, by simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hj⟩
    have hgen : ∀ z ∈ (S : Set ℂ), ∃ hz : z ∈ K_int, φ ⟨z, hz⟩ ∈ K_int := by
      intro z hz
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨hxsC_mem i, ?_⟩
        obtain ⟨j, hj⟩ := hphi_xs i
        rw [hj]; exact hxsC_mem j
      · refine ⟨hysC_mem i, ?_⟩
        obtain ⟨j, heq_j⟩ := hphi_xs i
        have hweq_K : (⟨ysC i, hysC_mem i⟩ : K_int) ^ 2 +
            (W.a₁ : K_int) * ⟨xsC i, hxsC_mem i⟩ * ⟨ysC i, hysC_mem i⟩ +
            (W.a₃ : K_int) * ⟨ysC i, hysC_mem i⟩ =
            ⟨xsC i, hxsC_mem i⟩ ^ 3 + (W.a₂ : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 2 +
            (W.a₄ : K_int) * ⟨xsC i, hxsC_mem i⟩ + (W.a₆ : K_int) := by
          apply Subtype.ext
          have h1 := (WeierstrassCurve.Affine.equation_iff (xsC i) (ysC i)).mp (hysC_eq i)
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
            eq_intCast] at h1
          change ysC i ^ 2 + (W.a₁ : ℂ) * xsC i * ysC i + (W.a₃ : ℂ) * ysC i =
            xsC i ^ 3 + (W.a₂ : ℂ) * xsC i ^ 2 + (W.a₄ : ℂ) * xsC i + (W.a₆ : ℂ)
          exact h1
        have hweq_φ := congrArg φ hweq_K
        simp only [map_add, map_mul, map_pow, map_intCast, heq_j] at hweq_φ
        have hweq_j := (WeierstrassCurve.Affine.equation_iff (xsC j) (ysC j)).mp (hysC_eq j)
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          eq_intCast] at hweq_j
        have hfac : (φ ⟨ysC i, hysC_mem i⟩ - ysC j) *
            (φ ⟨ysC i, hysC_mem i⟩ + ysC j + (W.a₁ : ℂ) * xsC j + (W.a₃ : ℂ)) = 0 := by
          linear_combination hweq_φ - hweq_j
        rcases mul_eq_zero.mp hfac with hy1 | hy2
        · rw [sub_eq_zero.mp hy1]
          exact hysC_mem j
        · have hy_neg : φ ⟨ysC i, hysC_mem i⟩ = -(ysC j) - (W.a₁ : ℂ) * xsC j - (W.a₃ : ℂ) := by
            linear_combination hy2
          rw [hy_neg]
          exact K_int.sub_mem (K_int.sub_mem (K_int.neg_mem (hysC_mem j))
            (K_int.mul_mem (K_int.intCast_mem W.a₁) (hxsC_mem j))) (K_int.intCast_mem W.a₃)
    let M : IntermediateField ℚ ℂ :=
      { carrier := {x : ℂ | ∃ hx : x ∈ K_int, φ ⟨x, hx⟩ ∈ K_int}
        mul_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          exact ⟨K_int.mul_mem ha hb, by
            change φ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ K_int
            rw [map_mul]; exact K_int.mul_mem hfa hfb⟩
        one_mem' := ⟨K_int.one_mem, by change φ 1 ∈ K_int; rw [map_one]; exact K_int.one_mem⟩
        add_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          exact ⟨K_int.add_mem ha hb, by
            change φ (⟨a, ha⟩ + ⟨b, hb⟩) ∈ K_int
            rw [map_add]; exact K_int.add_mem hfa hfb⟩
        zero_mem' := ⟨K_int.zero_mem, by change φ 0 ∈ K_int; rw [map_zero]; exact K_int.zero_mem⟩
        inv_mem' := by
          rintro a ⟨ha, hfa⟩
          exact ⟨K_int.inv_mem ha, by
            change φ (⟨a, ha⟩⁻¹) ∈ K_int
            rw [map_inv₀]; exact K_int.inv_mem hfa⟩
        algebraMap_mem' := fun q => ⟨K_int.algebraMap_mem q, by
          change φ (algebraMap ℚ K_int q) ∈ K_int
          rw [φ.commutes q]; exact K_int.algebraMap_mem q⟩ }
    have hK_le : K_int ≤ M := IntermediateField.adjoin_le_iff.mpr hgen
    intro z
    exact (hK_le z.2).2
  have hnorm_K : Normal ℚ K_int := by
    have : FiniteDimensional ℚ K_int := hfin_K
    have : Algebra.IsAlgebraic ℚ K_int := Algebra.IsAlgebraic.of_finite ℚ K_int
    have hnc_norm : Normal ℚ (IntermediateField.normalClosure ℚ K_int ℂ) :=
      (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := K_int) (L := ℂ)
        fun x => IsAlgClosed.splits _).normal
    have hnc_eq : IntermediateField.normalClosure ℚ K_int ℂ = K_int := by
      apply le_antisymm
      · change (⨆ φ : K_int →ₐ[ℚ] ℂ, φ.fieldRange) ≤ K_int
        rw [iSup_le_iff]
        intro φ x hx
        obtain ⟨z, rfl⟩ := hx
        exact hring_preserves_K φ z
      · exact IntermediateField.le_normalClosure K_int
    exact hnc_eq ▸ hnc_norm
  let L : Subfield ℂ := K_int.toSubfield
  have hfin_L : FiniteDimensional ℚ L := hfin_K
  have hnorm_L : Normal ℚ L := hnorm_K
  have hgal_L : IsGalois ℚ L := ⟨⟩
  have : FiniteDimensional ℚ L := hfin_L
  have : Normal ℚ L := hnorm_L
  have : IsGalois ℚ L := hgal_L
  let conjAlg : L →ₐ[ℚ] ℂ :=
    { toFun := fun x => starRingEnd ℂ (x : ℂ)
      map_one' := map_one _
      map_mul' := fun x y => map_mul _ _ _
      map_zero' := map_zero _
      map_add' := fun x y => map_add _ _ _
      commutes' := fun q => by
        change starRingEnd ℂ (q : ℂ) = (q : ℂ)
        simp }
  have hconj_mem : ∀ x : L, starRingEnd ℂ (x : ℂ) ∈ L := fun x =>
    hring_preserves_K conjAlg x
  let c : L ≃ₐ[ℚ] L :=
    { toFun := fun x => ⟨starRingEnd ℂ (x : ℂ), hconj_mem x⟩
      invFun := fun x => ⟨starRingEnd ℂ (x : ℂ), hconj_mem x⟩
      left_inv := fun x => Subtype.ext (Complex.conj_conj (x : ℂ))
      right_inv := fun x => Subtype.ext (Complex.conj_conj (x : ℂ))
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun q => Subtype.ext (by change starRingEnd ℂ (q : ℂ) = (q : ℂ); simp) }
  have hc_conj : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ) := fun _ => rfl
  let xsL : Fin 4 → L := fun i => ⟨xsC i, hxsC_mem i⟩
  let ysL : Fin 4 → L := fun i => ⟨ysC i, hysC_mem i⟩
  have hΔL : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h3L : (3 : L) ≠ 0 := by norm_num
  have hxsL_inj : Function.Injective xsL := fun i j h =>
    hxsC_inj (congrArg (Subtype.val : L → ℂ) h)
  have hxsL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (xsL i) = 0 := by
    intro i
    apply Subtype.ext
    have h1 := hxsC_root i
    rw [WeierstrassCurve.Ψ₃] at h1 ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at h1 ⊢
    change 3 * xsC i ^ 4 + (W.b₂ : ℂ) * xsC i ^ 3 + 3 * (W.b₄ : ℂ) * xsC i ^ 2 +
      3 * (W.b₆ : ℂ) * xsC i + (W.b₈ : ℂ) = 0
    exact h1
  have hysL_eq : ∀ i : Fin 4, (W.baseChange L).toAffine.Equation (xsL i) (ysL i) := by
    intro i
    rw [WeierstrassCurve.Affine.equation_iff]
    apply Subtype.ext
    have h1 := (WeierstrassCurve.Affine.equation_iff (xsC i) (ysC i)).mp (hysC_eq i)
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      eq_intCast] at h1 ⊢
    change ysC i ^ 2 + (W.a₁ : ℂ) * xsC i * ysC i + (W.a₃ : ℂ) * ysC i =
      xsC i ^ 3 + (W.a₂ : ℂ) * xsC i ^ 2 + (W.a₄ : ℂ) * xsC i + (W.a₆ : ℂ)
    exact h1
  obtain ⟨eL, heL_inj, heL_add, heL_tor⟩ :=
    exists_three_torsion_basis (W.baseChange L) h3L hΔL xsL ysL hxsL_inj hxsL_root hysL_eq
  have heL_zero : eL 0 = 0 := by
    have := heL_add 0 0
    rw [add_zero] at this
    exact add_left_cancel (a := eL 0) (by rw [add_zero]; exact this.symm)
  have heL_neg : ∀ v, eL (-v) = -(eL v) := by
    intro v
    have h0 : eL (-v) + eL v = 0 := by rw [← heL_add, neg_add_cancel, heL_zero]
    exact eq_neg_of_add_eq_zero_left h0
  have hval1 : (1 : ZMod 3).val = 1 := rfl
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  have heL_smul : ∀ (a : ZMod 3) (v : Fin 2 → ZMod 3), eL (a • v) = a.val • eL v := by
    intro a v
    have hz3 : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases hz3 with rfl | rfl | rfl
    · simp [heL_zero]
    · simp [hval1]
    · change eL ((1 + 1 : ZMod 3) • v) = (2 : ZMod 3).val • eL v
      rw [hval2, add_smul, one_smul, heL_add, two_nsmul]
  have hact_tor : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      ∃ w : Fin 2 → ZMod 3, eL w = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := by
    intro σ v
    rw [← heL_tor]
    rw [← map_nsmul, (heL_tor (eL v)).mpr ⟨v, rfl⟩, map_zero]
  let actMat (σ : L ≃ₐ[ℚ] L) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j =>
      if j = 0 then (hact_tor σ ![1, 0]).choose i else (hact_tor σ ![0, 1]).choose i
  have hactMat_spec : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      eL ((actMat σ).mulVec v) = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := by
    intro σ v
    have hv_decomp : v = (v 0) • ![1, 0] + (v 1) • ![0, 1] := by
      ext i; fin_cases i <;> simp
    have hmul_decomp : (actMat σ).mulVec v =
        (v 0) • (hact_tor σ ![1, 0]).choose + (v 1) • (hact_tor σ ![0, 1]).choose := by
      ext i
      simp [actMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hmul_decomp, heL_add, heL_smul, heL_smul,
      (hact_tor σ ![1, 0]).choose_spec, (hact_tor σ ![0, 1]).choose_spec]
    conv_rhs => rw [hv_decomp, heL_add, heL_smul, heL_smul, map_add, map_nsmul, map_nsmul]
  have hactMat_one : actMat 1 = 1 := by
    apply Matrix.ext
    intro i j
    have hv : ∀ v : Fin 2 → ZMod 3, (actMat 1).mulVec v = v := by
      intro v
      apply heL_inj
      rw [hactMat_spec 1 v]
      exact WeierstrassCurve.Affine.Point.map_id (eL v)
    fin_cases j <;> fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![1, 0]) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![1, 0]) 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![0, 1]) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![0, 1]) 1
  have hactMat_mul : ∀ σ τ : L ≃ₐ[ℚ] L, actMat (σ * τ) = actMat σ * actMat τ := by
    intro σ τ
    have hv : ∀ v : Fin 2 → ZMod 3, (actMat (σ * τ)).mulVec v = (actMat σ * actMat τ).mulVec v := by
      intro v
      apply heL_inj
      rw [hactMat_spec (σ * τ) v, ← Matrix.mulVec_mulVec, hactMat_spec σ, hactMat_spec τ]
      exact (WeierstrassCurve.Affine.Point.map_map τ.toAlgHom σ.toAlgHom (eL v)).symm
    apply Matrix.ext
    intro i j
    fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![1, 0]) i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![0, 1]) i
  let ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    { toFun := fun σ =>
        { val := actMat σ
          inv := actMat σ⁻¹
          val_inv := by rw [← hactMat_mul, mul_inv_cancel, hactMat_one]
          inv_val := by rw [← hactMat_mul, inv_mul_cancel, hactMat_one] }
      map_one' := Units.ext hactMat_one
      map_mul' := fun σ τ => Units.ext (hactMat_mul σ τ) }
  have hline_some : ∀ i : Fin 4, ∃ x y h, eL (lineRep i) = .some x y h := by
    intro i
    rcases hq : eL (lineRep i) with _ | ⟨x, y, h⟩
    · exact absurd (heL_inj (hq.trans heL_zero.symm)) (lineRep_ne_zero i)
    · exact ⟨x, y, h, rfl⟩
  let rxL : Fin 4 → L := fun i => (hline_some i).choose
  have hrxL_eq : ∀ i : Fin 4, ∃ y h, eL (lineRep i) = .some (rxL i) y h :=
    fun i => (hline_some i).choose_spec
  have hrxL_inj : Function.Injective rxL := by
    intro i j hij
    by_contra hne
    obtain ⟨yi, hi, hpi⟩ := hrxL_eq i
    obtain ⟨yj, hj, hpj⟩ := hrxL_eq j
    have hX := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hi) (h₂ := hj)).mp hij
    rw [← hpi, ← hpj] at hX
    rcases hX with hsame | hneg
    · exact (lineRep_independent i j hne).1 (heL_inj hsame)
    · rw [← heL_neg] at hneg
      exact (lineRep_independent i j hne).2 (heL_inj hneg)
  have hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0 := by
    intro i
    obtain ⟨yi, hi, hpi⟩ := hrxL_eq i
    have h3i : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (rxL i) yi hi = 0 := by
      rw [← hpi]
      exact (heL_tor (eL (lineRep i))).mpr ⟨lineRep i, rfl⟩
    exact (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hi).mp h3i
  have hΨ₃L_prod := Ψ₃_eq_three_mul_prod (W.baseChange L) h3L rxL hrxL_inj hrxL_root
  have hvand_sq := vand4_sq_eq_neg_three_mul_Δ_sq (W.baseChange L) h3L rxL hΨ₃L_prod
  let δL : L := (9 * vand4 rxL) / (W.baseChange L).Δ
  have hδL_sq : δL ^ 2 = -3 := by
    simp only [δL]
    field_simp [hΔL]
    linear_combination 3 * hvand_sq
  have hδC_sq : ((δL : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) *
      ((δL : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) = 0 := by
    have h1 : (δL : ℂ) ^ 2 = -3 := by
      have hsub := congrArg (Subtype.val : L → ℂ) hδL_sq
      push_cast at hsub
      exact hsub
    have h2 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
      rw [mul_pow, Complex.I_sq]
      have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      rw [hsq]
      ring
    linear_combination h1 - h2
  have hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L := by
    rcases mul_eq_zero.mp hδC_sq with hpos | hneg
    · have : Complex.I * (Real.sqrt 3 : ℂ) = (δL : ℂ) := (sub_eq_zero.mp hpos).symm
      rw [this]; exact δL.2
    · have : Complex.I * (Real.sqrt 3 : ℂ) = (-δL : L) := by
        push_cast; linear_combination hneg
      rw [this]; exact (-δL).2
  have hδL_act : ∀ σ : L ≃ₐ[ℚ] L,
      σ δL = (if Matrix.det (ρbar σ).1 = 1 then (1 : L) else -1) * δL := by
    intro σ
    have hdet : (ρbar σ).1.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (ρbar σ).1).mp (ρbar σ).isUnit).ne_zero
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (linePerm (ρbar σ).1)
        ⟨linePerm_injective (ρbar σ).1 hdet,
          Finite.injective_iff_surjective.mp (linePerm_injective (ρbar σ).1 hdet)⟩
    have hrx_perm : ∀ i : Fin 4, σ (rxL i) = rxL (π i) := by
      intro i
      obtain ⟨yi, hi, hpi⟩ := hrxL_eq i
      obtain ⟨yj, hj, hpj⟩ := hrxL_eq (π i)
      have hmap := hactMat_spec σ (lineRep i)
      rw [hpi, WeierstrassCurve.Affine.Point.map_some] at hmap
      rcases linePerm_spec (ρbar σ).1 hdet i with hpos | hneg
      · change eL ((ρbar σ).1.mulVec (lineRep i)) = _ at hmap
        rw [hpos, show linePerm (ρbar σ).1 i = π i from rfl, hpj] at hmap
        exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
      · change eL ((ρbar σ).1.mulVec (lineRep i)) = _ at hmap
        rw [hneg, show linePerm (ρbar σ).1 i = π i from rfl, heL_neg, hpj,
          WeierstrassCurve.Affine.Point.neg_some] at hmap
        exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
    have hvand_map : σ (vand4 rxL) = vand4 (rxL ∘ π) := by
      simp only [vand4, map_mul, map_sub, Function.comp_apply, hrx_perm]
    have hΔ_fix : σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      simp
    have hsign := sign_linePerm (ρbar σ)
    have hvand_sign : vand4 (rxL ∘ π) =
        (if Matrix.det (ρbar σ).1 = 1 then (1 : L) else -1) * vand4 rxL := by
      rw [vand4_comp_perm, hsign]
      split_ifs <;> simp
    simp only [δL, map_div₀, map_mul, map_ofNat, hvand_map, hΔ_fix, hvand_sign]
    ring
  have hs3_act : ∀ σ : L ≃ₐ[ℚ] L,
      (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
        (if Matrix.det (ρbar σ).1 = 1 then (1 : ℂ) else -1) *
          (Complex.I * (Real.sqrt 3 : ℂ)) := by
    intro σ
    rcases mul_eq_zero.mp hδC_sq with hpos | hneg
    · have heq : (⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : L) = δL :=
        Subtype.ext (sub_eq_zero.mp hpos).symm
      rw [heq, hδL_act σ]
      have hval : (δL : ℂ) = Complex.I * (Real.sqrt 3 : ℂ) := sub_eq_zero.mp hpos
      split_ifs <;> simp [hval]
    · have heq : (⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : L) = -δL :=
        Subtype.ext (by push_cast; linear_combination hneg)
      rw [heq, map_neg, hδL_act σ]
      have hval : -(δL : ℂ) = Complex.I * (Real.sqrt 3 : ℂ) := by linear_combination -hneg
      split_ifs
      · simp [hval]
      · simp [← hval]
  have hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ZMod 3, (ρbar σ).1.mulVec v ≠ a • v := by
    intro v hv0
    by_contra hred
    push_neg at hred
    rcases hP : eL v with _ | ⟨x, y, hns⟩
    · exact hv0 (heL_inj (hP.trans heL_zero.symm))
    · have hfix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x := by
        intro σ
        obtain ⟨a, ha⟩ := hred σ
        have hmap := hactMat_spec σ v
        change eL ((ρbar σ).1.mulVec v) = _ at hmap
        rw [ha, heL_smul, hP, WeierstrassCurve.Affine.Point.map_some] at hmap
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0] at hmap
          simp at hmap
        have ha12 : a = 1 ∨ a = 2 := by
          have hz3 : ∀ b : ZMod 3, b ≠ 0 → b = 1 ∨ b = 2 := by decide
          exact hz3 a ha0
        rcases ha12 with rfl | rfl
        · simp only [ZMod.val_one, one_nsmul] at hmap
          exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
        · have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
              -(WeierstrassCurve.Affine.Point.some x y hns) := by
            have h3P : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns = 0 := by
              rw [← hP]; exact (heL_tor (eL v)).mpr ⟨v, rfl⟩
            have : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns +
                WeierstrassCurve.Affine.Point.some x y hns = 0 := by
              rw [show (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns +
                  WeierstrassCurve.Affine.Point.some x y hns =
                  (2 + 1) • WeierstrassCurve.Affine.Point.some x y hns by
                rw [add_nsmul, one_nsmul]]
              exact h3P
            exact eq_neg_of_add_eq_zero_left this
          simp only [hval2, h2P, WeierstrassCurve.Affine.Point.neg_some] at hmap
          exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
      have hx_mem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) :=
        fun σ => hfix σ.1
      rw [IsGalois.fixedField_top] at hx_mem
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx_mem
      have hrootL : (W.baseChange L).Ψ₃.eval x = 0 :=
        (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp
          (by rw [← hP]; exact (heL_tor (eL v)).mpr ⟨v, rfl⟩)
      have hrootQ : ((W.baseChange ℚ).Ψ₃).eval q = 0 := by
        apply (algebraMap ℚ L).injective
        rw [map_zero]
        rw [← hq] at hrootL
        rw [WeierstrassCurve.Ψ₃] at hrootL ⊢
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at hrootL ⊢
        simpa [map_add, map_mul, map_pow, map_ofNat, map_intCast] using hrootL
      exact hpsi q hrootQ
  have hfix_gen : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ v : Fin 2 → ZMod 3, WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = eL v) → τ = 1 := by
    intro τ hfix_pt
    have hfix_S : ∀ z ∈ (S : Set ℂ), ∀ hz : z ∈ L, τ ⟨z, hz⟩ = ⟨z, hz⟩ := by
      intro z hz hzL
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hnsi := ((W.baseChange L).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp (hysL_eq i)
        have h3i : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (xsL i) (ysL i) hnsi = 0 :=
          (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsi).mpr (hxsL_root i)
        obtain ⟨v, hv⟩ := (heL_tor _).mp h3i
        have hf := hfix_pt v
        rw [hv, WeierstrassCurve.Affine.Point.map_some] at hf
        exact (WeierstrassCurve.Affine.Point.some.inj hf).1
      · have hnsi := ((W.baseChange L).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp (hysL_eq i)
        have h3i : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (xsL i) (ysL i) hnsi = 0 :=
          (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsi).mpr (hxsL_root i)
        obtain ⟨v, hv⟩ := (heL_tor _).mp h3i
        have hf := hfix_pt v
        rw [hv, WeierstrassCurve.Affine.Point.map_some] at hf
        exact (WeierstrassCurve.Affine.Point.some.inj hf).2
    let eqSub : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ L, τ ⟨z, hz⟩ = ⟨z, hz⟩}
        mul_mem' := by
          rintro a b ⟨ha, hta⟩ ⟨hb, htb⟩
          exact ⟨L.mul_mem ha hb, by
            have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
            rw [this, map_mul, hta, htb]⟩
        one_mem' := ⟨L.one_mem, map_one τ⟩
        add_mem' := by
          rintro a b ⟨ha, hta⟩ ⟨hb, htb⟩
          exact ⟨L.add_mem ha hb, by
            have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
            rw [this, map_add, hta, htb]⟩
        zero_mem' := ⟨L.zero_mem, map_zero τ⟩
        inv_mem' := by
          rintro a ⟨ha, hta⟩
          exact ⟨L.inv_mem ha, by
            have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = ⟨a, ha⟩⁻¹ := rfl
            rw [this, map_inv₀, hta]⟩
        algebraMap_mem' := fun q => ⟨K_int.algebraMap_mem q, τ.commutes q⟩ }
    have hK_le : K_int ≤ eqSub :=
      IntermediateField.adjoin_le_iff.mpr fun z hz =>
        ⟨IntermediateField.subset_adjoin ℚ (S : Set ℂ) hz, hfix_S z hz _⟩
    ext x
    exact congrArg (Subtype.val : L → ℂ) (hK_le x.2).2
  refine ⟨L, hfin_L, hgal_L, c, ρbar, hc_conj, ⟨hs3, hs3_act⟩, hirred, ?_⟩
  intro p hp hp3N
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hp3N (dvd_mul_right 3 N)
  have hpN : ¬ (p ∣ N) := fun h => hp3N (dvd_mul_of_dvd_right h 3)
  have hpΔ : ¬ ((p : ℤ) ∣ W.Δ) := mt (prime_dvd_rad_iff hΔ hp).mpr hpN
  exact good_reduction_at_prime W L ρbar eL heL_inj heL_add heL_tor hactMat_spec hfix_gen
    rxL hrxL_eq hrxL_root hΨ₃L_prod hΔL p hp hp3 hpΔ


end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.proof_H1
