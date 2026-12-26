import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
Proof of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4`:
surjectivity of multiplication by 5 on `E(Qbar)` for every rational elliptic curve `E`, proved
elementarily from the 5-division polynomials `Phi_5` and `Psi_5` over an algebraically closed field
of characteristic 0.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

private lemma coeff_mul_top {K : Type*} [Field K] {p q : K[X]} {d₁ d₂ : ℕ} {c₁ c₂ : K}
    (hp_le : p.natDegree ≤ d₁) (hq_le : q.natDegree ≤ d₂)
    (hp_c : p.coeff d₁ = c₁) (hq_c : q.coeff d₂ = c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (p * q).coeff (d₁ + d₂) = c₁ * c₂ := by
  have hd₁ : p.natDegree = d₁ := natDegree_eq_of_le_of_coeff_ne_zero hp_le (hp_c ▸ hc₁)
  have hd₂ : q.natDegree = d₂ := natDegree_eq_of_le_of_coeff_ne_zero hq_le (hq_c ▸ hc₂)
  have hp0 : p ≠ 0 := fun h => hc₁ (by rw [← hp_c, h, coeff_zero])
  have hq0 : q ≠ 0 := fun h => hc₂ (by rw [← hq_c, h, coeff_zero])
  have hdm : (p * q).natDegree = d₁ + d₂ := by rw [natDegree_mul hp0 hq0, hd₁, hd₂]
  calc (p * q).coeff (d₁ + d₂) = (p * q).leadingCoeff := by rw [leadingCoeff, hdm]
    _ = p.leadingCoeff * q.leadingCoeff := leadingCoeff_mul p q
    _ = c₁ * c₂ := by rw [leadingCoeff, leadingCoeff, hd₁, hd₂, hp_c, hq_c]

private lemma coeff_pow_top {K : Type*} [Field K] {p : K[X]} {d n : ℕ} {c : K}
    (hp_le : p.natDegree ≤ d) (hp_c : p.coeff d = c) (hc : c ≠ 0) :
    (p ^ n).coeff (n * d) = c ^ n := by
  have hd : p.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hp_le (hp_c ▸ hc)
  have hdp : (p ^ n).natDegree = n * d := by rw [natDegree_pow, hd]
  calc (p ^ n).coeff (n * d) = (p ^ n).leadingCoeff := by rw [leadingCoeff, hdp]
    _ = p.leadingCoeff ^ n := leadingCoeff_pow p n
    _ = c ^ n := by rw [leadingCoeff, hd, hp_c]

def shortW {K : Type*} [Field K] (A B : K) : WeierstrassCurve.Affine K :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

lemma short_weierstrass_surj_five {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (A B : K) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Function.Surjective (fun Q : (shortW A B).Point => (5 : ℕ) • Q) := by
  let W : WeierstrassCurve.Affine K := shortW A B
  intro P
  cases P with
  | zero => exact ⟨0, nsmul_zero 5⟩
  | some x₀ y₀ h₀ =>
    let P₀ : W.Point := Point.some x₀ y₀ h₀
    have heq₀ : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B := by
      have := h₀.1; rw [equation_iff] at this; simp only [shortW] at this; linear_combination this
    by_cases h2P : (2 : ℕ) • P₀ = 0
    · refine ⟨P₀, ?_⟩
      have h5 : (5 : ℕ) • P₀ = (2 : ℕ) • ((2 : ℕ) • P₀) + P₀ := by
        have : (5 : ℕ) = 2 * 2 + 1 := rfl
        rw [this, add_nsmul, mul_nsmul, one_nsmul]
      change (5 : ℕ) • P₀ = P₀
      rw [h5, h2P, nsmul_zero, zero_add]
    · by_cases h3P : (3 : ℕ) • P₀ = 0
      · refine ⟨-P₀, ?_⟩
        have h5 : (5 : ℕ) • (-P₀) = -((5 : ℕ) • P₀) := map_neg (nsmulAddMonoidHom 5) P₀
        have h6 : (6 : ℕ) • P₀ = (5 : ℕ) • P₀ + P₀ := by
          have : (6 : ℕ) = 5 + 1 := rfl
          rw [this, add_nsmul, one_nsmul]
        have h60 : (6 : ℕ) • P₀ = 0 := by
          have : (6 : ℕ) = 3 * 2 := rfl
          rw [this, mul_nsmul, h3P, nsmul_zero]
        rw [h60] at h6
        have h5eq : (5 : ℕ) • P₀ = -P₀ := eq_neg_of_add_eq_zero_left h6.symm
        change (5 : ℕ) • (-P₀) = P₀
        rw [h5, h5eq, neg_neg]
      · have hy₀_ne : y₀ ≠ 0 := by
          intro hy0
          apply h2P
          rw [two_nsmul]
          exact Point.add_self_of_Y_eq (by simp [negY, W, shortW, hy0])
        have hpsi3_x₀_ne : 3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 ≠ 0 := by
          intro hpsi30
          apply h3P
          have hneg₀ : y₀ ≠ W.negY x₀ y₀ := by
            simp only [negY, W, shortW]
            intro h
            have h2 : (2 : K) * y₀ = 0 := by linear_combination h
            exact mul_ne_zero (by norm_num) hy₀_ne h2
          have hℓ₂₀ : W.slope x₀ x₀ y₀ y₀ = (3 * x₀ ^ 2 + A) / (2 * y₀) := by
            rw [slope_of_Y_ne rfl hneg₀]; simp only [negY, W, shortW]; congr 1 <;> ring
          have hx₂₀ : W.addX x₀ x₀ (W.slope x₀ x₀ y₀ y₀) = x₀ := by
            rw [addX, hℓ₂₀]; simp only [W, shortW]
            field_simp [hy₀_ne]
            linear_combination -12 * x₀ * heq₀ - hpsi30
          have h2P₀_ns : W.Nonsingular x₀ (W.addY x₀ x₀ y₀ (W.slope x₀ x₀ y₀ y₀)) := by
            have h := nonsingular_add h₀ h₀ fun hxy => hneg₀ hxy.2
            rwa [hx₂₀] at h
          have h2P₀ : P₀ + P₀ =
              Point.some x₀ (W.addY x₀ x₀ y₀ (W.slope x₀ x₀ y₀ y₀)) h2P₀_ns := by
            rw [Point.add_self_of_Y_ne hneg₀]
            congr 1
          have hor := Point.X_eq_iff (h₁ := h₀) (h₂ := h2P₀_ns) |>.mp rfl
          rcases hor with hEq | hNeg
          · have hP2 : P₀ = P₀ + P₀ := by rw [h2P₀]; exact hEq
            have hP0 : P₀ = 0 :=
              (add_left_cancel (by rw [add_zero]; exact hP2 : P₀ + 0 = P₀ + P₀)).symm
            exact False.elim (Point.some_ne_zero h₀ hP0)
          · have h3eq : (3 : ℕ) • P₀ = P₀ + (P₀ + P₀) := by
              have : (3 : ℕ) = 1 + 2 := rfl
              rw [this, add_nsmul, one_nsmul, two_nsmul]
            rw [h3eq]
            have hPneg : P₀ = -(P₀ + P₀) := by rw [h2P₀]; exact hNeg
            nth_rw 1 [hPneg]
            rw [neg_add_cancel]
        -- Build polynomials f2, psi3, pre_psi4, psi5, Phi5 in K[X]
        let pf2 : K[X] := X ^ 3 + C A * X + C B
        let ppsi3 : K[X] := C 3 * X ^ 4 + C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)
        let pp4 : K[X] := C 2 * X ^ 6 + C (10 * A) * X ^ 4 + C (40 * B) * X ^ 3 -
          C (10 * A ^ 2) * X ^ 2 - C (8 * A * B) * X - C (2 * A ^ 3 + 16 * B ^ 2)
        let ppsi5 : K[X] := C 16 * pp4 * pf2 ^ 2 - ppsi3 ^ 3
        let pPhi5 : K[X] := X * ppsi5 ^ 2 - C 4 * pf2 * pp4 * ppsi3 * (ppsi5 - pp4 ^ 2)
        let pTarget : K[X] := pPhi5 - C x₀ * ppsi5 ^ 2
        have hdeg_f2 : pf2.natDegree ≤ 3 := by dsimp only [pf2]; compute_degree!
        have hdeg_p3 : ppsi3.natDegree ≤ 4 := by dsimp only [ppsi3]; compute_degree!
        have hdeg_p4 : pp4.natDegree ≤ 6 := by dsimp only [pp4]; compute_degree!
        have hdeg_p5 : ppsi5.natDegree ≤ 12 := by
          dsimp only [ppsi5]
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_mul_le).trans ?_
            have h1 : (C (16 : K) * pp4).natDegree ≤ 6 :=
              (natDegree_C_mul_le _ _).trans hdeg_p4
            have h2 : (pf2 ^ 2).natDegree ≤ 6 := by
              calc (pf2 ^ 2).natDegree ≤ 2 * pf2.natDegree := natDegree_pow_le
                _ ≤ 6 := by omega
            omega
          · calc (ppsi3 ^ 3).natDegree ≤ 3 * ppsi3.natDegree := natDegree_pow_le
              _ ≤ 12 := by omega
        have hcoeff_f2 : pf2.coeff 3 = 1 := by dsimp only [pf2]; compute_degree!
        have hcoeff_p3 : ppsi3.coeff 4 = 3 := by dsimp only [ppsi3]; compute_degree!
        have hcoeff_p4 : pp4.coeff 6 = 2 := by dsimp only [pp4]; compute_degree!
        have hcoeff_p5 : ppsi5.coeff 12 = 5 := by
          have hsq : (pf2 ^ 2).natDegree ≤ 6 := by
            calc (pf2 ^ 2).natDegree ≤ 2 * pf2.natDegree := natDegree_pow_le
              _ ≤ 6 := by omega
          have hsqc : (pf2 ^ 2).coeff 6 = 1 := by
            have := coeff_pow_top (n := 2) hdeg_f2 hcoeff_f2 (by norm_num)
            norm_num at this; exact this
          have hmul1 : (C (16 : K) * pp4).natDegree ≤ 6 :=
            (natDegree_C_mul_le _ _).trans hdeg_p4
          have hmul1c : (C (16 : K) * pp4).coeff 6 = 32 := by
            rw [coeff_C_mul, hcoeff_p4]; norm_num
          have h1 : (C (16 : K) * pp4 * pf2 ^ 2).coeff 12 = 32 := by
            have := coeff_mul_top hmul1 hsq hmul1c hsqc (by norm_num) (by norm_num)
            norm_num at this; exact this
          have h2 : (ppsi3 ^ 3).coeff 12 = 27 := by
            have := coeff_pow_top (n := 3) hdeg_p3 hcoeff_p3 (by norm_num)
            norm_num at this; exact this
          dsimp only [ppsi5]
          rw [coeff_sub, h1, h2]
          norm_num
        have hcoeff_p5sq : (ppsi5 ^ 2).coeff 24 = 25 := by
          have := coeff_pow_top (n := 2) hdeg_p5 hcoeff_p5 (by norm_num)
          norm_num at this; exact this
        have hcoeff_p4sq : (pp4 ^ 2).coeff 12 = 4 := by
          have := coeff_pow_top (n := 2) hdeg_p4 hcoeff_p4 (by norm_num)
          norm_num at this; exact this
        have hdeg_p4sq : (pp4 ^ 2).natDegree ≤ 12 := by
          calc (pp4 ^ 2).natDegree ≤ 2 * pp4.natDegree := natDegree_pow_le
            _ ≤ 12 := by omega
        have hcoeff_sub54 : (ppsi5 - pp4 ^ 2).coeff 12 = 1 := by
          rw [coeff_sub, hcoeff_p5, hcoeff_p4sq]; norm_num
        have hdeg_sub54 : (ppsi5 - pp4 ^ 2).natDegree ≤ 12 :=
          (natDegree_sub_le _ _).trans (max_le hdeg_p5 hdeg_p4sq)
        have hcoeff_term2 : (C (4 : K) * pf2 * pp4 * ppsi3 * (ppsi5 - pp4 ^ 2)).coeff 25 = 24 := by
          have h1 : (C (4 : K) * pf2).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans hdeg_f2
          have h1c : (C (4 : K) * pf2).coeff 3 = 4 := by rw [coeff_C_mul, hcoeff_f2]; norm_num
          have h2 : (C (4 : K) * pf2 * pp4).natDegree ≤ 9 := (natDegree_mul_le).trans (by omega)
          have h2c : (C (4 : K) * pf2 * pp4).coeff 9 = 8 := by
            have := coeff_mul_top h1 hdeg_p4 h1c hcoeff_p4 (by norm_num) (by norm_num)
            norm_num at this; exact this
          have h3 : (C (4 : K) * pf2 * pp4 * ppsi3).natDegree ≤ 13 :=
            (natDegree_mul_le).trans (by omega)
          have h3c : (C (4 : K) * pf2 * pp4 * ppsi3).coeff 13 = 24 := by
            have := coeff_mul_top h2 hdeg_p3 h2c hcoeff_p3 (by norm_num) (by norm_num)
            norm_num at this; exact this
          have := coeff_mul_top h3 hdeg_sub54 h3c hcoeff_sub54 (by norm_num) (by norm_num)
          norm_num at this; exact this
        have hcoeff_target25 : pTarget.coeff 25 = 1 := by
          have hdeg_p5sq : (ppsi5 ^ 2).natDegree ≤ 24 := by
            calc (ppsi5 ^ 2).natDegree ≤ 2 * ppsi5.natDegree := natDegree_pow_le
              _ ≤ 24 := by omega
          have hcx : (C x₀ * ppsi5 ^ 2).coeff 25 = 0 := by
            rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : (ppsi5 ^ 2).natDegree < 25),
              mul_zero]
          dsimp only [pTarget, pPhi5]
          rw [coeff_sub, coeff_sub, coeff_X_mul, hcoeff_p5sq, hcoeff_term2, hcx]
          norm_num
        have hdeg_target_ne : pTarget.degree ≠ 0 := by
          intro h0
          have hnat0 : pTarget.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          have hc0 : pTarget.coeff 25 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hcoeff_target25] at hc0
          exact one_ne_zero hc0
        obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root pTarget hdeg_target_ne
        set f2 : K := x ^ 3 + A * x + B
        set psi3 : K := 3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2
        set p4 : K := 2 * x ^ 6 + 10 * A * x ^ 4 + 40 * B * x ^ 3 - 10 * A ^ 2 * x ^ 2 -
          8 * A * B * x - (2 * A ^ 3 + 16 * B ^ 2)
        set psi5 : K := 16 * p4 * f2 ^ 2 - psi3 ^ 3
        set Phi5 : K := x * psi5 ^ 2 - 4 * f2 * p4 * psi3 * (psi5 - p4 ^ 2)
        have hPhi5_eq : Phi5 = x₀ * psi5 ^ 2 := by
          have hev : pTarget.eval x = 0 := hxroot
          simp only [pTarget, pPhi5, ppsi5, pp4, ppsi3, pf2, eval_sub, eval_mul, eval_pow,
            eval_add, eval_C, eval_X] at hev
          exact sub_eq_zero.mp hev
        have hnot_3_2 : ¬ (psi3 = 0 ∧ f2 = 0) := by
          rintro ⟨h3, h2⟩
          have hbez : (-16 * A ^ 4 - 12 * A ^ 3 * x ^ 2 - 108 * A * B ^ 2 - 81 * B ^ 2 * x ^ 2) *
              psi3 + (84 * A ^ 4 * x + 108 * A ^ 3 * B + 36 * A ^ 3 * x ^ 3 + 567 * A * B ^ 2 * x +
              729 * B ^ 3 + 243 * B ^ 2 * x ^ 3) * f2 = (4 * A ^ 3 + 27 * B ^ 2) ^ 2 := by
            dsimp only [psi3, f2]; ring
          rw [h3, h2, mul_zero, mul_zero, add_zero] at hbez
          exact pow_ne_zero 2 hΔ hbez.symm
        have hnot_3_4 : ¬ (psi3 = 0 ∧ p4 = 0) := by
          rintro ⟨h3, h4⟩
          have hbez : (-112 * A ^ 4 + 120 * A ^ 3 * x ^ 2 - 228 * A ^ 2 * B * x + 24 * A ^ 2 * x ^ 4 -
              846 * A * B ^ 2 + 504 * A * B * x ^ 3 + 2214 * B ^ 2 * x ^ 2 + 108 * B * x ^ 5) *
              psi3 + (-72 * A ^ 3 - 36 * A ^ 2 * x ^ 2 - 270 * A * B * x - 729 * B ^ 2 -
              162 * B * x ^ 3) * p4 = 16 * (4 * A ^ 3 + 27 * B ^ 2) ^ 2 := by
            dsimp only [psi3, p4]; ring
          rw [h3, h4, mul_zero, mul_zero, add_zero] at hbez
          exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔ) hbez.symm
        have hpsi5_ne : psi5 ≠ 0 := by
          intro h50
          have hPhi50 : Phi5 = 0 := by rw [hPhi5_eq, h50]; ring
          have hprod0 : 4 * f2 * p4 ^ 3 * psi3 = 0 := by
            dsimp only [Phi5] at hPhi50
            rw [h50] at hPhi50
            linear_combination hPhi50
          have hdef5 : 16 * p4 * f2 ^ 2 - psi3 ^ 3 = 0 := h50
          rcases mul_eq_zero.mp hprod0 with h12 | h30
          · rcases mul_eq_zero.mp h12 with h4f2 | hp43
            · have hf20 : f2 = 0 := (mul_eq_zero.mp h4f2).resolve_left (by norm_num)
              rw [hf20] at hdef5
              have h30 : psi3 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -hdef5 : psi3 ^ 3 = 0)
              exact hnot_3_2 ⟨h30, hf20⟩
            · have hp40 : p4 = 0 := eq_zero_of_pow_eq_zero hp43
              rw [hp40] at hdef5
              have h30 : psi3 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -hdef5 : psi3 ^ 3 = 0)
              exact hnot_3_4 ⟨h30, hp40⟩
          · rw [h30] at hdef5
            have h16 : 16 * p4 * f2 ^ 2 = 0 := by linear_combination hdef5
            rcases mul_eq_zero.mp h16 with h16p4 | hf22
            · exact hnot_3_4 ⟨h30, (mul_eq_zero.mp h16p4).resolve_left (by norm_num)⟩
            · exact hnot_3_2 ⟨h30, eq_zero_of_pow_eq_zero hf22⟩
        have hf2_ne : f2 ≠ 0 := by
          intro hf20
          have hPhi5x : Phi5 = x * psi5 ^ 2 := by dsimp only [Phi5]; rw [hf20]; ring
          have hx_eq : x = x₀ := mul_right_cancel₀ (pow_ne_zero 2 hpsi5_ne) (hPhi5x.symm.trans hPhi5_eq)
          subst hx_eq
          have hy0 : y₀ ^ 2 = 0 := by rw [heq₀]; exact hf20
          exact hy₀_ne (eq_zero_of_pow_eq_zero hy0)
        have hpsi3_ne : psi3 ≠ 0 := by
          intro hpsi30
          have hPhi5x : Phi5 = x * psi5 ^ 2 := by dsimp only [Phi5]; rw [hpsi30]; ring
          have hx_eq : x = x₀ := mul_right_cancel₀ (pow_ne_zero 2 hpsi5_ne) (hPhi5x.symm.trans hPhi5_eq)
          subst hx_eq
          exact hpsi3_x₀_ne hpsi30
        -- Pick y with y^2 = f2
        have hdeg_y : (X ^ 2 - C f2 : K[X]).degree ≠ 0 := by
          have hd : (X ^ 2 - C f2 : K[X]).natDegree = 2 := by compute_degree!
          intro h0
          have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          omega
        obtain ⟨y, hyroot⟩ := IsAlgClosed.exists_root (X ^ 2 - C f2) hdeg_y
        have hy_sq : y ^ 2 = f2 := by
          rw [IsRoot.def] at hyroot
          simp only [eval_sub, eval_pow, eval_X, eval_C] at hyroot
          exact sub_eq_zero.mp hyroot
        have hy_ne : y ≠ 0 := fun h => hf2_ne (by rw [← hy_sq, h]; ring)
        have hQ_ns : W.Nonsingular x y := by
          rw [nonsingular_iff, equation_iff]
          refine ⟨by simp only [W, shortW]; linear_combination hy_sq, Or.inr ?_⟩
          simp only [W, shortW]
          intro h
          have h2 : (2 : K) * y = 0 := by linear_combination h
          exact mul_ne_zero (by norm_num) hy_ne h2
        let Q : W.Point := Point.some x y hQ_ns
        have hQ_ne_neg : y ≠ W.negY x y := by
          simp only [negY, W, shortW]
          intro h
          have h2 : (2 : K) * y = 0 := by linear_combination h
          exact mul_ne_zero (by norm_num) hy_ne h2
        -- Compute 2Q
        let ℓ₂ : K := W.slope x x y y
        let x₂ : K := W.addX x x ℓ₂
        let y₂ : K := W.addY x x y ℓ₂
        have h2Q : Q + Q = Point.some x₂ y₂ (nonsingular_add hQ_ns hQ_ns fun hxy => hQ_ne_neg hxy.2) :=
          Point.add_self_of_Y_ne hQ_ne_neg
        have hℓ₂ : ℓ₂ = (3 * x ^ 2 + A) / (2 * y) := by
          dsimp only [ℓ₂]; rw [slope_of_Y_ne rfl hQ_ne_neg]; simp only [negY, W, shortW]; congr 1 <;> ring
        have hsq_slope : (3 * x ^ 2 + A) ^ 2 = 12 * f2 * x - psi3 := by
          dsimp only [f2, psi3]; ring
        have hp4_def : p4 + 16 * f2 ^ 2 = 2 * (3 * x ^ 2 + A) * psi3 := by
          dsimp only [p4, f2, psi3]; ring
        have hrel : (p4 + 16 * f2 ^ 2) ^ 2 - 4 * (12 * f2 * x - psi3) * psi3 ^ 2 = 0 := by
          rw [hp4_def, ← hsq_slope]; ring
        have hx₂ : x₂ = (4 * f2 * x - psi3) / (4 * f2) := by
          have hdef : x₂ = ℓ₂ ^ 2 - 2 * x := by dsimp only [x₂, addX, W, shortW]; ring
          rw [hdef, hℓ₂]
          field_simp [hy_ne, hf2_ne]
          rw [hy_sq]
          linear_combination hsq_slope
        have hy₂ : y₂ = y * p4 / (16 * f2 ^ 2) := by
          have hdef : y₂ = -(ℓ₂ * (x₂ - x) + y) := by
            dsimp only [y₂, x₂, addY, negAddY, negY, W, shortW]; ring
          rw [hdef, hℓ₂, hx₂]
          field_simp [hy_ne, hf2_ne]
          rw [show y ^ 2 = f2 from hy_sq]
          linear_combination -8 * f2 * hp4_def
        have hx_sub_x₂ : x - x₂ = psi3 / (4 * f2) := by
          rw [hx₂]; field_simp [hf2_ne]; ring
        have hx_ne_x₂ : x ≠ x₂ := fun h => hpsi3_ne (by
          have : psi3 / (4 * f2) = 0 := by rw [← hx_sub_x₂, h, sub_self]
          exact (div_eq_zero_iff.mp this).resolve_right (mul_ne_zero (by norm_num) hf2_ne))
        -- Compute 3Q = Q + 2Q
        have hxy₃ : ¬ (x = x₂ ∧ y = W.negY x₂ y₂) := fun h => hx_ne_x₂ h.1
        let ℓ₃ : K := W.slope x x₂ y y₂
        let x₃ : K := W.addX x x₂ ℓ₃
        let y₃ : K := W.addY x x₂ y ℓ₃
        have h3Q : Q + (Q + Q) = Point.some x₃ y₃
            (nonsingular_add hQ_ns (nonsingular_add hQ_ns hQ_ns fun hxy => hQ_ne_neg hxy.2) hxy₃) := by
          rw [h2Q]; exact Point.add_some hxy₃
        have hℓ₃ : ℓ₃ = y * (16 * f2 ^ 2 - p4) / (4 * f2 * psi3) := by
          dsimp only [ℓ₃]; rw [slope_of_X_ne hx_ne_x₂, hy₂, hx_sub_x₂]
          field_simp [hf2_ne, hpsi3_ne]; ring
        have hx₃ : x₃ = (x * psi3 ^ 2 - 4 * f2 * p4) / psi3 ^ 2 := by
          have hdef : x₃ = ℓ₃ ^ 2 - x - x₂ := by dsimp only [x₃, addX, W, shortW]; ring
          rw [hdef, hℓ₃, hx₂]
          field_simp [hf2_ne, hpsi3_ne]
          rw [hy_sq]
          linear_combination hrel
        have hy₃ : y₃ = y * (psi5 - p4 ^ 2) / psi3 ^ 3 := by
          have hdef : y₃ = -(ℓ₃ * (x₃ - x) + y) := by
            dsimp only [y₃, x₃, addY, negAddY, negY, W, shortW]; ring
          rw [hdef, hℓ₃, hx₃]
          field_simp [hf2_ne, hpsi3_ne]
          dsimp only [psi5]
          ring
        -- Compute 5Q = 2Q + 3Q
        have hx₃_sub_x₂ : x₃ - x₂ = -psi5 / (4 * f2 * psi3 ^ 2) := by
          rw [hx₃, hx₂]; field_simp [hf2_ne, hpsi3_ne]; dsimp only [psi5]; ring
        have hx₃_ne_x₂ : x₃ ≠ x₂ := fun h => hpsi5_ne (by
          have : -psi5 / (4 * f2 * psi3 ^ 2) = 0 := by rw [← hx₃_sub_x₂, h, sub_self]
          have hneg0 := (div_eq_zero_iff.mp this).resolve_right
            (mul_ne_zero (mul_ne_zero (by norm_num) hf2_ne) (pow_ne_zero 2 hpsi3_ne))
          exact neg_eq_zero.mp hneg0)
        have hxy₅ : ¬ (x₂ = x₃ ∧ y₂ = W.negY x₃ y₃) := fun h => hx₃_ne_x₂ h.1.symm
        let ℓ₅ : K := W.slope x₂ x₃ y₂ y₃
        let x₅ : K := W.addX x₂ x₃ ℓ₅
        have h5Q : (5 : ℕ) • Q = Point.some x₅ (W.addY x₂ x₃ y₂ ℓ₅)
            (nonsingular_add (nonsingular_add hQ_ns hQ_ns fun hxy => hQ_ne_neg hxy.2)
              (nonsingular_add hQ_ns (nonsingular_add hQ_ns hQ_ns fun hxy => hQ_ne_neg hxy.2) hxy₃)
              hxy₅) := by
          have h5eq : (5 : ℕ) • Q = (Q + Q) + (Q + (Q + Q)) := by
            have : (5 : ℕ) = 2 + (1 + 2) := rfl
            rw [this, add_nsmul, add_nsmul, two_nsmul, one_nsmul]
          rw [h5eq, h3Q, h2Q]
          exact Point.add_some hxy₅
        have hℓ₅ : ℓ₅ = y * (16 * f2 ^ 2 * (psi5 - p4 ^ 2) - p4 * psi3 ^ 3) /
            (-4 * f2 * psi3 * psi5) := by
          dsimp only [ℓ₅]; rw [slope_of_X_ne hx₃_ne_x₂.symm]
          have hnum : y₂ - y₃ = -(y₃ - y₂) := by ring
          have hden : x₂ - x₃ = -(x₃ - x₂) := by ring
          rw [hnum, hden, neg_div_neg_eq, hy₃, hy₂, hx₃_sub_x₂]
          field_simp [hf2_ne, hpsi3_ne, hpsi5_ne]
          ring
        have hx₅ : x₅ = Phi5 / psi5 ^ 2 := by
          have hdef : x₅ = ℓ₅ ^ 2 - x₂ - x₃ := by dsimp only [x₅, addX, W, shortW]; ring
          rw [hdef, hℓ₅, hx₂, hx₃]
          field_simp [hf2_ne, hpsi3_ne, hpsi5_ne]
          rw [hy_sq]
          have hkey :
              (16 * f2 ^ 2 * (psi5 - p4 ^ 2) - p4 * psi3 ^ 3) ^ 2 -
                4 * (4 * f2 * x - psi3) * psi3 ^ 2 * psi5 ^ 2 -
                16 * f2 * (x * psi3 ^ 2 - 4 * f2 * p4) * psi5 ^ 2 -
                16 * f2 * psi3 ^ 2 * Phi5 =
              psi5 ^ 2 * ((p4 + 16 * f2 ^ 2) ^ 2 - 4 * (12 * f2 * x - psi3) * psi3 ^ 2) := by
            dsimp only [Phi5, psi5]
            ring
          linear_combination hkey + psi5 ^ 2 * hrel
        have hx₅_eq : x₅ = x₀ := by
          rw [hx₅, hPhi5_eq]
          field_simp [hpsi5_ne]
        have hor := Point.X_eq_iff
          (h₁ := nonsingular_add (nonsingular_add hQ_ns hQ_ns fun hxy => hQ_ne_neg hxy.2)
            (nonsingular_add hQ_ns (nonsingular_add hQ_ns hQ_ns fun hxy => hQ_ne_neg hxy.2) hxy₃)
            hxy₅)
          (h₂ := h₀) |>.mp hx₅_eq
        rcases hor with hEq | hNeg
        · exact ⟨Q, h5Q.trans hEq⟩
        · refine ⟨-Q, ?_⟩
          change (5 : ℕ) • (-Q) = _
          rw [show (5 : ℕ) • (-Q) = -((5 : ℕ) • Q) from map_neg (nsmulAddMonoidHom 5) Q,
            h5Q, hNeg, neg_neg]

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro E
  have hΔ : 4 * (algebraMap ℚ (AlgebraicClosure ℚ) (E.A : ℚ)) ^ 3 +
      27 * (algebraMap ℚ (AlgebraicClosure ℚ) (E.B : ℚ)) ^ 2 ≠ 0 := by
    have hq : (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2 : ℚ) ≠ 0 := by
      have h := Int.cast_ne_zero (α := ℚ).mpr E.Δ_ne_zero
      push_cast at h
      exact h
    have h := (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ))
      (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr hq
    simpa only [map_add, map_mul, map_pow, map_ofNat] using h
  have hW : E.toWeierstrass.baseChange (AlgebraicClosure ℚ) =
      OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4.shortW
        (algebraMap ℚ (AlgebraicClosure ℚ) (E.A : ℚ))
        (algebraMap ℚ (AlgebraicClosure ℚ) (E.B : ℚ)) := by
    ext <;> simp [EllipticCurveRank.RatEllipticCurve.toWeierstrass,
      WeierstrassCurve.baseChange, WeierstrassCurve.map,
      OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4.shortW]
  rw [hW]
  exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4.short_weierstrass_surj_five
    (algebraMap ℚ (AlgebraicClosure ℚ) (E.A : ℚ))
    (algebraMap ℚ (AlgebraicClosure ℚ) (E.B : ℚ)) hΔ
