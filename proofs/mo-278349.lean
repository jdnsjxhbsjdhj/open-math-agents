import OMAStatements.S_mo_278349
import Mathlib

namespace OMA.P_mo_278349

open OMA.S_mo_278349 Polynomial

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma cp2_no_factor (a₀ a₁ : ZMod 2) :
    let mk : Polynomial (ZMod 2) →+* CP2Mod2 := Ideal.Quotient.mk _
    let x : CP2Mod2 := mk X
    (1 + mk (C a₀) * x) * (1 + mk (C a₁) * x) ≠ 1 + x + x ^ 2 := by
  intro mk x h
  have hdiff : mk ((1 + C a₀ * X) * (1 + C a₁ * X) - (1 + X + X ^ 2)) = 0 := by
    simp only [map_sub, map_mul, map_add, map_one, map_pow]
    exact sub_eq_zero.mpr h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
  obtain ⟨q, hq⟩ := hdiff
  have hc1 : (((1 + C a₀ * X) * (1 + C a₁ * X) - (1 + X + X ^ 2)) : Polynomial (ZMod 2)).coeff 1 =
      a₀ + a₁ - 1 := by
    have heq : (1 + C a₀ * X) * (1 + C a₁ * X) - (1 + X + X ^ 2) =
        C (a₀ + a₁ - 1) * X + C (a₀ * a₁ - 1) * X ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_one]; ring
    rw [heq, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow]
    simp
  have hq1 : (X ^ 3 * q : Polynomial (ZMod 2)).coeff 1 = 0 := by
    rw [coeff_X_pow_mul']
    simp
  have h1 : a₀ + a₁ = 1 := by
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) hq
    rw [hc1, hq1] at this
    exact sub_eq_zero.mp this
  have hc2 : (((1 + C a₀ * X) * (1 + C a₁ * X) - (1 + X + X ^ 2)) : Polynomial (ZMod 2)).coeff 2 =
      a₀ * a₁ - 1 := by
    have heq : (1 + C a₀ * X) * (1 + C a₁ * X) - (1 + X + X ^ 2) =
        C (a₀ + a₁ - 1) * X + C (a₀ * a₁ - 1) * X ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_one]; ring
    rw [heq, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow]
    simp
  have hq2 : (X ^ 3 * q : Polynomial (ZMod 2)).coeff 2 = 0 := by
    rw [coeff_X_pow_mul']
    simp
  have h2 : a₀ * a₁ = 1 := by
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) hq
    rw [hc2, hq2] at this
    exact sub_eq_zero.mp this
  rcases zmod2_cases a₀ with rfl | rfl <;> rcases zmod2_cases a₁ with rfl | rfl <;>
    simp_all

private lemma cp2_poly_irreducible : Irreducible (1 + X + X ^ 2 : Polynomial (ZMod 2)) := by
  let p : Polynomial (ZMod 2) := 1 + X + X ^ 2
  have hdeg : p.natDegree = 2 := by
    have hrew : p = X ^ 2 + (X + 1) := by dsimp only [p]; ring
    rw [hrew, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · calc (X + 1 : Polynomial (ZMod 2)).natDegree
          ≤ max (X : Polynomial (ZMod 2)).natDegree (1 : Polynomial (ZMod 2)).natDegree := natDegree_add_le _ _
        _ < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by simp
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  have hno_root : ∀ a : ZMod 2, p.eval a ≠ 0 := by
    intro a
    rcases zmod2_cases a with rfl | rfl <;> (simp only [p, eval_add, eval_one, eval_X, eval_pow]; decide)
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hp_ne (by change (1 + X + X ^ 2) = 0; rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hp_ne (by change (1 + X + X ^ 2) = 0; rw [hab, h, mul_zero])
    have hds : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      have hC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha
      have hne : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [hC, h, map_zero])
      have hone : a.coeff 0 = 1 := by
        rcases zmod2_cases (a.coeff 0) with h | h
        · exact (hne h).elim
        · exact h
      rw [hC, hone, map_one]
      exact isUnit_one
    · by_cases hb : b.natDegree = 0
      · right
        have hC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb
        have hne : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hC, h, map_zero])
        have hone : b.coeff 0 = 1 := by
          rcases zmod2_cases (b.coeff 0) with h | h
          · exact (hne h).elim
          · exact h
        rw [hC, hone, map_one]
        exact isUnit_one
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree ha0, ha1]; rfl)
        have hpr : p.eval r = 0 := by
          change (1 + X + X ^ 2).eval r = 0
          rw [hab, eval_mul, show a.eval r = 0 from hr, zero_mul]
        exact hno_root r hpr

private lemma two_u_ne_zero :
    (2 : ℤ) • Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℤ) ^ 2}) X ≠ 0 := by
  intro h
  have hmem : (2 * X : Polynomial ℤ) ∈ Ideal.span {(X : Polynomial ℤ) ^ 2} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [two_smul, two_mul] using h
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hc1 : (2 * X : Polynomial ℤ).coeff 1 = 2 := by simp
  have hq1 : (X ^ 2 * q : Polynomial ℤ).coeff 1 = 0 := by
    rw [coeff_X_pow_mul']
    simp
  have : (2 : ℤ) = 0 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 1) hq
    rw [hc1, hq1] at this
    exact this
  omega

end OMA.P_mo_278349

theorem OMA.solution : type_of% @OMA.S_mo_278349.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _
    refine ⟨isCompl_bot_top, fun E F hEF => ⟨hEF.symm, ?_⟩⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq E F
    rw [hEF.sup_eq_top, hEF.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  · intro n
    constructor
    · constructor
      · intro h
        rcases Nat.even_or_odd n with he | ho
        · rw [he.neg_one_pow] at h
          omega
        · exact ho
      · intro ho
        rw [ho.neg_one_pow]
        omega
    · intro he
      have hchi : (1 : ℤ) + (-1 : ℤ) ^ n = 2 := by rw [he.neg_one_pow]; omega
      refine ⟨hchi, fun e₀ e₁ hzero hmul => ?_⟩
      rw [hchi] at hmul
      rcases hzero with rfl | rfl
      · rw [zero_mul] at hmul
        exact OMA.P_mo_278349.two_u_ne_zero hmul.symm
      · rw [mul_zero] at hmul
        exact OMA.P_mo_278349.two_u_ne_zero hmul.symm
  · refine ⟨by decide, ?_, ?_, OMA.P_mo_278349.cp2_poly_irreducible⟩
    · intro a₀ a₁
      rcases OMA.P_mo_278349.zmod2_cases a₀ with rfl | rfl <;>
        rcases OMA.P_mo_278349.zmod2_cases a₁ with rfl | rfl <;> decide
    · dsimp only
      exact OMA.P_mo_278349.cp2_no_factor
