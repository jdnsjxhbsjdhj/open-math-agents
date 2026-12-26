import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace UnramifiedBounds

open WeierstrassCurve
open scoped WithZero

section

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)

private lemma prod_le {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [v.map_mul]
  exact mul_le_one₀ hx zero_le hy

private lemma power_le {x : K} (hx : v x ≤ 1) (n : ℕ) : v (x ^ n) ≤ 1 := by
  rw [v.map_pow]
  exact pow_le_one₀ zero_le hx

private lemma invariants (W : WeierstrassCurve K)
    (h : v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1) :
    v W.b₄ ≤ 1 ∧ v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  have two : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
  have four : v (4 : K) ≤ 1 := ofNat_mem v.integer 4
  refine ⟨?_, ?_, ?_⟩
  · rw [b₄]
    exact v.map_add_le (prod_le v two h₄) (prod_le v h₁ h₃)
  · rw [b₆]
    exact v.map_add_le (power_le v h₃ 2) (prod_le v four h₆)
  · rw [b₈]
    have hsum := v.map_add_le (prod_le v (power_le v h₁ 2) h₆)
      (prod_le v (prod_le v four h₂) h₆)
    have hdiff := v.map_sub_le hsum (prod_le v (prod_le v h₁ h₃) h₄)
    exact v.map_sub_le (v.map_add_le hdiff (prod_le v h₂ (power_le v h₃ 2))) (power_le v h₄ 2)

private lemma quartic {x a b c : K} (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : x ^ 4 = a * x ^ 2 + b * x + c) : v x ≤ 1 := by
  by_contra! hx
  have hlt : v (a * x ^ 2 + b * x + c) < v x ^ 4 := by
    apply v.map_add_lt
    · apply v.map_add_lt
      · rw [v.map_mul, v.map_pow]
        exact mul_lt_of_le_one_of_lt ha (pow_lt_pow_right₀ hx (by decide : 2 < 4))
      · rw [v.map_mul]
        exact mul_lt_of_le_one_of_lt hb (lt_self_pow₀ hx (by decide : 1 < 4))
    · exact hc.trans_lt (one_lt_pow₀ hx (by decide : (4 : ℕ) ≠ 0))
  rw [← h, v.map_pow] at hlt
  exact lt_irrefl _ hlt

private lemma quadratic {x a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (h : x ^ 2 = b - a * x) : v x ≤ 1 := by
  by_contra! hx
  have hlt : v (b - a * x) < v x ^ 2 := by
    apply v.map_sub_lt
    · exact hb.trans_lt (one_lt_pow₀ hx (by decide : (2 : ℕ) ≠ 0))
    · rw [v.map_mul]
      exact mul_lt_of_le_one_of_lt ha (lt_self_pow₀ hx (by decide : 1 < 2))
  rw [← h, v.map_pow] at hlt
  exact lt_irrefl _ hlt

end

/-- A change of variables of unit scale between integral equations has integral
translation parameters, including in residue characteristics two and three. -/
theorem bounds (K : Type) [Field K] (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (C : VariableChange K) (hu : v C.u.val = 1)
    (h : v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1)
    (h' : v (C • E).a₁ ≤ 1 ∧ v (C • E).a₂ ≤ 1 ∧ v (C • E).a₃ ≤ 1 ∧
      v (C • E).a₄ ≤ 1 ∧ v (C • E).a₆ ≤ 1) :
    v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1 := by
  obtain ⟨hb₄, hb₆, hb₈⟩ := invariants v E h
  obtain ⟨_, hb₆', hb₈'⟩ := invariants v (C • E) h'
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨_, h₂', _, _, h₆'⟩ := h'
  have cancel (n : ℕ) (x : K) : C.u.val ^ n * ((C.u⁻¹).val ^ n * x) = x := by
    rw [← mul_assoc, ← mul_pow, C.u.mul_inv, one_pow, one_mul]
  -- Subtract the transformed b₈ equation from r times the b₆ equation.
  -- The cubic terms cancel and the coefficient of r⁴ is 4 - 3.
  have hr : v C.r ≤ 1 := by
    have two : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
    have hb := v.map_add_le (prod_le v two hb₆) (prod_le v (power_le v hu.le 6) hb₆')
    have hc := v.map_sub_le hb₈ (prod_le v (power_le v hu.le 8) hb₈')
    apply quartic v hb₄ hb hc
    simp only [variableChange_b₆, variableChange_b₈, Units.val_pow_eq_pow_val, cancel]
    ring
  have hs : v C.s ≤ 1 := by
    have three : v (3 : K) ≤ 1 := ofNat_mem v.integer 3
    have hb := v.map_sub_le (v.map_add_le h₂ (prod_le v three hr))
      (prod_le v (power_le v hu.le 2) h₂')
    apply quadratic v h₁ hb
    simp only [variableChange_a₂, Units.val_pow_eq_pow_val, cancel]
    ring
  refine ⟨hr, hs, ?_⟩
  have ha := v.map_add_le h₃ (prod_le v hr h₁)
  have hsum := v.map_add_le (v.map_add_le h₆ (prod_le v hr h₄))
    (prod_le v (power_le v hr 2) h₂)
  have hb := v.map_sub_le (v.map_add_le hsum (power_le v hr 3))
    (prod_le v (power_le v hu.le 6) h₆')
  apply quadratic v ha hb
  simp only [variableChange_a₆, Units.val_pow_eq_pow_val, cancel]
  ring

end UnramifiedBounds

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 :=
  UnramifiedBounds.bounds
