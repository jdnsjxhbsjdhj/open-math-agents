import OMAStatements.S_mo_350291
import Mathlib

namespace OMA_Helpers

theorem vp_prod (p : ℕ) (hp : p.Prime) : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
    padicValNat p (∏ q ∈ T, q) = if p ∈ T then 1 else 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert a T ha ih =>
    intro hT
    have haP : a.Prime := hT a (by simp)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (by simp [hq])
    have hne : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hT' q hq).ne_zero)
    haveI := Fact.mk hp
    haveI := Fact.mk haP
    rw [Finset.prod_insert ha, padicValNat.mul haP.ne_zero hne, ih hT']
    by_cases hpa : p = a
    · subst hpa; simp [ha, padicValNat_self]
    · rw [padicValNat_primes (p := p) (q := a) hpa]
      simp [hpa]

theorem twist (A B d₁ d₂ u : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hd2 : d₂ ≠ 0)
    (e1 : d₂ ^ 2 * A = u ^ 4 * (d₁ ^ 2 * A)) (e2 : d₂ ^ 3 * B = u ^ 6 * (d₁ ^ 3 * B)) :
    d₂ = u ^ 2 * d₁ := by
  have f1 : d₂ ^ 2 = u ^ 4 * d₁ ^ 2 := by
    exact mul_right_cancel₀ hA (by linear_combination e1 : d₂ ^ 2 * A = (u ^ 4 * d₁ ^ 2) * A)
  have f2 : d₂ ^ 3 = u ^ 6 * d₁ ^ 3 := by
    exact mul_right_cancel₀ hB (by linear_combination e2 : d₂ ^ 3 * B = (u ^ 6 * d₁ ^ 3) * B)
  have : d₂ ^ 2 * (d₂ - u ^ 2 * d₁) = 0 := by linear_combination f2 - u^2 * d₁ * f1
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hd2
  · linear_combination h

end OMA_Helpers

open OMA.S_mo_350291 in
theorem OMA.solution : type_of% @OMA.S_mo_350291.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B u hu
    have hd : disc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * disc A B := by unfold disc; ring
    refine ⟨hd, ?_⟩
    unfold jInv; rw [hd]
    have : -1728 * (4 * (u ^ 4 * A)) ^ 3 = u ^ 12 * (-1728 * (4 * A) ^ 3) := by ring
    rw [this, mul_div_mul_left _ _ (pow_ne_zero _ hu)]
  · intro A B u hu
    have hd : disc (u ^ 2 * A) (u ^ 3 * B) = u ^ 6 * disc A B := by unfold disc; ring
    refine ⟨hd, ?_⟩
    unfold jInv; rw [hd]
    have : -1728 * (4 * (u ^ 2 * A)) ^ 3 = u ^ 6 * (-1728 * (4 * A) ^ 3) := by ring
    rw [this, mul_div_mul_left _ _ (pow_ne_zero _ hu)]
  · intro A B d₁ d₂ hA hB h1 h2
    constructor
    · rintro ⟨u, hu, e1, e2⟩
      refine ⟨u, hu, ?_⟩
      rw [OMA_Helpers.twist A B d₁ d₂ u hA hB h2 e1 e2]; field_simp
    · rintro ⟨v, hv, e⟩
      have : d₂ = v ^ 2 * d₁ := by rw [← e]; field_simp
      refine ⟨v, hv, ?_, ?_⟩ <;> rw [this] <;> ring
  · intro A B S hA hB hS T₁ h1 T₂ h2 ⟨u, hu, e1, e2⟩
    rw [Finset.mem_powerset] at h1 h2
    have hT1 : ∀ q ∈ T₁, q.Prime := fun q hq => hS q (h1 hq)
    have hT2 : ∀ q ∈ T₂, q.Prime := fun q hq => hS q (h2 hq)
    have n1 : (((∏ p ∈ T₁, p : ℕ) : ℚ)) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun q hq => (hT1 q hq).ne_zero)
    have n2 : (((∏ p ∈ T₂, p : ℕ) : ℚ)) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun q hq => (hT2 q hq).ne_zero)
    have key := OMA_Helpers.twist A B _ _ u hA hB n2 e1 e2
    have hv : ∀ p, p.Prime → (padicValNat p (∏ q ∈ T₂, q) : ℤ)
        = 2 * padicValRat p u + padicValNat p (∏ q ∈ T₁, q) := by
      intro p hp
      haveI := Fact.mk hp
      have := congrArg (padicValRat p) key
      rw [padicValRat.mul (pow_ne_zero _ hu) n1, padicValRat.pow u,
        padicValRat.of_nat, padicValRat.of_nat] at this
      rw [this]; push_cast; ring
    ext p
    constructor
    · intro hp
      have pp := hT1 p hp
      have := hv p pp
      rw [OMA_Helpers.vp_prod p pp T₁ hT1, OMA_Helpers.vp_prod p pp T₂ hT2] at this
      by_contra hc
      simp [hp, hc] at this
      omega
    · intro hp
      have pp := hT2 p hp
      have := hv p pp
      rw [OMA_Helpers.vp_prod p pp T₁ hT1, OMA_Helpers.vp_prod p pp T₂ hT2] at this
      by_contra hc
      simp [hp, hc] at this
      omega
