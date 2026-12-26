import OMAReductions.R_oeis_a235712_R1_H2_R2
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : OMA.R_oeis_a235712_R1_H2_R2.H1 := by
  intro q hq h7
  letI : Fact q.Prime := ⟨hq⟩
  classical
  have key : ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
      ((2 ^ p₁ + 1 : ℕ) : ZMod q) = 0 → ((2 ^ p₂ + 1 : ℕ) : ZMod q) = 0 → p₁ = p₂ := by
    intro p₁ p₂ h₁ h₂ e₁ e₂
    by_contra hne
    have f₁ : (2 : ZMod q) ^ (2 * p₁) = 1 := by
      have : (2 : ZMod q) ^ p₁ = -1 := by
        push_cast at e₁
        exact eq_neg_of_add_eq_zero_left e₁
      rw [pow_mul', this]; norm_num
    have f₂ : (2 : ZMod q) ^ (2 * p₂) = 1 := by
      have : (2 : ZMod q) ^ p₂ = -1 := by
        push_cast at e₂
        exact eq_neg_of_add_eq_zero_left e₂
      rw [pow_mul', this]; norm_num
    have d₁ := orderOf_dvd_of_pow_eq_one f₁
    have d₂ := orderOf_dvd_of_pow_eq_one f₂
    have hg : Nat.gcd (2 * p₁) (2 * p₂) = 2 := by
      rw [Nat.gcd_mul_left, (Nat.coprime_primes h₁ h₂).mpr hne]
    have d := Nat.dvd_gcd d₁ d₂
    rw [hg] at d
    have s : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp d
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) ^ 2 = 4 := by norm_num
      rw [this] at s
      have : (4 : ZMod q) - 1 = 0 := sub_eq_zero.mpr s
      push_cast
      calc (3 : ZMod q) = 4 - 1 := by norm_num
        _ = 0 := this
    have := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rw [Finset.sum_boole]
  have : ((Finset.range q).filter Nat.Prime |>.filter
      (fun p => ((2 ^ p + 1 : ℕ) : ZMod q) = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact key a b ha.1.2 hb.1.2 ha.2 hb.2
  simpa [Finset.filter_filter] using this