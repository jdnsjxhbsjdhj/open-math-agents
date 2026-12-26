import OMAStatements.S_mo_210921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210921.main := by
  intro G _ g
  have hiff : ∀ r₁ r₂ : ℕ, g ^ r₁ = g ^ r₂ ↔ r₁ % orderOf g = r₂ % orderOf g :=
    fun r₁ r₂ ↦ pow_eq_pow_iff_modEq
  have hper : ∀ (r k : ℕ), r ^ k % orderOf g = 1 → ∀ i : ℕ, g ^ (r ^ (i + k)) = g ^ (r ^ i) := by
    intro r k hk i
    rw [hiff, pow_add, Nat.mul_mod, hk, mul_one, Nat.mod_mod]
  refine ⟨hiff, hper, fun r hpos hcop ↦ ?_⟩
  by_cases h1 : orderOf g = 1
  · have hg : g = 1 := orderOf_eq_one_iff.mp h1
    simp [hg]
  · have hmod : r ^ Nat.totient (orderOf g) % orderOf g = 1 := by
      have h := Nat.ModEq.pow_totient hcop
      change r ^ Nat.totient (orderOf g) % orderOf g = 1 % orderOf g at h
      rwa [Nat.mod_eq_of_lt (by omega : 1 < orderOf g)] at h
    have h0 := hper r (Nat.totient (orderOf g)) hmod 0
    simpa using h0
