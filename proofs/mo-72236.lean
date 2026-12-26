import OMAStatements.S_mo_72236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72236.main := by
  refine ⟨⟨?_, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [Matrix.card_GL_field, ZMod.card]
    decide
  · intro A _ p
    dsimp only
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · rintro a ⟨k₁, hk₁⟩ b ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      rw [smul_add, pow_add, mul_smul, mul_smul, hk₂, smul_zero, add_zero, ← mul_smul, mul_comm (p ^ k₁), mul_smul, hk₁, smul_zero]
    · rintro a ⟨k, hk⟩
      exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩
  · intro A _ p q hp hq hpq a ⟨k, hk⟩ ⟨m, hm⟩
    have hcop : Nat.Coprime (p ^ k) (q ^ m) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow k m
    have hbez := hcop.gcd_eq_one
    have h1 := Nat.gcd_eq_gcd_ab (p ^ k) (q ^ m)
    rw [hbez] at h1
    have hka : ((p ^ k : ℕ) : ℤ) • a = 0 := by rw [natCast_zsmul]; exact hk
    have hma : ((q ^ m : ℕ) : ℤ) • a = 0 := by rw [natCast_zsmul]; exact hm
    calc a = (1 : ℤ) • a := (one_zsmul a).symm
      _ = (((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) (q ^ m) +
            ((q ^ m : ℕ) : ℤ) * Nat.gcdB (p ^ k) (q ^ m)) • a := by rw [← h1]; simp
      _ = Nat.gcdA (p ^ k) (q ^ m) • (((p ^ k : ℕ) : ℤ) • a) +
            Nat.gcdB (p ^ k) (q ^ m) • (((q ^ m : ℕ) : ℤ) • a) := by
          rw [add_zsmul, mul_comm ((p ^ k : ℕ) : ℤ), mul_comm ((q ^ m : ℕ) : ℤ),
            mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hka, hma, smul_zero, smul_zero, add_zero]
