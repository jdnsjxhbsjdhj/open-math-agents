import OMAStatements.S_mo_247624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247624.main := by
  intro p hp B _
  have part1 : ∀ (a : B) (k m : ℕ), Nat.Coprime p m → (p ^ k * m) • a = 0 →
      ∃ a₁ a₂ : B, a = a₁ + a₂ ∧ p ^ k • a₁ = 0 ∧ m • a₂ = 0 := by
    intro a k m hc h
    have hc' : Nat.Coprime (p ^ k) m := Nat.Coprime.pow_left k hc
    have hb := Nat.gcd_eq_gcd_ab (p ^ k) m
    rw [Nat.Coprime.gcd_eq_one hc'] at hb
    have h' : (((p ^ k : ℕ) : ℤ) * (m : ℤ)) • a = 0 := by
      rw [← Nat.cast_mul, natCast_zsmul]; exact h
    refine ⟨((m : ℤ) * Nat.gcdB (p ^ k) m) • a,
      (((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) m) • a, ?_, ?_, ?_⟩
    · rw [← add_smul, add_comm, ← hb]; simp
    · rw [← natCast_zsmul, smul_smul,
        show ((p ^ k : ℕ) : ℤ) * ((m : ℤ) * Nat.gcdB (p ^ k) m)
          = Nat.gcdB (p ^ k) m * (((p ^ k : ℕ) : ℤ) * (m : ℤ)) by ring,
        mul_smul, h', smul_zero]
    · rw [← natCast_zsmul, smul_smul,
        show (m : ℤ) * (((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) m)
          = Nat.gcdA (p ^ k) m * (((p ^ k : ℕ) : ℤ) * (m : ℤ)) by ring,
        mul_smul, h', smul_zero]
  refine ⟨part1, fun htor => ⟨fun h => ⟨fun a _ => h a, fun a _ => h a⟩, ?_⟩⟩
  rintro ⟨h1, h2⟩ a
  obtain ⟨n, hn, hna⟩ := htor a
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := part1 a k m ((Nat.Prime.coprime_iff_not_dvd hp).2 hm) hna
  have hm0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hn
    · exact h
  rw [h1 a₁ ⟨k, ha₁⟩, h2 a₂ ⟨m, hm0, hm, ha₂⟩, add_zero]
