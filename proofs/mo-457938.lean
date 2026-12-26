import OMAStatements.S_mo_457938

namespace OMA_Helpers

lemma sq_form (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ∃ q : ℤ, (p : ℤ) ^ 2 - 1 = 3 * q := by
  have h : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  have h' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h' with h' | h'
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 3 * k + 1 := ⟨(p : ℤ) / 3, by omega⟩
    exact ⟨3 * k ^ 2 + 2 * k, by rw [hk]; ring⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 3 * k + 2 := ⟨(p : ℤ) / 3, by omega⟩
    exact ⟨3 * k ^ 2 + 4 * k + 1, by rw [hk]; ring⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_457938.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    dsimp only
    ring
  · intro p
    have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    apply Int.dvd_of_emod_eq_zero
    rcases h with h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
  · intro p hp h3
    obtain ⟨q, hq⟩ := OMA_Helpers.sq_form p hp h3
    have hp3 : (3 : ℤ) < p := by exact_mod_cast h3
    have hqpos : 0 < q := by nlinarith
    have hc : OMA.S_mo_457938.c4 p = -(p : ℤ) * q := by
      unfold OMA.S_mo_457938.c4
      have : (p : ℤ) - (p : ℤ) ^ 3 = 3 * (-(p : ℤ) * q) := by
        linear_combination (-(p : ℤ)) * hq
      rw [this]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    have hneg : OMA.S_mo_457938.c4 p < 0 := by
      rw [hc]
      nlinarith
    refine ⟨⟨q, hq⟩, ?_, hneg, hneg.ne⟩
    rw [hc, hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro p hp h3 hd
    obtain ⟨q, hq⟩ := OMA_Helpers.sq_form p hp h3
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hd
    obtain ⟨r, hr⟩ := hd
    have h1 : (p : ℤ) ∣ 1 := ⟨p - 3 * r, by rw [hr] at hq; linear_combination -hq⟩
    have := Int.le_of_dvd (by norm_num) h1
    omega
  · intro M _ p m a b h1 h2 h3
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact h3 (dvd_zero _)
    · intro h
      rw [h, zero_add] at h2
      exact h3 ((h1 m).1 h2)
