import OMAStatements.S_mo_121105
import Mathlib

open OMA.S_mo_121105

theorem OMA.solution : type_of% @OMA.S_mo_121105.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k d hd
    have hpow : 2 ^ k ≤ ∏ i : Fin k, d i := by
      calc 2 ^ k = ∏ _i : Fin k, (2 : ℕ) := by simp
        _ ≤ ∏ i : Fin k, d i := Finset.prod_le_prod' fun i _ => hd i
    have hlog : k ≤ Nat.log 2 (∏ i : Fin k, d i) :=
      Nat.le_log_of_pow_le (by omega) hpow
    exact ⟨hpow, hlog⟩
  · intro k D hk hprime ⟨d, hd, hprod⟩
    have hd0 : d ⟨0, by omega⟩ ∣ D := by
      rw [← hprod]; exact Finset.dvd_prod_of_mem d (Finset.mem_univ _)
    rcases hprime.eq_one_or_self_of_dvd _ hd0 with h1 | hself
    · have := hd ⟨0, by omega⟩; omega
    · have hrest : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), d i = 1 := by
        have hmul := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
        rw [hself, hprod] at hmul
        have hDpos : 0 < D := hprime.pos
        exact Nat.eq_of_mul_eq_mul_left hDpos (by simpa using hmul)
      have hge2 : 2 ≤ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), d i := by
        have hne : (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).Nonempty :=
          ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
        obtain ⟨j, hj⟩ := hne
        have h1' : 2 ≤ d j := hd j
        have h2' : d j ∣ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), d i :=
          Finset.dvd_prod_of_mem d hj
        exact le_trans h1' (Nat.le_of_dvd (by rw [hrest]; omega) h2')
      omega
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨d, hd, hprod⟩
      rw [Fin.prod_univ_two] at hprod
      have h0 := hd 0; have h1 := hd 1
      nlinarith
    · rintro ⟨d, hd, hprod⟩
      rw [Fin.prod_univ_three] at hprod
      have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
      have hge8 : 8 ≤ d 0 * d 1 * d 2 := by
        calc 8 = 2 * 2 * 2 := by norm_num
          _ ≤ d 0 * d 1 * d 2 := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
      omega
    · intro d hd hprod
      rw [Fin.prod_univ_two] at hprod
      have h0 := hd 0; have h1 := hd 1
      constructor <;> nlinarith
  · intro k n d hd
    have hsum_cast : (∑ i : Fin k, (d i : ℤ)) = ((∑ i : Fin k, d i : ℕ) : ℤ) := by
      push_cast; rfl
    have hsum_ge : 2 * k ≤ ∑ i : Fin k, d i := by
      calc 2 * k = ∑ _i : Fin k, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ i : Fin k, d i := Finset.sum_le_sum fun i _ => hd i
    unfold canonShift
    rw [hsum_cast]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro k n hkn; omega
  · intro d hd; omega
  · intro d₁ d₂ h1 h2 hprod
    have hge4 : 4 ≤ d₁ + d₂ := by nlinarith
    have hnonneg : (0 : ℤ) ≤ (d₁ * d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ) - 4) := by
      have : (0 : ℤ) ≤ (d₁ : ℤ) + (d₂ : ℤ) - 4 := by omega
      positivity
    exact ⟨hnonneg, by linarith⟩
