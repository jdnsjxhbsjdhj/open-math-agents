import OMAReductions.R_oeis_a224242_R2_H4_R1
import Mathlib

namespace OMA.R_oeis_a224242_R2_H4_R1_H2_R1

open OMA.S_oeis_a224242

def H1 : Prop :=
  ∀ N : ℕ, 300 < N → N < 263160 → ∃ k : ℕ, N < k ∧ P k ∧
    ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k = B*q →
      B^3 ≤ k^2 ^^^ (k+1)^2 ∧ B^3 < 8*(k+1)

def H2 : Prop :=
  ∀ N : ℕ, 263160 ≤ N → ∃ k : ℕ, N < k ∧ P k ∧
    ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k = B*q →
      B^3 ≤ k^2 ^^^ (k+1)^2 ∧ B^3 < 8*(k+1)

theorem H1_holds : H1 := by
  intro N hlo hhi
  refine ⟨263160, hhi, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨1255, by decide⟩
  · exact ⟨745, by decide⟩
  · intro B q hB h64 hq hk
    obtain ⟨s, rfl⟩ := hB
    have hdvd : 2 ^ s ∣ 263160 := ⟨q, hk⟩
    have h16 : 2 ^ 4 ∣ 2 ^ s := pow_dvd_pow 2 (by
      have : 6 ≤ s := by
        by_contra h
        have : s ≤ 5 := by omega
        have : 2 ^ s ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) this
        omega
      omega)
    have : 16 ∣ 263160 := dvd_trans h16 hdvd
    norm_num at this

theorem main : H1 → H2 → OMA.R_oeis_a224242_R2_H4_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hlt : N < 263160
  · exact h1 N hlo hlt
  · exact h2 N (by omega)

end OMA.R_oeis_a224242_R2_H4_R1_H2_R1
