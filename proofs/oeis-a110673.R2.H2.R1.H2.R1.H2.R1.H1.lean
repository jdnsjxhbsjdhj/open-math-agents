import OMAReductions.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Put the upper bound first so the kernel only tests divisors up to √p.
private theorem prime_iff {p : ℕ} :
    p.Prime ↔ 2 ≤ p ∧ ∀ d ≤ p.sqrt, 2 ≤ d → ¬ d ∣ p := by
  rw [Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ =>
    ⟨fun h d hd h₂ => h d h₂ hd, fun h d h₂ hd => h d hd h₂⟩

-- The sum representation holds throughout the interval, even without the
-- hypothesis excluding a difference of two primes.
private theorem pairs : ∀ i : Fin 300,
    ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61] : List ℕ),
      p.Prime ∧ (226 + 4 * i.val - p).Prime ∧ p ≤ 226 + 4 * i.val := by
  simp only [prime_iff]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi _
  let i : Fin 300 := ⟨m - 56, by omega⟩
  have heq : 226 + 4 * i.val = 4 * m + 2 := by
    change 226 + 4 * (m - 56) = 4 * m + 2
    omega
  obtain ⟨p, _, hp, hq, hle⟩ := pairs i
  rw [heq] at hq hle
  exact ⟨p, 4 * m + 2 - p, hp, hq, Nat.add_sub_of_le hle⟩
