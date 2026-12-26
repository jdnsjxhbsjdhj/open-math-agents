import OMAReductions.R_oeis_a100593_R3_H1_R1_H2_R1
import Mathlib

-- Put the upper bound first so the kernel only tests divisors up to √p.
private theorem prime_iff {p : ℕ} :
    p.Prime ↔ 2 ≤ p ∧ ∀ d ≤ p.sqrt, 2 ≤ d → ¬ d ∣ p := by
  rw [Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ =>
    ⟨fun h d hd h₂ => h d h₂ hd, fun h d h₂ hd => h d hd h₂⟩

-- The even numbers in this interval are exactly 168 + 2i for 0 ≤ i < 150.
private theorem pairs : ∀ i : Fin 150,
    ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p.Prime ∧ (168 + 2 * i.val - p).Prime ∧ 2 * p ≤ 168 + 2 * i.val := by
  simp only [prime_iff]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a100593_R3_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  rw [Nat.even_iff] at heven
  let i : Fin 150 := ⟨(n - 168) / 2, by omega⟩
  have heq : 168 + 2 * i.val = n := by
    change 168 + 2 * ((n - 168) / 2) = n
    omega
  obtain ⟨p, _, hp, hq, hle⟩ := pairs i
  rw [heq] at hq hle
  exact ⟨p, n - p, hp, hq, by omega, by omega⟩
