import OMAReductions.R_oeis_a342172_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a342172_R1_H2_R1_H2_R1

open OMA.S_oeis_a342172

def H1 : Prop := ∀ n : ℕ, 7 < n → n ≤ 8 → ∃ k < n, ∀ l < n, l ≠ k → count n (Multiset.replicate l 1) < count n (Multiset.replicate k 1)

def H2 : Prop := ∀ n : ℕ, 8 < n → ∃ k < n, ∀ l < n, l ≠ k → count n (Multiset.replicate l 1) < count n (Multiset.replicate k 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n
  · refine ⟨2, by decide, fun l hl hne => ?_⟩
    interval_cases l <;> first | contradiction | decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a342172_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 8
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a342172_R1_H2_R1_H2_R1
