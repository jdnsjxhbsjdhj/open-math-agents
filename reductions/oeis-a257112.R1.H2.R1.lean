import OMAReductions.R_oeis_a257112_R1

-- Reduction oeis-a257112.R1.H2.R1 of step oeis-a257112.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split surjectivity of A257112 (`oeis-a257112.R1.H2`) by settling the nine seeded values `1..9`
directly from `initVal` (`a 1 = 1, a 2 = 2, a 11 = 3, a 4 = 4, a 15 = 5, a 6 = 6, a 19 = 7,
a 8 = 8, a 23 = 9`) and splitting `m ≥ 10` into primes and composites:

* `H1`: every prime `p ≥ 10` occurs in the spiral (the single-prime-factor bottleneck under
  the distance-2 non-coprimality rule).
* `H2`: every composite `m ≥ 10` occurs in the spiral.
-/

namespace OMA.R_oeis_a257112_R1_H2_R1

open OMA.S_oeis_a257112

private lemma a_of_initVal (k : ℕ) (hk : initVal k ≠ 0) : a (k + 1) = initVal k := by
  have hlen : (tab k).length = k := OMA.R_oeis_a257112_R1.tab_length k
  simp only [a, Nat.add_sub_cancel, tab, next, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
  simp [if_pos hk]

/-- Every prime `p ≥ 10` occurs in A257112. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ≤ p → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Every composite integer `m ≥ 10` occurs in A257112. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ≤ m → ¬ m.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a257112_R1.H2 := by
  intro h1 h2 m hm
  by_cases h10 : 10 ≤ m
  · by_cases hp : m.Prime
    · exact h1 m hp h10
    · exact h2 m h10 hp
  · interval_cases m
    · exact ⟨1, by decide, a_of_initVal 0 (by decide)⟩
    · exact ⟨2, by decide, a_of_initVal 1 (by decide)⟩
    · exact ⟨11, by decide, a_of_initVal 10 (by decide)⟩
    · exact ⟨4, by decide, a_of_initVal 3 (by decide)⟩
    · exact ⟨15, by decide, a_of_initVal 14 (by decide)⟩
    · exact ⟨6, by decide, a_of_initVal 5 (by decide)⟩
    · exact ⟨19, by decide, a_of_initVal 18 (by decide)⟩
    · exact ⟨8, by decide, a_of_initVal 7 (by decide)⟩
    · exact ⟨23, by decide, a_of_initVal 22 (by decide)⟩

end OMA.R_oeis_a257112_R1_H2_R1
