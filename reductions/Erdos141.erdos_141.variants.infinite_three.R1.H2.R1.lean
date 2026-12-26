import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R1

/-! # Consecutive primes from a fixed admissible triple -/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R1_H2_R1

/-- A covering by small divisors for the ten unwanted offsets. -/
def H1 : Prop :=
  ∀ n m : ℕ, 210 * n + 151 < m → m < 210 * n + 163 → m ≠ 210 * n + 157 →
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ 7 ∧ d ∣ m

/-- A single instance of Dickson's conjecture for three linear forms.
The primes dividing 210 divide none of the constants. Every other prime
has more than three residue classes, of which at most three are forbidden. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Prime (210 * n + 151) ∧
    Nat.Prime (210 * n + 157) ∧ Nat.Prime (210 * n + 163)

lemma covering : H1 := by
  intro n m hlo hhi hne
  have offsets : m = 210 * n + 152 ∨
      m = 210 * n + 153 ∨
      m = 210 * n + 154 ∨
      m = 210 * n + 155 ∨
      m = 210 * n + 156 ∨
      m = 210 * n + 158 ∨
      m = 210 * n + 159 ∨
      m = 210 * n + 160 ∨
      m = 210 * n + 161 ∨
      m = 210 * n + 162 := by omega
  rcases offsets with h | h | h | h | h | h | h | h | h | h
  · exact ⟨2, by decide, by decide, 105 * n + 76, by omega⟩
  · exact ⟨3, by decide, by decide, 70 * n + 51, by omega⟩
  · exact ⟨2, by decide, by decide, 105 * n + 77, by omega⟩
  · exact ⟨5, by decide, by decide, 42 * n + 31, by omega⟩
  · exact ⟨2, by decide, by decide, 105 * n + 78, by omega⟩
  · exact ⟨2, by decide, by decide, 105 * n + 79, by omega⟩
  · exact ⟨3, by decide, by decide, 70 * n + 53, by omega⟩
  · exact ⟨2, by decide, by decide, 105 * n + 80, by omega⟩
  · exact ⟨7, by decide, by decide, 30 * n + 23, by omega⟩
  · exact ⟨2, by decide, by decide, 105 * n + 81, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.H2 := by
  intro cover triples N
  obtain ⟨n, hn, hp, hq, hr⟩ := triples N
  have exclude (m : ℕ) (hl : 210 * n + 151 < m) (hu : m < 210 * n + 163)
      (hne : m ≠ 210 * n + 157) : ¬ Nat.Prime m := by
    obtain ⟨d, hd, hd', hdvd⟩ := cover n m hl hu hne
    intro hm
    have := hm.eq_one_or_self_of_dvd d hdvd
    omega
  refine ⟨210 * n + 151, 1, by omega, by omega, by decide, hp, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * n + 151 + 6 * 1 = 210 * n + 157 by omega]
    exact hq
  · rw [show 210 * n + 151 + 12 * 1 = 210 * n + 163 by omega]
    exact hr
  · intro m hl hu
    exact exclude m hl (by omega) (by omega)
  · intro m hl hu
    exact exclude m (by omega) (by omega) (by omega)

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R1_H2_R1
