import OMAReductions.R_oeis_a085450_R1

namespace OMA.R_oeis_a085450_R1_H2_R1

open OMA.S_oeis_a085450

/-- Unconditional infinite family closure: `m = 25` divides `∑_{k=1}^{25} pr(k)^n` for every `n > 3` with `n % 20 ∈ {3, 5, 7, 11, 15, 19}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n % 20 ∈ ({3, 5, 7, 11, 15, 19} : Finset ℕ) →
    25 ∣ ∑ k ∈ Finset.Icc 1 25, pr k ^ n

/-- Remaining residue classes modulo `20` outside `{3, 5, 7, 11, 15, 19}` for `n > 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n % 20 ∉ ({3, 5, 7, 11, 15, 19} : Finset ℕ) →
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, pr k ^ n

theorem main : H1 → H2 → OMA.R_oeis_a085450_R1.H2 := by
  intro h1 h2 n hn
  by_cases hmem : n % 20 ∈ ({3, 5, 7, 11, 15, 19} : Finset ℕ)
  · exact ⟨25, by decide, h1 n hn hmem⟩
  · exact h2 n hn hmem

end OMA.R_oeis_a085450_R1_H2_R1
