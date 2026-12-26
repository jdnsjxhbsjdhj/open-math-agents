import OMAReductions.R_oeis_a297475_R1

namespace OMA.R_oeis_a297475_R1_H1_R1
open OMA.S_oeis_a297475

/-- Without three odd factors, absence of 3 from the lower endpoint forces a two-point fiber. -/
def H1 : Prop := ∀ k : ℕ, InSeq k → ¬3 ∣ sInf (S k) → ¬ (∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧ a*b*c ∣ k) → (S k).ncard = 2

/-- Keep only the remaining prime-factor configurations in the upstream parity question. -/
def H2 : Prop :=
  ∀ k : ℕ, InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ ¬3∣sInf (S k)) → (3∣sInf (S k) ∨ (∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧ a*b*c ∣ k)) →
    (S k).ncard=2 ∨ ((if 3∣sInf (S k) then 1 else 0) +
      (if 3∣k then ({y : ℕ | y∈S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0))%2=1

theorem main : H1 → H2 → OMA.R_oeis_a297475_R1.H1 := by
  intro small rest k hk bound four branch
  by_cases h : 3 ∣ sInf (S k) ∨ (∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧ a*b*c ∣ k)
  · exact rest k hk bound four branch h
  · exact Or.inl (small k hk (fun d => h (Or.inl d)) (fun d => h (Or.inr d)))
end OMA.R_oeis_a297475_R1_H1_R1
