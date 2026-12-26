import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 2 < p →
    0 ≤ 5 * (∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2*a < p)).filter
          (fun a => 3 ≤ p/a),
          ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a*j/(p % a))) +
      ∑ a ∈ (Ico 1 p).filter Odd, ((p/a : ℕ) : ℤ)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 2 < p →
    0 ≤ 5 * (∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2*a < p)).filter
          (fun a => 3 ≤ p/a),
          ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a*j/(p % a))) +
      ∑ a ∈ (Ico 1 p).filter Odd, ((p/a : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1
