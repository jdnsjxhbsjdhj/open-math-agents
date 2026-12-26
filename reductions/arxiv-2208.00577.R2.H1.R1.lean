import OMAReductions.R_arxiv_2208_00577_R2

/-!
Split H1 at r = 300.
-/

namespace OMA.R_arxiv_2208_00577_R2_H1_R1

open OMA.S_arxiv_2208_00577
open Finset

def H1 : Prop :=
  ∀ r s : ℕ, r ≤ 300 → 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
    (∑ x ∈ paths r s, qtMonomial (area x) (dinv x)) =
    ∑ x ∈ paths r s, qtMonomial (dinv x) (area x)

def H2 : Prop :=
  ∀ r s : ℕ, 300 < r → 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
    (∑ x ∈ paths r s, qtMonomial (area x) (dinv x)) =
    ∑ x ∈ paths r s, qtMonomial (dinv x) (area x)

theorem main : H1 → H2 → OMA.R_arxiv_2208_00577_R2.H1 := by
  intro h1 h2 r s
  by_cases hle : r ≤ 300
  · exact h1 r s hle
  · exact h2 r s (by omega)

end OMA.R_arxiv_2208_00577_R2_H1_R1
