import OMAReductions.R_Erdos393_erdos_393_R1_H2_R2

/-!
Split tail 0 < d at d = 20.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1

open Finset
open scoped Nat

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 20 → ∃ k : ℕ, ∀ x : ℕ, 0 < x → x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

def H2 : Prop :=
  ∀ d : ℕ, 20 < d → ∃ k : ℕ, ∀ x : ℕ, 0 < x → x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H2_R2.H2 := by
  intro h1 h2 d hd
  by_cases hle : d ≤ 20
  · exact h1 d hd hle
  · exact h2 d (by omega)

end OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1
