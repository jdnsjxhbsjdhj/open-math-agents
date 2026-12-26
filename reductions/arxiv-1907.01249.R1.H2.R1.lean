import OMAReductions.R_arxiv_1907_01249_R1

/-!
Split tail 6 ≤ n at n = 306.
-/

namespace OMA.R_arxiv_1907_01249_R1_H2_R1

open OMA.S_arxiv_1907_01249

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → Odd n → ∃ σ : Equiv.Perm (Fin n), IsElegantPath n σ

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → Odd n → ∃ σ : Equiv.Perm (Fin n), IsElegantPath n σ

theorem main : H1 → H2 → OMA.R_arxiv_1907_01249_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_1907_01249_R1_H2_R1
