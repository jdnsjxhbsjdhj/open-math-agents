import OMAReductions.R_mo_322271_R1_H1_R1

/-!
Split H1 interval 14617 < n at n = 15617.
-/

namespace OMA.R_mo_322271_R1_H1_R1_H1_R1

open OMA.S_mo_322271

def H1 : Prop :=
  ∀ n : ℕ, 14617 < n → n ≤ 15617 → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun x _ _ => x % 2 = n % 2)

def H2 : Prop :=
  ∀ n : ℕ, 15617 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun x _ _ => x % 2 = n % 2)

theorem main : H1 → H2 → OMA.R_mo_322271_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 15617
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_322271_R1_H1_R1_H1_R1
