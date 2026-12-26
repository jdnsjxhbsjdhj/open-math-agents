import OMAReductions.R_Erdos556_erdos_556_R2

/-!
Split tail 5 ≤ n at n = 305.
-/

namespace OMA.R_Erdos556_erdos_556_R2_H2_R1

open SimpleGraph
open SimpleGraph
open scoped SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∀ A B : SimpleGraph (Fin (4 * n - 3)),
    Maximal (fun G => ¬ cycleGraph n ⊑ G) A →
    Maximal (fun G => ¬ cycleGraph n ⊑ G) B →
    cycleGraph (n - 1) ⊑ A →
    A.IndepSetFree (2 * n - 1) → B.IndepSetFree (2 * n - 1) →
    cycleGraph n ⊑ (A ⊔ B)ᶜ

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ A B : SimpleGraph (Fin (4 * n - 3)),
    Maximal (fun G => ¬ cycleGraph n ⊑ G) A →
    Maximal (fun G => ¬ cycleGraph n ⊑ G) B →
    cycleGraph (n - 1) ⊑ A →
    A.IndepSetFree (2 * n - 1) → B.IndepSetFree (2 * n - 1) →
    cycleGraph n ⊑ (A ⊔ B)ᶜ

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos556_erdos_556_R2_H2_R1
