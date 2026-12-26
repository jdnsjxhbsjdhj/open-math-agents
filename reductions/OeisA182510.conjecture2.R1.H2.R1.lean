import OMAReductions.R_OeisA182510_conjecture2_R1

/-!
Split tail 3000000 < n at n = 3001000.
-/

namespace OMA.R_OeisA182510_conjecture2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3000000 < n → n ≤ 3001000 → ((Finset.range n).filter (fun k => OeisA182510.a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < OeisA182510.a k)).card

def H2 : Prop :=
  ∀ n : ℕ, 3001000 < n → ((Finset.range n).filter (fun k => OeisA182510.a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < OeisA182510.a k)).card

theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA182510_conjecture2_R1_H2_R1
