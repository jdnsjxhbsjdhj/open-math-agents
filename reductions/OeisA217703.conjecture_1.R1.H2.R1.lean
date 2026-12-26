import OMAReductions.R_OeisA217703_conjecture_1_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_OeisA217703_conjecture_1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA217703_conjecture_1_R1_H2_R1
