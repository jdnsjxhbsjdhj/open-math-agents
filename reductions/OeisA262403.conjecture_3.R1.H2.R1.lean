import OMAReductions.R_OeisA262403_conjecture_3_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA262403_conjecture_3_R1_H2_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 0 < m → 0 < n → (10000 < m ∨ 10000 < n) →
    OeisA262403.primeCountTriangular m = OeisA262403.primeCountTriangular n → m = n

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 0 < m → 0 < n → (10000 < m ∨ 10000 < n) →
    OeisA262403.primeCountTriangular m = OeisA262403.primeCountTriangular n → m = n

theorem main : H1 → H2 → OMA.R_OeisA262403_conjecture_3_R1.H2 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_OeisA262403_conjecture_3_R1_H2_R1
