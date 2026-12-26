import OMAReductions.R_OeisA219055_conjecture_2_R2

/-!
Split H2 at A = 300.
-/

namespace OMA.R_OeisA219055_conjecture_2_R2_H2_R1

def H1 : Prop :=
  ∀ A B : ℕ, A ≤ 300 → ∃ N : ℕ, ∀ n ≥ N, n%2=1 →
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧
        (q+6*B).Prime ∧ n=p+2*(q+6*B)

def H2 : Prop :=
  ∀ A B : ℕ, 300 < A → ∃ N : ℕ, ∀ n ≥ N, n%2=1 →
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧
        (q+6*B).Prime ∧ n=p+2*(q+6*B)

theorem main : H1 → H2 → OMA.R_OeisA219055_conjecture_2_R2.H2 := by
  intro h1 h2 A B
  by_cases hle : A ≤ 300
  · exact h1 A B hle
  · exact h2 A B (by omega)

end OMA.R_OeisA219055_conjecture_2_R2_H2_R1
