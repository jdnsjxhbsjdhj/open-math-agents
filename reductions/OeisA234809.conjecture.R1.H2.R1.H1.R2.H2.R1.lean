import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H1_R2

/-!
Split tail 4000 < n at n = 5000.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 5000 → Even n → n%3≠0 → ¬ (n-1).Prime →
    (¬ ∃ s c : ℕ, s.Prime ∧ 3<s ∧ (c=1 ∨ c=5 ∨ c=7) ∧
       n=3*s+c ∧ (2*s+5).Prime ∧ (n-(s+2)).Prime) →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ q<p ∧ 2*n+1=2*p+q ∧
      r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ q+1=2*(r+s) ∧ (r-1)*(s-1)<p

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n → n%3≠0 → ¬ (n-1).Prime →
    (¬ ∃ s c : ℕ, s.Prime ∧ 3<s ∧ (c=1 ∨ c=5 ∨ c=7) ∧
       n=3*s+c ∧ (2*s+5).Prime ∧ (n-(s+2)).Prime) →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ q<p ∧ 2*n+1=2*p+q ∧
      r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ q+1=2*(r+s) ∧ (r-1)*(s-1)<p

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H2_R1
