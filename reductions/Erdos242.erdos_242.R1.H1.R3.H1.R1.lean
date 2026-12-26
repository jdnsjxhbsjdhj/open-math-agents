import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p%24=1 →
    (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →
    (∀ q a b : ℕ, q.Prime → 7 < q → q < p → q%4=3 → q ∣ p^2+1-p →
      a ∣ ((p+q)/4) → b ∣ ((p+q)/4) → (a : ZMod q)^3=(b : ZMod q)^3 → (a : ZMod q)=(b : ZMod q)) →
    ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧
      ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p%24=1 →
    (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →
    (∀ q a b : ℕ, q.Prime → 7 < q → q < p → q%4=3 → q ∣ p^2+1-p →
      a ∣ ((p+q)/4) → b ∣ ((p+q)/4) → (a : ZMod q)^3=(b : ZMod q)^3 → (a : ZMod q)=(b : ZMod q)) →
    ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧
      ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R3.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R1
