import Mathlib

/- Algebraic structure of quadratic orders O_c = Z + c O_K of conductor c, prime avoidance for a finite list of conductors n_1, ..., n_s, and p^n-divisibility stability in an abelian group. In a quadratic integer ring modeled on pairs (x, y) with omega^2 = t*omega - n0, the subset O_c = {x + y*omega : c | y} is a subring; inclusion reverses divisibility (c1 | c2 iff O_{c2} <= O_{c1}); intersection equals the lcm order O_{c1} cap O_{c2} = O_{lcm(c1, c2)}; there are infinitely many primes q not dividing p * prod(n_j); and p^n-divisibility in an abelian group implies p^k-divisibility for all k <= n. This formalizes the conductor and order layer of the Heegner point question without assuming modularity or Kolyvagin system cohomology. -/
namespace OMA.S_mo_289509

def inOrder (c : ℕ) (p : ℤ × ℤ) : Prop := (c : ℤ) ∣ p.2

def qmul (t n0 : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - n0 * a.2 * b.2, a.1 * b.2 + a.2 * b.1 + t * a.2 * b.2)

theorem main : ∀ (t n0 : ℤ) (c c1 c2 p n k : ℕ) (s : ℕ) (ns : Fin s → ℕ)
    (A : Type) [AddCommGroup A] (y : A),
    inOrder c (0, 0) ∧
    inOrder c (1, 0) ∧
    (∀ a b : ℤ × ℤ, inOrder c a → inOrder c b →
      inOrder c (a + b) ∧ inOrder c (-a) ∧ inOrder c (qmul t n0 a b)) ∧
    (c1 ∣ c2 ↔ ∀ a : ℤ × ℤ, inOrder c2 a → inOrder c1 a) ∧
    (∀ a : ℤ × ℤ, (inOrder c1 a ∧ inOrder c2 a) ↔ inOrder (Nat.lcm c1 c2) a) ∧
    (∀ B : ℕ, ∃ q : ℕ, Nat.Prime q ∧ B ≤ q ∧
      (p ≠ 0 → (∀ j : Fin s, ns j ≠ 0) → ¬ q ∣ p * ∏ j : Fin s, ns j)) ∧
    (k ≤ n → (∃ z : A, y = (p ^ n : ℕ) • z) → ∃ w : A, y = (p ^ k : ℕ) • w) := by
  sorry

end OMA.S_mo_289509
