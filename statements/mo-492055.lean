import Mathlib

/-!
Source: https://mathoverflow.net/questions/492055
Credit: @Kay0k1

Structural and closure properties of the class of Pi^0_2 singleton sets of natural
numbers, defined via computable predicates R : (N x N) x N -> Bool evaluated on
finite characteristic-function bitmask prefixes sum_{i < m+n+1} [X i] * 2^i:
(1) Every computable set is a Pi^0_2 singleton;
(2) Every computably enumerable (1-REA) set (given by a computable stage predicate
    g : N x N -> Bool with k in A <-> exists s, g (k, s) = true) is a Pi^0_2 singleton;
(3) Closure under complement (so every co-c.e. / Pi^0_1 set is also a Pi^0_2 singleton);
(4) Uniqueness of the represented set (each predicate defines at most one set).
Establishes core structural properties of Pi^0_2 singletons containing 1-REA sets;
does not classify intermediate classes between alpha-REA sets and Pi^0_2 singletons.
-/

namespace OMA.S_mo_492055

def prefixBits (X : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixBits X n + if X n then 2 ^ n else 0

theorem main :
  ∀ (IsPi02 : Set ℕ → Prop),
    (∀ A, IsPi02 A ↔
      ∃ R : (ℕ × ℕ) × ℕ → Bool,
        Computable R ∧
        ∀ X : ℕ → Bool,
          (∀ m : ℕ, ∃ n : ℕ, R ((m, n), prefixBits X (m + n + 1)) = true) ↔
          (∀ k : ℕ, X k = true ↔ k ∈ A)) →
    (∀ (A : Set ℕ) (f : ℕ → Bool), Computable f → (∀ k : ℕ, f k = true ↔ k ∈ A) → IsPi02 A) ∧
    (∀ (A : Set ℕ) (g : ℕ × ℕ → Bool),
      Computable g →
      (∀ k : ℕ, k ∈ A ↔ ∃ s : ℕ, g (k, s) = true) →
      IsPi02 A) ∧
    (∀ A : Set ℕ, IsPi02 A → IsPi02 Aᶜ) ∧
    (∀ A B : Set ℕ, ∀ R : (ℕ × ℕ) × ℕ → Bool,
      (∀ X : ℕ → Bool,
        (∀ m : ℕ, ∃ n : ℕ, R ((m, n), prefixBits X (m + n + 1)) = true) ↔
        (∀ k : ℕ, X k = true ↔ k ∈ A)) →
      (∀ X : ℕ → Bool,
        (∀ m : ℕ, ∃ n : ℕ, R ((m, n), prefixBits X (m + n + 1)) = true) ↔
        (∀ k : ℕ, X k = true ↔ k ∈ B)) →
      A = B) := by
  sorry

end OMA.S_mo_492055
