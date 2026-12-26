import Mathlib

/- Algebraic structure of the positive-depth congruence filtration on GL_n(R)
modulo an ideal power I^r (the Moy-Prasad / generalized Deligne-Lusztig kernel).
For any commutative ring R, ideal I, level r, and m >= 1 with 2*m >= r,
the congruence subgroup K_m = {1 + A : A in M_n(I^m)} inside M_n(R/I^r)
is abelian and isomorphic as a group to the additive group M_n(I^m / I^r).
More precisely, for any commutative ring S and ideal-squared-zero elements
x, y in S (representing pi^m * A in R / pi^r R with 2*m >= r):
  (1) (1 + A) * (1 + B) = 1 + (A + B),
  (2) (1 + A) * (1 + (-A)) = 1 and (1 + (-A)) * (1 + A) = 1,
  (3) (1 + A) * (1 + B) = (1 + B) * (1 + A) (K_m is abelian),
  (4) conjugation by any unit g in GL_n(S) satisfies g * (1 + A) * g^(-1) = 1 + g * A * g^(-1)
      (intertwining multiplication in K_m with the adjoint action on M_n), and
  (5) the commutator of two congruence matrices 1 + A and 1 + B with entries in
      I^a and I^b satisfies (1+A)(1+B) - (1+B)(1+A) = A*B - B*A, whose entries
      lie in I^(a+b).
Scope note: formalizes the exact matrix algebra of the Moy-Prasad congruence
layers (abelianness, additive isomorphism, adjoint equivariance, and commutator
filtration [K_a, K_b] <= K_{a+b}) over any commutative ring and dimension n;
does not construct generalized Deligne-Lusztig varieties or l-adic cohomology. -/
namespace OMA.S_mo_49402

abbrev MatN (n : ℕ) (S : Type*) := Matrix (Fin n) (Fin n) S

def hasEntriesIn {n : ℕ} {S : Type*} [CommRing S] (I : Ideal S) (A : MatN n S) : Prop :=
  ∀ i j : Fin n, A i j ∈ I

theorem main : ∀ (n : ℕ) (S : Type) [CommRing S] (I J : Ideal S),
    (∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn J B →
      hasEntriesIn (I * J) (A * B)) ∧
    (∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn J B →
      (1 + A) * (1 + B) - (1 + B) * (1 + A) = A * B - B * A ∧
      hasEntriesIn (I * J) ((1 + A) * (1 + B) - (1 + B) * (1 + A))) ∧
    (I * I = ⊥ →
      (∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn I B →
        (1 + A) * (1 + B) = 1 + (A + B) ∧
        (1 + A) * (1 + B) = (1 + B) * (1 + A)) ∧
      (∀ A : MatN n S, hasEntriesIn I A →
        (1 + A) * (1 - A) = 1 ∧ (1 - A) * (1 + A) = 1) ∧
      (∀ (g : (MatN n S)ˣ) (A : MatN n S),
        (g : MatN n S) * (1 + A) * (↑g⁻¹ : MatN n S) =
          1 + (g : MatN n S) * A * (↑g⁻¹ : MatN n S))) := by
  sorry

end OMA.S_mo_49402
