import Mathlib

/-!
# Infinity-operads and Day convolution in Goodwillie calculus

Source: https://arxiv.org/abs/1801.03467

Algebraic Goodwillie calculus for polynomial functors over an arbitrary commutative ring `R`,
establishing the Faà di Bruno / operadic composition-product chain rule for Goodwillie
derivatives, the monoidal associativity and unit laws of the composition product of symmetric
sequences, the Day convolution product rule for derivatives of pointwise products, and right
distributivity of the operadic composition product over Day convolution.
-/

namespace OMA.S_arxiv_1801_03467

/-- The `n`-th Goodwillie derivative `∂_n p = p^{(n)}(0)` of a polynomial functor `p ∈ R[X]`. -/
noncomputable def goodwillieDeriv {R : Type} [CommRing R] (p : Polynomial R) (n : ℕ) : R :=
  (Polynomial.derivative^[n] p).eval 0

/-- The Goodwillie derivatives `∂_* Id` of the identity functor `X ∈ R[X]`. -/
def idDeriv (R : Type) [CommRing R] (n : ℕ) : R :=
  if n = 1 then 1 else 0

/-- The operadic composition product `(A ∘ B)_n` of symmetric sequences `A, B : ℕ → R`,
defined as the sum over all set partitions `π` of `Fin n`. -/
noncomputable def compProduct {R : Type} [CommRing R] (A B : ℕ → R) (n : ℕ) : R :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    A π.parts.card * ∏ b ∈ π.parts, B b.card

/-- The Day convolution `(A ⋆ B)_n` of symmetric sequences `A, B : ℕ → R`,
defined as the sum over all bipartitions `(s, univ \ s)` of `Fin n`. -/
def dayConv {R : Type} [CommRing R] (A B : ℕ → R) (n : ℕ) : R :=
  ∑ s : Finset (Fin n), A s.card * B (Finset.univ \ s).card

/-- Algebraic Goodwillie chain rule and Day convolution laws over every commutative ring `R`:
1. Chain rule: for all `p, q ∈ R[X]` with `q(0) = 0` and all `n : ℕ`,
   `∂_n(p ∘ q) = (∂_* p ∘_G ∂_* q)_n`.
2. Identity derivatives: `∂_n(Id) = idDeriv R n` for all `n : ℕ`.
3. Unit laws: `idDeriv R` is a right unit on all sequences and a left unit on reduced
   sequences (`A 0 = 0`) under `compProduct`.
4. Operadic associativity: `(A ∘_G B) ∘_G C = A ∘_G (B ∘_G C)` for all `A, B, C : ℕ → R`.
5. Day convolution Leibniz rule: `∂_n(p * q) = (∂_* p ⋆ ∂_* q)_n` for all `p, q ∈ R[X]`.
6. Right distributivity of composition product over Day convolution:
   `((A ⋆ B) ∘_G C)_n = ((A ∘_G C) ⋆ (B ∘_G C))_n` for all `A, B, C : ℕ → R`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (p q : Polynomial R), q.eval 0 = 0 → ∀ n : ℕ,
      goodwillieDeriv (p.comp q) n =
        compProduct (goodwillieDeriv p) (goodwillieDeriv q) n) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ),
      goodwillieDeriv (Polynomial.X : Polynomial R) n = idDeriv R n) ∧
    (∀ (R : Type) [CommRing R] (A : ℕ → R) (n : ℕ),
      compProduct A (idDeriv R) n = A n ∧
      (A 0 = 0 → compProduct (idDeriv R) A n = A n)) ∧
    (∀ (R : Type) [CommRing R] (A B C : ℕ → R) (n : ℕ),
      compProduct (compProduct A B) C n = compProduct A (compProduct B C) n) ∧
    (∀ (R : Type) [CommRing R] (p q : Polynomial R) (n : ℕ),
      goodwillieDeriv (p * q) n = dayConv (goodwillieDeriv p) (goodwillieDeriv q) n) ∧
    (∀ (R : Type) [CommRing R] (A B C : ℕ → R) (n : ℕ),
      compProduct (dayConv A B) C n =
        dayConv (compProduct A C) (compProduct B C) n) := by
  sorry

end OMA.S_arxiv_1801_03467
