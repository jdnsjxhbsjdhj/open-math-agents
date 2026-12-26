/-
Fulton-MacPherson X[n]: diagonal blowup Rees algebras and product-ideal closure

Source: https://mathoverflow.net/questions/470858
The question asks whether the Fulton-MacPherson compactification X[n] (or more
generally a wonderful compactification) can be written as Proj_{X^n} A for an
intelligible graded O_{X^n}-algebra A. A comment suggests using the
description of X[n] as the closure of the configuration space inside the
product of blowups of all diagonals Δ_S (|S| >= 2), each being a Proj.

We formalize the exact commutative-algebraic theorem underlying this
product-of-blowups = Proj description:
1. Rees algebra of an ideal I ⊂ R (the homogeneous coordinate ring of Bl_I(Spec R)):
   Define reesSubalgebra R I ⊆ Polynomial R as {p | ∀ d, p.coeff d ∈ I^d}.
   Prove it is a genuine graded R-subalgebra of R[T] (containing all constants
   since I^0 = ⊤, closed under addition, multiplication, and R-scaling, and
   with degree-d pieces multiplying by I^d * I^e ⊆ I^{d+e}).
2. Product of ideals = Segre/diagonal blowup algebra:
   For any two ideals I, J ⊂ R and every d : ℕ, (I * J)^d = I^d * J^d, and
   hence the Rees algebra of the product ideal I * J is an R-subalgebra of
   BOTH Rees(R, I) and Rees(R, J) (modeling the blowup of I * J dominating
   both Bl_I and Bl_J as the closure of Conf_n(X) in Bl_I × Bl_J!).
3. Exact diagonal ideal of X^2 = (k^d)^2:
   For the polynomial ring k[X_0..X_{d-1}, Y_0..Y_{d-1}] (modeled via
   MvPolynomial (Fin d ⊕ Fin d) k), the diagonal ideal
   diagIdeal k d = Ideal.span {X(inl i) - X(inr i) | i : Fin d} equals
   EXACTLY the kernel of the diagonal restriction homomorphism
   diagEval k d : k[X, Y] →ₐ[k] k[X] sending both X(inl i) and X(inr i) to X i!
4. Combinatorics of the Fulton-MacPherson diagonal subsets and Segre relation:
   - The number of subsets S ⊆ Fin n with |S| >= 2 is 2^n - n - 1
     (1 for n=2, 4 for n=3, 11 for n=4).
   - For any commutative ring R, the Segre coordinates s_{ab} = x_a y_b satisfy
     the exact 2×2 minor identity s_{00} s_{11} = s_{01} s_{10}.

Not formalized: scheme-theoretic gluing of global Proj_{X^n} of the sheafified
Rees algebra or showing smoothness/normal-crossings boundary of X[n].

Conventions: Explicit universe u; Rees algebra as Subalgebra R (Polynomial R);
diagonal ideal via MvPolynomial (Fin d ⊕ Fin d) k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_470858

universe u

/-- The Rees algebra ⨁_{d ≥ 0} I^d T^d as an R-subalgebra of R[T]. -/
def reesSubalgebra (R : Type u) [CommRing R] (I : Ideal R) : Subalgebra R (Polynomial R) where
  carrier := {p | ∀ d : ℕ, p.coeff d ∈ I ^ d}
  mul_mem' := by
    intro p q hp hq d
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ ?_
    intro x hx
    have hsum : x.1 + x.2 = d := by simpa using hx
    rw [← hsum, pow_add]
    exact Ideal.mul_mem_mul (hp x.1) (hq x.2)
  one_mem' d := by
    by_cases h : d = 0
    · subst h; simp
    · simp [Polynomial.coeff_one, h]
  add_mem' hp hq d := by
    rw [Polynomial.coeff_add]
    exact (I ^ d).add_mem (hp d) (hq d)
  zero_mem' d := by simp
  algebraMap_mem' r d := by
    by_cases h : d = 0
    · subst h; simp
    · simp [Polynomial.algebraMap_eq, Polynomial.coeff_C, h]

/-- Diagonal restriction homomorphism k[X_0..X_{d-1}, Y_0..Y_{d-1}] →ₐ[k] k[X_0..X_{d-1}]. -/
noncomputable def diagEval (k : Type u) [CommRing k] (d : ℕ) :
    MvPolynomial (Fin d ⊕ Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X MvPolynomial.X)

/-- Diagonal ideal I_Δ = (X_i - Y_i | i : Fin d) inside k[X, Y]. -/
noncomputable def diagIdeal (k : Type u) [CommRing k] (d : ℕ) :
    Ideal (MvPolynomial (Fin d ⊕ Fin d) k) :=
  Ideal.span (Set.range fun i : Fin d =>
    MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i))

/-- Number of diagonal subsets S ⊆ Fin n with |S| >= 2. -/
def diagCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => 2 ≤ S.card)).card

theorem main : (∀ (R : Type u) [CommRing R] (I J : Ideal R) (d : ℕ), (I * J) ^ d = I ^ d * J ^ d ∧ reesSubalgebra R (I * J) ≤ reesSubalgebra R I ∧ reesSubalgebra R (I * J) ≤ reesSubalgebra R J) ∧ (∀ (k : Type u) [CommRing k] (d : ℕ), diagIdeal k d = RingHom.ker (diagEval k d).toRingHom) ∧ (∀ n : ℕ, diagCount n + n + 1 = 2 ^ n) ∧ (diagCount 2 = 1 ∧ diagCount 3 = 4 ∧ diagCount 4 = 11) ∧ (∀ (R : Type u) [CommRing R] (x₀ x₁ y₀ y₁ : R), (x₀ * y₀) * (x₁ * y₁) = (x₀ * y₁) * (x₁ * y₀)) := by sorry

end OMA.S_mo_470858
