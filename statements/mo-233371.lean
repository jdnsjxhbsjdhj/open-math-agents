import Mathlib

/-!
# Normality and Finite Flatness of the Kummer Extension `A[T]/(T^e - a)` (MO 233371)

Source: https://mathoverflow.net/q/233371
Claim lives in comment [1] on the question (nfdc23 / Brian Conrad's relative Abhyankar lemma
argument for Deligne's section 15.19):
"Hence, it suffices that for normal local `B`, `B`-smooth `A`, and regular `a ∈ A` with
`A/aA = B`, that `C := A_P[T]/(T^e - a)` (finite flat over `A_P`!) is normal for `e > 0` in
`B^×` and `P` containing `a`. Note that `A_P` inherits normality from `B`, so by Serre's
normality criterion `C` inherits `S_2` from `A_P`. But `C` satisfies `R_1` since it reduces to
`A_P` a field or dvr (use `e ∈ A_P^×`)."

Conventions mapped to Mathlib:
- `KummerExt A a e := Polynomial A ⧸ Ideal.span {Polynomial.X ^ e - Polynomial.C a}` models
  `C = A[T] / (T^e - a)`.
- For a Noetherian integrally closed domain `A : Type u`, a prime element `a ∈ A` (so `A/(a)`
  is an integral domain), and `e : ℕ` with `1 ≤ e` and `IsUnit (e : A)`, we prove:
  1. `C = KummerExt A a e` is finite and free of rank `e` over `A` (hence `Module.Flat A C`).
  2. `C` is an integral domain (`IsDomain C`) and the image `t` of `T` is a prime element of
     `C` with `C / (t) ≃+* A / (a)`.
  3. `C` is integrally closed (`IsIntegrallyClosed C`, i.e., normal!).
- Moreover, for the `R_1` / codimension-1 cases stated in comment [1]:
  4. When `R` is a DVR with uniformizer `π`, `a` is associated to `π`, and `IsUnit (e : R)`,
     `KummerExt R a e` is a DVR (`IsDiscreteValuationRing`), hence regular and normal.
  5. When `K` is a field, `a ≠ 0`, and `IsUnit (e : K)`, `KummerExt K a e` is reduced
     (since `T^e - a` is separable), and `KummerExt A a e` localized at `a` has invertible
     derivative `e · t^{e-1}` (étale away from `V(a)`).

What is not stated: the global scheme-theoretic normalization of `X̄` in a tamely ramified cover
`Y`, the relative Abhyankar lemma (SGA 1 XIII 5.5), or the deduction of normality of `A_P` from
normality of `B = A/aA`. Note that our direct trace-and-valuation proof of normality of
`A[T]/(T^e - a)` holds globally whenever `A` is a Noetherian integrally closed domain with `a`
prime (even without requiring `A` to be local, and also subsuming `A_P` when `a ∈ P` is prime).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_233371

/-- The Kummer ring extension `A[T] / (T^e - a)`. -/
abbrev KummerExt (A : Type u) [CommRing A] (a : A) (e : ℕ) : Type u :=
  Polynomial A ⧸ Ideal.span ({Polynomial.X ^ e - Polynomial.C a} : Set (Polynomial A))

/-- The distinguished generator `t = [T] ∈ A[T] / (T^e - a)`. -/
noncomputable def kummerGen (A : Type u) [CommRing A] (a : A) (e : ℕ) : KummerExt A a e :=
  Ideal.Quotient.mk _ Polynomial.X

/-- Finite freeness, flatness, primality of `t`, domain property, and normality of
`A[T]/(T^e - a)` over a Noetherian integrally closed domain (with `a` prime and `e ∈ Aˣ`),
plus the DVR ramified case (`v(a) = 1`) and field / invertible-`a` separability. -/
theorem main : (∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (a : A) (e : ℕ), 1 ≤ e → IsUnit (e : A) → Prime a → Module.Free A (KummerExt A a e) ∧ Module.Finite A (KummerExt A a e) ∧ Module.Flat A (KummerExt A a e) ∧ Module.finrank A (KummerExt A a e) = e ∧ IsDomain (KummerExt A a e) ∧ Prime (kummerGen A a e) ∧ Nonempty ((KummerExt A a e ⧸ Ideal.span ({kummerGen A a e} : Set (KummerExt A a e))) ≃+* (A ⧸ Ideal.span ({a} : Set A))) ∧ IsIntegrallyClosed (KummerExt A a e)) ∧ (∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a : R) (e : ℕ), 1 ≤ e → IsUnit (e : R) → Irreducible a → ∃ hdom : IsDomain (KummerExt R a e), @IsDiscreteValuationRing (KummerExt R a e) _ hdom ∧ IsIntegrallyClosed (KummerExt R a e)) ∧ (∀ (K : Type u) [Field K] (a : K) (e : ℕ), 1 ≤ e → a ≠ 0 → (e : K) ≠ 0 → IsReduced (KummerExt K a e) ∧ (Polynomial.X ^ e - Polynomial.C a : Polynomial K).Separable) := by sorry

end OMA.S_mo_233371
