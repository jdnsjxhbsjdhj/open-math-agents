import Mathlib

/-!
# Formal Additive vs. Multiplicative Groups as Formal Schemes and Formal Groups (MO 382919)

Source: https://mathoverflow.net/q/382919
Claims live in Question body and Comment C[1]:
- Question asks why preorientations of the additive formal group `Ĝ_a` over `ℤ` match those of the
  multiplicative formal group `Ĝ_m` over `ℤ` (classified by `ℤ[ℂℙ^∞]`).
- Comment C[1] explains: a preorientation depends only on the underlying formal scheme together
  with a base point, and over `ℤ` the formal additive and multiplicative groups are isomorphic as
  formal schemes via `t ↦ t + 1`.

Conventions mapped to Mathlib:
- On any commutative ring `A : Type u`, the functors of points of `Ĝ_a` and `Ĝ_m` are:
  - `GaPts A := { x : A // IsNilpotent x }` with group law `(x, y) ↦ x + y`, unit `0`, inverse `-x`.
  - `GmPts A := { u : A // IsNilpotent (u - 1) }` with group law `(u, v) ↦ u * v`, unit `1`, and
    inverse given by `IsNilpotent.isUnit_add_one` / truncated geometric series.
- We prove:
  1. Pointed formal-scheme isomorphism (C[1]): for every commutative ring `A : Type u`, the map
     `t ↦ t + 1` (inverse `u ↦ u - 1`) is a bijection `GaPts A ≃ GmPts A` sending `0 ↦ 1`, natural
     in every ring homomorphism `f : A →+* B`.
  2. Both `GaPts A` and `GmPts A` carry abelian group structures (closure under `+`, `-`, `*`,
     existence of multiplicative inverses for `u` with `IsNilpotent (u - 1)`).
  3. Degree-1 agreement vs. degree-2 failure: whenever `x * y = 0` in `A`, `(x + 1) * (y + 1) =
     (x + y) + 1`, yet over `ℤ` in `ℤ[X]/(X^3)` the map `t ↦ t + 1` fails to be a group
     homomorphism since `(1 + X)^2 = 1 + 2X + X^2 ≠ 1 + 2X`.
  4. Non-isomorphism as formal groups over `ZMod p` (every prime `p`) and over `ℤ`: in
     `A_p := (ZMod p)[X]/(X^(p+1))`, every element of `GaPts A_p` is killed by `p`-fold addition,
     while `1 + X ∈ GmPts A_p` satisfies `(1 + X)^p = 1 + X^p ≠ 1`, so no group isomorphism
     `GaPts A_p ≃ GmPts A_p` exists (hence no natural group isomorphism `Ĝ_a ≃ Ĝ_m` over `ℤ`).
  5. Rational formal-group isomorphism: over any commutative `ℚ`-algebra `A : Type u`, the
     truncated exponential `exp(x) = ∑_{k < N} (k!)⁻¹ • x^k` (for `x^N = 0`) is a well-defined
     bijective group homomorphism `GaPts A → GmPts A` with inverse given by truncated logarithm
     `log(1 + t) = ∑_{1 ≤ k < N} ((-1)^(k-1) / k) • t^k`.

What is not stated: the `𝔼_∞`-ring / ring-spectrum adjunction `Σ^∞_+ Ω^∞ ⊣ gl_1`, the Dold–Thom
theorem, or the homotopy equivalence `Map(ℂℙ^∞, Ĝ_a(A)) ≃ Map_{CAlg}(ℤ[ℂℙ^∞], A)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_382919

/-- Nilpotent points `Ĝ_a(A) = { x ∈ A | IsNilpotent x }` of the additive formal group. -/
def GaPts (A : Type u) [CommRing A] : Type u := { x : A // IsNilpotent x }

/-- Points `Ĝ_m(A) = { u ∈ A | IsNilpotent (u - 1) }` of the multiplicative formal group. -/
def GmPts (A : Type u) [CommRing A] : Type u := { u : A // IsNilpotent (u - 1) }

/-- The formal-scheme map `t ↦ t + 1` between `Ĝ_a(A)` and `Ĝ_m(A)`. -/
def toGm {A : Type u} [CommRing A] (x : GaPts A) : GmPts A :=
  ⟨x.1 + 1, by simpa using x.2⟩

/-- The inverse formal-scheme map `u ↦ u - 1` between `Ĝ_m(A)` and `Ĝ_a(A)`. -/
def toGa {A : Type u} [CommRing A] (u : GmPts A) : GaPts A :=
  ⟨u.1 - 1, u.2⟩

/-- Additive/multiplicative formal group comparison over `ℤ`, `ZMod p`, and `ℚ`-algebras. -/
theorem main : (∀ (A : Type u) [CommRing A], Function.Bijective (@toGm A _) ∧ (∀ x : GaPts A, toGa (toGm x) = x) ∧ (∀ u : GmPts A, toGm (toGa u) = u) ∧ (toGm (⟨0, IsNilpotent.zero⟩ : GaPts A) = ⟨1, by simp⟩) ∧ (∀ (B : Type u) [CommRing B] (f : A →+* B) (x : GaPts A), (toGm (⟨f x.1, x.2.map f⟩ : GaPts B)).1 = f (toGm x).1) ∧ (∀ x y : GaPts A, IsNilpotent (x.1 + y.1) ∧ IsNilpotent (-x.1)) ∧ (∀ u v : GmPts A, IsNilpotent (u.1 * v.1 - 1) ∧ ∃ w : GmPts A, u.1 * w.1 = 1) ∧ (∀ x y : GaPts A, x.1 * y.1 = 0 → (toGm x).1 * (toGm y).1 = (toGm ⟨x.1 + y.1, Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2⟩).1)) ∧ (let A := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}; let xbar : A := Ideal.Quotient.mk _ Polynomial.X; ∃ hx : IsNilpotent xbar, (toGm ⟨xbar, hx⟩).1 * (toGm ⟨xbar, hx⟩).1 ≠ (toGm ⟨xbar + xbar, Commute.isNilpotent_add (Commute.all xbar xbar) hx hx⟩).1) ∧ (∀ (p : ℕ), Nat.Prime p → let A := Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p + 1)}; (∀ x : GaPts A, (p • x.1) = 0) ∧ (∃ u : GmPts A, u.1 ^ p ≠ 1) ∧ (¬ ∃ φ : GaPts A ≃ GmPts A, ∀ x y : GaPts A, (φ ⟨x.1 + y.1, Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2⟩).1 = (φ x).1 * (φ y).1)) ∧ (∀ (A : Type u) [CommRing A] [Algebra ℚ A], ∃ φ : GaPts A ≃ GmPts A, (φ ⟨0, IsNilpotent.zero⟩).1 = 1 ∧ (∀ x y : GaPts A, (φ ⟨x.1 + y.1, Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2⟩).1 = (φ x).1 * (φ y).1) ∧ (∀ x : GaPts A, ∃ N : ℕ, x.1 ^ N = 0 ∧ (φ x).1 = ∑ k ∈ Finset.range N, ((Nat.factorial k : ℚ)⁻¹) • x.1 ^ k)) := by sorry

end OMA.S_mo_382919
