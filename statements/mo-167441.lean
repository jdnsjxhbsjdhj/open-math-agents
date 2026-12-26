import Mathlib

/-!
# Landweber exactness for formal groups over Witt vectors and over deformation rings

Source: https://mathoverflow.net/questions/167441

The question concerns complex oriented cohomology theories whose formal group is the Artin-Mazur formal group Φ^n of a
Calabi-Yau variety of dimension n, in particular n = 3, and asks for sufficient conditions for this formal group to be
Landweber exact. The Artin-Mazur formal group of a Calabi-Yau variety is a one-dimensional formal group, and the results
below apply to any one-dimensional formal group law `F` over a commutative ring `R`.

For a prime p let u_i be the coefficient of x^(p^i) in the p-series [p]_F(x), so that u_0 = p. Then `F` is Landweber exact if
for every prime p and every i, multiplication by u_i is injective on R/(u_0, ..., u_(i-1)).

`main` states: (1) [n]_F has linear coefficient n; (2) `F` is exact if R is a ℚ-algebra; (3) `F` is exact if for each p
there is an h such that u_0, ..., u_(h-1) satisfy the regularity condition and u_0, ..., u_h generate the unit ideal, which
is the case of a sufficiently general deformation of a formal group of finite height h; (4) over the Witt vectors of a
perfect field k of characteristic p, `F` is exact if and only if its reduction to k has height one, i.e. the coefficient of
x^p in the p-series of the reduction is not zero; (5) over these Witt vectors the multiplicative formal group is exact and
the additive one is not.
-/

namespace OMA.S_mo_167441

/-- The `n`-series `[n]_F(x)`, defined by `[0]_F(x) = 0` and `[n+1]_F(x) = F([n]_F(x), x)`. -/
noncomputable def nSeries {R : Type} [CommRing R] (F : FormalGroup R) : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 => MvPowerSeries.subst ![nSeries F n, (PowerSeries.X : PowerSeries R)] F.toPowerSeries

/-- The coefficient `u_i` of `x^(p^i)` in the `p`-series of `F`. -/
noncomputable def u {R : Type} [CommRing R] (F : FormalGroup R) (p i : ℕ) : R :=
  PowerSeries.coeff (p ^ i) (nSeries F p)

/-- The ideal `(u_0, ..., u_(i-1))`. -/
noncomputable def I {R : Type} [CommRing R] (F : FormalGroup R) (p i : ℕ) : Ideal R :=
  Ideal.span {r | ∃ j < i, r = u F p j}

/-- Multiplication by `u_i` is injective on `R/(u_0, ..., u_(i-1))`. -/
def RegularAt {R : Type} [CommRing R] (F : FormalGroup R) (p i : ℕ) : Prop :=
  ∀ x : R, u F p i * x ∈ I F p i → x ∈ I F p i

/-- Landweber's exactness condition for the formal group law `F`. -/
def LandweberExact {R : Type} [CommRing R] (F : FormalGroup R) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : ℕ, RegularAt F p i

theorem main :
    (∀ (R : Type) [CommRing R] (F : FormalGroup R) (n : ℕ), PowerSeries.coeff 1 (nSeries F n) = (n : R)) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] (F : FormalGroup R), LandweberExact F) ∧
    (∀ (R : Type) [CommRing R] (F : FormalGroup R),
      (∀ p : ℕ, p.Prime → ∃ h : ℕ, (∀ i < h, RegularAt F p i) ∧ I F p (h + 1) = ⊤) → LandweberExact F) ∧
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
      (∀ F : FormalGroup (WittVector p k),
        LandweberExact F ↔ u (F.map (WittVector.constantCoeff : WittVector p k →+* k)) p 1 ≠ 0) ∧
      LandweberExact (FormalGroup.𝔾ₘ : FormalGroup (WittVector p k)) ∧
      ¬ LandweberExact (FormalGroup.𝔾ₐ : FormalGroup (WittVector p k)) := by
  sorry

end OMA.S_mo_167441
