import Mathlib

/-!
# Global dimensions of orders over non-Gorenstein centers

Source: https://mathoverflow.net/questions/33173 (Hailong Dao, 2010-07-24; CC BY-SA)

Van den Bergh (Lemma 4.2) proved that if `R` is a local, normal, Gorenstein ring of dimension `d`,
`M` is a reflexive `R`-module such that `A = End_R(M)` is maximal Cohen-Macaulay (an `R`-order),
and `gl.dim(A) < ∞`, then `gl.dim(A) = d`.

The question asks, for dimension `d > 2`:
1. Is this lemma still true when `R` is only assumed normal and Cohen-Macaulay (dropping
   Gorenstein)?
2. If not, is there an upper bound (depending on `d`) on finite `gl.dim(A)`? (`d` is a lower
   bound.)

Conventions:
* A local, normal, Noetherian ring of dimension `d` is modeled as a commutative Noetherian local
  integrally closed domain `R : Type` with `ringKrullDim R = (d : WithBot ℕ∞)`.
* Over a Noetherian local ring `(R, m)` of Krull dimension `d`, a finitely generated `R`-module
  `N` is maximal Cohen-Macaulay (`IsMaximalCohenMacaulay R N d`) iff it admits an `N`-regular
  sequence of length `d` in `m` (since `depth_m(N) ≤ dim(N) ≤ dim(R) = d`, this is equivalent to
  `N ≠ 0` and `depth_m(N) = d`; `IsMaximalCohenMacaulay R R d` states that `R` is Cohen-Macaulay).
* A finitely generated `R`-module `M` is reflexive iff `Module.Dual.eval R M` is bijective.
* The left global dimension of a ring `A` is bounded by `n` (`HasGlobalDimLE A n`) iff every
  object of `ModuleCat.{0} A` has projective dimension at most `n`.
* `main` states `Q1 ∨ Q2` (either the lemma holds without Gorenstein for `d > 2`, or finite
  global dimensions admit a dimension-dependent upper bound for each `d > 2`). A disproof of
  `main` simultaneously refutes both questions.
-/

namespace OMA.S_mo_33173

/-- Over a Noetherian local ring `(R, m)` of Krull dimension `d`, a finitely generated `R`-module
`N` is maximal Cohen-Macaulay if it admits an `N`-regular sequence of length `d` in `m`. -/
def IsMaximalCohenMacaulay (R : Type) [CommRing R] [IsLocalRing R]
    (N : Type) [AddCommGroup N] [Module R N] (d : ℕ) : Prop :=
  ∃ rs : List R, rs.length = d ∧ (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
    RingTheory.Sequence.IsRegular N rs

/-- The left global dimension of `A` is at most `n`. -/
def HasGlobalDimLE (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∀ N : ModuleCat.{0} A, CategoryTheory.HasProjectiveDimensionLE N n

/-- The left global dimension of `A` is finite. -/
def HasFiniteGlobalDim (A : Type) [Ring A] : Prop :=
  ∃ n : ℕ, HasGlobalDimLE A n

/-- The left global dimension of `A` equals `d`. -/
def HasGlobalDimEq (A : Type) [Ring A] (d : ℕ) : Prop :=
  HasGlobalDimLE A d ∧ ∀ k : ℕ, k < d → ¬ HasGlobalDimLE A k

/-- Question 1: Van den Bergh's Lemma 4.2 without the Gorenstein hypothesis for `d > 2`. -/
def Q1 : Prop :=
  ∀ (d : ℕ), 2 < d →
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
      [IsIntegrallyClosed R],
      ringKrullDim R = (d : WithBot ℕ∞) →
      IsMaximalCohenMacaulay R R d →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        Function.Bijective (Module.Dual.eval R M) →
        IsMaximalCohenMacaulay R (Module.End R M) d →
        HasFiniteGlobalDim (Module.End R M) →
        HasGlobalDimEq (Module.End R M) d

/-- Question 2: Existence of a dimension-dependent upper bound on finite global dimension of
maximal Cohen-Macaulay endomorphism orders over normal Cohen-Macaulay local rings of
dimension `d > 2`. -/
def Q2 : Prop :=
  ∀ (d : ℕ), 2 < d →
    ∃ B : ℕ,
      ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
        [IsIntegrallyClosed R],
        ringKrullDim R = (d : WithBot ℕ∞) →
        IsMaximalCohenMacaulay R R d →
        ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
          Function.Bijective (Module.Dual.eval R M) →
          IsMaximalCohenMacaulay R (Module.End R M) d →
          HasFiniteGlobalDim (Module.End R M) →
          HasGlobalDimLE (Module.End R M) B

theorem main : Q1 ∨ Q2 := by
  sorry

end OMA.S_mo_33173
