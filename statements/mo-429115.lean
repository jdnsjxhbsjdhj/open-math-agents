import Mathlib

/-!
# Balmer spectrum of the derived category of sheaves on the spectrum of finite spectra

Source: https://mathoverflow.net/questions/429115

Write X for the spectrum of finite spectra and K for the compact part of the derived category of O_X-modules. For a quasi-compact
open U of X, different from X and nonempty, let a = j_! O_U and let b be the cone of the counit a -> O_X = 1. Then a and b are nonzero
objects of K with a tensor b = 0.
Part 1: in any tensor triangulated category such a triangle splits the Balmer spectrum into two disjoint nonempty closed
subsets, the supports of a and b, so the spectrum is not connected.
Part 2: the spectrum X of finite spectra, in its explicit description by Hopkins, Smith and Balmer, is irreducible, hence
connected. Part 3: so the two spaces are not homeomorphic.
-/

namespace OMA.S_mo_429115

open CategoryTheory MonoidalCategory Limits Pretriangulated

universe v u

section balmer

variable (K : Type u) [Category.{v} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [MonoidalCategory K]

/-- Thick tensor ideals. -/
structure IsThickIdeal (J : K → Prop) : Prop where
  zero : ∀ X, IsZero X → J X
  shift : ∀ (X : K) (n : ℤ), J X → J (X⟦n⟧)
  ext : ∀ T : Triangle K, T ∈ distTriang K → J T.obj₁ → J T.obj₃ → J T.obj₂
  retract : ∀ X Y : K, Nonempty (Retract X Y) → J Y → J X
  tensor : ∀ X Y : K, J X → J (Y ⊗ X)

/-- Prime ideals: proper thick tensor ideals containing one factor of each product they contain. -/
structure IsPrimeIdeal (J : K → Prop) : Prop extends IsThickIdeal K J where
  proper : ¬ J (𝟙_ K)
  prime : ∀ X Y : K, J (X ⊗ Y) → J X ∨ J Y

/-- The Balmer spectrum. -/
def Spc : Type (max u 0) := {J : K → Prop // IsPrimeIdeal K J}

variable {K}

/-- The support of an object: the primes which do not contain it. -/
def supp (x : K) : Set (Spc K) := {P | ¬ P.1 x}

/-- The supports of objects are a subbasis of closed sets. -/
instance : TopologicalSpace (Spc K) := TopologicalSpace.generateFrom {U | ∃ x : K, U = (supp x)ᶜ}

end balmer

/-- Points of the spectrum of finite spectra: the generic point (torsion spectra), and for each prime p the points of
height n = 1, 2, ..., infinity, here numbered from 0. -/
def Chrom : Type := Option (Nat.Primes × ℕ∞)

/-- The points over p of height at least n, which is the support of a finite p-local spectrum. -/
def tower (p : Nat.Primes) (n : ℕ) : Set Chrom := {x | ∃ m : ℕ∞, (n : ℕ∞) ≤ m ∧ x = some (p, m)}

/-- The closed sets are the intersections of finite unions of towers, and the whole space. -/
instance : TopologicalSpace Chrom := TopologicalSpace.generateFrom {U | ∃ p n, U = (tower p n)ᶜ}

theorem main :
    (∀ (K : Type u) [Category.{v} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
      [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [MonoidalCategory K] [SymmetricCategory K]
      [MonoidalPreadditive K] [∀ x : K, (tensorLeft x).CommShift ℤ] [∀ x : K, (tensorLeft x).IsTriangulated]
      (a b : K) (f : a ⟶ 𝟙_ K) (g : 𝟙_ K ⟶ b) (h : b ⟶ a⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang K → IsZero (a ⊗ b) → ¬ IsZero a → ¬ IsZero b →
      (IsClosed (supp a) ∧ IsClosed (supp b) ∧ (supp a).Nonempty ∧ (supp b).Nonempty ∧
        Disjoint (supp a) (supp b) ∧ supp a ∪ supp b = Set.univ) ∧
      ¬ PreconnectedSpace (Spc K) ∧ IsEmpty (Spc K ≃ₜ Chrom)) ∧
    IrreducibleSpace Chrom := by
  sorry

end OMA.S_mo_429115
