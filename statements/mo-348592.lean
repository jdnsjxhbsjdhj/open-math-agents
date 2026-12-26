import Mathlib

/-!
# The commutative group of characters given by noncrossing partitions

Source: https://mathoverflow.net/questions/348592
Credit: @Kay0k1

The post asks for elementary introductions to Hopf algebras.  It wants to unwrap the remark of Figueroa, Gracia-Bondía and
Várilly that noncrossing partitions give a cocommutative incidence Hopf algebra, whose characters form a commutative group.
main proves the statement about characters in terms of permutations.

* Orb σ is the set of cycles of a permutation σ, with fixed points included, and len σ is the number of points minus the
  number of cycles.
* The permutations π of n points with len π + len (π⁻¹ c) = len c, for the long cycle c = finRotate n, correspond to the
  noncrossing partitions of n points (Biane).  The blocks of the partition are the cycles of π, and the cycles of π⁻¹ c are
  the blocks of its Kreweras complement.
* A sequence f of ring elements gives the multiplicative function mult f σ, the product of f (size) over the cycles of σ.
* star f g n is the sum of mult f π * mult g (π⁻¹ c) over these π.  This is the convolution of the multiplicative functions
  given by f and g on the lattice of noncrossing partitions of n points.
-/

namespace OMA.S_mo_348592

open Equiv

/-- The cycles of σ, with fixed points included. -/
abbrev Orb {α : Type} (σ : Perm α) : Type := Quotient (Perm.SameCycle.setoid σ)

/-- The number of points minus the number of cycles. -/
noncomputable def len {α : Type} [Fintype α] (σ : Perm α) : ℕ := Fintype.card α - Nat.card (Orb σ)

open Classical in
/-- The product of the values of f at the sizes of the cycles of σ. -/
noncomputable def mult {R : Type} [CommRing R] (f : ℕ → R) {α : Type} [Fintype α] (σ : Perm α) : R :=
  ∏ q : Orb σ, f (Nat.card {x : α // (Quotient.mk _ x : Orb σ) = q})

open Classical in
/-- The convolution of two functions on permutations, over the factorizations in which the lengths add. -/
noncomputable def conv {R : Type} [CommRing R] {α : Type} [Fintype α] (F G : Perm α → R) (σ : Perm α) : R :=
  ∑ π : Perm α, if len π + len (π⁻¹ * σ) = len σ then F π * G (π⁻¹ * σ) else 0

/-- The noncrossing convolution of two sequences. -/
noncomputable def star {R : Type} [CommRing R] (f g : ℕ → R) (n : ℕ) : R := conv (mult f) (mult g) (finRotate n)

/-- The normalised sequences, which are the characters. -/
def IsChar {R : Type} [CommRing R] (f : ℕ → R) : Prop := f 0 = 1 ∧ f 1 = 1

/-- The neutral character. -/
def unit (R : Type) [CommRing R] (n : ℕ) : R := if n ≤ 1 then 1 else 0

theorem main :
    ∀ (R : Type) [CommRing R],
      -- the convolution of multiplicative functions is multiplicative, on the permutations of every finite set
      (∀ (f g : ℕ → R) (α : Type) [Fintype α] (σ : Perm α), conv (mult f) (mult g) σ = mult (star f g) σ) ∧
      -- star is associative and commutative
      (∀ f g h : ℕ → R, star (star f g) h = star f (star g h)) ∧
      (∀ f g : ℕ → R, star f g = star g f) ∧
      -- the characters are closed under star, and unit R is a neutral character
      (∀ f g : ℕ → R, IsChar f → IsChar g → IsChar (star f g)) ∧
      (IsChar (unit R) ∧ ∀ f : ℕ → R, IsChar f → star f (unit R) = f) ∧
      -- every character has an inverse, so the characters form a commutative group
      (∀ f : ℕ → R, IsChar f → ∃ g : ℕ → R, IsChar g ∧ star f g = unit R) := by
  sorry

end OMA.S_mo_348592
