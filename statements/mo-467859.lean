import Mathlib

/-!
# A function on Turing degrees of rank Theta dominates all functions on the reals and cannot be uniformized

Source: https://mathoverflow.net/questions/467859
Credit: @Kay0k1

The post asks if AD + DC and Martin's Conjecture are consistent with the existence of a function f from Turing degrees to
Turing degrees which has rank Theta in the prewellordering of these functions by domination on a cone.  This entry does not
decide the consistency.  It proves the strong necessary conditions that such an f has to satisfy.

main: let W be an inner model that contains all reals and satisfies AD, and assume in W that domination on a cone prewellorders
the functions on degrees which are not constant on a cone.  Let f be such a function in W whose rank is at least Theta.  Then
(1) for each function F from reals to reals in W there is a cone such that F(x) is computable from the reals of degree f([x])
    for all x in this cone;
(2) no function in W picks a real of degree f([x]) for all x in a cone.  So uniformization fails in W.

Conventions.
* Lean has the axiom of choice, so AD cannot be assumed for all sets of reals.  The family Gam stands for the sets of reals in W.
  The structure Model lists the closure properties that are used; they hold for the sets of reals of each inner model of ZF
  that contains all reals.
* Reals are functions from ℕ to ℕ, and Tle is Turing reducibility from Mathlib.
* A strategy is a function which is applied to the code of the previous moves of the opponent.
* Rank at least Theta means: each prewellordering of the reals in W is mapped, preserving the strict order, to the functions
  strictly below f.
-/

namespace OMA.S_mo_467859

/-- The reals. -/
abbrev R : Type := ℕ → ℕ

/-- x is Turing reducible to y. -/
def Tle (x y : R) : Prop := TuringReducible (fun n => Part.some (x n)) (fun n => Part.some (y n))

instance tset : Setoid R where
  r x y := Tle x y ∧ Tle y x
  iseqv := ⟨fun _ => ⟨TuringReducible.refl _, TuringReducible.refl _⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨TuringReducible.trans h.1 h'.1, TuringReducible.trans h'.2 h.2⟩⟩

/-- Turing degrees of reals. -/
def Deg : Type := Quotient tset

def deg (x : R) : Deg := Quotient.mk tset x

/-- The order of Turing degrees. -/
def Dle (a b : Deg) : Prop := ∃ x y : R, deg x = a ∧ deg y = b ∧ Tle x y

/-- The real with x on the even and y on the odd numbers. -/
def join (x y : R) : R := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- Closure properties of the family of all sets of reals in an inner model that contains all reals. -/
structure Model (Gam : Set (Set R)) : Prop where
  borel : ∀ A : Set R, MeasurableSet A → A ∈ Gam
  compl : ∀ A ∈ Gam, Aᶜ ∈ Gam
  inter : ∀ A ∈ Gam, ∀ B ∈ Gam, A ∩ B ∈ Gam
  preimage : ∀ A ∈ Gam, ∀ h : R → R, Continuous h → h ⁻¹' A ∈ Gam
  proj : ∀ A ∈ Gam, {x | ∃ y, join x y ∈ A} ∈ Gam

/-- The code of the first n values of x. -/
def pre (x : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.pair (pre x n) (x n) + 1

/-- The moves of player I with the strategy s when player II plays y. -/
def playI (s y : R) : R := fun n => s (pre y n)

/-- The moves of player II with the strategy s when player I plays x. -/
def playII (s x : R) : R := fun n => s (pre x (n + 1))

/-- The game in which I plays x, II plays y and I wins if join x y is in A is determined. -/
def Determined (A : Set R) : Prop :=
  (∃ s, ∀ y, join (playI s y) y ∈ A) ∨ ∃ s, ∀ x, join x (playII s x) ∉ A

/-- The function F on reals belongs to the model. -/
def InR (Gam : Set (Set R)) (F : R → R) : Prop := {z | ∃ x, z = join x (F x)} ∈ Gam

/-- The function f on degrees belongs to the model. -/
def InD (Gam : Set (Set R)) (f : Deg → Deg) : Prop := {z | ∃ x y, z = join x y ∧ deg y = f (deg x)} ∈ Gam

/-- f is at most g on a cone. -/
def LeC (f g : Deg → Deg) : Prop := ∃ b, ∀ d, Dle b d → Dle (f d) (g d)

def LtC (f g : Deg → Deg) : Prop := LeC f g ∧ ¬ LeC g f

/-- The functions on degrees in the model that are not constant on a cone. -/
def Fun (Gam : Set (Set R)) : Set (Deg → Deg) := {f | InD Gam f ∧ ¬ ∃ b c, ∀ d, Dle b d → f d = c}

/-- Domination on a cone is a prewellordering of these functions. -/
def Martin (Gam : Set (Set R)) : Prop :=
  (∀ f ∈ Fun Gam, ∀ g ∈ Fun Gam, LeC f g ∨ LeC g f) ∧ WellFounded fun f g : Fun Gam => LtC f.1 g.1

/-- E is a prewellordering of the reals. -/
def IsPwo (E : R → R → Prop) : Prop :=
  (∀ x y, E x y ∨ E y x) ∧ (∀ x y z, E x y → E y z → E x z) ∧ WellFounded fun x y => E x y ∧ ¬ E y x

/-- The rank of f is at least Theta. -/
def RankTheta (Gam : Set (Set R)) (f : Deg → Deg) : Prop :=
  ∀ E : R → R → Prop, {z | ∃ x y, z = join x y ∧ E x y} ∈ Gam → IsPwo E →
    ∃ u : R → Deg → Deg, (∀ x, u x ∈ Fun Gam ∧ LtC (u x) f) ∧ ∀ x y, E x y → ¬ E y x → LtC (u x) (u y)

theorem main : ∀ Gam : Set (Set R), Model Gam → (∀ A ∈ Gam, Determined A) → Martin Gam →
    ∀ f ∈ Fun Gam, RankTheta Gam f →
      (∀ F : R → R, InR Gam F → ∃ b, ∀ x, Dle b (deg x) → Dle (deg (F x)) (f (deg x))) ∧
      ¬ ∃ F : R → R, InR Gam F ∧ ∃ b, ∀ x, Dle b (deg x) → deg (F x) = f (deg x) := by
  sorry

end OMA.S_mo_467859
