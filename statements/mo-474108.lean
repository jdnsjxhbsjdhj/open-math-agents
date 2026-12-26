import Mathlib

/-!
# Tame base change and the conductor of a hyperelliptic curve

Source: Maleeha, MathOverflow 474108 (CC BY-SA 4.0), https://mathoverflow.net/questions/474108
Formalization: @manolosake

For the Artin conductor of H¹, take `U` to be the wild-inertia invariants
and `T` a generator of tame inertia on `U`. Restriction to an extension of
tame ramification index `e` replaces `T` by `T^e` and scales positive upper
breaks by `e` (Herbrand). `restriction` computes the resulting conductor
from these inputs, also for representations with nonsemisimple tame action.

At 7 two genus-three examples (g=(7−1)/2), as well as genus-two examples, have tame inertia of order three and two,
respectively. The next definitions separate their linear algebra and their
curve equations from the geometric interpretation of these inertia actions.
-/

namespace OMA.S_mo_474108

noncomputable section
open Module Polynomial

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U]

def fixed (T : Module.End K U) := LinearMap.ker (T - 1)

def geom (K : Type) [Field K] (e : ℕ) : K[X] := ∑ i ∈ Finset.range e, X ^ i

def swan {ι : Type} [Fintype ι] (b : ι → ℚ) (m : ι → ℕ) : ℚ := ∑ i, b i * (m i : ℚ)

def artin (d : ℕ) (T : Module.End K U) (s : ℚ) : ℚ := (d : ℚ) - (finrank K (fixed T) : ℚ) + s

def restriction : Prop :=
  ∀ (K U : Type) [Field K] [CharZero K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (T : Module.End K U) (e : ℕ), 0 < e →
    let G := LinearMap.ker (aeval T (geom K e))
    Disjoint (fixed T) G ∧ fixed (T ^ e) = fixed T ⊔ G ∧
      ∀ (ι : Type) [Fintype ι] (b : ι → ℚ) (m : ι → ℕ) (d : ℕ),
        artin d (T ^ e) (swan (fun i => (e : ℚ) * b i) m) =
          artin d T (swan b m) + ((e : ℚ) - 1) * swan b m - (finrank K G : ℚ)

abbrev Four := (ℚ × ℚ) × (ℚ × ℚ)

def turn : Module.End ℚ (ℚ × ℚ) where
  toFun p := (-p.2, p.1 - p.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp [mul_sub]

def cubic : Module.End ℚ Four := turn.prodMap turn

def quadratic : Module.End ℚ Four := -1

def examples : Prop :=
  cubic ^ 3 = 1 ∧ quadratic ^ 3 = quadratic ∧
    artin 4 cubic 0 = 4 ∧ artin 4 quadratic 0 = 4 ∧
    artin 4 (cubic ^ 3) 0 = 0 ∧ artin 4 (quadratic ^ 3) 0 = 4

/-- The cubic uniformizer identity, the two good-model substitutions, geometric
separability of the genus-two special fibre, and persistence of the quadratic
square class when the valuation of 7 becomes three. -/
def models : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] (π X Y : F),
    π ^ 3 - 7 * π ^ 2 + 14 * π - 7 = 0 →
    π ^ 3 = 7 * (π - 1) ^ 2 ∧
    (((7 * Y) ^ 2 = (π * X) ^ 6 + 49) ↔ Y ^ 2 = (π - 1) ^ 4 * X ^ 6 + 1) ∧
    (((7 * Y) ^ 2 = (π ^ 2 * X) ^ 3 + 49) ↔ Y ^ 2 = (π - 1) ^ 4 * X ^ 3 + 1)) ∧
  (∀ (F : Type) [Field F] (x : F), (6 : F) ≠ 0 → x ^ 6 + 1 = 0 → 6 * x ^ 5 ≠ 0) ∧
  (∀ m : ℤ, 2 * m ≠ 3)

/-- A single size-two unipotent block retains the same fixed direction under
all positive tame indices, including when the original conductor is one. -/
def shear (c : ℚ) : Module.End ℚ (ℚ × ℚ) where
  toFun x := (x.1 + c * x.2, x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

def unipotent : Prop := ∀ e : ℕ, 0 < e → (shear 1) ^ e = shear (e : ℚ) ∧
  fixed ((shear 1) ^ e) = fixed (shear 1)

/-- In genus three the elliptic quotient supplies a two-dimensional fixed
summand. Its contribution cancels in each Artin conductor. -/
def liftInertia (T : Module.End ℚ Four) := (1 : Module.End ℚ (ℚ × ℚ)).prodMap T

def fixedSummand : Prop := ∀ T : Module.End ℚ Four,
  (liftInertia T) ^ 3 = liftInertia (T ^ 3) ∧ artin 6 (liftInertia T) 0 = artin 4 T 0

/-- The cubic and quadratic twists in genus three, their elliptic quotient
maps on the good fibres, and squarefreeness over a residue field of char 7. -/
def genusThree : Prop :=
  (∀ (F : Type) [Field F] (π X Y : F), π ^ 3 = 7 * (π - 1) ^ 2 →
    (π - 1) ^ 8 * ((π ^ 7 * Y) ^ 2 - (π ^ 2 * X) ^ 7 - 7 ^ 4 * (π ^ 2 * X)) =
      π ^ 14 * ((π - 1) ^ 8 * (Y ^ 2 - X ^ 7) - X)) ∧
  (∀ (F : Type) [Field F] (t x : F), t ^ 2 = 7 → (t * x) ^ 8 + 1 = 7 ^ 4 * x ^ 8 + 1) ∧
  (∀ (F : Type) [Field F] (x y : F),
    (y ^ 2 = x ^ 7 + x → (x * y) ^ 2 = (x ^ 3) ^ 3 + x ^ 3) ∧
    (y ^ 2 = x ^ 8 + 1 → y ^ 2 = (x ^ 2) ^ 4 + 1)) ∧
  (∀ (F : Type) [Field F] [CharP F 7] (x : F),
    (7 * x ^ 6 + 1 : F) ≠ 0 ∧ (x ^ 8 + 1 = 0 → (8 : F) * x ^ 7 ≠ 0))

theorem main : restriction ∧ examples ∧ models ∧ unipotent ∧ fixedSummand ∧ genusThree := by
  sorry

end
end OMA.S_mo_474108
