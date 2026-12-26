import Mathlib

/-!
# At most one of the pointclasses Sigma^2_2 and Pi^2_2 has the scale property

Source: https://mathoverflow.net/questions/355395
Credit: @Kay0k1

The post asks which of the two pointclasses Pi^2_2 and Sigma^2_2 is expected to have the scale property under diamond and
large cardinals.  This entry proves in ZFC, without any other assumption, that the two possible answers exclude each other,
also when the scale property is weakened to the prewellordering property or to the uniformization property for one or both
of the pointclasses.  It does not decide which of the two alternatives holds under diamond and large cardinals.

main: it is impossible that Sigma^2_2 has one of the properties scale, prewellordering, uniformization and that Pi^2_2 also
has one of these properties.

Conventions.
* Reals are functions from ℕ to ℕ.  The pointclasses are the boldface ones: real parameters are allowed.
* A set of reals A is Sigma^2_2 if x is in A iff there is a set of reals X such that for all sets of reals Y the formula phi
  holds of X, Y, x and the parameters, where phi has only quantifiers over reals.  Pi^2_2 sets are the complements.
* The formulas are given by an explicit syntax with de Bruijn indices.  A real v stands also for the number v 0, so the
  quantifiers over reals include the quantifiers over numbers.
-/

namespace OMA.S_mo_355395

/-- The reals. -/
abbrev R : Type := ℕ → ℕ

/-- Formulas of arithmetic with variables for reals and two variables X, Y for sets of reals.
Only reals are quantified. -/
inductive Fm : Type
  | app (i j k : ℕ)
  | add (i j k : ℕ)
  | mul (i j k : ℕ)
  | memX (i : ℕ)
  | memY (i : ℕ)
  | neg (φ : Fm)
  | and (φ ψ : Fm)
  | all (φ : Fm)

/-- The assignment which gives the value x to the variable 0 and shifts the values of v. -/
def cons (x : R) (v : ℕ → R) : ℕ → R
  | 0 => x
  | n + 1 => v n

/-- Truth of a formula. -/
def Sat (X Y : Set R) : Fm → (ℕ → R) → Prop
  | .app i j k, v => v i (v j 0) = v k 0
  | .add i j k, v => v i 0 + v j 0 = v k 0
  | .mul i j k, v => v i 0 * v j 0 = v k 0
  | .memX i, v => v i ∈ X
  | .memY i, v => v i ∈ Y
  | .neg φ, v => ¬ Sat X Y φ v
  | .and φ ψ, v => Sat X Y φ v ∧ Sat X Y ψ v
  | .all φ, v => ∀ x : R, Sat X Y φ (cons x v)

/-- A is Sigma^2_2 with real parameters p 0, p 1, ... (each formula mentions only finitely many of them). -/
def Sigma22 (A : Set R) : Prop :=
  ∃ (φ : Fm) (p : ℕ → R), ∀ x, x ∈ A ↔ ∃ X : Set R, ∀ Y : Set R, Sat X Y φ (cons x p)

/-- A is Pi^2_2. -/
def Pi22 (A : Set R) : Prop := Sigma22 Aᶜ

/-- The real with x on the even and y on the odd numbers. -/
def join (x y : R) : R := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- The binary relation r on reals belongs to the pointclass. -/
def Rel (Gam : Set R → Prop) (r : R → R → Prop) : Prop := Gam {z | ∃ x y, z = join x y ∧ r x y}

/-- f is a norm on A for the pointclass Gam: the relations x ≤* y and x <* y belong to Gam. -/
def IsNorm (Gam : Set R → Prop) (A : Set R) (f : R → Ordinal.{0}) : Prop :=
  Rel Gam (fun x y => x ∈ A ∧ (y ∉ A ∨ f x ≤ f y)) ∧ Rel Gam (fun x y => x ∈ A ∧ (y ∉ A ∨ f x < f y))

/-- The prewellordering property. -/
def Prewellordering (Gam : Set R → Prop) : Prop := ∀ A, Gam A → ∃ f, IsNorm Gam A f

/-- The scale property. -/
def ScaleProperty (Gam : Set R → Prop) : Prop :=
  ∀ A, Gam A → ∃ f : ℕ → R → Ordinal.{0}, (∀ n, IsNorm Gam A (f n)) ∧
    ∀ (s : ℕ → R) (x : R) (l : ℕ → Ordinal.{0}), (∀ i, s i ∈ A) → Filter.Tendsto s Filter.atTop (nhds x) →
      (∀ n, ∀ᶠ i in Filter.atTop, f n (s i) = l n) → x ∈ A ∧ ∀ n, f n x ≤ l n

/-- The uniformization property. -/
def Uniformization (Gam : Set R → Prop) : Prop :=
  ∀ A, Gam A → ∃ B, B ⊆ A ∧ Gam B ∧ ∀ x, (∃ y, join x y ∈ A) → ∃! y, join x y ∈ B

theorem main : ¬ ((ScaleProperty Sigma22 ∨ Prewellordering Sigma22 ∨ Uniformization Sigma22) ∧
    (ScaleProperty Pi22 ∨ Prewellordering Pi22 ∨ Uniformization Pi22)) := by
  sorry

end OMA.S_mo_355395
