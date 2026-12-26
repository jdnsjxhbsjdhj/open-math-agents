import Mathlib

/-!
# Choice below the critical point of a Reinhardt embedding

Source: https://mathoverflow.net/questions/439113
Credit: @Kay0k1

The post works in ZF with a Reinhardt cardinal `κ`, the critical point of an elementary embedding
`j : V → V`, and asks whether choice can hold for all families of sets which belong to the stages `V_α`
for `α < κ`.

The theorem determines how far such an instance of choice extends.
1. If choice holds for the families of sets from `V_α` for each `α < κ`, then it holds for the families
   of sets from `V_κ`, and also with `κ` replaced by `j(κ)`, `j(j(κ))` and so on.
2. The first stage where choice fails is a fixed point of `j`. It is either below `κ`, or above all ordinals
   `κ`, `j(κ)`, `j(j(κ))`, …

The theorem holds for all models of ZF with an elementary embedding into itself, well-founded or not.
-/

namespace OMA.S_mo_439113

open Function

/-- Formulas of set theory with variables `x₀, x₁, …`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm

/-- Satisfaction in a structure with membership `E`. -/
def Sat {M : Type} (E : M → M → Prop) : Fm → (ℕ → M) → Prop
  | .mem i j, e => E (e i) (e j)
  | .eq i j, e => e i = e j
  | .neg φ, e => ¬ Sat E φ e
  | .and φ ψ, e => Sat E φ e ∧ Sat E ψ e
  | .all i φ, e => ∀ x, Sat E φ (update e i x)

section

variable {M : Type} (E : M → M → Prop)

/-- The axioms of ZF, without choice, for a structure which need not be well-founded. -/
structure ZF : Prop where
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  pairing : ∀ x y, ∃ p, ∀ q, E q p ↔ q = x ∨ q = y
  union : ∀ a, ∃ u, ∀ q, E q u ↔ ∃ z, E z a ∧ E q z
  power : ∀ a, ∃ u, ∀ q, E q u ↔ ∀ x, E x q → E x a
  separation : ∀ (φ : Fm) (e : ℕ → M) (i : ℕ) (a : M),
    ∃ b, ∀ q, E q b ↔ E q a ∧ Sat E φ (update e i q)
  replacement : ∀ (φ : Fm) (e : ℕ → M) (i j : ℕ), i ≠ j → ∀ a : M,
    (∀ x, E x a → ∃! y, Sat E φ (update (update e i x) j y)) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Sat E φ (update (update e i x) j y)
  infinity : ∃ w, (∃ z, E z w ∧ ∀ x, ¬ E x z) ∧
    ∀ x, E x w → ∃ s, E s w ∧ ∀ q, E q s ↔ E q x ∨ q = x

/-- `p` is the unordered pair of `x` and `y`. -/
def IsP (x y p : M) : Prop := ∀ q, E q p ↔ q = x ∨ q = y

/-- `z` is the ordered pair of `x` and `y`. -/
def OP (x y z : M) : Prop := ∃ u v, IsP E x x u ∧ IsP E x y v ∧ IsP E u v z

/-- The ordered pair of `x` and `y` is an element of `r`. -/
def In (r x y : M) : Prop := ∃ z, OP E x y z ∧ E z r

/-- `a` is an ordinal: a transitive set linearly ordered by membership. -/
def Ord (a : M) : Prop :=
  (∀ b, E b a → ∀ c, E c b → E c a) ∧ ∀ b c, E b a → E c a → E b c ∨ b = c ∨ E c b

/-- `x` is an element of `V_α`: it belongs to a transitive set `t` with a relation `r` that gives
ordinals below `α` to the elements of `t`, larger ones to sets than to their elements. -/
def InStage (α x : M) : Prop :=
  ∃ t r, E x t ∧ (∀ y, E y t → ∀ z, E z y → E z t) ∧
    (∀ y, E y t → ∃ β, E β α ∧ In E r y β) ∧
    ∀ y z β γ, E y t → E z y → In E r y β → In E r z γ → E γ β

/-- The family `X` has a choice function `f`: it picks one element of each nonempty member of `X`. -/
def HasChoice (X : M) : Prop :=
  ∃ f, ∀ y, E y X → (∃ z, E z y) → ∃ z, E z y ∧ ∀ z', In E f y z' ↔ z' = z

/-- Each family of sets from `V_α` has a choice function. -/
def ChoiceAt (α : M) : Prop := ∀ X, (∀ y, E y X → InStage E α y) → HasChoice E X

/-- `j` is an elementary embedding of the universe into itself. -/
def Elementary (j : M → M) : Prop := ∀ (φ : Fm) (e : ℕ → M), Sat E φ (j ∘ e) ↔ Sat E φ e

/-- `κ` is the critical point of `j`: the least ordinal moved by `j`. -/
def Critical (j : M → M) (κ : M) : Prop := Ord E κ ∧ j κ ≠ κ ∧ ∀ α, E α κ → j α = α

end

theorem main : ∀ (M : Type) (E : M → M → Prop), ZF E → ∀ (j : M → M) (κ : M),
    Elementary E j → Critical E j κ →
    ((∀ α, E α κ → ChoiceAt E α) →
      ∀ n : ℕ, ChoiceAt E (j^[n] κ) ∧ ∀ α, E α (j^[n] κ) → ChoiceAt E α) ∧
    ∀ η, Ord E η → ¬ ChoiceAt E η → (∀ β, E β η → ChoiceAt E β) →
      j η = η ∧ (E η κ ∨ ∀ n : ℕ, E (j^[n] κ) η) := by
  sorry

end OMA.S_mo_439113
