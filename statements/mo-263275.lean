import Mathlib

/-!
# Destroying worldly cardinals below a worldly cardinal forces cofinality ω

Source: https://mathoverflow.net/questions/263275

A cardinal θ is worldly if V_θ is a model of ZFC. The question asks whether a
forcing can destroy the worldliness of all worldly cardinals below an inaccessible κ while
κ stays worldly, and remarks that such a forcing must singularize κ.

`main` is a ZFC theorem, to be applied inside the forcing extension:

1. if θ is an ordinal and V_θ is a model of ZFC, then θ is a cardinal, so that
   `Worldly`, stated for ordinals, is exactly the notion of the post;
2. if κ is worldly and has uncountable cofinality, then the worldly
   cardinals below κ contain a closed unbounded subset of κ;
3. hence if κ is worldly and no θ < κ is worldly, then κ has cofinality ω.

So a forcing as in the question must change the cofinality of κ to ω exactly. The
existence of such a forcing is not decided here.

Satisfaction of ZFC in V_θ is written out in full: extensionality, foundation, pairing,
union, power set, infinity and choice are relativized to V_θ, and the schemes of
separation and replacement range over all first order formulas of the language of set
theory, evaluated in V_θ by the Mathlib satisfaction relation, with any finite number of
parameters.
-/

namespace OMA.S_mo_263275

open Cardinal FirstOrder

universe u

/-- The only symbol of the language of set theory: a binary relation. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The first order language of set theory. -/
def LSet : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, SetRel⟩

/-- The elements of the set `U`, as the domain of a structure. -/
abbrev Dom (U : ZFSet.{u}) : Type (u + 1) := {x : ZFSet.{u} // x ∈ U}

/-- `U` with the true membership relation. -/
instance domStructure (U : ZFSet.{u}) : LSet.Structure (Dom U) where
  funMap := fun f => Empty.elim f
  RelMap := fun {_} r => match r with
    | SetRel.mem => fun v => (v 0).1 ∈ (v 1).1

/-- The structure `(U, ∈)` satisfies every axiom of ZFC. -/
structure ModelsZFC (U : ZFSet.{u}) : Prop where
  extensionality : ∀ x y : Dom U, (∀ z : Dom U, z.1 ∈ x.1 ↔ z.1 ∈ y.1) → x = y
  foundation : ∀ x : Dom U, (∃ y : Dom U, y.1 ∈ x.1) →
    ∃ y : Dom U, y.1 ∈ x.1 ∧ ∀ z : Dom U, z.1 ∈ y.1 → z.1 ∉ x.1
  pairing : ∀ x y : Dom U, ∃ z : Dom U, ∀ t : Dom U, t.1 ∈ z.1 ↔ t = x ∨ t = y
  union : ∀ x : Dom U, ∃ z : Dom U, ∀ t : Dom U,
    t.1 ∈ z.1 ↔ ∃ y : Dom U, y.1 ∈ x.1 ∧ t.1 ∈ y.1
  powerset : ∀ x : Dom U, ∃ z : Dom U, ∀ t : Dom U,
    t.1 ∈ z.1 ↔ ∀ s : Dom U, s.1 ∈ t.1 → s.1 ∈ x.1
  infinity : ∃ w : Dom U, (∃ e : Dom U, e.1 ∈ w.1 ∧ ∀ t : Dom U, t.1 ∉ e.1) ∧
    ∀ x : Dom U, x.1 ∈ w.1 → ∃ s : Dom U, s.1 ∈ w.1 ∧ ∀ t : Dom U, t.1 ∈ s.1 ↔ t.1 ∈ x.1 ∨ t = x
  separation : ∀ (n : ℕ) (φ : LSet.Formula (Option (Fin n))) (p : Fin n → Dom U) (a : Dom U),
    ∃ b : Dom U, ∀ x : Dom U,
      x.1 ∈ b.1 ↔ x.1 ∈ a.1 ∧ φ.Realize (fun o => o.elim x p)
  replacement : ∀ (n : ℕ) (φ : LSet.Formula (Option (Option (Fin n)))) (p : Fin n → Dom U)
    (a : Dom U),
    (∀ x y y' : Dom U, φ.Realize (fun o => o.elim y fun o' => o'.elim x p) →
      φ.Realize (fun o => o.elim y' fun o' => o'.elim x p) → y = y') →
    ∃ b : Dom U, ∀ y : Dom U,
      y.1 ∈ b.1 ↔ ∃ x : Dom U, x.1 ∈ a.1 ∧ φ.Realize (fun o => o.elim y fun o' => o'.elim x p)
  choice : ∀ x : Dom U, (∀ y : Dom U, y.1 ∈ x.1 → ∃ z : Dom U, z.1 ∈ y.1) →
    (∀ y y' z : Dom U, y.1 ∈ x.1 → y'.1 ∈ x.1 → z.1 ∈ y.1 → z.1 ∈ y'.1 → y = y') →
    ∃ c : Dom U, ∀ y : Dom U, y.1 ∈ x.1 →
      ∃ z : Dom U, z.1 ∈ y.1 ∧ z.1 ∈ c.1 ∧ ∀ z' : Dom U, z'.1 ∈ y.1 → z'.1 ∈ c.1 → z' = z

/-- `V_θ` is a model of ZFC. -/
def Worldly (θ : Ordinal.{u}) : Prop := ModelsZFC (ZFSet.vonNeumann θ)

/-- `C` is a closed unbounded subset of `κ`. -/
def ClubIn (C : Set Ordinal.{u}) (κ : Ordinal.{u}) : Prop :=
  C ⊆ Set.Iio κ ∧ (∀ b < κ, ∃ x ∈ C, b < x) ∧
    ∀ γ < κ, γ ≠ 0 → (∀ b < γ, ∃ x ∈ C, b < x ∧ x < γ) → γ ∈ C

theorem main :
    (∀ θ : Ordinal.{u}, Worldly θ → θ.card.ord = θ) ∧
    (∀ κ : Ordinal.{u}, Worldly κ → ℵ₀ < κ.cof →
      ∃ C, ClubIn C κ ∧ ∀ θ ∈ C, Worldly θ) ∧
    (∀ κ : Ordinal.{u}, Worldly κ → (∀ θ < κ, ¬ Worldly θ) → κ.cof = ℵ₀) := by
  sorry

end OMA.S_mo_263275
