import Mathlib

/-!
# Grounds without excluded middle, and Heyting-valued extensions

Source: https://mathoverflow.net/questions/477505
Credit: @Kay0k1

The post asks for an intuitionistic version of set-theoretic geology: whether the grounds of V without
the law of excluded middle are uniformly definable, and how the subject is connected with Heyting-valued
models and presheaves.

The theorem has two parts.
1. Grounds that are inner models. Let V be a classical universe and let W be a transitive class,
   with truth in W defined in the usual way. Then W satisfies the intuitionistic theory IZF iff it
   satisfies ZF. So the grounds of V satisfying IZF are the grounds satisfying ZF, and a definition of
   the latter family defines the former.
2. Heyting-valued extensions. For a complete Heyting algebra H let V^(H) be the class of H-names.
   The universe V embeds in V^(H) with two-valued membership and equality, every element of H is the
   truth value of a membership statement, and V^(H) satisfies excluded middle iff H is Boolean.
   For the algebra of lower sets of a preordered set P, which gives the presheaf model over P, this
   holds iff the order of P is symmetric.
-/

namespace OMA.S_mo_477505

open Function

/-- Formulas of set theory with intuitionistic connectives and variables `x₀, x₁, …`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | bot : Fm
  | and (φ ψ : Fm) : Fm
  | or (φ ψ : Fm) : Fm
  | imp (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm
  | ex (i : ℕ) (φ : Fm) : Fm

/-- The instance `φ ∨ ¬ φ` of excluded middle. -/
def lem (φ : Fm) : Fm := .or φ (.imp φ .bot)

/-! ### Inner models -/

/-- Truth in the class `W`. -/
def Sat (W : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .bot, _ => False
  | .and φ ψ, e => Sat W φ e ∧ Sat W ψ e
  | .or φ ψ, e => Sat W φ e ∨ Sat W ψ e
  | .imp φ ψ, e => Sat W φ e → Sat W ψ e
  | .all i φ, e => ∀ x ∈ W, Sat W φ (update e i x)
  | .ex i φ, e => ∃ x ∈ W, Sat W φ (update e i x)

/-- The axioms common to IZF and ZF. -/
structure Basic (W : Set ZFSet.{0}) : Prop where
  ext : ∀ a ∈ W, ∀ b ∈ W, (∀ x ∈ W, x ∈ a ↔ x ∈ b) → a = b
  pairing : ∀ a ∈ W, ∀ b ∈ W, ∃ c ∈ W, ∀ x ∈ W, x ∈ c ↔ x = a ∨ x = b
  union : ∀ a ∈ W, ∃ u ∈ W, ∀ x ∈ W, x ∈ u ↔ ∃ y ∈ W, y ∈ a ∧ x ∈ y
  power : ∀ a ∈ W, ∃ p ∈ W, ∀ x ∈ W, x ∈ p ↔ ∀ y ∈ W, y ∈ x → y ∈ a
  infinity : ∃ w ∈ W, (∃ z ∈ W, z ∈ w ∧ ∀ x ∈ W, x ∉ z) ∧
    ∀ x ∈ W, x ∈ w → ∃ s ∈ W, s ∈ w ∧ ∀ y ∈ W, y ∈ s ↔ y ∈ x ∨ y = x
  separation : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}) (i : ℕ), (∀ n, e n ∈ W) → ∀ a ∈ W,
    ∃ b ∈ W, ∀ x ∈ W, x ∈ b ↔ x ∈ a ∧ Sat W φ (update e i x)

/-- `W` satisfies IZF, with the schemes of Collection and of induction on membership. -/
structure IZF (W : Set ZFSet.{0}) : Prop extends Basic W where
  collection : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}) (i j : ℕ), (∀ n, e n ∈ W) → ∀ a ∈ W,
    (∀ x ∈ W, x ∈ a → ∃ y ∈ W, Sat W φ (update (update e i x) j y)) →
    ∃ b ∈ W, ∀ x ∈ W, x ∈ a → ∃ y ∈ W, y ∈ b ∧ Sat W φ (update (update e i x) j y)
  induction : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}) (i : ℕ), (∀ n, e n ∈ W) →
    (∀ x ∈ W, (∀ y ∈ W, y ∈ x → Sat W φ (update e i y)) → Sat W φ (update e i x)) →
    ∀ x ∈ W, Sat W φ (update e i x)

/-- `W` satisfies ZF, with excluded middle, Foundation, Collection and Replacement. -/
structure ZF (W : Set ZFSet.{0}) : Prop extends Basic W where
  excluded_middle : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}), (∀ n, e n ∈ W) → Sat W (lem φ) e
  foundation : ∀ a ∈ W, (∃ x ∈ W, x ∈ a) → ∃ x ∈ W, x ∈ a ∧ ∀ y ∈ W, y ∈ x → y ∉ a
  collection : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}) (i j : ℕ), (∀ n, e n ∈ W) → ∀ a ∈ W,
    (∀ x ∈ W, x ∈ a → ∃ y ∈ W, Sat W φ (update (update e i x) j y)) →
    ∃ b ∈ W, ∀ x ∈ W, x ∈ a → ∃ y ∈ W, y ∈ b ∧ Sat W φ (update (update e i x) j y)
  replacement : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}) (i j : ℕ), (∀ n, e n ∈ W) → ∀ a ∈ W,
    (∀ x ∈ W, x ∈ a → ∃! y, y ∈ W ∧ Sat W φ (update (update e i x) j y)) →
    ∃ b ∈ W, ∀ x ∈ W, x ∈ a → ∀ y ∈ W, Sat W φ (update (update e i x) j y) → y ∈ b

/-! ### Heyting-valued extensions -/

/-- `H`-names: a name is a family of names `A i` with values `B i` in `H`. -/
inductive Name (H : Type) : Type 1
  | mk (ι : Type) (A : ι → Name H) (B : ι → H) : Name H

section

variable {H : Type} [Order.Frame H]

/-- The truth value of `x = y`: each member of `x` is a member of `y`, and conversely. -/
def veq : Name H → Name H → H
  | .mk ι A B, .mk κ C D =>
    (⨅ i : ι, B i ⇨ ⨆ k : κ, D k ⊓ veq (A i) (C k)) ⊓
      (⨅ k : κ, D k ⇨ ⨆ i : ι, B i ⊓ veq (A i) (C k))

/-- The truth value of `x ∈ y`. -/
def vmem (x : Name H) : Name H → H
  | .mk κ C D => ⨆ k : κ, D k ⊓ veq x (C k)

/-- The truth value of a formula in `V^(H)`. -/
noncomputable def val : Fm → (ℕ → Name H) → H
  | .mem i j, e => vmem (e i) (e j)
  | .eq i j, e => veq (e i) (e j)
  | .bot, _ => ⊥
  | .and φ ψ, e => val φ e ⊓ val ψ e
  | .or φ ψ, e => val φ e ⊔ val ψ e
  | .imp φ ψ, e => val φ e ⇨ val ψ e
  | .all i φ, e => ⨅ x : Name H, val φ (update e i x)
  | .ex i φ, e => ⨆ x : Name H, val φ (update e i x)

variable (H) in
/-- The name of a set of `V`. -/
def check : PSet.{0} → Name H
  | .mk ι A => .mk ι (fun i => check (A i)) fun _ => ⊤

end

/-- `V^(H)` satisfies the law of excluded middle. -/
def Classical (H : Type) [Order.Frame H] : Prop :=
  ∀ (φ : Fm) (e : ℕ → Name H), val (lem φ) e = ⊤

theorem main : (∀ W : Set ZFSet.{0}, (∀ x ∈ W, ∀ y ∈ x, y ∈ W) → (IZF W ↔ ZF W)) ∧
    (∀ (H : Type) [Order.Frame H],
      (∀ x y : PSet.{0},
        (PSet.Equiv x y → veq (check H x) (check H y) = ⊤) ∧
        (¬ PSet.Equiv x y → veq (check H x) (check H y) = ⊥) ∧
        (x ∈ y → vmem (check H x) (check H y) = ⊤) ∧
        (x ∉ y → vmem (check H x) (check H y) = ⊥)) ∧
      (∀ a : H, ∃ y : Name H, vmem (check H ∅) y = a) ∧
      (Classical H ↔ ∀ a : H, a ⊔ aᶜ = ⊤)) ∧
    ∀ (P : Type) [Preorder P], Classical (LowerSet P) ↔ ∀ p q : P, p ≤ q → q ≤ p := by
  sorry

end OMA.S_mo_477505
