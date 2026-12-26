import Mathlib

/-!
# Ordinals first-order definable over a structure closed under countable subsets

Source: https://mathoverflow.net/questions/342341
Credit: @Kay0k1

The post asks about the supremum of the ordinals that are `Σ_n` over `L_α`, or arithmetical over
`L_α`, compared with the next admissible ordinal.  Here `M` is a transitive set or class closed
under countable subsets and with a definable well-order; the intended case is `L_α` for `α` a
regular uncountable cardinal under `V = L`, for instance `α = ω_1`.  The language `L` contains a
symbol `E` for membership and may contain more symbols, for instance a satisfaction predicate.

* `HasType R o`: the relation `R` is a reflexive well-order of `{x | R x x}`, of order type `o`.
* `Fam σ p`: the binary relation on `M` defined by the formula `σ` with parameter `p`.
* `Rel ψ`: the binary relation on `M` defined by `ψ` without parameters.

The theorem.
1. For each formula `σ` there is one parameter-free definable well-order that is longer than all
   well-orders defined by `σ`, for all parameters.  So a uniformly parametrized class, for instance
   the `Σ_n` relations, given by a universal `Σ_n` formula, is never cofinal.
2. If the language is countable, there is a strictly increasing `ω`-sequence of ordinals defined
   without parameters which is cofinal in the ordinals definable with parameters.  So the
   supremum of the definable ordinals is not attained and has cofinality `ω`.
-/

namespace OMA.S_mo_342341

open FirstOrder

def HasType {X : Type 1} (R : X → X → Prop) (o : Ordinal.{1}) : Prop :=
  ∃ h : IsWellOrder {x // R x x} (fun a b => R a.1 b.1 ∧ a ≠ b),
    @Ordinal.type _ (fun a b : {x // R x x} => R a.1 b.1 ∧ a ≠ b) h = o

def Fam {L : FirstOrder.Language.{0, 0}} {M : Type 1} [L.Structure M] (σ : L.Formula (Fin 3)) (p : M) :
    M → M → Prop := fun x y => σ.Realize ![p, x, y]

def Rel {L : FirstOrder.Language.{0, 0}} {M : Type 1} [L.Structure M] (ψ : L.Formula (Fin 2)) :
    M → M → Prop := fun x y => ψ.Realize ![x, y]

theorem main :
    ∀ (M : Set ZFSet.{0}), M.Nonempty → (∀ x ∈ M, ∀ y ∈ x, y ∈ M) →
      (∀ f : ℕ → ZFSet.{0}, (∀ n, f n ∈ M) → ∃ c ∈ M, ∀ z, z ∈ c ↔ ∃ n, z = f n) →
    ∀ (L : FirstOrder.Language.{0, 0}) [L.Structure M] (E : L.Relations 2),
      (∀ x y : M, Language.Structure.RelMap E ![x, y] ↔ x.1 ∈ y.1) →
    ∀ w : L.Formula (Fin 2), IsWellOrder M (Rel w) →
      (∀ σ : L.Formula (Fin 3), ∃ (ψ : L.Formula (Fin 2)) (o : Ordinal.{1}),
        HasType (Rel (M := M) ψ) o ∧ ∀ (p : M) (o' : Ordinal.{1}), HasType (Fam σ p) o' → o' < o) ∧
      (Countable L.Symbols → ∃ f : ℕ → Ordinal.{1}, StrictMono f ∧
        (∀ n, ∃ ψ : L.Formula (Fin 2), HasType (Rel (M := M) ψ) (f n)) ∧
        ∀ (σ : L.Formula (Fin 3)) (p : M) (o : Ordinal.{1}), HasType (Fam σ p) o →
          ∃ n, o < f n) := by
  sorry

end OMA.S_mo_342341
