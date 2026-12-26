import Mathlib

/-!
# Two-cardinal functions of sentences and the continuum function

Source: https://mathoverflow.net/questions/304435
Credit: @Kay0k1

For a sentence phi in a language with unary predicates P and Q, the post studies the supremum
f_phi(kappa) of the possible sizes of P in models of phi in which Q has size kappa. Two sentences
are generically equivalent if these functions agree in every forcing extension. The theorem is a
statement of ZFC, so it holds in every forcing extension. There are two sequences of sentences
whose functions are the n-th iterate of the cardinal successor and the n-th iterate of the
continuum function. All suprema are attained. Members of the same sequence with different indices
have different functions, and for n at least one the two n-th sentences have the same function if
and only if the generalized continuum hypothesis holds.
-/

namespace OMA.S_mo_304435

open FirstOrder Cardinal

/-- The sizes of `P` in models of `φ` in which `Q` has size `κ`. -/
def Sizes {L : FirstOrder.Language.{0, 0}} (P Q : L.Relations 1) (φ : L.Sentence)
    (κ : Cardinal.{0}) : Set Cardinal.{0} :=
  {μ | ∃ (A : Type) (_ : L.Structure A), A ⊨ φ ∧
    #{a : A // FirstOrder.Language.Structure.RelMap Q ![a]} = κ ∧
    #{a : A // FirstOrder.Language.Structure.RelMap P ![a]} = μ}

/-- The two-cardinal function of `φ`. -/
noncomputable def twoCard {L : FirstOrder.Language.{0, 0}} (P Q : L.Relations 1)
    (φ : L.Sentence) (κ : Cardinal.{0}) : Cardinal.{0} := sSup (Sizes P Q φ κ)

/-- The two-cardinal functions of `φ` and `ψ` agree at all infinite cardinals. -/
def SameFunction {L : FirstOrder.Language.{0, 0}} (P Q : L.Relations 1)
    (φ ψ : L.Sentence) : Prop :=
  ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → twoCard P Q φ κ = twoCard P Q ψ κ

theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (P Q : L.Relations 1) (σ β : ℕ → L.Sentence),
      (∀ n κ, ℵ₀ ≤ κ → IsGreatest (Sizes P Q (σ n) κ) (Order.succ^[n] κ)) ∧
      (∀ n κ, ℵ₀ ≤ κ → IsGreatest (Sizes P Q (β n) κ) ((fun μ => 2 ^ μ)^[n] κ)) ∧
      (∀ m n, SameFunction P Q (σ m) (σ n) ↔ m = n) ∧
      (∀ m n, SameFunction P Q (β m) (β n) ↔ m = n) ∧
      (∀ n, 1 ≤ n → (SameFunction P Q (σ n) (β n) ↔
        ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ)) := by
  sorry

end OMA.S_mo_304435
