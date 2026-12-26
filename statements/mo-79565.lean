import Mathlib

/-!
# Forcing the nonexistence of a certain set (WISC — Weakly Initial Set of Covers)

Source: https://mathoverflow.net/questions/79565

We formalize the Weakly Initial Set of Covers (WISC) axiom and its quantitative version
(requiring `|C_S| < κ`) in the category of `κ`-supported `Perm(α)`-sets (the Fraenkel-Mostowski /
Schanuel permutation model setting referenced in the question and answers), and prove:
1. **Failure of quantitative `κ`-WISC for every regular strong-limit cardinal `κ = #α`**
   (covering both `κ = ℵ₀` and every strongly inaccessible cardinal `κ`): for every nonempty
   `κ`-supported `Perm(α)`-set `S`, no family of covers `C : I → Cover α S` of cardinality
   `#I < #α` can be weakly initial.
2. **Existence of a small weakly initial set of covers of the terminal object `1`** via the
   orbit cosets `Perm(α) ⧸ Fix(E)` over all `κ`-small supports `E ⊆ α`.
3. **Exact threshold at `α = ℕ` (Schanuel / finite-support permutation model)**: `ℕ` satisfies
   the regularity and strong-limit hypotheses, so quantitative WISC fails for every finite family
   (`#I < ℵ₀`, in particular COSHEP / presentation axiom `κ = 2`), while a countable family
   indexed by `Finset ℕ` (`#I = ℵ₀`) is a weakly initial set of covers of `1`.
-/

namespace OMA.S_mo_79565

/-- A `Perm(α)`-set in which every element has a support `E ⊆ α` of cardinality `< #α`. -/
structure SmallSupportSet (α : Type) where
  carrier : Type
  action : MulAction (Equiv.Perm α) carrier
  supported : ∀ x : carrier, ∃ E : Set α, Cardinal.mk E < Cardinal.mk α ∧
    ∀ g : Equiv.Perm α, (∀ a ∈ E, g a = a) → action.smul g x = x

/-- A `Perm(α)`-equivariant map between two `SmallSupportSet α`. -/
def EquivariantMap {α : Type} (A B : SmallSupportSet α) (s : A.carrier → B.carrier) : Prop :=
  ∀ (g : Equiv.Perm α) (x : A.carrier), s (A.action.smul g x) = B.action.smul g (s x)

/-- A surjective equivariant cover `p : A → S` in `SmallSupportSet α`. -/
structure Cover (α : Type) (S : SmallSupportSet α) where
  domain : SmallSupportSet α
  proj : domain.carrier → S.carrier
  equivariant : EquivariantMap domain S proj
  surjective : Function.Surjective proj

/-- The WISC property for a family `C : I → Cover α S`: every cover `f : B → S` receives an
equivariant map `s : A_i → B` over `S` from some cover `(p_i : A_i → S)` in `C`. -/
def IsWISC {α : Type} (S : SmallSupportSet α) {I : Type} (C : I → Cover α S) : Prop :=
  ∀ B : Cover α S, ∃ (i : I) (s : (C i).domain.carrier → B.domain.carrier),
    EquivariantMap (C i).domain B.domain s ∧ ∀ x, B.proj (s x) = (C i).proj x

/-- The terminal `SmallSupportSet α` on `PUnit` with trivial `Perm(α)`-action. -/
def unitSet (α : Type) [Nonempty α] : SmallSupportSet α where
  carrier := PUnit
  action :=
    { smul := fun _ _ => PUnit.unit
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  supported := fun _ =>
    ⟨∅, by
      simp only [Cardinal.mk_eq_zero]
      exact pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero α), fun _ _ => rfl⟩

/-- Regularity and strong-limit closure on `α` (satisfied by `ℕ` and by any strongly inaccessible
cardinal). -/
def IsRegularStrongLimit (α : Type) : Prop :=
  Infinite α ∧
  (∀ (I : Type) (E : I → Set α),
    Cardinal.mk I < Cardinal.mk α →
    (∀ i, Cardinal.mk (E i) < Cardinal.mk α) →
    Cardinal.mk (⋃ i, E i) < Cardinal.mk α) ∧
  (∀ (S : Set α), Cardinal.mk S < Cardinal.mk α → Cardinal.mk (Set S) < Cardinal.mk α)

/-- Main theorem: failure of quantitative `κ`-WISC for all regular strong-limit `α` and nonempty
`S`, existence of a WISC of `1` indexed by `< κ`-small subsets, and the exact `ℵ₀` threshold in
the finite-support `Perm(ℕ)`-set model. -/
theorem main :
    (∀ (α : Type), IsRegularStrongLimit α →
      ∀ (S : SmallSupportSet α), Nonempty S.carrier →
        ∀ (I : Type) (C : I → Cover α S),
          Cardinal.mk I < Cardinal.mk α → ¬ IsWISC S C) ∧
    (∀ (α : Type) [Nonempty α],
      ∃ (C : {E : Set α // Cardinal.mk E < Cardinal.mk α} → Cover α (unitSet α)),
        IsWISC (unitSet α) C) ∧
    (IsRegularStrongLimit ℕ ∧
      ∃ (C : Finset ℕ → Cover ℕ (unitSet ℕ)), IsWISC (unitSet ℕ) C) := by
  sorry

end OMA.S_mo_79565
