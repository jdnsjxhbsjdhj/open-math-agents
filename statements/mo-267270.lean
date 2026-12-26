import Mathlib

/-!
# The tree property at successors of singular limits of strongly compact cardinals

Source: https://mathoverflow.net/questions/267270

The post asks for analogues of Silver's theorem: if every `ℵ_{α+1}` with α < ω₁ a limit carries an
Aronszajn tree, must `ℵ_{ω₁+1}` carry one? A remark in the post explains why the simplest way to get
the tree property at the successor of a singular cardinal of cofinality ω₁ gives no counterexample:
a limit of an increasing ω₁-sequence of strongly compact cardinals also has the tree property at the
successor of the supremum of every limit initial segment. `main` proves the theorem behind this remark
(Magidor and Shelah) and the remark itself.
-/

namespace OMA.S_mo_267270

open Cardinal Order

universe u

/-- `κ` is strongly compact: it is regular, uncountable, and every `κ`-complete proper filter extends to
a `κ`-complete ultrafilter. -/
def StronglyCompact (κ : Cardinal.{u}) : Prop :=
  κ.IsRegular ∧ ℵ₀ < κ ∧ ∀ (I : Type u) (F : Filter I), F.NeBot → CardinalInterFilter F κ →
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ CardinalInterFilter (U : Filter I) κ

/-- `T` with height function `h` is a `κ`-tree: the height is `κ` and the levels have size less
than `κ`. -/
structure IsTree (κ : Cardinal.{u}) {T : Type u} [PartialOrder T] (h : T → Ordinal.{u}) : Prop where
  lt : ∀ x, h x < κ.ord
  mono : ∀ x y : T, x < y → h x < h y
  pred : ∀ y : T, ∀ α < h y, ∃ x : T, x < y ∧ h x = α
  chain : ∀ x x' y : T, x ≤ y → x' ≤ y → x ≤ x' ∨ x' ≤ x
  nonempty : ∀ α < κ.ord, ∃ x, h x = α
  level : ∀ α < κ.ord, #{x // h x = α} < κ

/-- `b` is a cofinal branch. -/
def CofinalBranch (κ : Cardinal.{u}) {T : Type u} [PartialOrder T] (h : T → Ordinal.{u})
    (b : Set T) : Prop :=
  IsChain (fun x y : T => x ≤ y) b ∧ ∀ α < κ.ord, ∃ x ∈ b, h x = α

/-- There is a `κ`-Aronszajn tree: a `κ`-tree without a cofinal branch. -/
def HasAronszajnTree (κ : Cardinal.{u}) : Prop :=
  ∃ (T : Type u) (_ : PartialOrder T) (h : T → Ordinal.{u}),
    IsTree κ h ∧ ∀ b : Set T, ¬ CofinalBranch κ h b

theorem main :
    -- the successor of a singular limit of strongly compact cardinals has the tree property
    (∀ μ : Cardinal.{u}, μ.IsSingular → (∀ ν < μ, ∃ κ, ν < κ ∧ κ < μ ∧ StronglyCompact κ) →
      ¬ HasAronszajnTree (succ μ)) ∧
    -- the remark: for an increasing ω₁-sequence of strongly compact cardinals this holds at the
    -- successor of the supremum of the whole sequence (α = ω₁) and of every limit initial segment
    (∀ κ : Ordinal.{u} → Cardinal.{u},
      (∀ ξ < (ℵ₁ : Cardinal.{u}).ord, StronglyCompact (κ ξ)) →
      (∀ ξ η, ξ < η → η < (ℵ₁ : Cardinal.{u}).ord → κ ξ < κ η) →
      ∀ α ≤ (ℵ₁ : Cardinal.{u}).ord, IsSuccLimit α →
      ∀ μ, IsLUB (κ '' Set.Iio α) μ → μ.IsSingular ∧ ¬ HasAronszajnTree (succ μ)) := by
  sorry

end OMA.S_mo_267270
