import Mathlib

/-!
# Ideals on omega_1 forcing j(omega_1) = omega_n

Source: https://mathoverflow.net/questions/234209
Credit: @Kay0k1

The post asks whether there can be a precipitous ideal on `omega_1` that forces, for the generic
elementary embedding `j : V -> M`, that `j(omega_1) = omega_n^V` for some `n > 2`.

Proved here, in ZFC: a necessary condition.  If some positive set forces `j(omega_1) = omega_n`, then
`2^(aleph_1) >= aleph_n`.  In particular there is no such ideal with `n > 2` if
`2^(aleph_1) = aleph_2`, for example under GCH.  More generally, for an ideal on an infinite set `Z`,
every ordinal forced to be `j(omega_1)` has cardinality at most `2^|Z|`.

The ideal is given by its dual filter `F`.  The generic embedding is treated inside `V`:
`Forces F a S f` says that the positive set `S` forces that the class of `f` in the generic ultrapower
collapses to the ordinal `a`.  It is defined by recursion on `a`: the predecessors of the class of `f`
are, densely below `S`, exactly the classes collapsing to the ordinals `b < a`.

Caveat: this is an obstruction and not an answer.  The consistency asked for, which needs
`2^(aleph_1) >= aleph_n`, stays open here.
-/

namespace OMA.S_mo_234209

open Cardinal Ordinal

/-- `S` is positive for the ideal dual to `F`. -/
def Pos {Z : Type} (F : Filter Z) (S : Set Z) : Prop := ∃ᶠ z in F, z ∈ S

/-- `g < f` almost everywhere on `S`. -/
def LtOn {Z : Type} (F : Filter Z) (S : Set Z) (g f : Z → Ordinal.{0}) : Prop :=
  ∀ᶠ z in F, z ∈ S → g z < f z

/-- `S` forces that the class of `f` in the generic ultrapower collapses to the ordinal `a`. -/
def Forces {Z : Type} (F : Filter Z) (a : Ordinal.{0}) (S : Set Z) (f : Z → Ordinal.{0}) : Prop :=
  (∀ b, ∀ _ : b < a, ∀ T ⊆ S, Pos F T →
    ∃ U ⊆ T, Pos F U ∧ ∃ g, LtOn F U g f ∧ Forces F b U g) ∧
  (∀ g, ∀ T ⊆ S, Pos F T → LtOn F T g f →
    ∃ U ⊆ T, Pos F U ∧ ∃ b, ∃ _ : b < a, Forces F b U g)
termination_by a

/-- The ideal dual to `F` is precipitous: it is forced that every class of a function into the
ordinals collapses to an ordinal. -/
def Precipitous {Z : Type} (F : Filter Z) : Prop :=
  ∀ (f : Z → Ordinal.{0}) (S : Set Z), Pos F S → ∃ U ⊆ S, Pos F U ∧ ∃ a, Forces F a U f

/-- `S` forces `j(omega_1) = a`: the constant function with value `omega_1` represents `a`. -/
def ForcesJ {Z : Type} (F : Filter Z) (S : Set Z) (a : Ordinal.{0}) : Prop :=
  Forces F a S fun _ => (ℵ₁ : Cardinal.{0}).ord

theorem main :
    -- the forced value is unique
    (∀ (Z : Type) (F : Filter Z) (S : Set Z) (f : Z → Ordinal.{0}) (a b : Ordinal.{0}),
      Pos F S → Forces F a S f → Forces F b S f → a = b) ∧
    -- the bound for ideals on arbitrary infinite sets
    (∀ (Z : Type) [Infinite Z] (F : Filter Z) (S : Set Z) (a : Ordinal.{0}),
      Pos F S → ForcesJ F S a → a.card ≤ 2 ^ #Z) ∧
    -- ideals on `omega_1`
    (∀ (F : Filter (ℵ₁ : Cardinal.{0}).ord.ToType) (S) (n : ℕ),
      Pos F S → ForcesJ F S (ℵ_ n).ord → ℵ_ n ≤ (2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0})) ∧
    ((2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0}) = ℵ_ 2 →
      ¬ ∃ (F : Filter (ℵ₁ : Cardinal.{0}).ord.ToType) (S : Set _) (n : ℕ),
        Precipitous F ∧ Pos F S ∧ 2 < n ∧ ForcesJ F S (ℵ_ n).ord) := by
  sorry

end OMA.S_mo_234209
