import Mathlib

/-!
# n-fold supercompactness below an extendible cardinal is correctly computed in V_lam

Source: https://mathoverflow.net/questions/403123
Credit: @Kay0k1

The first of the three quoted problems from the paper of Sato concerns the following fact about
ordinary supercompact cardinals: if lam is supercompact and kap < lam, then kap is supercompact if and
only if V_lam satisfies that kap is supercompact. Sato notes that this does not seem to carry over
to n-fold versions in the same way. The theorem shows that it does carry over to n-fold
supercompact kap, for every n, as soon as lam is extendible.

1. General form. Let psi be a formula in which every quantifier is bounded by membership in a set or by
   inclusion in a set. If lam is extendible and kap < lam, then the statement (for every
   ordinal gam there is w with psi(kap, gam, w)) holds in V if and only if it holds in V_lam.
2. Special case. If lam is extendible and kap < lam, then kap is n-fold supercompact if and only if
   it is n-fold supercompact in V_lam. Here n-fold supercompactness is expressed by normal
   ultrafilters, as in the usual characterization of n-huge cardinals. The file counts from
   zero: m = 0 is ordinary supercompactness, and m stands for (m+1)-fold supercompactness.
-/

namespace OMA.S_mo_403123

open Function

/-! ### Formulas, and extendible cardinals -/

/-- Formulas of set theory. The last two constructors are the quantifiers for all `x_i` in `x_j` and
for all `x_i` included in `x_j`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm
  | ball (i j : ℕ) (φ : Fm) : Fm
  | bsub (i j : ℕ) (φ : Fm) : Fm

/-- Satisfaction in the structure `W` with true membership. -/
def Sat (W : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .neg φ, e => ¬ Sat W φ e
  | .and φ ψ, e => Sat W φ e ∧ Sat W ψ e
  | .all i φ, e => ∀ x ∈ W, Sat W φ (update e i x)
  | .ball i j φ, e => ∀ x ∈ W, x ∈ e j → Sat W φ (update e i x)
  | .bsub i j φ, e => ∀ x ∈ W, x ⊆ e j → Sat W φ (update e i x)

/-- All quantifiers are bounded by membership or by inclusion. -/
def Bounded : Fm → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .neg φ => Bounded φ
  | .and φ ψ => Bounded φ ∧ Bounded ψ
  | .all _ _ => False
  | .ball _ _ φ => Bounded φ
  | .bsub _ _ φ => Bounded φ

/-- The level `V_a` of the cumulative hierarchy. -/
def V (a : Ordinal.{0}) : Set ZFSet.{0} := {x | x ∈ ZFSet.vonNeumann a}

/-- `f` is an elementary embedding of `V_a` into `V_b`. -/
def Elementary (a b : Ordinal.{0}) (f : ZFSet.{0} → ZFSet.{0}) : Prop :=
  (∀ x ∈ V a, f x ∈ V b) ∧
    ∀ (φ : Fm) (e : ℕ → ZFSet.{0}), (∀ n, e n ∈ V a) → (Sat (V a) φ e ↔ Sat (V b) φ (f ∘ e))

/-- `lam` is extendible: for each `η > 0` there is an elementary embedding of `V_(lam+η)` into some
`V_b` with critical point `lam` that sends `lam` above `lam + η`. -/
def Extendible (lam : Ordinal.{0}) : Prop :=
  ∀ η > 0, ∃ b f, Elementary (lam + η) b f ∧ (∀ α < lam, f α.toZFSet = α.toZFSet) ∧
    ∃ μ : Ordinal.{0}, f lam.toZFSet = μ.toZFSet ∧ lam + η < μ

/-- The assignment with `x₀ = κ`, `x₁ = γ`, `x₂ = w`, and `x_n = ∅` for `n ≥ 3`. -/
noncomputable def asg (κ γ : Ordinal.{0}) (w : ZFSet.{0}) : ℕ → ZFSet.{0} := fun n =>
  if n = 0 then κ.toZFSet else if n = 1 then γ.toZFSet else if n = 2 then w else ∅

/-! ### `n`-fold supercompact cardinals -/

/-- The property `θ` holds on a set in `U`. -/
def Large (U : ZFSet.{0}) (θ : ZFSet.{0} → Prop) : Prop := ∃ A ∈ U, ∀ x ∈ A, θ x

/-- The set `x ∩ γ` has order type `β`: some `f` is the graph of an isomorphism. -/
def Otp (x γ β : ZFSet.{0}) : Prop :=
  ∃ f : ZFSet.{0}, (∀ a ∈ x, a ∈ γ → ∃ b ∈ β, ZFSet.pair a b ∈ f) ∧
    (∀ b ∈ β, ∃ a ∈ x, a ∈ γ ∧ ZFSet.pair a b ∈ f) ∧
    ∀ a ∈ x, ∀ a' ∈ x, a ∈ γ → a' ∈ γ → ∀ b ∈ β, ∀ b' ∈ β,
      ZFSet.pair a b ∈ f → ZFSet.pair a' b' ∈ f → (a ∈ a' ↔ b ∈ b')

/-- There are ordinals `γ = γ₀ ≤ γ₁ ≤ … ≤ γ_m = δ` such that, for each `i < m`, the set of all `x` for
which `x ∩ γ_(i+1)` has order type `γ_i` is in `U`. -/
def Chain (U δ : ZFSet.{0}) : ℕ → ZFSet.{0} → Prop
  | 0, γ => γ = δ
  | m + 1, γ => ∃ γ', γ' ⊆ δ ∧ γ'.IsOrdinal ∧ γ ⊆ γ' ∧ Large U (fun x => Otp x γ' γ) ∧ Chain U δ m γ'

/-- `U` is a `κ`-complete normal fine ultrafilter on the power set of `δ`, concentrating on the sets `x`
for which `x ∩ γ` has order type below `κ`, and there is a chain of length `m` from `γ` to `δ`. For an
embedding `j` with critical point `κ` and `γ < j κ` this is the ultrafilter derived from the
image of `δ`, where `δ` is the `m`-th iterated image of `γ`. -/
structure Witness (m : ℕ) (κ γ δ U : ZFSet.{0}) : Prop where
  sub : ∀ A ∈ U, A ⊆ δ.powerset
  up : ∀ A ∈ U, ∀ B, B ⊆ δ.powerset → A ⊆ B → B ∈ U
  ultra : ∀ B, B ⊆ δ.powerset → (B ∈ U ↔ ¬ Large U fun x => x ∉ B)
  complete : ∀ β ∈ κ, ∀ S, S ⊆ δ.prod δ.powerset → (∀ ξ ∈ β, Large U fun x => ZFSet.pair ξ x ∈ S) →
    Large U fun x => ∀ ξ ∈ β, ZFSet.pair ξ x ∈ S
  normal : ∀ S, S ⊆ δ.prod δ.powerset → (∀ ξ ∈ δ, Large U fun x => ZFSet.pair ξ x ∈ S) →
    Large U fun x => ∀ ξ ∈ x, ZFSet.pair ξ x ∈ S
  fine : ∀ ξ ∈ δ, Large U fun x => ξ ∈ x
  small : Large U fun x => ∃ β ∈ κ, Otp x γ β
  chain : Chain U δ m γ

/-- `κ` is `(m+1)`-fold supercompact. -/
def FoldSC (m : ℕ) (κ : Ordinal.{0}) : Prop :=
  Ordinal.omega0 < κ ∧ ∀ γ, κ ≤ γ → ∃ δ : Ordinal.{0}, ∃ U, γ ≤ δ ∧
    Witness m κ.toZFSet γ.toZFSet δ.toZFSet U

/-- `κ` is `(m+1)`-fold supercompact in `V_lam`: for all `γ < lam` there are witnesses in `V_lam`. All
quantifiers in `Witness` are bounded, so being a witness means the same in `V_lam` and in `V`. -/
def FoldSCIn (lam : Ordinal.{0}) (m : ℕ) (κ : Ordinal.{0}) : Prop :=
  Ordinal.omega0 < κ ∧ ∀ γ, κ ≤ γ → γ < lam → ∃ δ < lam, ∃ U ∈ V lam, γ ≤ δ ∧
    Witness m κ.toZFSet γ.toZFSet δ.toZFSet U

theorem main : ∀ lam : Ordinal.{0}, Extendible lam → ∀ κ < lam,
    (∀ ψ, Bounded ψ → ((∀ γ, ∃ w, Sat Set.univ ψ (asg κ γ w)) ↔
      ∀ γ < lam, ∃ w ∈ V lam, Sat (V lam) ψ (asg κ γ w))) ∧
    ∀ m, FoldSC m κ ↔ FoldSCIn lam m κ := by
  sorry

end OMA.S_mo_403123
