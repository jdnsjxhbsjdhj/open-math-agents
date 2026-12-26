import Mathlib

/-!
# Length of Gaps in Clockable Values

Source: https://mathoverflow.net/questions/323970
Credit: @SirMacke

The source asks how fast the lengths of the gaps in the ordinals clockable by ordinal Turing
machines (OTMs) grow and, as its concrete example: "is there a relatively simple upper-bound for a
value `α` such that the first gap that occurs after `ω^CK_α` has a length greater than
`ω^CK_{α+1}`?" This file formalizes that concrete question. The informal request for an intuition
about the growth of the gap function is not a proposition and is not covered.

**The bound.** The source names no bound, so one is specified here: the least ordinal `β` such that
`L_β` is a `Σ₁`-elementary substructure of `L_{β⁺⁺}`, where `β⁺⁺` is the second admissible ordinal
above `β` (the least "`(⁺⁺)`-stable" ordinal). The theorem says that this `β` exists and that some
`α ≤ β` has the property asked for.

Why this bound (informal): a halting computation of length below `β⁺⁺` is an element of `L_{β⁺⁺}`,
so by `Σ₁`-elementarity and determinism the program halts before `β`. Hence no ordinal in
`[β, β⁺⁺)` is clockable. The gap containing `β` starts at some `γ ≤ β`, and by Carl (Corollary 5.7 of
the note below: gaps start at admissible limits of admissible ordinals) `γ = ω^CK_α` with `α ≤ β`.
Its length is at least `β⁺⁺ > ω^CK_{α+1}`.

**Conventions.**
* Machines: P. Koepke, *Turing computations on ordinals* (arXiv:math/0502264), Definition 2, with
  finitely many tapes as in M. Carl, *A Note on Clockability for Ordinal Turing Machines*
  (arXiv:1906.10087). Empty input, no ordinal parameters.
* `α` is clockable if some program halts at time `α + 1`, that is, the `α`-th step is the one that
  halts (Carl, Definition 2.1). So limit ordinals can be clockable.
* A gap is a maximal interval `[a, b)` of non-clockable ordinals below the supremum of the clockable
  ordinals; its length is the order type `b - a` (Carl, Definition 2.1).
* `ω^CK_α` is the `α`-th admissible ordinal, counted from `ω^CK_0 = ω`.
* The first gap after `ω^CK_α` is the first gap starting at or after `ω^CK_α`.
-/

namespace OMA.S_mo_323970

open Order

/-! ### The constructible hierarchy, admissible ordinals, `Σ₁`-elementarity -/

/-- Formulas of set theory with free variables indexed by `Fin n`. In `ball j φ` and `ex φ` the
bound variable is variable `0` of `φ`, and variable `i` of the formula is variable `i + 1` of `φ`. -/
inductive Fml : ℕ → Type
  | mem {n : ℕ} (i j : Fin n) : Fml n
  | eq {n : ℕ} (i j : Fin n) : Fml n
  | neg {n : ℕ} (φ : Fml n) : Fml n
  | and {n : ℕ} (φ ψ : Fml n) : Fml n
  /-- the bounded quantifier `∀ x ∈ v_j, φ` -/
  | ball {n : ℕ} (j : Fin n) (φ : Fml (n + 1)) : Fml n
  /-- the unbounded quantifier `∃ x, φ` -/
  | ex {n : ℕ} (φ : Fml (n + 1)) : Fml n

/-- Satisfaction in the structure `(X, ∈)`. -/
def Sat (X : Set ZFSet.{0}) : {n : ℕ} → Fml n → (Fin n → ZFSet.{0}) → Prop
  | _, .mem i j, v => v i ∈ v j
  | _, .eq i j, v => v i = v j
  | _, .neg φ, v => ¬ Sat X φ v
  | _, .and φ ψ, v => Sat X φ v ∧ Sat X ψ v
  | _, .ball j φ, v => ∀ x ∈ X, x ∈ v j → Sat X φ (Fin.cons x v)
  | _, .ex φ, v => ∃ x ∈ X, Sat X φ (Fin.cons x v)

/-- `Δ₀` formulas: all quantifiers are bounded. -/
def IsDelta0 : {n : ℕ} → Fml n → Prop
  | _, .mem _ _ => True
  | _, .eq _ _ => True
  | _, .neg φ => IsDelta0 φ
  | _, .and φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | _, .ball _ φ => IsDelta0 φ
  | _, .ex _ => False

/-- `Σ₁` formulas: a block of unbounded existential quantifiers in front of a `Δ₀` formula. -/
inductive IsSigma1 : {n : ℕ} → Fml n → Prop
  | delta0 {n : ℕ} {φ : Fml n} : IsDelta0 φ → IsSigma1 φ
  | ex {n : ℕ} {φ : Fml (n + 1)} : IsSigma1 φ → IsSigma1 (.ex φ)

/-- `s ⊆ X` is first-order definable over `(X, ∈)` with parameters from `X`. -/
def IsDefinable (X s : Set ZFSet.{0}) : Prop :=
  ∃ (n : ℕ) (φ : Fml (n + 1)) (p : Fin n → ZFSet.{0}),
    (∀ i, p i ∈ X) ∧ s = {x | x ∈ X ∧ Sat X φ (Fin.cons x p)}

/-- The level `L_α = ⋃_{β < α} Def(L_β)` of Gödel's constructible hierarchy. -/
def L (α : Ordinal.{0}) : Set ZFSet.{0} :=
  {y | ∃ β, ∃ _ : β < α, IsDefinable (L β) {z | z ∈ y}}
termination_by α

/-- `α` is admissible: a limit ordinal such that `L_α` satisfies `Δ₀`-collection with parameters
(equivalently, `L_α` is a model of Kripke–Platek set theory). The least one is `ω`. -/
def Admissible (α : Ordinal.{0}) : Prop :=
  IsSuccLimit α ∧
    ∀ (n : ℕ) (φ : Fml (n + 2)), IsDelta0 φ →
      ∀ p : Fin n → ZFSet.{0}, (∀ i, p i ∈ L α) → ∀ a ∈ L α,
        (∀ x ∈ L α, x ∈ a → ∃ y ∈ L α, Sat (L α) φ (Fin.cons y (Fin.cons x p))) →
          ∃ b ∈ L α, ∀ x ∈ L α, x ∈ a →
            ∃ y ∈ L α, y ∈ b ∧ Sat (L α) φ (Fin.cons y (Fin.cons x p))

/-- `ω^CK_α`, the `α`-th admissible ordinal: `ω^CK_0 = ω`, `ω^CK_1` is the Church–Kleene ordinal. -/
noncomputable def omegaCK (α : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.enumOrd {γ | Admissible γ} α

/-- `β⁺`, the least admissible ordinal above `β`. -/
noncomputable def nextAdmissible (β : Ordinal.{0}) : Ordinal.{0} :=
  sInf {γ | Admissible γ ∧ β < γ}

/-- `L_β ≺_{Σ₁} L_γ`. -/
def Sigma1Elementary (β γ : Ordinal.{0}) : Prop :=
  L β ⊆ L γ ∧ ∀ (n : ℕ) (φ : Fml n), IsSigma1 φ →
    ∀ p : Fin n → ZFSet.{0}, (∀ i, p i ∈ L β) → (Sat (L β) φ p ↔ Sat (L γ) φ p)

/-! ### Ordinal Turing machines -/

/-- A program with `k` tapes, each with its own head. The program states are the `q < numStates`;
the machine stops as soon as its state is not a program state. In state `q`, reading `r i` on tape
`i`, it writes `write q r i` there, moves head `i` to the right if `right q r i` is true and to the
left otherwise, and goes to state `next q r`. (Values at `q ≥ numStates` are never used, so a program
is a finite object.) -/
structure Program where
  k : ℕ
  numStates : ℕ
  write : ℕ → (Fin k → Bool) → Fin k → Bool
  right : ℕ → (Fin k → Bool) → Fin k → Bool
  next : ℕ → (Fin k → Bool) → ℕ

/-- A machine configuration: the state, the head positions and the contents of the tapes, whose
cells are indexed by all ordinals. -/
structure Config (k : ℕ) where
  state : ℕ
  head : Fin k → Ordinal.{0}
  tape : Fin k → Ordinal.{0} → Bool

/-- One step to the left: `γ + 1 ↦ γ`; from `0` or a limit position the head goes to `0`. -/
noncomputable def moveLeft (h : Ordinal.{0}) : Ordinal.{0} :=
  open Classical in if h ∈ Set.range (fun γ : Ordinal.{0} => γ + 1) then Ordinal.pred h else 0

/-- One step of the computation. A stopped machine keeps its configuration. -/
noncomputable def Program.step (P : Program) (c : Config P.k) : Config P.k :=
  if c.state < P.numStates then
    let r : Fin P.k → Bool := fun i => c.tape i (c.head i)
    { state := P.next c.state r
      head := fun i => if P.right c.state r i then c.head i + 1 else moveLeft (c.head i)
      tape := fun i => Function.update (c.tape i) (c.head i) (P.write c.state r i) }
  else c

/-- The inferior limit, as `s → l`, of `f s` over those `s < l` with `good s`. -/
noncomputable def liminfBelow {A : Type*} [SupSet A] [InfSet A] (l : Ordinal.{0})
    (good : ∀ s < l, Prop) (f : ∀ s < l, A) : A :=
  sSup {x | ∃ r < l, x = sInf {y | ∃ (s : Ordinal.{0}) (hs : s < l), r ≤ s ∧ good s hs ∧ y = f s hs}}

/-- The configuration at a limit time `l`: the state and the cell contents are inferior limits
(for a cell with values `0`, `1`: the value is `1` iff it is eventually constantly `1`), and each
head position is the inferior limit over the earlier times at which the machine was in the limit
state. -/
noncomputable def limitConfig {k : ℕ} (l : Ordinal.{0}) (C : ∀ s < l, Config k) : Config k :=
  let q : ℕ := liminfBelow l (fun _ _ => True) (fun s hs => (C s hs).state)
  { state := q
    head := fun i => liminfBelow l (fun s hs => (C s hs).state = q) (fun s hs => (C s hs).head i)
    tape := fun i ξ => open Classical in
      decide (∃ r < l, ∀ (s : Ordinal.{0}) (hs : s < l), r ≤ s → (C s hs).tape i ξ = true) }

/-- The configuration at time `t`, started in state `0` with all heads at `0` on empty tapes. -/
noncomputable def Program.config (P : Program) (t : Ordinal.{0}) : Config P.k :=
  Ordinal.limitRecOn t ⟨0, fun _ => 0, fun _ _ => false⟩ (fun _ c => P.step c)
    (fun l _ C => limitConfig l C)

/-- `α` is OTM-clockable: some program, started on empty tapes, is still running at time `α` and
has stopped at time `α + 1`. -/
def Clockable (α : Ordinal.{0}) : Prop :=
  ∃ P : Program, (P.config α).state < P.numStates ∧ P.numStates ≤ (P.config (α + 1)).state

/-- `[a, b)` is a gap: a maximal nonempty interval of non-clockable ordinals below a clockable one. -/
def IsGap (a b : Ordinal.{0}) : Prop :=
  a < b ∧ (∀ x, a ≤ x → x < b → ¬ Clockable x) ∧ Clockable b ∧
    ∀ x < a, ∃ y, x ≤ y ∧ y < a ∧ Clockable y

/-- `[a, b)` is the first gap after `γ`: the first one that starts at or after `γ`. -/
def IsFirstGapAfter (γ a b : Ordinal.{0}) : Prop :=
  IsGap a b ∧ γ ≤ a ∧ ∀ a' b', IsGap a' b' → γ ≤ a' → a ≤ a'

/-- There is a least `β` with `L_β ≺_{Σ₁} L_{β⁺⁺}`, and it is an upper bound for the least `α` such
that the first gap after `ω^CK_α` has length greater than `ω^CK_{α+1}`. -/
theorem main :
    ∃ β, IsLeast {β | Sigma1Elementary β (nextAdmissible (nextAdmissible β))} β ∧
      ∃ α ≤ β, ∃ a b, IsFirstGapAfter (omegaCK α) a b ∧ omegaCK (α + 1) < b - a := by
  sorry

end OMA.S_mo_323970
