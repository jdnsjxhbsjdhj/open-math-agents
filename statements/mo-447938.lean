import Mathlib.Computability.Halting
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.Rank

/-!
# Lifting Wilkie's theorem from N to other structures

MathOverflow question 447938 (Noah Schweber, 2023-05-31):
https://mathoverflow.net/questions/447938

For a first-order language `Sigma`, let `|=`, `|=_2`, and `|=_d` denote first-order satisfaction,
full second-order satisfaction, and second-order satisfaction with set quantifiers ranging over
definable-with-parameters subsets respectively. A first-order `Sigma`-theory `A` Wilkie-captures
a `Sigma`-structure `M` if:
1. `M |= A`.
2. Whenever `T` is a finite first-order `Sigma`-theory, `psi_1(X), ..., psi_n(X)` are first-order
   `Sigma`-formulas with a free set variable `X`,
   `M |=_2 T u {forall X, psi_i(X) : 1 <= i <= n}`, and
   `T u {forall X, psi_i(X) : 1 <= i <= n} |=_2 Th_2(M)`, there is a finite first-order
   `Sigma`-theory `S` (contained in `Th(M)`) such that
   `S u {forall X, psi_i(X) : 1 <= i <= n} |=_d A`.
3. `A` is maximal-mod-finite with properties (1) and (2): for any `Sigma`-theory `B` satisfying
   (1) and (2), there is a finite set `U` of first-order `Sigma`-sentences (contained in `Th(M)`)
   such that `A u U |= B`.

(In conditions (2) and (3), the finite sets `S` and `U` lie in `Th(M)`, matching the preorder on
subsets of `Th(M)` specified in the problem statement and in Wilkie's theorem.)

Working over `Sigma = {in}` and letting `V = (V_kappa; in)` where `kappa` is the least strongly
inaccessible cardinal, this asks whether `V` is Wilkie-capturable, and if so, whether there is a
computably enumerable theory that Wilkie-captures `V`.
-/

namespace OMA.S_mo_447938

universe u v

/-- First-order formulas in the language of set theory `{in}` with `n` free variables. -/
inductive SetFormula : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → SetFormula n
  | mem {n : ℕ} : Fin n → Fin n → SetFormula n
  | falsum {n : ℕ} : SetFormula n
  | imp {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | all {n : ℕ} : SetFormula (n + 1) → SetFormula n

/-- A first-order sentence in `{in}` (no free variables). -/
abbrev SetSentence : Type := SetFormula 0

/-- A first-order `{in}`-theory. -/
abbrev SetTheory : Type := Set SetSentence

/-- Standard first-order satisfaction of an `{in}`-formula in a structure `(V, r)`. -/
def SetFormula.Eval {V : Type v} (r : V → V → Prop) :
    ∀ {n : ℕ}, SetFormula n → (Fin n → V) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => r (ρ i) (ρ j)
  | _, .falsum, _ => False
  | _, .imp φ ψ, ρ => φ.Eval r ρ → ψ.Eval r ρ
  | _, .all φ, ρ => ∀ x : V, φ.Eval r (Fin.cons x ρ)

/-- First-order satisfaction `M |= phi` of a sentence. -/
def Models {V : Type v} (r : V → V → Prop) (φ : SetSentence) : Prop :=
  φ.Eval r Fin.elim0

/-- First-order satisfaction `M |= T` of a theory. -/
def ModelsTheory {V : Type v} (r : V → V → Prop) (T : SetTheory) : Prop :=
  ∀ φ ∈ T, Models r φ

/-- First-order semantic consequence `Gamma |= Delta` across nonempty `{in}`-structures in
`Type v`. -/
def TheoryEntails (Γ Δ : SetTheory) : Prop :=
  ∀ (W : Type v) [Nonempty W] (s : W → W → Prop), ModelsTheory s Γ → ModelsTheory s Δ

/-- A subset `X` of `V` is definable with parameters in `(V, r)`. -/
def IsParamDefinable {V : Type v} (r : V → V → Prop) (X : Set V) : Prop :=
  ∃ (k : ℕ) (θ : SetFormula (k + 1)) (p : Fin k → V),
    ∀ x : V, x ∈ X ↔ θ.Eval r (Fin.cons x p)

/-- First-order `{in}`-formulas with a distinguished free unary set variable `X` and `n` free
first-order variables. -/
inductive SchemeFormula : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → SchemeFormula n
  | mem {n : ℕ} : Fin n → Fin n → SchemeFormula n
  | inSet {n : ℕ} : Fin n → SchemeFormula n
  | falsum {n : ℕ} : SchemeFormula n
  | imp {n : ℕ} : SchemeFormula n → SchemeFormula n → SchemeFormula n
  | all {n : ℕ} : SchemeFormula (n + 1) → SchemeFormula n

/-- Satisfaction of a `SchemeFormula` in `(V, r)` with `X` interpreted by a given subset. -/
def SchemeFormula.Eval {V : Type v} (r : V → V → Prop) (X : Set V) :
    ∀ {n : ℕ}, SchemeFormula n → (Fin n → V) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => r (ρ i) (ρ j)
  | _, .inSet i, ρ => ρ i ∈ X
  | _, .falsum, _ => False
  | _, .imp φ ψ, ρ => φ.Eval r X ρ → ψ.Eval r X ρ
  | _, .all φ, ρ => ∀ x : V, φ.Eval r X (Fin.cons x ρ)

/-- Full second-order satisfaction `M |=_2 forall X, psi(X)` (allowing `m` free first-order
variables, universally closed). -/
def Models2ForallSet {V : Type v} (r : V → V → Prop) {m : ℕ} (ψ : SchemeFormula m) : Prop :=
  ∀ (X : Set V) (ρ : Fin m → V), ψ.Eval r X ρ

/-- Definable-with-parameters satisfaction `M |=_d forall X, psi(X)` (allowing `m` free
first-order variables, universally closed). -/
def ModelsDefForallSet {V : Type v} (r : V → V → Prop) {m : ℕ} (ψ : SchemeFormula m) : Prop :=
  ∀ X : Set V, IsParamDefinable r X → ∀ ρ : Fin m → V, ψ.Eval r X ρ

/-- A scheme template `psi(X)` bundling its number of free first-order variables. -/
abbrev SchemeTemplate : Type := Sigma SchemeFormula

/-- Second-order `{in}`-formulas with `n` free first-order variables and free relation variables
whose arities are listed in `ctx`. -/
inductive SOFormula : ℕ → List ℕ → Type
  | eq {n : ℕ} {ctx : List ℕ} : Fin n → Fin n → SOFormula n ctx
  | mem {n : ℕ} {ctx : List ℕ} : Fin n → Fin n → SOFormula n ctx
  | rel {n : ℕ} {ctx : List ℕ} (j : Fin ctx.length) :
      (Fin (ctx.get j) → Fin n) → SOFormula n ctx
  | falsum {n : ℕ} {ctx : List ℕ} : SOFormula n ctx
  | imp {n : ℕ} {ctx : List ℕ} : SOFormula n ctx → SOFormula n ctx → SOFormula n ctx
  | allFO {n : ℕ} {ctx : List ℕ} : SOFormula (n + 1) ctx → SOFormula n ctx
  | allSO {n : ℕ} {ctx : List ℕ} (k : ℕ) : SOFormula n (k :: ctx) → SOFormula n ctx

/-- A closed second-order `{in}`-sentence. -/
abbrev SOSentence : Type := SOFormula 0 []

/-- Full second-order assignment of relations on `V` matching an arity context `ctx`. -/
def SOEnv (V : Type v) : List ℕ → Type v
  | [] => PUnit
  | k :: ctx => ((Fin k → V) → Prop) × SOEnv V ctx

/-- Lookup of the `j`-th relation variable in a full second-order environment. -/
def SOEnv.lookup {V : Type v} :
    ∀ {ctx : List ℕ}, SOEnv V ctx → (j : Fin ctx.length) → (Fin (ctx.get j) → V) → Prop
  | _ :: _, (R, _), ⟨0, _⟩ => R
  | _ :: _, (_, σ), ⟨j + 1, h⟩ => SOEnv.lookup σ ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Full second-order satisfaction of an `SOFormula` in `(V, r)`. -/
def SOFormula.Eval {V : Type v} (r : V → V → Prop) :
    ∀ {n : ℕ} {ctx : List ℕ}, SOFormula n ctx → (Fin n → V) → SOEnv V ctx → Prop
  | _, _, .eq i j, ρ, _ => ρ i = ρ j
  | _, _, .mem i j, ρ, _ => r (ρ i) (ρ j)
  | _, _, .rel j args, ρ, σ => σ.lookup j (fun a => ρ (args a))
  | _, _, .falsum, _, _ => False
  | _, _, .imp φ ψ, ρ, σ => φ.Eval r ρ σ → ψ.Eval r ρ σ
  | _, _, .allFO φ, ρ, σ => ∀ x : V, φ.Eval r (Fin.cons x ρ) σ
  | _, _, .allSO k φ, ρ, σ => ∀ R : (Fin k → V) → Prop, φ.Eval r ρ (R, σ)

/-- Full second-order satisfaction `M |=_2 phi` of a second-order sentence. -/
def Models2 {V : Type v} (r : V → V → Prop) (φ : SOSentence) : Prop :=
  φ.Eval r Fin.elim0 PUnit.unit

/-- The full second-order theory `Th_2(M)` of `(V, r)`. -/
def SecondOrderTh {V : Type v} (r : V → V → Prop) : Set SOSentence :=
  {φ | Models2 r φ}

/-- Conditions (1) and (2) in the definition of Wilkie-capturing `(V, r)`. -/
def SatisfiesWilkieConditions {V : Type v} (r : V → V → Prop) (A : SetTheory) : Prop :=
  ModelsTheory r A ∧
  ∀ (T : Finset SetSentence) (n : ℕ) (ψ : Fin n → SchemeTemplate),
    ModelsTheory r (T : SetTheory) →
    (∀ i : Fin n, Models2ForallSet r (ψ i).2) →
    (∀ (W : Type v) [Nonempty W] (s : W → W → Prop),
      ModelsTheory s (T : SetTheory) →
      (∀ i : Fin n, Models2ForallSet s (ψ i).2) →
      ∀ φ ∈ SecondOrderTh r, Models2 s φ) →
    ∃ S : Finset SetSentence,
      ModelsTheory r (S : SetTheory) ∧
      ∀ (W : Type v) [Nonempty W] (s : W → W → Prop),
        ModelsTheory s (S : SetTheory) →
        (∀ i : Fin n, ModelsDefForallSet s (ψ i).2) →
        ModelsTheory s A

/-- A first-order `{in}`-theory `A` Wilkie-captures the `{in}`-structure `(V, r)`. -/
def WilkieCaptures {V : Type v} (r : V → V → Prop) (A : SetTheory) : Prop :=
  SatisfiesWilkieConditions r A ∧
  ∀ B : SetTheory, SatisfiesWilkieConditions r B →
    ∃ U : Finset SetSentence,
      ModelsTheory r (U : SetTheory) ∧ TheoryEntails.{v} (A ∪ (U : SetTheory)) B

/-- The `{in}`-structure `(V, r)` is Wilkie-capturable. -/
def WilkieCapturable {V : Type v} (r : V → V → Prop) : Prop :=
  ∃ A : SetTheory, WilkieCaptures r A

/-- Canonical primitive recursive Goedel numbering of first-order `{in}`-formulas. -/
def SetFormula.goedelCode : ∀ {n : ℕ}, SetFormula n → ℕ
  | _, .eq i j => Nat.pair 0 (Nat.pair i.1 j.1)
  | _, .mem i j => Nat.pair 1 (Nat.pair i.1 j.1)
  | _, .falsum => Nat.pair 2 0
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair φ.goedelCode ψ.goedelCode)
  | _, .all φ => Nat.pair 4 φ.goedelCode

/-- A first-order `{in}`-theory `A` is computably enumerable if its set of Goedel numbers is a
recursively enumerable predicate on `Nat`. -/
def IsComputablyEnumerable (A : SetTheory) : Prop :=
  REPred (fun c : ℕ => ∃ φ ∈ A, φ.goedelCode = c)

/-- `kappa` is the least strongly inaccessible cardinal. -/
def IsLeastStronglyInaccessible (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible ∧ ∀ μ : Cardinal.{u}, μ.IsInaccessible → κ ≤ μ

/-- The von Neumann cumulative-hierarchy stage `V_alpha` consisting of sets of rank `< alpha`. -/
def VonNeumannStage (α : Ordinal.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x.rank < α}

/-- The membership relation on `V_alpha`. -/
def VonNeumannMem (α : Ordinal.{u}) (x y : VonNeumannStage α) : Prop :=
  x.1 ∈ y.1

/-- Both parts of MathOverflow 447938: for `V = (V_kappa; in)` with `kappa` the least strongly
inaccessible cardinal, `V` is Wilkie-capturable, and moreover there exists a computably
enumerable first-order `{in}`-theory that Wilkie-captures `V`. -/
theorem main :
    ∀ κ : Cardinal.{u}, IsLeastStronglyInaccessible κ →
      WilkieCapturable (VonNeumannMem κ.ord) ∧
      ∃ A : SetTheory, IsComputablyEnumerable A ∧ WilkieCaptures (VonNeumannMem κ.ord) A := by
  sorry

end OMA.S_mo_447938
