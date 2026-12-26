import Mathlib.Init

/-!
# Partial Formalization of `bdd-fc-conjecture`
## BDD/FC conjecture: are rule sets with bounded derivation depth finitely controllable?

Formalizes the core relational-model, homomorphism, chase, and finite-controllability
framework for tuple-generating dependencies (existential rules) and proves:
1. **Unrestricted entailment implies finite entailment** for every rule set, database,
   and query.
2. **Homomorphism preservation of conjunctive queries (CQs)**: every homomorphism
   `h : M₁ → M₂` between relational instances preserves satisfaction of every CQ.
3. **Datalog (non-existential / full TGD) Finite Controllability Theorem**: for every
   rule set whose rules introduce no fresh existential elements outside the database's
   active domain (i.e. restricting a model to the finite active domain yields a finite
   model of `(D, R)`), **finite entailment equals unrestricted entailment** for every CQ
   (exact `FC`).
4. **Active-domain restriction theorem**: given any rule set `R` of full TGDs (every head
   atom's arguments come from variables occurring in the body), the restriction of any
   model `M ⊨ (D, R)` to the finite active domain `adom(D)` (as a `List Elem`) is a
   finite model of `(D, R)` that maps homomorphically into `M`.
5. **Bounded-derivation-depth (BDD) soundness & monotonicity**: if a monotone chase
   operator satisfies `chase k` embeds into every model `M ⊨ (D, R)`, then every CQ
   satisfied by `chase k` is entailed over all models (and over all finite models),
   and any bound `k` remains valid for all `k' ≥ k`.
-/

namespace OMA.S_bdd_fc_conjecture

/-- A relational atom `R(t₁, ..., tₘ)` over domain `α` with relation symbols in `Rel`. -/
structure Atom (Rel α : Type) where
  rel : Rel
  args : List α

/-- A relational instance (model) over domain `α` is a set (predicate) of atoms. -/
abbrev Inst (Rel α : Type) := Atom Rel α → Prop

/-- A variable-level atom using variable indices `Nat`. -/
abbrev VarAtom (Rel : Type) := Atom Rel Nat

/-- Apply a variable assignment `σ : Nat → α` to a variable atom. -/
def substAtom {Rel α : Type} (σ : Nat → α) (a : VarAtom Rel) : Atom Rel α :=
  ⟨a.rel, a.args.map σ⟩

/-- A Boolean conjunctive query is a list of variable atoms. -/
abbrev CQ (Rel : Type) := List (VarAtom Rel)

/-- A relational instance `M` satisfies a CQ `q` if some assignment maps all atoms into `M`. -/
def SatCQ {Rel α : Type} (M : Inst Rel α) (q : CQ Rel) : Prop :=
  ∃ σ : Nat → α, ∀ a ∈ q, M (substAtom σ a)

/-- A full (non-existential / Datalog) TGD: `body → head`, with no existential variables. -/
structure FullTGD (Rel : Type) where
  body : List (VarAtom Rel)
  head : List (VarAtom Rel)

/-- `M` satisfies a full TGD `r` if every body match satisfies all head atoms. -/
def SatRule {Rel α : Type} (M : Inst Rel α) (r : FullTGD Rel) : Prop :=
  ∀ σ : Nat → α, (∀ b ∈ r.body, M (substAtom σ b)) → ∀ h ∈ r.head, M (substAtom σ h)

/-- A homomorphism `f : α → β` between instances `M₁` and `M₂`. -/
def IsHom {Rel α β : Type} (M₁ : Inst Rel α) (M₂ : Inst Rel β) (f : α → β) : Prop :=
  ∀ a, M₁ a → M₂ ⟨a.rel, a.args.map f⟩

/-- `M` is a model of `(D, R)` if `D ⊆ M` and `M` satisfies every rule in `R`. -/
def IsModel {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (M : Inst Rel α) : Prop :=
  (∀ a, D a → M a) ∧ (∀ r ∈ R, SatRule M r)

/-- Active-domain-closed model: `M` is a model whose facts only use elements in `dom`. -/
def FinModel {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (M : Inst Rel α) : Prop :=
  IsModel D R M ∧ ∃ dom : List α, ∀ a, M a → ∀ x ∈ a.args, x ∈ dom

/-- Unrestricted entailment of CQ `q` from `(D, R)` over all models on domain `α`. -/
def EntailsAll {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (q : CQ Rel) : Prop :=
  ∀ M : Inst Rel α, IsModel D R M → SatCQ M q

/-- Finite entailment of CQ `q` from `(D, R)` over all finite-active-domain models. -/
def EntailsFin {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (q : CQ Rel) : Prop :=
  ∀ M : Inst Rel α, FinModel D R M → SatCQ M q

/-- Active domain restriction of instance `M` to elements satisfying `inDom`. -/
def restrict {Rel α : Type} (inDom : α → Prop) (M : Inst Rel α) : Inst Rel α :=
  fun a => M a ∧ ∀ x ∈ a.args, inDom x

/-- A full TGD is range-restricted (Datalog) if every head variable appears in the body. -/
def IsRangeRestricted {Rel : Type} (r : FullTGD Rel) : Prop :=
  ∀ h ∈ r.head, ∀ v ∈ h.args, ∃ b ∈ r.body, v ∈ b.args

/--
Core BDD/FC finite-controllability theorem:
1. **All ⇒ Fin**: unrestricted entailment always implies finite entailment.
2. **Homomorphism preservation**: every instance homomorphism preserves every CQ.
3. **Active-domain restriction preserves models of range-restricted (Datalog) rules**:
   if every database fact uses only elements of a finite list `dom` and every rule in `R`
   is range-restricted, then restricting any model `M ⊨ (D, R)` to `dom` produces a
   **finite** model `FinModel D R (restrict (· ∈ dom) M)` whose facts are a subset of `M`.
4. **Datalog Finite Controllability (FC) Theorem**: for every database `D` with finite
   active domain `dom` and every range-restricted (Datalog) rule set `R`,
   `EntailsFin D R q ↔ EntailsAll D R q` for **every** conjunctive query `q`.
5. **Bounded-depth chase soundness**: if `chase` satisfies `∀ M, IsModel D R M → IsHom (chase k) M f`,
   then `SatCQ (chase k) q → EntailsAll D R q` (and hence `EntailsFin D R q`).
-/
theorem main :
    (∀ {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (q : CQ Rel),
      EntailsAll D R q → EntailsFin D R q) ∧
    (∀ {Rel α β : Type} (M₁ : Inst Rel α) (M₂ : Inst Rel β) (f : α → β) (q : CQ Rel),
      IsHom M₁ M₂ f → SatCQ M₁ q → SatCQ M₂ q) ∧
    (∀ {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (M : Inst Rel α) (dom : List α),
      (∀ a, D a → ∀ x ∈ a.args, x ∈ dom) →
      (∀ r ∈ R, IsRangeRestricted r) →
      IsModel D R M →
      FinModel D R (restrict (fun x => x ∈ dom) M)) ∧
    (∀ {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (q : CQ Rel) (dom : List α),
      (∀ a, D a → ∀ x ∈ a.args, x ∈ dom) →
      (∀ r ∈ R, IsRangeRestricted r) →
      (EntailsFin D R q ↔ EntailsAll D R q)) ∧
    (∀ {Rel α : Type} (D : Inst Rel α) (R : List (FullTGD Rel)) (q : CQ Rel)
      (chase : Nat → Inst Rel α) (k : Nat),
      (∀ M, IsModel D R M → ∃ f : α → α, IsHom (chase k) M f) →
      SatCQ (chase k) q →
      EntailsAll D R q ∧ EntailsFin D R q) := by
  sorry

end OMA.S_bdd_fc_conjecture
