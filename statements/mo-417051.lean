import Mathlib

/-!
# MathOverflow 417051: How big a "scaffold" does second-order logic need to detect its own
# equivalence notion?

Source: https://mathoverflow.net/questions/417051

Let `Σ` be the language consisting of a single binary relation symbol. The scaffold number `ξ` for
second-order logic is the smallest cardinal such that there exist a finite language
`Σ' ⊇ Σ ⊔ {X, Y}` (with `X, Y` unary relation symbols) and a second-order `Σ'`-sentence `η`
such that for all countable `Σ`-structures `A, B`, `A ≡_SOL B` holds if and only if there is a
`Σ'`-structure `M` of cardinality strictly less than `ξ` satisfying `η` with `X^M ↾ Σ ≅ A` and
`Y^M ↾ Σ ≅ B`.

The question asks whether it is consistent with ZFC + a proper class of Woodin cardinals (or a
similar large-cardinal hypothesis) that `ω₁ = ξ < c`. Under ZFC + ω Woodin cardinals (hence under
ZFC + a proper class of Woodin cardinals), boldface Projective Determinacy (`PD`) holds
(Martin--Steel, 1989). We formalize the negative resolution: `PD` alone refutes `ξ = ω₁`, i.e.,
no finite language extension and single SOL sentence can detect `≡_SOL` on countable
`Σ`-structures using countable scaffolds.
-/

namespace OMA.S_mo_417051

/-- A finite first-order/second-order signature with finitely many relation and function symbols
of arbitrary finite arities (0-ary function symbols represent constants). -/
structure FinSig where
  relCount : ℕ
  relArity : Fin relCount → ℕ
  funCount : ℕ
  funArity : Fin funCount → ℕ

/-- The base language `Σ` consisting of a single binary relation symbol. -/
abbrev binSig : FinSig where
  relCount := 1
  relArity := fun _ => 2
  funCount := 0
  funArity := Fin.elim0

/-- Arity map for an extended signature `Σ' ⊇ Σ ⊔ {X, Y}`: relation `0` is the binary relation of
`Σ`, relations `1` and `2` are the unary relations `X` and `Y`, and the remaining relations have
the specified arities. -/
def extRelArity {n : ℕ} (ar : Fin n → ℕ) : Fin (n + 3) → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨k + 3, h⟩ => ar ⟨k, Nat.lt_of_add_lt_add_right h⟩

/-- Data for a finite extension `Σ' ⊇ Σ ⊔ {X, Y}`. -/
structure ExtSig where
  extraRelCount : ℕ
  extraRelArity : Fin extraRelCount → ℕ
  funCount : ℕ
  funArity : Fin funCount → ℕ

/-- View an extended signature `Σ'` as a `FinSig`. -/
abbrev ExtSig.toFinSig (σ : ExtSig) : FinSig where
  relCount := σ.extraRelCount + 3
  relArity := extRelArity σ.extraRelArity
  funCount := σ.funCount
  funArity := σ.funArity

/-- A `σ`-structure on a domain `M`. -/
structure Struct (σ : FinSig) (M : Type) where
  rel : (i : Fin σ.relCount) → (Fin (σ.relArity i) → M) → Prop
  func : (j : Fin σ.funCount) → (Fin (σ.funArity j) → M) → M

/-- Isomorphism of `binSig`-structures. -/
def BinIso {A B : Type} (S : Struct binSig A) (T : Struct binSig B) : Prop :=
  ∃ e : A ≃ B, ∀ x y : A, S.rel 0 ![x, y] ↔ T.rel 0 ![e x, e y]

/-- The `Σ`-reduct of the unary predicate `X` (relation index `1`) in an `ExtSig`-structure. -/
def restrictX {σ : ExtSig} {M : Type} (U : Struct σ.toFinSig M) :
    Struct binSig {a : M // U.rel ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ (fun _ => a)} where
  rel := fun _ v => U.rel ⟨0, Nat.zero_lt_succ _⟩ (fun k => (v k).1)
  func := fun j => j.elim0

/-- The `Σ`-reduct of the unary predicate `Y` (relation index `2`) in an `ExtSig`-structure. -/
def restrictY {σ : ExtSig} {M : Type} (U : Struct σ.toFinSig M) :
    Struct binSig
      {a : M // U.rel ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
        (fun _ => a)} where
  rel := fun _ v => U.rel ⟨0, Nat.zero_lt_succ _⟩ (fun k => (v k).1)
  func := fun j => j.elim0

/-- Terms of full second-order logic over `σ`, allowing object variables, signature function
symbols, and second-order function variables of arbitrary finite arity. -/
inductive SOLTerm (σ : FinSig) : Type where
  | var (k : ℕ) : SOLTerm σ
  | func (j : Fin σ.funCount) (args : Fin (σ.funArity j) → SOLTerm σ) : SOLTerm σ
  | funVar (r : ℕ) (k : ℕ) (args : Fin r → SOLTerm σ) : SOLTerm σ

/-- Formulas of full second-order logic over `σ`, allowing first-order quantification and
second-order quantification over relations and functions of arbitrary finite arity. -/
inductive SOLFormula (σ : FinSig) : Type where
  | eq (t₁ t₂ : SOLTerm σ) : SOLFormula σ
  | rel (i : Fin σ.relCount) (args : Fin (σ.relArity i) → SOLTerm σ) : SOLFormula σ
  | relVar (r : ℕ) (k : ℕ) (args : Fin r → SOLTerm σ) : SOLFormula σ
  | not (φ : SOLFormula σ) : SOLFormula σ
  | and (φ ψ : SOLFormula σ) : SOLFormula σ
  | allObj (k : ℕ) (φ : SOLFormula σ) : SOLFormula σ
  | allRel (r : ℕ) (k : ℕ) (φ : SOLFormula σ) : SOLFormula σ
  | allFun (r : ℕ) (k : ℕ) (φ : SOLFormula σ) : SOLFormula σ

/-- Evaluation of an `SOLTerm` under an object and function-variable assignment. -/
def evalTerm {σ : FinSig} {M : Type} (S : Struct σ M)
    (vObj : ℕ → M) (vFun : (r : ℕ) → ℕ → (Fin r → M) → M) : SOLTerm σ → M
  | .var k => vObj k
  | .func j args => S.func j (fun i => evalTerm S vObj vFun (args i))
  | .funVar r k args => vFun r k (fun i => evalTerm S vObj vFun (args i))

/-- Satisfaction of an `SOLFormula` in full second-order semantics. -/
def Sat {σ : FinSig} {M : Type} (S : Struct σ M) :
    (ℕ → M) → ((r : ℕ) → ℕ → (Fin r → M) → Prop) →
    ((r : ℕ) → ℕ → (Fin r → M) → M) → SOLFormula σ → Prop
  | vObj, _, vFun, .eq t₁ t₂ => evalTerm S vObj vFun t₁ = evalTerm S vObj vFun t₂
  | vObj, _, vFun, .rel i args => S.rel i (fun idx => evalTerm S vObj vFun (args idx))
  | vObj, vRel, vFun, .relVar r k args =>
      vRel r k (fun idx => evalTerm S vObj vFun (args idx))
  | vObj, vRel, vFun, .not φ => ¬ Sat S vObj vRel vFun φ
  | vObj, vRel, vFun, .and φ ψ => Sat S vObj vRel vFun φ ∧ Sat S vObj vRel vFun ψ
  | vObj, vRel, vFun, .allObj k φ =>
      ∀ a : M, Sat S (Function.update vObj k a) vRel vFun φ
  | vObj, vRel, vFun, .allRel r k φ =>
      ∀ R : (Fin r → M) → Prop,
        Sat S vObj (fun r' => if h : r' = r then h ▸ Function.update (vRel r) k R else vRel r')
          vFun φ
  | vObj, vRel, vFun, .allFun r k φ =>
      ∀ F : (Fin r → M) → M,
        Sat S vObj vRel
          (fun r' => if h : r' = r then h ▸ Function.update (vFun r) k F else vFun r') φ

/-- Closedness of an `SOLTerm` relative to bound object and function variables. -/
def termClosed {σ : FinSig} (bObj : Finset ℕ) (bFun : Finset (ℕ × ℕ)) : SOLTerm σ → Prop
  | .var k => k ∈ bObj
  | .func _ args => ∀ i, termClosed bObj bFun (args i)
  | .funVar r k args => (r, k) ∈ bFun ∧ ∀ i, termClosed bObj bFun (args i)

/-- Closedness of an `SOLFormula` relative to bound object, relation, and function variables. -/
def formulaClosed {σ : FinSig} (bObj : Finset ℕ) (bRel bFun : Finset (ℕ × ℕ)) :
    SOLFormula σ → Prop
  | .eq t₁ t₂ => termClosed bObj bFun t₁ ∧ termClosed bObj bFun t₂
  | .rel _ args => ∀ i, termClosed bObj bFun (args i)
  | .relVar r k args => (r, k) ∈ bRel ∧ ∀ i, termClosed bObj bFun (args i)
  | .not φ => formulaClosed bObj bRel bFun φ
  | .and φ ψ => formulaClosed bObj bRel bFun φ ∧ formulaClosed bObj bRel bFun ψ
  | .allObj k φ => formulaClosed (insert k bObj) bRel bFun φ
  | .allRel r k φ => formulaClosed bObj (insert (r, k) bRel) bFun φ
  | .allFun r k φ => formulaClosed bObj bRel (insert (r, k) bFun) φ

/-- A formula is a sentence when it has no free variables. -/
def IsSentence {σ : FinSig} (φ : SOLFormula σ) : Prop := formulaClosed ∅ ∅ ∅ φ

/-- `S ⊨ φ` under all variable assignments. -/
def Models {σ : FinSig} {M : Type} (S : Struct σ M) (φ : SOLFormula σ) : Prop :=
  ∀ (vObj : ℕ → M) (vRel : (r : ℕ) → ℕ → (Fin r → M) → Prop)
    (vFun : (r : ℕ) → ℕ → (Fin r → M) → M), Sat S vObj vRel vFun φ

/-- Second-order elementary equivalence `S ≡_SOL T` for `Σ`-structures. -/
def SOLEquiv {A B : Type} (S : Struct binSig A) (T : Struct binSig B) : Prop :=
  ∀ φ : SOLFormula binSig, IsSentence φ → (Models S φ ↔ Models T φ)

/-- The scaffold number satisfies `ξ = ω₁`: a single SOL sentence in a finite extension
`Σ' ⊇ Σ ⊔ {X, Y}` detects `≡_SOL` on countable `Σ`-structures via countable witnesses `M`. -/
def HasCountableScaffold : Prop :=
  ∃ (σ : ExtSig) (η : SOLFormula σ.toFinSig), IsSentence η ∧
    ∀ (A B : Type) [Nonempty A] [Countable A] [Nonempty B] [Countable B]
      (S : Struct binSig A) (T : Struct binSig B),
      SOLEquiv S T ↔
        ∃ (M : Type) (_ : Nonempty M) (_ : Countable M) (U : Struct σ.toFinSig M),
          Models U η ∧ BinIso (restrictX U) S ∧ BinIso (restrictY U) T

/-- Baire space `ℕ → ℕ` (equipped with the product topology from discrete `ℕ`). -/
abbrev Baire := ℕ → ℕ

/-- A strategy in a Gale--Stewart game on `ℕ`. -/
abbrev Strategy := List ℕ → ℕ

/-- First `n` moves of the alternating play of Player I (`σ`) against Player II (`τ`). -/
def playPrefix (σ τ : Strategy) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := playPrefix σ τ n
    prev ++ [if n % 2 = 0 then σ prev else τ prev]

/-- The infinite play in `Baire` produced by Player I (`σ`) and Player II (`τ`). -/
def play (σ τ : Strategy) : Baire := fun n => (playPrefix σ τ (n + 1)).getLastD 0

/-- `σ` is a winning strategy for Player I in the Gale--Stewart game with payoff set `A`. -/
def IsWinningI (A : Set Baire) (σ : Strategy) : Prop := ∀ τ : Strategy, play σ τ ∈ A

/-- `τ` is a winning strategy for Player II in the Gale--Stewart game with payoff set `A`. -/
def IsWinningII (A : Set Baire) (τ : Strategy) : Prop := ∀ σ : Strategy, play σ τ ∉ A

/-- The Gale--Stewart game with payoff set `A` is determined. -/
def IsDetermined (A : Set Baire) : Prop :=
  (∃ σ : Strategy, IsWinningI A σ) ∨ (∃ τ : Strategy, IsWinningII A τ)

/-- Homeomorphic pairing `Baire × Baire → Baire` by interleaving coordinates. -/
def interleave (x y : Baire) : Baire :=
  fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- Boldface projective subsets of Baire space: the smallest class containing all open sets and
closed under complements, finite intersections, continuous preimages, and projections. -/
inductive IsProjective : Set Baire → Prop where
  | open_set {U : Set Baire} (hU : IsOpen U) : IsProjective U
  | compl {A : Set Baire} (hA : IsProjective A) : IsProjective Aᶜ
  | inter {A B : Set Baire} (hA : IsProjective A) (hB : IsProjective B) : IsProjective (A ∩ B)
  | preimage {A : Set Baire} {f : Baire → Baire} (hf : Continuous f) (hA : IsProjective A) :
      IsProjective (f ⁻¹' A)
  | proj {A : Set Baire} (hA : IsProjective A) :
      IsProjective {x : Baire | ∃ y : Baire, interleave x y ∈ A}

/-- Boldface Projective Determinacy (`PD`): every projective subset of Baire space is determined
in the Gale--Stewart game. -/
def ProjectiveDeterminacy : Prop :=
  ∀ A : Set Baire, IsProjective A → IsDetermined A

/-- Main theorem (MO 417051): Projective Determinacy refutes `ξ = ω₁` (hence `ω₁ = ξ < c` is
inconsistent with ZFC + PD and with ZFC + a proper class of Woodin cardinals). -/
theorem main : ProjectiveDeterminacy → ¬ HasCountableScaffold := by
  sorry

end OMA.S_mo_417051
