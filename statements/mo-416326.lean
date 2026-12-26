import Mathlib.ModelTheory.Semantics

/-!
# Bi-Interpretability of Set Theory with Ordered Higher-Order Predication

Source: https://mathoverflow.net/questions/416326

MathOverflow question 416326 considers a mono-sorted first-order language with equality, a unary
order function symbol `ξ`, and a binary predication relation `P[x]` ("`P` predicates `x`"), with
defined notions of subpredicate `Q ⊆ P`, proper subpredicate `Q ⊊ P`, co-predication `Q ≡ P`,
preordinal `preord(α)`, extensional predicate `ext(α)`, ordinal predicate `ord(α)`, and strict
ordinal order `α < β`, governed by Orders, the Comprehension schema, Ordering, the
Inaccessibility schema for definable functions, and Infinity, together with Extensionality and
Choice, and asks whether this first-order theory is bi-interpretable with `ZFC`.
-/

namespace OMA.S_mo_416326

open FirstOrder FirstOrder.Language

universe u

/-- Shift a bounded-variable substitution under a universal quantifier. -/
def shiftSubst {m k : ℕ} (σ : Fin m → Fin k) : Fin (m + 1) → Fin (k + 1) :=
  Fin.lastCases (Fin.last k) (fun i => Fin.castSucc (σ i))

/-- Reindex the bounded variables of a formula without free variables. -/
def substVars {L : FirstOrder.Language} :
    ∀ {m k : ℕ}, (Fin m → Fin k) → L.BoundedFormula Empty m → L.BoundedFormula Empty k
  | _, _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, σ, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.equal (t₁.relabel (Sum.map id σ)) (t₂.relabel (Sum.map id σ))
  | _, _, σ, BoundedFormula.rel R ts =>
      BoundedFormula.rel R (fun i => (ts i).relabel (Sum.map id σ))
  | _, _, σ, BoundedFormula.imp f₁ f₂ =>
      BoundedFormula.imp (substVars σ f₁) (substVars σ f₂)
  | _, _, σ, BoundedFormula.all f =>
      BoundedFormula.all (substVars (shiftSubst σ) f)

/-- Bounded variable term `&i` in a formula with no free variables. -/
def bv {L : FirstOrder.Language} {k : ℕ} (i : Fin k) : L.Term (Empty ⊕ Fin k) :=
  Term.var (Sum.inr i)

/-- Universal closure of a bounded formula with no free variables into a sentence. -/
def closeAll {L : FirstOrder.Language} : ∀ {k : ℕ}, L.BoundedFormula Empty k → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => closeAll (BoundedFormula.all φ)

/-- Two-element tuple `Fin 2 → α`. -/
def pair2 {α : Type*} (a b : α) : Fin 2 → α :=
  Fin.cases a (fun _ => b)

/-- The mono-sorted first-order language `{∈}` of set theory. -/
def setLang : FirstOrder.Language where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- Atomic membership formula `t₁ ∈ t₂` in `setLang`. -/
def fMem {k : ℕ} (t₁ t₂ : setLang.Term (Empty ⊕ Fin k)) : setLang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := setLang) (l := 2) () (pair2 t₁ t₂)

/-- Atomic formula `bv i ∈ bv j` in `setLang`. -/
def vMem {k : ℕ} (i j : Fin k) : setLang.BoundedFormula Empty k :=
  fMem (bv i) (bv j)

/-- Atomic equality `bv i = bv j`. -/
def vEq {L : FirstOrder.Language} {k : ℕ} (i j : Fin k) : L.BoundedFormula Empty k :=
  Term.bdEqual (bv i) (bv j)

/-- Extensionality: `∀ a b, (∀ z, z ∈ a ↔ z ∈ b) → a = b`. -/
def zfcExtensionality : setLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all
    ((BoundedFormula.all ((vMem 2 0).iff (vMem 2 1))).imp (vEq 0 1)))

/-- Empty set: `∃ e, ∀ z, ¬ z ∈ e`. -/
def zfcEmpty : setLang.Sentence :=
  BoundedFormula.ex (BoundedFormula.all (vMem 1 0).not)

/-- Pairing: `∀ a b, ∃ p, ∀ z, z ∈ p ↔ (z = a ∨ z = b)`. -/
def zfcPairing : setLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all (BoundedFormula.ex (BoundedFormula.all
    ((vMem 3 2).iff (vEq 3 0 ⊔ vEq 3 1)))))

/-- Union: `∀ a, ∃ u, ∀ z, z ∈ u ↔ ∃ y, y ∈ a ∧ z ∈ y`. -/
def zfcUnion : setLang.Sentence :=
  BoundedFormula.all (BoundedFormula.ex (BoundedFormula.all
    ((vMem 2 1).iff (BoundedFormula.ex (vMem 3 0 ⊓ vMem 2 3)))))

/-- Power set: `∀ a, ∃ p, ∀ z, z ∈ p ↔ ∀ w, w ∈ z → w ∈ a`. -/
def zfcPowerset : setLang.Sentence :=
  BoundedFormula.all (BoundedFormula.ex (BoundedFormula.all
    ((vMem 2 1).iff (BoundedFormula.all ((vMem 3 2).imp (vMem 3 0))))))

/-- Infinity: `∃ w, (∃ e, (∀ z, ¬ z ∈ e) ∧ e ∈ w) ∧ ∀ x ∈ w, ∃ s, (∀ z, z ∈ s ↔ z ∈ x ∨ z = x) ∧ s ∈ w`. -/
def zfcInfinity : setLang.Sentence :=
  BoundedFormula.ex
    (BoundedFormula.ex (BoundedFormula.all (vMem 2 1).not ⊓ vMem 1 0) ⊓
      BoundedFormula.all ((vMem 1 0).imp
        (BoundedFormula.ex
          (BoundedFormula.all ((vMem 3 2).iff (vMem 3 1 ⊔ vEq 3 1)) ⊓ vMem 2 0))))

/-- Foundation: `∀ a, (∃ z, z ∈ a) → ∃ y ∈ a, ∀ z, ¬ (z ∈ a ∧ z ∈ y)`. -/
def zfcFoundation : setLang.Sentence :=
  BoundedFormula.all
    ((BoundedFormula.ex (vMem 1 0)).imp
      (BoundedFormula.ex (vMem 1 0 ⊓ BoundedFormula.all (vMem 2 0 ⊓ vMem 2 1).not)))

/-- Choice: every set of pairwise disjoint nonempty sets admits a choice set. -/
def zfcChoice : setLang.Sentence :=
  BoundedFormula.all
    ((BoundedFormula.all ((vMem 1 0).imp
        (BoundedFormula.ex (vMem 2 1) ⊓
          BoundedFormula.all ((vMem 2 0).imp
            ((BoundedFormula.ex (vMem 3 1 ⊓ vMem 3 2)).imp (vEq 1 2)))))).imp
      (BoundedFormula.ex (BoundedFormula.all ((vMem 2 0).imp
        (BoundedFormula.ex
          ((vMem 3 2 ⊓ vMem 3 1) ⊓
            BoundedFormula.all ((vMem 4 2 ⊓ vMem 4 1).imp (vEq 4 3))))))))

/-- Separation schema: `∀ u₀ … u_{n-1} a, ∃ s, ∀ z, z ∈ s ↔ (z ∈ a ∧ φ(u, z))`. -/
def zfcSeparation (n : ℕ) (φ : setLang.BoundedFormula Empty (n + 1)) : setLang.Sentence :=
  let ia : Fin (n + 3) := Fin.castSucc (Fin.castSucc (Fin.last n))
  let is_ : Fin (n + 3) := Fin.castSucc (Fin.last (n + 1))
  let iz : Fin (n + 3) := Fin.last (n + 2)
  let σ : Fin (n + 1) → Fin (n + 3) :=
    Fin.lastCases iz (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
  closeAll (BoundedFormula.all (BoundedFormula.ex (BoundedFormula.all
    ((vMem iz is_).iff (vMem iz ia ⊓ substVars σ φ)))))

/-- Replacement schema:
`∀ u₀ … u_{n-1} a, (∀ x ∈ a, ∃! y, φ(u, x, y)) → ∃ b, ∀ y, y ∈ b ↔ ∃ x ∈ a, φ(u, x, y)`. -/
def zfcReplacement (n : ℕ) (φ : setLang.BoundedFormula Empty (n + 2)) : setLang.Sentence :=
  let σ₁ : Fin (n + 2) → Fin (n + 3) :=
    Fin.lastCases (Fin.last (n + 2))
      (Fin.lastCases (Fin.castSucc (Fin.last (n + 1)))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
  let σ₂ : Fin (n + 2) → Fin (n + 4) :=
    Fin.lastCases (Fin.last (n + 3))
      (Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last (n + 1))))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))))
  let σ₃ : Fin (n + 2) → Fin (n + 4) :=
    Fin.lastCases (Fin.castSucc (Fin.last (n + 2)))
      (Fin.lastCases (Fin.last (n + 3))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))))
  let hyp : setLang.BoundedFormula Empty (n + 1) :=
    BoundedFormula.all
      ((vMem (Fin.last (n + 1)) (Fin.castSucc (Fin.last n))).imp
        (BoundedFormula.ex
          (substVars σ₁ φ ⊓
            BoundedFormula.all
              ((substVars σ₂ φ).imp
                (vEq (Fin.last (n + 3)) (Fin.castSucc (Fin.last (n + 2))))))))
  let concl : setLang.BoundedFormula Empty (n + 1) :=
    BoundedFormula.ex (BoundedFormula.all
      ((vMem (Fin.last (n + 2)) (Fin.castSucc (Fin.last (n + 1)))).iff
        (BoundedFormula.ex
          (vMem (Fin.last (n + 3))
              (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last n)))) ⊓
            substVars σ₃ φ))))
  closeAll (BoundedFormula.all (hyp.imp concl))

/-- The first-order theory `ZFC` in the language `{∈}`. -/
def ZFC : setLang.Theory :=
  {zfcExtensionality, zfcEmpty, zfcPairing, zfcUnion, zfcPowerset,
    zfcInfinity, zfcFoundation, zfcChoice} ∪
  {σ | ∃ (n : ℕ) (φ : setLang.BoundedFormula Empty (n + 1)), σ = zfcSeparation n φ} ∪
  {σ | ∃ (n : ℕ) (φ : setLang.BoundedFormula Empty (n + 2)), σ = zfcReplacement n φ}

/-- The mono-sorted first-order language `{ξ, [·]}` with unary order function `ξ` and binary
predication relation `P[x]`. -/
def opLang : FirstOrder.Language where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- Term `ξ(t)` in `opLang`. -/
def fXi {k : ℕ} (t : opLang.Term (Empty ⊕ Fin k)) : opLang.Term (Empty ⊕ Fin k) :=
  Term.func (L := opLang) (l := 1) () (fun _ => t)

/-- Lift a term across one new bound variable. -/
def wkTerm {L : FirstOrder.Language} {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    L.Term (Empty ⊕ Fin (k + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- Atomic predication formula `tP[tx]` ("`tP` predicates `tx`") in `opLang`. -/
def fPred {k : ℕ} (tP tx : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := opLang) (l := 2) () (pair2 tP tx)

/-- Subpredicate `Q ⊆ P ⇔ ∀ X, Q[X] → P[X]`. -/
def fSub {k : ℕ} (tQ tP : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  BoundedFormula.all ((fPred (wkTerm tQ) (bv (Fin.last k))).imp
    (fPred (wkTerm tP) (bv (Fin.last k))))

/-- Proper subpredicate `Q ⊊ P ⇔ Q ⊆ P ∧ P ≠ Q`. -/
def fSSub {k : ℕ} (tQ tP : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  fSub tQ tP ⊓ (Term.bdEqual tP tQ).not

/-- Co-predication `Q ≡ P ⇔ ∀ X, Q[X] ↔ P[X]`. -/
def fCoPred {k : ℕ} (tQ tP : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  BoundedFormula.all ((fPred (wkTerm tQ) (bv (Fin.last k))).iff
    (fPred (wkTerm tP) (bv (Fin.last k))))

/-- Preordinal: `preord(α) ⇔ ∀ β, α[β] → (β ⊊ α ∧ ∀ γ, β[γ] → γ ⊊ β)`. -/
def fPreord {k : ℕ} (tα : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  let bβ : opLang.Term (Empty ⊕ Fin (k + 1)) := bv (Fin.last k)
  let bγ : opLang.Term (Empty ⊕ Fin (k + 2)) := bv (Fin.last (k + 1))
  BoundedFormula.all
    ((fPred (wkTerm tα) bβ).imp
      (fSSub bβ (wkTerm tα) ⊓
        BoundedFormula.all ((fPred (wkTerm bβ) bγ).imp (fSSub bγ (wkTerm bβ)))))

/-- Extensional predicate: `ext(α) ⇔ ∀ γ, γ ≡ α → γ = α`. -/
def fExt {k : ℕ} (tα : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  let bγ : opLang.Term (Empty ⊕ Fin (k + 1)) := bv (Fin.last k)
  BoundedFormula.all ((fCoPred bγ (wkTerm tα)).imp (Term.bdEqual bγ (wkTerm tα)))

/-- Ordinal predicate: `ord(α) ⇔ preord(α) ∧ ext(α)`. -/
def fOrd {k : ℕ} (tα : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  fPreord tα ⊓ fExt tα

/-- Strict order on ordinals: `α < β ⇔ ord(α) ∧ ord(β) ∧ β[α]`. -/
def fOrdLt {k : ℕ} (tα tβ : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  fOrd tα ⊓ (fOrd tβ ⊓ fPred tβ tα)

/-- Non-strict order on ordinals: `α ≤ β ⇔ α < β ∨ (ord(α) ∧ ord(β) ∧ α = β)`. -/
def fOrdLe {k : ℕ} (tα tβ : opLang.Term (Empty ⊕ Fin k)) : opLang.BoundedFormula Empty k :=
  fOrdLt tα tβ ⊔ (fOrd tα ⊓ (fOrd tβ ⊓ Term.bdEqual tα tβ))

/-- Orders: `∀ P, ∃ α, ord(α) ∧ ξ(P) = α`. -/
def opOrders : opLang.Sentence :=
  BoundedFormula.all (BoundedFormula.ex (fOrd (bv 1) ⊓ Term.bdEqual (fXi (bv 0)) (bv 1)))

/-- Comprehension schema: `∀ u₀ … u_{n-1} α, ord(α) → ∃ P, ∀ q, P[q] ↔ (ξ(q) ≤ α ∧ ψ(u, α, q))`. -/
def opComprehension (n : ℕ) (ψ : opLang.BoundedFormula Empty (n + 2)) : opLang.Sentence :=
  let iα : Fin (n + 3) := Fin.castSucc (Fin.castSucc (Fin.last n))
  let iP : Fin (n + 3) := Fin.castSucc (Fin.last (n + 1))
  let iq : Fin (n + 3) := Fin.last (n + 2)
  let σ : Fin (n + 2) → Fin (n + 3) :=
    Fin.lastCases iq
      (Fin.lastCases iα (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
  closeAll (BoundedFormula.all
    ((fOrd (bv (Fin.last n))).imp
      (BoundedFormula.ex (BoundedFormula.all
        ((fPred (bv iP) (bv iq)).iff (fOrdLe (fXi (bv iq)) (bv iα) ⊓ substVars σ ψ))))))

/-- Ordering: `ξ(P) = min α : ∀ q, P[q] → ξ(q) < α`. -/
def opOrdering : opLang.Sentence :=
  BoundedFormula.all
    (fOrd (fXi (bv 0)) ⊓
      (BoundedFormula.all ((fPred (bv 0) (bv 1)).imp (fOrdLt (fXi (bv 1)) (fXi (bv 0)))) ⊓
        BoundedFormula.all
          ((fOrd (bv 1) ⊓
              BoundedFormula.all ((fPred (bv 0) (bv 2)).imp (fOrdLt (fXi (bv 2)) (bv 1)))).imp
            (fOrdLe (fXi (bv 0)) (bv 1)))))

/-- Inaccessibility schema: for every definable function `f`,
`¬ ∃ P, ∀ α, ord(α) → ∃ q, P[q] ∧ f(q) ≥ α`. -/
def opInaccessibility (n : ℕ) (φ : opLang.BoundedFormula Empty (n + 2)) : opLang.Sentence :=
  let σ₁ : Fin (n + 2) → Fin (n + 3) :=
    Fin.lastCases (Fin.last (n + 2))
      (Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last n)))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
  let σ₂ : Fin (n + 2) → Fin (n + 4) :=
    Fin.lastCases (Fin.last (n + 3))
      (Fin.lastCases (Fin.castSucc (Fin.last (n + 2)))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))))
  let isTotalFun : opLang.BoundedFormula Empty n :=
    BoundedFormula.all (BoundedFormula.ex
      (φ ⊓ BoundedFormula.all
        ((substVars σ₁ φ).imp (vEq (Fin.last (n + 2)) (Fin.castSucc (Fin.last (n + 1)))))))
  let unbounded : opLang.BoundedFormula Empty n :=
    BoundedFormula.ex (BoundedFormula.all
      ((fOrd (bv (Fin.last (n + 1)))).imp
        (BoundedFormula.ex
          (fPred (bv (Fin.castSucc (Fin.castSucc (Fin.last n)))) (bv (Fin.last (n + 2))) ⊓
            BoundedFormula.ex
              (substVars σ₂ φ ⊓
                fOrdLe (bv (Fin.castSucc (Fin.castSucc (Fin.last (n + 1)))))
                  (bv (Fin.last (n + 3))))))))
  closeAll (isTotalFun.imp unbounded.not)

/-- Infinity: `∃ ord λ > ∅, ∀ α < λ, ∃ β, α < β ∧ β < λ`. -/
def opInfinity : opLang.Sentence :=
  BoundedFormula.ex
    (fOrd (bv 0) ⊓
      (BoundedFormula.ex (BoundedFormula.all (fPred (bv 1) (bv 2)).not ⊓ fOrdLt (bv 1) (bv 0)) ⊓
        BoundedFormula.all
          ((fOrdLt (bv 1) (bv 0)).imp
            (BoundedFormula.ex (fOrdLt (bv 1) (bv 2) ⊓ fOrdLt (bv 2) (bv 0))))))

/-- Extensionality: `∀ P Q, P ≡ Q → P = Q`. -/
def opExtensionality : opLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all ((fCoPred (bv 0) (bv 1)).imp (vEq 0 1)))

/-- Choice: every predicate of pairwise disjoint nonempty predicates admits a choice predicate. -/
def opChoice : opLang.Sentence :=
  BoundedFormula.all
    ((BoundedFormula.all ((fPred (bv 0) (bv 1)).imp
        (BoundedFormula.ex (fPred (bv 1) (bv 2)) ⊓
          BoundedFormula.all ((fPred (bv 0) (bv 2)).imp
            ((BoundedFormula.ex (fPred (bv 1) (bv 3) ⊓ fPred (bv 2) (bv 3))).imp (vEq 1 2)))))).imp
      (BoundedFormula.ex (BoundedFormula.all ((fPred (bv 0) (bv 2)).imp
        (BoundedFormula.ex
          ((fPred (bv 2) (bv 3) ⊓ fPred (bv 1) (bv 3)) ⊓
            BoundedFormula.all ((fPred (bv 2) (bv 4) ⊓ fPred (bv 1) (bv 4)).imp (vEq 4 3))))))))

/-- The first-order theory of ordered higher-order predication with Extensionality and Choice. -/
def OPTheory : opLang.Theory :=
  {opOrders, opOrdering, opInfinity, opExtensionality, opChoice} ∪
  {σ | ∃ (n : ℕ) (ψ : opLang.BoundedFormula Empty (n + 2)), σ = opComprehension n ψ} ∪
  {σ | ∃ (n : ℕ) (φ : opLang.BoundedFormula Empty (n + 2)), σ = opInaccessibility n φ}

/-- A one-dimensional parameter-free first-order syntactic translation from `L₁` into `L₂`,
allowing relativization of the domain and quotienting by a definable equivalence relation. -/
structure Translation (L₁ L₂ : FirstOrder.Language) where
  dom : L₂.BoundedFormula Empty 1
  eqRel : L₂.BoundedFormula Empty 2
  rel : ∀ {k : ℕ}, L₁.Relations k → L₂.BoundedFormula Empty k
  funGraph : ∀ {k : ℕ}, L₁.Functions k → L₂.BoundedFormula Empty (k + 1)

/-- Relativized domain `{x : M // M ⊨ τ.dom(x)}`. -/
def Translation.Carrier {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] : Type u :=
  {x : M // τ.dom.Realize Empty.elim (fun _ => x)}

/-- Interpreted equality relation on `τ.Carrier M`. -/
def Translation.Eqv {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] (a b : τ.Carrier M) : Prop :=
  τ.eqRel.Realize Empty.elim (pair2 a.1 b.1)

/-- Quotient domain `τ(M)` of `M` under `τ`. -/
def Translation.QuotDom {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] : Type u :=
  Quot (τ.Eqv M)

/-- Admissibility of `τ` in `M`: nonempty domain, equivalence relation `eqRel`, and well-defined
relations and total single-valued function graphs modulo `eqRel`. -/
def Translation.Admissible {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] : Prop :=
  Nonempty (τ.Carrier M) ∧
  Equivalence (τ.Eqv M) ∧
  (∀ {k : ℕ} (R : L₁.Relations k) (xs ys : Fin k → τ.Carrier M),
    (∀ i, τ.Eqv M (xs i) (ys i)) →
    (τ.rel R).Realize Empty.elim (fun i => (xs i).1) →
    (τ.rel R).Realize Empty.elim (fun i => (ys i).1)) ∧
  (∀ {k : ℕ} (f : L₁.Functions k) (xs ys : Fin k → τ.Carrier M) (a b : τ.Carrier M),
    (∀ i, τ.Eqv M (xs i) (ys i)) → τ.Eqv M a b →
    (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) →
    (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (ys i).1) b.1)) ∧
  (∀ {k : ℕ} (f : L₁.Functions k) (xs : Fin k → τ.Carrier M),
    ∃ a : τ.Carrier M,
      (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) ∧
      ∀ b : τ.Carrier M,
        (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) b.1) →
        τ.Eqv M a b)

/-- Characterization of the `L₁`-structure on `τ.QuotDom M` induced by `τ`. -/
def Translation.InducesStructure {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] (inst : L₁.Structure (τ.QuotDom M)) : Prop :=
  (∀ {k : ℕ} (R : L₁.Relations k) (xs : Fin k → τ.Carrier M),
    @Language.Structure.RelMap L₁ (τ.QuotDom M) inst k R
      (fun i => Quot.mk (τ.Eqv M) (xs i)) ↔
      (τ.rel R).Realize Empty.elim (fun i => (xs i).1)) ∧
  (∀ {k : ℕ} (f : L₁.Functions k) (xs : Fin k → τ.Carrier M) (a : τ.Carrier M),
    @Language.Structure.funMap L₁ (τ.QuotDom M) inst k f
      (fun i => Quot.mk (τ.Eqv M) (xs i)) = Quot.mk (τ.Eqv M) a ↔
      (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1))

/-- `τ` is a first-order interpretation of `T₁` in `T₂`. -/
def IsInterpretation {L₁ L₂ : FirstOrder.Language} (T₁ : L₁.Theory) (T₂ : L₂.Theory)
    (τ : Translation L₁ L₂) : Prop :=
  ∀ (M : Type u) [L₂.Structure M], M ⊨ T₂ →
    τ.Admissible M ∧
    ∃ inst : L₁.Structure (τ.QuotDom M),
      τ.InducesStructure M inst ∧ @Theory.Model L₁ (τ.QuotDom M) inst T₁

/-- A formula `η(x, y)` of `L₁` defines an `L₁`-isomorphism `M ≅ τ(σ(M))` uniformly across all
models `M ⊨ T₁`. -/
def DefinesCompIso {L₁ L₂ : FirstOrder.Language} (T₁ : L₁.Theory)
    (τ : Translation L₁ L₂) (σ : Translation L₂ L₁)
    (η : L₁.BoundedFormula Empty 2) : Prop :=
  ∀ (M : Type u) [L₁.Structure M], M ⊨ T₁ →
    ∀ (inst₂ : L₂.Structure (σ.QuotDom M)), σ.InducesStructure M inst₂ →
    ∀ (inst₁ : L₁.Structure (@Translation.QuotDom L₁ L₂ τ (σ.QuotDom M) inst₂)),
      @Translation.InducesStructure L₁ L₂ τ (σ.QuotDom M) inst₂ inst₁ →
      ∃ e : @Language.Equiv L₁ M (@Translation.QuotDom L₁ L₂ τ (σ.QuotDom M) inst₂) _ inst₁,
        ∀ (a : M) (b : σ.Carrier M)
          (c : @Translation.Carrier L₁ L₂ τ (σ.QuotDom M) inst₂),
          c.1 = Quot.mk (σ.Eqv M) b →
          (e a = Quot.mk (@Translation.Eqv L₁ L₂ τ (σ.QuotDom M) inst₂) c ↔
            η.Realize Empty.elim (pair2 a b.1))

/-- Two first-order theories `T₁` and `T₂` are bi-interpretable if there exist interpretations
`τ : T₁ → T₂` and `σ : T₂ → T₁` together with definable isomorphisms `id ≅ τ ∘ σ` and
`id ≅ σ ∘ τ`. -/
def BiInterpretable {L₁ L₂ : FirstOrder.Language} (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ (τ : Translation L₁ L₂) (σ : Translation L₂ L₁)
    (η₁ : L₁.BoundedFormula Empty 2) (η₂ : L₂.BoundedFormula Empty 2),
    IsInterpretation.{u} T₁ T₂ τ ∧
    IsInterpretation.{u} T₂ T₁ σ ∧
    DefinesCompIso.{u} T₁ τ σ η₁ ∧
    DefinesCompIso.{u} T₂ σ τ η₂

/-- Is the first-order theory of ordered higher-order predication (with Extensionality and Choice)
bi-interpretable with `ZFC`? -/
theorem main : BiInterpretable.{u} OPTheory ZFC := by
  sorry

end OMA.S_mo_416326
