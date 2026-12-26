import Mathlib

namespace OMA.S_c2_interpolant_existence_decidable

/-- The two individual variables of two-variable logic with counting `C²`. -/
inductive Var2 : Type
  | x
  | y
  deriving DecidableEq, Repr

/-- Syntax of `C²` (two-variable first-order logic with equality and counting quantifiers `∃^{≥k}`)
over countably indexed unary predicates `P_p` (`p : ℕ`) and binary predicates `R_r` (`r : ℕ`). -/
inductive C2Formula : Type
  | top : C2Formula
  | bot : C2Formula
  | eq : Var2 → Var2 → C2Formula
  | unary : ℕ → Var2 → C2Formula
  | binary : ℕ → Var2 → Var2 → C2Formula
  | neg : C2Formula → C2Formula
  | and : C2Formula → C2Formula → C2Formula
  | or : C2Formula → C2Formula → C2Formula
  | existsGE : ℕ → Var2 → C2Formula → C2Formula
  deriving DecidableEq, Repr

/-- Free variables of a `C²` formula. -/
def freeVars : C2Formula → Finset Var2
  | .top => ∅
  | .bot => ∅
  | .eq v₁ v₂ => {v₁, v₂}
  | .unary _ v => {v}
  | .binary _ v₁ v₂ => {v₁, v₂}
  | .neg φ => freeVars φ
  | .and φ ψ => freeVars φ ∪ freeVars ψ
  | .or φ ψ => freeVars φ ∪ freeVars ψ
  | .existsGE _ v φ => (freeVars φ).erase v

/-- A `C²` sentence is a `C²` formula with no free variables. -/
def IsSentence (φ : C2Formula) : Prop :=
  freeVars φ = ∅

/-- Non-logical signature of a `C²` formula: `Sum.inl p` for unary predicate `P_p`,
`Sum.inr r` for binary predicate `R_r`. -/
def sig : C2Formula → Finset (ℕ ⊕ ℕ)
  | .top => ∅
  | .bot => ∅
  | .eq _ _ => ∅
  | .unary p _ => {Sum.inl p}
  | .binary r _ _ => {Sum.inr r}
  | .neg φ => sig φ
  | .and φ ψ => sig φ ∪ sig ψ
  | .or φ ψ => sig φ ∪ sig ψ
  | .existsGE _ _ φ => sig φ

/-- A `C²` formula is monadic if it uses no binary relation symbols (only unary predicates,
equality, Boolean connectives, and arbitrary nested counting quantifiers `∃^{≥k}`). -/
def IsMonadic (φ : C2Formula) : Prop :=
  ∀ r : ℕ, Sum.inr r ∉ sig φ

/-- Nonempty relational structures interpreting unary and binary predicates. -/
structure Struct where
  U : Type
  nonempty : Nonempty U
  unary : ℕ → U → Prop
  binary : ℕ → U → U → Prop

/-- Select the value assigned to `v : Var2` from `(ax, ay)`. -/
def pick {α : Type*} (ax ay : α) : Var2 → α
  | .x => ax
  | .y => ay

/-- Satisfaction of a `C²` formula in a structure `M` under variable assignment `(ax, ay)`. -/
def eval (M : Struct) : M.U → M.U → C2Formula → Prop
  | _, _, .top => True
  | _, _, .bot => False
  | ax, ay, .eq v₁ v₂ => pick ax ay v₁ = pick ax ay v₂
  | ax, ay, .unary p v => M.unary p (pick ax ay v)
  | ax, ay, .binary r v₁ v₂ => M.binary r (pick ax ay v₁) (pick ax ay v₂)
  | ax, ay, .neg φ => ¬ eval M ax ay φ
  | ax, ay, .and φ ψ => eval M ax ay φ ∧ eval M ax ay ψ
  | ax, ay, .or φ ψ => eval M ax ay φ ∨ eval M ax ay ψ
  | ax, ay, .existsGE k .x φ =>
      ∃ f : Fin k → M.U, Function.Injective f ∧ ∀ i : Fin k, eval M (f i) ay φ
  | ax, ay, .existsGE k .y φ =>
      ∃ f : Fin k → M.U, Function.Injective f ∧ ∀ i : Fin k, eval M ax (f i) φ

/-- A structure `M` models `φ` if `eval M ax ay φ` holds for all assignments `(ax, ay)`. -/
def Models (M : Struct) (φ : C2Formula) : Prop :=
  ∀ ax ay : M.U, eval M ax ay φ

/-- Semantic entailment over all nonempty structures. -/
def Entails (φ ψ : C2Formula) : Prop :=
  ∀ M : Struct, Models M φ → Models M ψ

/-- Craig interpolant existence for `C²` sentences `φ` and `ψ`: there exists a `C²` sentence `χ`
in the common non-logical signature `sig φ ∩ sig ψ` such that `φ ⊨ χ` and `χ ⊨ ψ`. -/
def HasInterpolant (φ ψ : C2Formula) : Prop :=
  ∃ χ : C2Formula, IsSentence χ ∧ sig χ ⊆ sig φ ∩ sig ψ ∧ Entails φ χ ∧ Entails χ ψ

/-- List of unary predicate indices occurring in a `C²` formula. -/
def unarySyms : C2Formula → List ℕ
  | .top => []
  | .bot => []
  | .eq _ _ => []
  | .unary p _ => [p]
  | .binary _ _ _ => []
  | .neg φ => unarySyms φ
  | .and φ ψ => unarySyms φ ++ unarySyms ψ
  | .or φ ψ => unarySyms φ ++ unarySyms ψ
  | .existsGE _ _ φ => unarySyms φ

/-- Maximum counting threshold `k` occurring in `existsGE k` inside a `C²` formula. -/
def maxK : C2Formula → ℕ
  | .top => 0
  | .bot => 0
  | .eq _ _ => 0
  | .unary _ _ => 0
  | .binary _ _ _ => 0
  | .neg φ => maxK φ
  | .and φ ψ => max (maxK φ) (maxK ψ)
  | .or φ ψ => max (maxK φ) (maxK ψ)
  | .existsGE k _ φ => max k (maxK φ)

/-- All sublists of a list (enumerating unary types over a finite unary signature). -/
def allSubsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | p :: ps =>
      let s := allSubsets ps
      s ++ s.map (p :: ·)

/-- All `m`-tuples of counts in `{0, …, B}`. -/
def allProfiles : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, B => (List.range (B + 1)).flatMap (fun c => (allProfiles m B).map (c :: ·))

/-- Elements of the canonical finite monadic structure determined by `colors` and `counts`. -/
def canonElems (colors : List (List ℕ)) (counts : List ℕ) : List (ℕ × ℕ) :=
  (List.range colors.length).flatMap (fun idx =>
    (List.range (counts.getD idx 0)).map (fun j => (idx, j)))

/-- Computable Boolean evaluation of a monadic `C²` formula on a finite canonical structure. -/
def evalFin (colors : List (List ℕ)) (es : List (ℕ × ℕ)) :
    ℕ × ℕ → ℕ × ℕ → C2Formula → Bool
  | _, _, .top => true
  | _, _, .bot => false
  | ax, ay, .eq v₁ v₂ => decide (pick ax ay v₁ = pick ax ay v₂)
  | ax, ay, .unary p v => (colors.getD (pick ax ay v).1 []).contains p
  | _, _, .binary _ _ _ => false
  | ax, ay, .neg φ => !(evalFin colors es ax ay φ)
  | ax, ay, .and φ ψ => evalFin colors es ax ay φ && evalFin colors es ax ay ψ
  | ax, ay, .or φ ψ => evalFin colors es ax ay φ || evalFin colors es ax ay ψ
  | ax, ay, .existsGE k .x φ => decide (k ≤ (es.filter (fun u => evalFin colors es u ay φ)).length)
  | ax, ay, .existsGE k .y φ => decide (k ≤ (es.filter (fun u => evalFin colors es ax u φ)).length)

/-- Explicit computable decision procedure for the Interpolant Existence Problem (IEP)
on monadic `C²` sentences. -/
def decideMonadicIEP (φ ψ : C2Formula) : Bool :=
  let uList := (unarySyms φ ++ unarySyms ψ).dedup
  let colors := allSubsets uList
  let B := max 2 (max (maxK φ) (maxK ψ) + 1)
  (allProfiles colors.length B).all (fun counts =>
    match canonElems colors counts with
    | [] => true
    | e0 :: rest =>
        let es := e0 :: rest
        !(evalFin colors es e0 e0 φ) || evalFin colors es e0 e0 ψ)

/-- Core theorem on the Craig Interpolant Existence Problem (IEP) for `C²`:
1. Full `C²` lacks the Craig interpolation property: there exist `C²` sentences `φ, ψ`
   with `φ ⊨ ψ` that admit no `C²` interpolant in `sig φ ∩ sig ψ`.
2. Monadic `C²` (two-variable logic with equality, arbitrary unary predicates, and arbitrary
   nested counting quantifiers `∃^{≥k}`) enjoys the Craig interpolation property
   (`HasInterpolant φ ψ ↔ Entails φ ψ`), and its IEP is decidable via the computable
   algorithm `decideMonadicIEP`. -/
theorem main :
    (∃ φ ψ : C2Formula,
      IsSentence φ ∧ IsSentence ψ ∧ Entails φ ψ ∧ ¬ HasInterpolant φ ψ) ∧
    (∀ φ ψ : C2Formula,
      IsSentence φ → IsSentence ψ → IsMonadic φ → IsMonadic ψ →
        (HasInterpolant φ ψ ↔ Entails φ ψ) ∧
        (decideMonadicIEP φ ψ = true ↔ HasInterpolant φ ψ)) := by
  sorry

end OMA.S_c2_interpolant_existence_decidable
