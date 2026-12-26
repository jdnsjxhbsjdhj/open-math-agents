import Mathlib

/-!
# Feferman universes are conservative

Source: https://mathoverflow.net/questions/437462
-/

namespace OMA.S_mo_437462

open FirstOrder FirstOrder.Language

/-- The single binary relation symbol of membership. -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
abbrev LE : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

/-- The language of set theory with constants c 0, c 1, ... naming universes. -/
abbrev LU : FirstOrder.Language.{0, 0} := LE[[ℕ]]

/-- The inclusion of the language of set theory. -/
abbrev ι : LE →ᴸ LU := lhomWithConstants LE ℕ

/-- The formula stating that a is a member of b. -/
def memF {α : Type} {k : ℕ} (a b : LU.Term (α ⊕ Fin k)) : LU.BoundedFormula α k :=
  Relations.boundedFormula₂ (ι.onRelation MemRel.mem) a b

/-- The n-th universe constant as a term. -/
def univ {α : Type} (n : ℕ) : LU.Term α := (LE.con n).term

/-- Relativization of a formula to the n-th universe. -/
def rel (n : ℕ) {α : Type} : ∀ {k : ℕ}, LE.BoundedFormula α k → LU.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (ι.onTerm t₁) (ι.onTerm t₂)
  | _, .rel R ts => .rel (ι.onRelation R) (fun i => ι.onTerm (ts i))
  | _, .imp φ ψ => (rel n φ).imp (rel n ψ)
  | k, .all φ => ((memF (.var (.inr (Fin.last k))) (univ n)).imp (rel n φ)).all

/-- Universal closure with all quantified variables ranging over the n-th universe. -/
def gall (n : ℕ) : ∀ (k : ℕ), LU.BoundedFormula Empty k → LU.Sentence
  | 0, ψ => ψ
  | k + 1, ψ => gall n k (((memF (.var (.inr (Fin.last k))) (univ n)).imp ψ).all)

/-- Feferman reflection axiom: the n-th universe reflects the formula φ. -/
def reflAx (n k : ℕ) (φ : LE.BoundedFormula Empty k) : LU.Sentence :=
  gall n k ((rel n φ).iff (ι.onBoundedFormula φ))

/-- The n-th universe belongs to the next one. -/
def chainAx (n : ℕ) : LU.Sentence := memF (univ n) (univ (n + 1))

/-- The n-th universe is transitive. -/
def transAx (n : ℕ) : LU.Sentence :=
  (((memF (.var (.inr 0)) (univ n)).imp
    ((memF (.var (.inr 1)) (.var (.inr 0))).imp (memF (.var (.inr 1)) (univ n)))).all).all

/-- The theory T extended by an increasing tower of countably many Feferman universes. -/
def feferman (T : LE.Theory) : LU.Theory :=
  ι.onTheory T ∪
    Set.range (fun p : ℕ × (Σ k, LE.BoundedFormula Empty k) => reflAx p.1 p.2.1 p.2.2) ∪
    Set.range chainAx ∪ Set.range transAx

/-- The set of E-members of u, as a structure for the language of set theory. -/
abbrev Sub {M : Type} [LE.Structure M] (u : M) : Type :=
  {x : M // Structure.RelMap (L := LE) MemRel.mem ![x, u]}

instance subStructure {M : Type} [LE.Structure M] (u : M) : LE.Structure (Sub u) where
  funMap f := Empty.elim f
  RelMap R x := Structure.RelMap (L := LE) R (fun i => (x i).1)

/-- The reflection theorem of set theory, as a property of a model: every finite family of
formulas is reflected by some transitive set containing any given set. -/
def Reflects (M : Type) [LE.Structure M] : Prop :=
  ∀ (F : Finset (Σ k, LE.BoundedFormula Empty k)) (a : M),
    ∃ u : M, Structure.RelMap (L := LE) MemRel.mem ![a, u] ∧
      (∀ x y : M, Structure.RelMap (L := LE) MemRel.mem ![y, x] →
        Structure.RelMap (L := LE) MemRel.mem ![x, u] →
        Structure.RelMap (L := LE) MemRel.mem ![y, u]) ∧
      ∀ p ∈ F, ∀ xs : Fin p.1 → Sub u,
        (p.2.Realize (default : Empty → Sub u) xs ↔
          p.2.Realize (default : Empty → M) (fun i => (xs i).1))

/-- If every model of T satisfies the reflection theorem (as every model of ZF does), then
adding a tower of Feferman universes proves no new sentence of set theory. -/
theorem main :
    ∀ T : LE.Theory,
      (∀ (M : Type) [LE.Structure M] [Nonempty M], M ⊨ T → Reflects M) →
      (∀ σ : LE.Sentence, feferman T ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ) ∧
      (T.IsSatisfiable → (feferman T).IsSatisfiable) := by
  sorry

end OMA.S_mo_437462
