import Mathlib

/-!
# Woodin cardinals without power set: strength for sets implies strength for functions

Source: https://mathoverflow.net/questions/258025
Credit: @Kay0k1

The post compares two definitions of Woodin cardinals in transitive models N of ZFC without
power set: definition 2, by embeddings that are strong for the subsets A of V_d, and definition 4,
by embeddings that are strong for the functions f from d to d. It asks whether they can differ if
all extenders have to be elements of N. The theorem proves one half of the equivalence with no
axioms at all for N. Let N be a transitive class, let K be any class of elementary embeddings of N
into transitive classes, for instance those given by the extenders in N, and let d be a limit
ordinal. If d is Woodin for sets with embeddings in K then d is Woodin for functions with
embeddings in K, and a cardinal k that is strong for the set f is itself a witness for the
function f. So a model as asked for in the post can only satisfy definition 4 and violate
definition 2. Whether there is such a model is left open. Strength for A includes that the sets
of N of rank below n are in the target model, as in the remark after definition 1 in the post.
-/

namespace OMA.S_mo_258025

open FirstOrder Ordinal

/-- The membership symbol. -/
inductive MemSymb : ℕ → Type
  | mem : MemSymb 2

/-- The language of set theory. -/
def setLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemSymb⟩

/-- A class of sets as a structure with the true membership relation. -/
instance (X : Set ZFSet.{0}) : setLang.Structure X where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => match r, v with
    | .mem, v => (v 0).1 ∈ (v 1).1

/-- A transitive class. -/
def TransClass (N : Set ZFSet.{0}) : Prop := ∀ x ∈ N, ∀ y ∈ x, y ∈ N

/-- Classes of elementary embeddings of `N` into classes `M`. -/
abbrev EmbClass (N : Set ZFSet.{0}) : Type 1 := ∀ M : Set ZFSet.{0}, (N ↪ₑ[setLang] M) → Prop

/-- `k` is the critical point of `j`. -/
def IsCrit {N M : Set ZFSet.{0}} (j : N ↪ₑ[setLang] M) (k : Ordinal.{0}) : Prop :=
  (∃ h : k.toZFSet ∈ N, (j ⟨k.toZFSet, h⟩).1 ≠ k.toZFSet) ∧
    ∀ a < k, ∀ h : a.toZFSet ∈ N, (j ⟨a.toZFSet, h⟩).1 = a.toZFSet

/-- `k` is strong for `A` up to `d`: for each `n < d` there is an embedding `j` in `K` of `N` into
a transitive class `M` with critical point `k`, `j(k) > n`, `j(A) ∩ V_n = A ∩ V_n`, such that `M`
contains all sets in `N` of rank below `n`. -/
def StrongFor (N : Set ZFSet.{0}) (K : EmbClass N) (d : Ordinal.{0}) (A : N) (k : Ordinal.{0}) :
    Prop :=
  ∀ n < d, ∃ (M : Set ZFSet.{0}) (j : N ↪ₑ[setLang] M), K M j ∧ TransClass M ∧ IsCrit j k ∧
    (∃ h : k.toZFSet ∈ N, n.toZFSet ∈ (j ⟨k.toZFSet, h⟩).1) ∧
    (∀ x : ZFSet.{0}, x.rank < n → (x ∈ (j A).1 ↔ x ∈ A.1)) ∧
    ∀ x ∈ N, x.rank < n → x ∈ M

/-- `d` is Woodin in the sense of definition 2 (definition 1 if `K` consists of all embeddings). -/
def WoodinSets (N : Set ZFSet.{0}) (K : EmbClass N) (d : Ordinal.{0}) : Prop :=
  ∀ A : N, (∀ x ∈ A.1, x.rank < d) → ∃ k < d, StrongFor N K d A k

/-- The element `f` of `N` is a function from `d` to `d`. -/
def IsFun (N : Set ZFSet.{0}) (d : Ordinal.{0}) (f : N) : Prop :=
  (∀ p ∈ f.1, ∃ a < d, ∃ b < d, p = ZFSet.pair a.toZFSet b.toZFSet) ∧
  ∀ a < d, ∃! b : Ordinal.{0}, ZFSet.pair a.toZFSet b.toZFSet ∈ f.1

/-- `k` is closed under `f`, and there is an embedding `j` in `K` of `N` into a transitive class
`M` with critical point `k` such that `j(f)(k)` is defined, with value `b`, and such that `M`
contains all sets in `N` of rank below `b`. -/
def Witness (N : Set ZFSet.{0}) (K : EmbClass N) (f : N) (k : Ordinal.{0}) : Prop :=
  (∀ a < k, ∀ b : Ordinal.{0}, ZFSet.pair a.toZFSet b.toZFSet ∈ f.1 → b < k) ∧
  ∃ (M : Set ZFSet.{0}) (j : N ↪ₑ[setLang] M), K M j ∧ TransClass M ∧ IsCrit j k ∧
    ∃ b : Ordinal.{0}, (∀ y, ZFSet.pair k.toZFSet y ∈ (j f).1 ↔ y = b.toZFSet) ∧
      ∀ x ∈ N, x.rank < b → x ∈ M

/-- `d` is Woodin in the sense of definition 4 (definition 3 if `K` consists of all embeddings). -/
def WoodinFunctions (N : Set ZFSet.{0}) (K : EmbClass N) (d : Ordinal.{0}) : Prop :=
  ∀ f : N, IsFun N d f → ∃ k < d, Witness N K f k

theorem main : ∀ N : Set ZFSet.{0}, TransClass N → ∀ (K : EmbClass N) (d : Ordinal.{0}),
    Order.IsSuccLimit d →
    (∀ f : N, IsFun N d f → ∀ k < d, StrongFor N K d f k → Witness N K f k) ∧
    (WoodinSets N K d → WoodinFunctions N K d) := by
  sorry

end OMA.S_mo_258025
