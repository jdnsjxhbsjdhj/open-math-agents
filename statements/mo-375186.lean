import Mathlib.Init

/-!
# Choice function for elementary embedding $j: V_\lambda \prec V_\lambda$

Source: https://mathoverflow.net/questions/375186

Partial formalization of the structural theory of first-order elementary embeddings
`j : M ≺ M` in the language of set theory `{∈, =}` with critical point `κ`:
1. Composition closure of elementary embeddings with critical point `κ` and the
   non-decreasing property on well-founded ordinals (`j(α) ≥ α`).
2. Elementarity, critical-point preservation, and strict monotonicity of the
   critical sequence `n ↦ j^[n](κ)` for all `n ≥ 1`.
3. Choice-free canonical sequence construction in the cofinal critical-sequence case:
   whenever `sup_{n < ω} j^[n](κ)` is cofinal in the ordinals of `M`, selecting the
   unique minimal positive iterate `idx(α)` with `α ∈ j^[idx(α)](κ)` yields a
   canonical monotone sequence `A(α) = j^[idx(α)]` of non-trivial elementary
   embeddings with critical point `κ` and `α ∈ A(α)(κ)`.
-/

namespace OMA.S_mo_375186

/-- First-order formulas in the language of set theory `{∈, =}` with `n` free variables. -/
inductive SetFormula : Nat → Type
  | eq {n : Nat} (i j : Fin n) : SetFormula n
  | mem {n : Nat} (i j : Fin n) : SetFormula n
  | bot {n : Nat} : SetFormula n
  | imp {n : Nat} (φ ψ : SetFormula n) : SetFormula n
  | all {n : Nat} (φ : SetFormula (n + 1)) : SetFormula n

/-- Extend a variable assignment `ρ : Fin n → M` by placing `x` at index `0`. -/
def envCons {M : Type} {n : Nat} (x : M) (ρ : Fin n → M) : Fin (n + 1) → M :=
  Fin.cases x ρ

/-- Tarski satisfaction for `SetFormula` in a structure `(M, mem)`. -/
def Sat {M : Type} (mem : M → M → Prop) : ∀ {n : Nat}, SetFormula n → (Fin n → M) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => mem (ρ i) (ρ j)
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => Sat mem φ ρ → Sat mem ψ ρ
  | _, .all φ, ρ => ∀ x : M, Sat mem φ (envCons x ρ)

/-- `j : M → M` is an elementary self-embedding of `(M, mem)`. -/
def IsElemEmb {M : Type} (mem : M → M → Prop) (j : M → M) : Prop :=
  ∀ (n : Nat) (φ : SetFormula n) (ρ : Fin n → M),
    Sat mem φ (fun i => j (ρ i)) ↔ Sat mem φ ρ

/-- A well-ordered class of ordinals inside `(M, mem)`. -/
structure OrdModel (M : Type) (mem : M → M → Prop) where
  Ord : M → Prop
  irrefl : ∀ x, Ord x → ¬ mem x x
  trans : ∀ x y z, Ord x → Ord y → Ord z → mem x y → mem y z → mem x z
  trich : ∀ x y, Ord x → Ord y → mem x y ∨ x = y ∨ mem y x
  wf : WellFounded (fun x y : {a : M // Ord a} => mem x.1 y.1)

/-- `κ` is the critical point of an ordinal-preserving map `j : M → M`. -/
def IsCritPt {M : Type} {mem : M → M → Prop} (O : OrdModel M mem) (j : M → M) (κ : M) : Prop :=
  O.Ord κ ∧
  (∀ x, O.Ord x → O.Ord (j x)) ∧
  (∀ β, O.Ord β → mem β κ → j β = β) ∧
  mem κ (j κ)

/-- `n`-fold iterate of `j : M → M`. -/
def iter {M : Type} (j : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => j (iter j n x)

theorem main :
    (∀ (M : Type) (mem : M → M → Prop) (O : OrdModel M mem) (κ : M) (j k : M → M),
      IsElemEmb mem j → IsElemEmb mem k →
      IsCritPt O j κ → IsCritPt O k κ →
      IsElemEmb mem (fun x => k (j x)) ∧
      IsCritPt O (fun x => k (j x)) κ ∧
      mem (k κ) (k (j κ)) ∧
      (j κ = k (j κ) ∨ mem (j κ) (k (j κ)))) ∧
    (∀ (M : Type) (mem : M → M → Prop) (O : OrdModel M mem) (κ : M) (j : M → M),
      IsElemEmb mem j → IsCritPt O j κ →
      (∀ n : Nat, 0 < n → IsElemEmb mem (iter j n) ∧ IsCritPt O (iter j n) κ) ∧
      (∀ m n : Nat, m < n → mem (iter j m κ) (iter j n κ))) ∧
    (∀ (M : Type) (mem : M → M → Prop) (O : OrdModel M mem) (κ : M) (j : M → M),
      IsElemEmb mem j → IsCritPt O j κ →
      (∀ α : M, O.Ord α → ∃ n : Nat, 0 < n ∧ mem α (iter j n κ)) →
      ∃ (A : {α : M // O.Ord α} → (M → M)) (idx : {α : M // O.Ord α} → Nat),
        (∀ α, 0 < idx α ∧ A α = iter j (idx α) ∧
          IsElemEmb mem (A α) ∧ IsCritPt O (A α) κ ∧
          mem α.1 (A α κ) ∧
          (∀ m, 0 < m → m < idx α → ¬ mem α.1 (iter j m κ))) ∧
        (∀ α β : {a : M // O.Ord a}, mem α.1 β.1 →
          A α κ = A β κ ∨ mem (A α κ) (A β κ))) := by
  sorry

end OMA.S_mo_375186
