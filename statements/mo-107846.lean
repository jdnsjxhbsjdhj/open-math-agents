import Mathlib

/-!
# Consistent histories as a Kripke model of intuitionistic logic

Source: https://mathoverflow.net/questions/107846

The question asks whether the consistent histories interpretation of quantum mechanics and the Kripke semantics of
intuitionistic logic have something in common.

The dictionary formalized here is the following. The quantum system has state space `ℂ^m`, and histories have `n` times. As
in the history projection formulation of Isham, a history proposition is a projection on the `n`-fold tensor power of `ℂ^m`;
the elementary history `P_1` at time 1, ..., `P_n` at time `n` is the tensor product of the `P_k`, and its class operator is
the product `P_n ... P_1` (Heisenberg picture). An initial state `ρ` and a final state `F` give the decoherence functional.

* A Kripke world is a consistent set of histories: a Boolean algebra of commuting history projections in which exclusive
  histories do not interfere.
* A world is later than another one if it is a refinement of it, that is, contains it.
* A history proposition is true at a world if it belongs to the consistent set and has probability one there.

`main` states that this is a Kripke model: probabilities make sense at each world, truth persists under refinement,
intuitionistic logic is sound. It also states that worlds which cannot be refined obey classical logic and determine which
double negations hold, and that already for one time and a three-dimensional system two consistent sets may be incompatible in
such a way that the weak law of excluded middle fails at the trivial world.
-/

namespace OMA.S_mo_107846

open Matrix
open scoped ComplexOrder

/-- Operators on the `n`-fold tensor power of `ℂ^m`, the space of histories with `n` times. -/
abbrev HistOp (n m : ℕ) := Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ

/-- The tensor product `P 0 ⊗ ... ⊗ P (n-1)`: the history in which `P k` is realized at time `k`, for all `k`. -/
def hist {n m : ℕ} (P : Fin n → Matrix (Fin m) (Fin m) ℂ) : HistOp n m := fun i j => ∏ k, P k (i k) (j k)

/-- The class operator of a history proposition: the linear map which sends `P 0 ⊗ ... ⊗ P (n-1)` to `P (n-1) * ... * P 0`.
It is a sum over paths `x 0, ..., x n` of basis states. -/
def classOp {n m : ℕ} (X : HistOp n m) : Matrix (Fin m) (Fin m) ℂ := fun a b =>
  ∑ x : Fin (n + 1) → Fin m, if x 0 = b ∧ x (Fin.last n) = a then X (fun k => x k.succ) (fun k => x k.castSucc) else 0

/-- The decoherence functional with initial state `ρ` and final state `F`, not normalized. (No condition on the final state
is the case `F = 1`.) -/
def dec {n m : ℕ} (ρ F : Matrix (Fin m) (Fin m) ℂ) (X Y : HistOp n m) : ℂ :=
  (F * classOp X * ρ * (classOp Y)ᴴ).trace

/-- The probability of a history proposition. -/
noncomputable def prob {n m : ℕ} (ρ F : Matrix (Fin m) (Fin m) ℂ) (X : HistOp n m) : ℝ :=
  (dec ρ F X X / dec ρ F (1 : HistOp n m) 1).re

/-- A consistent set of histories, closed under the Boolean operations: commuting projections such that exclusive histories do
not interfere. -/
structure World (n m : ℕ) (ρ F : Matrix (Fin m) (Fin m) ℂ) where
  carrier : Set (HistOp n m)
  proj : ∀ P ∈ carrier, Pᴴ = P ∧ P * P = P
  comm : ∀ P ∈ carrier, ∀ Q ∈ carrier, P * Q = Q * P
  one_mem : 1 ∈ carrier
  compl_mem : ∀ P ∈ carrier, 1 - P ∈ carrier
  mul_mem : ∀ P ∈ carrier, ∀ Q ∈ carrier, P * Q ∈ carrier
  consistent : ∀ P ∈ carrier, ∀ Q ∈ carrier, P * Q = 0 → dec ρ F P Q = 0

/-- `W ≤ W'` if `W'` is a refinement of `W`. -/
instance {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ} : Preorder (World n m ρ F) :=
  Preorder.lift World.carrier

/-- Propositional formulas with atoms in `A`. -/
inductive Form (A : Type) : Type
  | atom : A → Form A
  | bot : Form A
  | and : Form A → Form A → Form A
  | or : Form A → Form A → Form A
  | imp : Form A → Form A → Form A

/-- Negation. -/
def Form.neg {A : Type} (φ : Form A) : Form A := φ.imp .bot

/-- Natural deduction for intuitionistic propositional logic. -/
inductive Nd {A : Type} : List (Form A) → Form A → Prop
  | ax {Γ : List (Form A)} {φ : Form A} : φ ∈ Γ → Nd Γ φ
  | botE {Γ : List (Form A)} {φ : Form A} : Nd Γ .bot → Nd Γ φ
  | andI {Γ : List (Form A)} {φ ψ : Form A} : Nd Γ φ → Nd Γ ψ → Nd Γ (φ.and ψ)
  | andL {Γ : List (Form A)} {φ ψ : Form A} : Nd Γ (φ.and ψ) → Nd Γ φ
  | andR {Γ : List (Form A)} {φ ψ : Form A} : Nd Γ (φ.and ψ) → Nd Γ ψ
  | orL {Γ : List (Form A)} {φ ψ : Form A} : Nd Γ φ → Nd Γ (φ.or ψ)
  | orR {Γ : List (Form A)} {φ ψ : Form A} : Nd Γ ψ → Nd Γ (φ.or ψ)
  | orE {Γ : List (Form A)} {φ ψ χ : Form A} : Nd Γ (φ.or ψ) → Nd (φ :: Γ) χ → Nd (ψ :: Γ) χ → Nd Γ χ
  | impI {Γ : List (Form A)} {φ ψ : Form A} : Nd (φ :: Γ) ψ → Nd Γ (φ.imp ψ)
  | impE {Γ : List (Form A)} {φ ψ : Form A} : Nd Γ (φ.imp ψ) → Nd Γ φ → Nd Γ ψ

/-- Kripke forcing over the worlds given by consistent sets. An atom is a history proposition; it is forced at `W` if it
belongs to `W` and has probability one. The other clauses are those of Kripke. -/
def Forces {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ} : World n m ρ F → Form (HistOp n m) → Prop
  | W, .atom P => P ∈ W.carrier ∧ prob ρ F P = 1
  | _, .bot => False
  | W, .and φ ψ => Forces W φ ∧ Forces W ψ
  | W, .or φ ψ => Forces W φ ∨ Forces W ψ
  | W, .imp φ ψ => ∀ W', W ≤ W' → Forces W' φ → Forces W' ψ

theorem main :
    -- the class operator of an elementary history is the time-ordered product
    (∀ (n m : ℕ) (P : Fin n → Matrix (Fin m) (Fin m) ℂ), classOp (hist P) = (List.ofFn P).reverse.prod) ∧
    (∀ (n m : ℕ) (ρ F : Matrix (Fin m) (Fin m) ℂ), ρ.PosSemidef → F.PosSemidef → (F * ρ).trace ≠ 0 →
      -- each world carries a probability measure
      (∀ W : World n m ρ F, prob ρ F (1 : HistOp n m) = 1 ∧ (∀ P ∈ W.carrier, 0 ≤ prob ρ F P) ∧
        ∀ P ∈ W.carrier, ∀ Q ∈ W.carrier, P * Q = 0 →
          P + Q ∈ W.carrier ∧ prob ρ F (P + Q) = prob ρ F P + prob ρ F Q) ∧
      -- truth persists under refinement
      (∀ (W W' : World n m ρ F) (φ : Form (HistOp n m)), W ≤ W' → Forces W φ → Forces W' φ) ∧
      -- intuitionistic logic is sound
      (∀ (Γ : List (Form (HistOp n m))) (φ : Form (HistOp n m)), Nd Γ φ →
        ∀ W : World n m ρ F, (∀ ψ ∈ Γ, Forces W ψ) → Forces W φ) ∧
      -- worlds without proper refinement are classical, and there are enough of them to decide double negations
      (∀ W : World n m ρ F, IsMax W → ∀ φ : Form (HistOp n m), Forces W (φ.or φ.neg)) ∧
      (∀ (W : World n m ρ F) (φ : Form (HistOp n m)),
        Forces W φ.neg.neg ↔ ∀ M : World n m ρ F, W ≤ M → IsMax M → Forces M φ)) ∧
    -- incompatible consistent sets: two exclusive histories, each of which is certain in one of them
    (∃ (ρ F : Matrix (Fin 3) (Fin 3) ℂ) (A B : HistOp 1 3) (W₀ W₁ W₂ : World 1 3 ρ F),
      ρ.PosSemidef ∧ F.PosSemidef ∧ (F * ρ).trace ≠ 0 ∧ W₀ ≤ W₁ ∧ W₀ ≤ W₂ ∧ A * B = 0 ∧
      Forces W₁ (.atom A) ∧ Forces W₂ (.atom B) ∧ (¬ ∃ W, W₁ ≤ W ∧ W₂ ≤ W) ∧
      Forces W₂ (Form.atom A).neg ∧
      ¬ Forces W₀ ((Form.atom A).neg.or (Form.atom A).neg.neg)) := by
  sorry

end OMA.S_mo_107846
