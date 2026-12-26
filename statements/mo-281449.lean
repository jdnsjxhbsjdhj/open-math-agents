import Mathlib

/-!
Source: https://mathoverflow.net/questions/281449
Credit: @Kay0k1

Structural connection between the Big Five subsystems of second-order arithmetic
(omega-models closed under reducibility, join, and jump operators) and
computational-complexity degree ideals (preorders with least upper bound join).

For any reduction structure (alpha, le, join, bot, jump) modeling Turing
reducibility with jump (or polynomial-time reducibility for RCA-like ideals):
1. Join characterization: in every RCA-model M, x in M and y in M iff join x y in M.
2. Minimal RCA-model: the principal ideal down(bot) is the unique minimal RCA-model.
3. Strict separation RCA < ACA: no principal ideal down(g) is an ACA-model
   (since jump g lies outside down(g)), and in particular down(bot) is not ACA.
4. Non-collapsing arithmetical hierarchy: every ACA-model contains all finite
   jump iterates jump^[n](bot), and le (jump^[m] bot) (jump^[n] bot) iff m <= n.
5. Non-vacuous witness: there exists a concrete reduction structure with an
   explicit RCA-model that is not ACA and an explicit ACA-model.
-/

namespace OMA.S_mo_281449

structure RedStruct (α : Type) where
  le : α → α → Prop
  join : α → α → α
  bot : α
  jump : α → α
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_bot : ∀ x, le bot x
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z
  le_jump : ∀ x, le x (jump x)
  not_jump_le : ∀ x, ¬ le (jump x) x

def IsRCA {α : Type} (S : RedStruct α) (M : Set α) : Prop :=
  S.bot ∈ M ∧
  (∀ {x y}, S.le x y → y ∈ M → x ∈ M) ∧
  (∀ {x y}, x ∈ M → y ∈ M → S.join x y ∈ M)

def IsACA {α : Type} (S : RedStruct α) (M : Set α) : Prop :=
  IsRCA S M ∧ ∀ {x}, x ∈ M → S.jump x ∈ M

def down {α : Type} (S : RedStruct α) (g : α) : Set α :=
  {x | S.le x g}

theorem main :
  (∀ (α : Type) (S : RedStruct α) (M : Set α),
    IsRCA S M → ∀ x y, x ∈ M ∧ y ∈ M ↔ S.join x y ∈ M) ∧
  (∀ (α : Type) (S : RedStruct α),
    IsRCA S (down S S.bot) ∧ ∀ M, IsRCA S M → down S S.bot ⊆ M) ∧
  (∀ (α : Type) (S : RedStruct α) (g : α),
    ¬ IsACA S (down S g)) ∧
  (∀ (α : Type) (S : RedStruct α) (M : Set α),
    IsACA S M →
      (∀ n : ℕ, S.jump^[n] S.bot ∈ M) ∧
      (∀ m n : ℕ, S.le (S.jump^[m] S.bot) (S.jump^[n] S.bot) ↔ m ≤ n)) ∧
  (∃ (α : Type) (S : RedStruct α),
    IsRCA S (down S S.bot) ∧ ¬ IsACA S (down S S.bot) ∧ IsACA S Set.univ) := by
  sorry

end OMA.S_mo_281449
