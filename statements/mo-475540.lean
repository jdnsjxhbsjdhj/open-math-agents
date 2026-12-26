import Mathlib

/-!
# Excluded middle in constructive mathematics over an arbitrary model of computation

Source: https://mathoverflow.net/questions/475540
Credit: @Kay0k1

Constructive mathematics can be read as mathematics realized by Turing machines. The post asks what
happens when these are replaced by stronger devices, such as infinite time Turing machines or
a universal hypercomputer, and whether the latter makes the whole classical universe constructive.

A model of computation is given here as a partial combinatory algebra: a set `A` of programs,
which are also the data, with a partial application and the usual combinators. Statements are
interpreted by their sets of realizers. The theorem says the following.
1. In every model there is a predicate on programs for which excluded middle has no realizer, and the
   negation of this instance is realized. If some computation of the model diverges, then the
   halting problem of the model itself is such a predicate.
2. Excluded middle for a predicate is realized iff the model computes its characteristic function.
3. If the model has fewer programs than there are subsets of `X`, then excluded middle fails for some
   predicate on `X`.
4. For every set `X` there is a model containing `X` in which every function on `X` is computable
   and excluded middle is realized for all predicates on `X`.
-/

namespace OMA.S_mo_475540

open Cardinal

universe u

/-- A model of computation on `A`. The value `app a b = none` means that program `a` does not halt on
input `b`. The programs `K` and `F` return the first and the second of two inputs, and they serve
as truth values. The program `S` applies one program to another, uniformly in an input. -/
structure Machine (A : Type u) where
  app : A → A → Option A
  K : A
  F : A
  S : A
  K_ne_F : K ≠ F
  K_app : ∀ a, ∃ b, app K a = some b ∧ ∀ c, app b c = some a
  F_app : ∀ a, ∃ b, app F a = some b ∧ ∀ c, app b c = some c
  S_app : ∀ a b, ∃ c d, app S a = some c ∧ app c b = some d ∧
    ∀ x, app d x = (app a x).bind fun u => (app b x).bind fun v => app u v

section

variable {A : Type u} (M : Machine A)

/-- A true statement without computational content is realized by everything, a false one by
nothing. -/
def truth (P : Prop) : Set A := {_a | P}

/-- Realizers of an implication send realizers to realizers. -/
def Machine.imp (X Y : Set A) : Set A := {r | ∀ a ∈ X, ∃ b, M.app r a = some b ∧ b ∈ Y}

/-- A realizer of a disjunction is a pair: its first component tells which side holds and the second
one realizes that side. The components of `p` are its values at `K` and `F`. -/
def Machine.or (X Y : Set A) : Set A :=
  {p | ∃ t q, M.app p M.K = some t ∧ M.app p M.F = some q ∧
    (t = M.K ∧ q ∈ X ∨ t = M.F ∧ q ∈ Y)}

/-- A realizer of `∀ x, Φ x` computes a realizer of `Φ x` from the code of `x`. -/
def Machine.all {X : Type u} (c : X → A) (Φ : X → Set A) : Set A :=
  {r | ∀ x, ∃ p, M.app r (c x) = some p ∧ p ∈ Φ x}

/-- The realizers of `∀ x, P x ∨ ¬ P x`, where `c x` is the code of `x`. -/
def Machine.LEM {X : Type u} (c : X → A) (P : X → Prop) : Set A :=
  M.all c fun x => M.or (truth (P x)) (M.imp (truth (P x)) ∅)

end

theorem main : (∀ (A : Type u) (M : Machine A),
      (∃ D : A → Prop, M.LEM id D = ∅ ∧ ∀ r, r ∈ M.imp (M.LEM id D) ∅) ∧
      ((∃ a b, M.app a b = none) → M.LEM id (fun a => ∃ b, M.app a a = some b) = ∅) ∧
      (∀ (X : Type u) (c : X → A) (P : X → Prop), (M.LEM c P).Nonempty ↔
        ∃ d, ∀ x, (P x → M.app d (c x) = some M.K) ∧ (¬ P x → M.app d (c x) = some M.F)) ∧
      ∀ (X : Type u) (c : X → A), #A < 2 ^ #X → ∃ P : X → Prop, M.LEM c P = ∅) ∧
    ∀ X : Type u, ∃ (A : Type u) (M : Machine A) (c : X → A), Function.Injective c ∧
      (∀ f : X → A, ∃ e, ∀ x, M.app e (c x) = some (f x)) ∧
      ∀ P : X → Prop, (M.LEM c P).Nonempty := by
  sorry

end OMA.S_mo_475540
