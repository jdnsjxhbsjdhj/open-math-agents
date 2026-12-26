import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.WithBot

/-!
Source: https://mathoverflow.net/questions/179068
Credit: @Kay0k1

A structural reduction of the universality assertion, not a relative
consistency proof. Work with a size comparison structure: objects are
set codes, I and S denote existence of an internal injection and an
internal surjection respectively. This keeps ambient choice from turning
all the comparisons into comparisons of Lean cardinals. Strict size is
exactly I and not S as in the last formulation of the question.

Universality is equivalent to realizing every order entirely outside
the well-founded part of strict size, with copies of any prescribed
linear order simultaneously interpolating all its strict intervals.
In fact the interpolated points are also outside the well-founded part.
This rules out any use of well-orderable sizes in these witnesses when
their strict initial segments are well-founded. The reduction uses
explicit lexicographic index sets; no choice of maps witnessing size
comparisons or model of ZF is assumed.
-/

namespace OMA.S_mo_179068

def Smaller {U : Type 1} (I S : U → U → Prop) (x y : U) := I x y ∧ ¬ S x y

def Chain {U : Type 1} (R : U → U → Prop) {L : Type} [LinearOrder L] (f : L → U) :=
  ∀ x y, R (f x) (f y) ↔ x < y

theorem main :
    ∀ (U : Type 1) (I S : U → U → Prop),
    let R := Smaller I S
    (∀ (L : Type) [LinearOrder L], ∃ f : L → U, Chain R f) ↔
    ∀ (L T : Type) [LinearOrder L] [LinearOrder T],
      ∃ (f : L → U) (g : L → T → U),
        Chain R f ∧ (∀ x, ¬ Acc R (f x)) ∧
        (∀ x, Chain R (g x)) ∧ (∀ x t, ¬ Acc R (g x t)) ∧
        ∀ x y, x < y → ∀ t, R (f x) (g x t) ∧ R (g x t) (f y) := by
  sorry

end OMA.S_mo_179068
