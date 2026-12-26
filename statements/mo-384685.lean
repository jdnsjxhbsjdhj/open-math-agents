import Mathlib

/-!
# Small forcing is absorbed by the Levy collapse and gives no independence after generic collapses

Source: https://mathoverflow.net/questions/384685
Credit: @Kay0k1

The post asks for statements in V_(ω+ω) that are independent through forcing after the iterated collapse
Col(ω, <κ_1) * Col(κ_1, <κ_2) * ... of supercompact cardinals: the truth value has to depend on whether the collapse is
performed in V or in a generic extension V[G].  This entry proves an obstruction: a forcing P of size less than κ_1 cannot
produce such an extension V[G].  It does not decide the question for larger forcings.

main: let κ be an uncountable cardinal.
(1) If P is a forcing with fewer than κ conditions, then the product of P and Col(ω, <κ) is forcing equivalent to Col(ω, <κ):
    there is a partial order which is densely embedded in both.
(2) Col(ω, <κ) is weakly homogeneous: for all conditions p and q some automorphism maps p to a condition compatible with q.

By (1) each extension V[G][H], where H is generic for the collapse over V[G], is also an extension of V by the collapse.  By (2)
all these extensions have the same theory, also after the later steps of the iteration.

Conventions.
* A forcing is a preorder with a largest element; q ≤ p means that q is stronger.
* A condition of Col(ω, <κ) is a finite partial function p with p(α, n) < α for all (α, n) in the domain, α < κ.
-/

namespace OMA.S_mo_384685

open Cardinal

/-- The Levy collapse Col(ω, <κ): finite partial functions p on κ × ω with p(α, n) < α. -/
structure Levy (κ : Cardinal.{0}) : Type 1 where
  val : Ordinal.{0} × ℕ → Option Ordinal.{0}
  fin : {x | val x ≠ none}.Finite
  bound : ∀ x β, val x = some β → x.1 < κ.ord ∧ β < x.1

/-- q ≤ p if q extends p. -/
instance (κ : Cardinal.{0}) : Preorder (Levy κ) where
  le q p := ∀ x β, p.val x = some β → q.val x = some β
  le_refl _ _ _ h := h
  le_trans _ _ _ h h' x β e := h x β (h' x β e)

/-- Two conditions are compatible. -/
def Compat {P : Type*} [Preorder P] (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- Dense embeddings of forcings. -/
structure DenseEmb {D P : Type*} [Preorder D] [Preorder P] (e : D → P) : Prop where
  mono : ∀ c d, c ≤ d → e c ≤ e d
  compat : ∀ c d, Compat (e c) (e d) → Compat c d
  dense : ∀ p, ∃ d, e d ≤ p

/-- Two forcings are equivalent, as witnessed by a common dense part. -/
def ForcingEquiv (P Q : Type 1) [Preorder P] [Preorder Q] : Prop :=
  ∃ (D : Type 1) (_ : Preorder D) (e : D → P) (e' : D → Q), DenseEmb e ∧ DenseEmb e'

theorem main : ∀ κ : Cardinal.{0}, ℵ₀ < κ →
    (∀ (P : Type) [Preorder P] [OrderTop P], #P < κ → ForcingEquiv (P × Levy κ) (Levy κ)) ∧
    ∀ p q : Levy κ, ∃ π : Levy κ ≃o Levy κ, Compat (π p) q := by
  sorry

end OMA.S_mo_384685
