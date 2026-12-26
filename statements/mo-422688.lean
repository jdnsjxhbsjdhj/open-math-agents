import Mathlib.LinearAlgebra.Prod

/-!
Source: https://mathoverflow.net/questions/422688
Credit: @Kay0k1

The motivating dimension bound in the question does not hold for the
module category itself. For the Artin algebra K[t]/(t^2), a module is
a vector space with a square-zero linear operator d. The free module on
a vector space U has operator (x,y) ↦ (0,x); projectives are retracts
of such modules. A finite projective resolution is encoded inductively
by peeling off a short exact sequence at each step.

Any module admitting such a resolution has ker d = im d. In particular
the simple residue module admits no projective resolution of any finite
length, even allowing infinitely generated projectives. This addresses
the starting homological claim, not a survey of higher AR theory.
-/

namespace OMA.S_mo_422688

structure Rep (K : Type) [Field K] where
  V : Type
  [add : AddCommGroup V]
  [modK : Module K V]
  d : V →ₗ[K] V
  sq : ∀ x, d (d x) = 0

variable {K : Type} [Field K]

instance (M : Rep K) : AddCommGroup M.V := M.add
instance (M : Rep K) : Module K M.V := M.modK

def Projective (P : Rep K) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K U)
    (i : P.V →ₗ[K] U × U) (r : U × U →ₗ[K] P.V),
    (∀ x, r (i x) = x) ∧ (∀ x, i (P.d x) = (0,(i x).1)) ∧
    ∀ x : U × U, P.d (r x) = r (0,x.1)

inductive Resolves : ℕ → Rep K → Prop
  | base (P : Rep K) : Projective P → Resolves 0 P
  | step {n : ℕ} (M P N : Rep K) (i : N.V →ₗ[K] P.V) (f : P.V →ₗ[K] M.V) :
      Projective P → Function.Injective i → Function.Surjective f →
      (∀ x, i (N.d x) = P.d (i x)) → (∀ x, f (P.d x) = M.d (f x)) →
      (∀ x, f x = 0 ↔ ∃ y, i y = x) → Resolves n N → Resolves (n+1) M

def residue (K : Type) [Field K] : Rep K where
  V := K
  d := 0
  sq := by simp

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ),
      (∀ M : Rep K, Resolves n M → ∀ x, M.d x = 0 ↔ ∃ y, M.d y = x) ∧
      ¬ Resolves n (residue K) := by
  sorry

end OMA.S_mo_422688
