import Mathlib

/-!
Source: https://mathoverflow.net/questions/253866
Credit: @Kay0k1

Degree zero of the proposed fixed point construction for an ordinary
associative algebra with a discrete group acting by ring automorphisms.
Evaluation at one identifies equivariant bimodule endomorphisms with the
fixed center. The inverse and the composition law are computed explicitly.
This is the algebraic degree-zero model only, without higher operations,
derived fixed points or a topological rotation group.
-/

namespace OMA.S_mo_253866

theorem main :
  ∀ (R G : Type) [Ring R] [Group G] (ρ : G →* (R ≃+* R)),
    let End := {f : R → R // (∀ x y, f (x+y) = f x + f y) ∧
      (∀ a x b, f (a*x*b) = a*f x*b) ∧ (∀ g x, f (ρ g x) = ρ g (f x))}
    let Z := {z : R // (∀ x, x*z = z*x) ∧ ∀ g, ρ g z = z}
    ∃ e : End ≃ Z, (∀ f, (e f).val = f.val 1) ∧
      (∀ z x, (e.symm z).val x = x*z.val) ∧
      ∀ f k : End, ∀ x, f.val (k.val x) = x * ((e k).val * (e f).val) := by
  sorry

end OMA.S_mo_253866
