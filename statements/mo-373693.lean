import Mathlib

namespace OMA.S_mo_373693

/-!
# Steenbrink weight-monodromy filtration, SNC inclusion-exclusion, and invariant cycles

Source: https://mathoverflow.net/q/373693 (question body recalls Steenbrink's weight monodromy
spectral sequence computing gr^W H^*(X_infty) from the strata E_I = cap_{i in I} E_i of a
strictly normal crossing fiber Y = sum E_i).

Formalized here are the exact algebraic and combinatorial foundations of the weight-monodromy
filtration and SNC strata:
(1) exact 2-step monodromy weight filtration (N^2 = 0): setting W_0 = range N, W_1 = ker N,
    W_2 = V, we have W_0 <= W_1, the monodromy N induces a linear isomorphism
    V / ker N ~= range N (i.e. gr^W_2 ~= gr^W_0), and the invariant subspace ker(T - I) of
    T = id + N equals ker N = W_1;
(2) exact nilpotency index of the m x m Jordan shift matrix J_m (modeling a maximal intersection
    of m SNC components): J_m^m = 0, and for m >= 2, J_m^{m-1} != 0 (sharp index m);
(3) exact alternating strata Euler-characteristic inclusion-exclusion for 2 and 3 SNC divisors:
    chi(E_1 U E_2) = chi(E_1) + chi(E_2) - chi(E_1 cap E_2) and the 3-divisor formula
    (for finite sets / counting functions).

Not formalized: Steenbrink's mixed Hodge structure construction or cycle-class maps from
flat analytic subsets Z into {}_W E_2^{*,*}.

Credit: @yhay81
-/

def jordanShift (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

theorem main : (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (N : V →ₗ[ℝ] V), N.comp N = 0 → LinearMap.range N ≤ LinearMap.ker N ∧ Nonempty ((V ⧸ LinearMap.ker N) ≃ₗ[ℝ] LinearMap.range N) ∧ (∀ v : V, v + N v = v ↔ v ∈ LinearMap.ker N)) ∧ (∀ (m : ℕ) (k : ℕ) (i j : Fin m), (jordanShift m ^ k) i j = if j.val = i.val + k then 1 else 0) ∧ (∀ (m : ℕ), jordanShift m ^ m = 0 ∧ (2 ≤ m → jordanShift m ^ (m - 1) ≠ 0)) ∧ (∀ (α : Type) [DecidableEq α] (A B C : Finset α), ((A ∪ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) - ((A ∩ B).card : ℤ) ∧ ((A ∪ B ∪ C).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) + (C.card : ℤ) - ((A ∩ B).card : ℤ) - ((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ) + ((A ∩ B ∩ C).card : ℤ)) := by sorry

end OMA.S_mo_373693
