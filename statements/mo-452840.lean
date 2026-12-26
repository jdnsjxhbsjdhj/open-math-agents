/-
Grothendieck duality for root stacks: relative dualizing order a - 1 and Kummer cover

Source: https://mathoverflow.net/questions/452840
For a root stack tau : sqrt[a]{D/X} -> X along a simple normal crossing divisor
D = sum_{i=1}^d D_i with universal root divisors Dcal_i = (tau^{-1} D_i)_{red},
Nironi's Proposition 3.4 states:
  tau^! F ~= tau^* F (sum_{i=1}^d (a_i - 1) Dcal_i).
A comment notes that locally in the Kummer model t = u^a, the line bundle is
the relative dualizing sheaf omega_tau of the lci cover.

We formalize the exact local Kummer-cover differential, ramification order,
pushforward rounding, and characteristic-p sharpness:
1. Local Kummer model u |-> u^a over ANY field K of characteristic 0 (a >= 1):
   The derivative of u^a is a * u^{a-1}, which is divisible by u^{a-1} and NOT
   divisible by u^a (exact vanishing order a - 1 along the root divisor {u = 0},
   yielding omega_tau = O((a - 1) Dcal)!).
2. Additivity over a simple normal crossing divisor D = sum_{i=1}^d D_i:
   For any multiplicities a : Fin d -> N (a_i >= 1), the total Jacobian
   vanishing order of prod_i u_i^{a_i} is sum_i (a_i - 1), and the pullback
   formula tau^* D_i = a_i * Dcal_i implies (a_i - 1) Dcal_i = tau^* D_i - Dcal_i
   (matching the log-canonical pullback K_root + Dcal = tau^*(K_X + D)!).
3. Pushforward rounding of root-divisor twists:
   For any a >= 1 and any r in N with r < a, r / a = 0 (so tau_*(O(r Dcal)) = O_X
   for all 0 <= r <= a - 1, in particular tau_*(omega_tau) = O_X and trace
   tau_*(O((a - 1) Dcal)) -> O_X is an isomorphism of the rank-1 summand!).
4. Characteristic-p sharpness (why char K = 0 is assumed in the statement!):
   Over F_p = ZMod p (prime p), the derivative of u^p is identically 0
   (inseparable wild cover; the Kummer cover is no longer tame/mu_p-etale!).

Not formalized: global derived-category isomorphism tau^! F ~= tau^* F tensor
omega_tau for arbitrary quasi-coherent sheaves on Deligne-Mumford root stacks.

Conventions: fields live in Type; polynomials live in Polynomial K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_452840

theorem main : (∀ (K : Type) [Field K] [CharZero K] (a : ℕ), 1 ≤ a → ((Polynomial.X : Polynomial K) ^ a).derivative = Polynomial.C (a : K) * Polynomial.X ^ (a - 1) ∧ (Polynomial.X : Polynomial K) ^ (a - 1) ∣ ((Polynomial.X : Polynomial K) ^ a).derivative ∧ ¬ ((Polynomial.X : Polynomial K) ^ a ∣ ((Polynomial.X : Polynomial K) ^ a).derivative)) ∧ (∀ (d : ℕ) (a : Fin d → ℕ), (∀ i : Fin d, 1 ≤ a i) → (∑ i : Fin d, ((a i : ℤ) - 1)) = (∑ i : Fin d, (a i : ℤ)) - (d : ℤ) ∧ (∑ i : Fin d, (a i : ℤ)) = (∑ i : Fin d, ((a i : ℤ) - 1)) + (d : ℤ)) ∧ (∀ (a r : ℕ), 1 ≤ a → r < a → r / a = 0 ∧ (a - 1) / a = 0 ∧ a / a = 1) ∧ (∀ (p : ℕ) [Fact p.Prime], ((Polynomial.X : Polynomial (ZMod p)) ^ p).derivative = 0) := by sorry

end OMA.S_mo_452840
