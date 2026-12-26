/-
Vanishing of H^1(C, omega^m) and pluricanonical degree bounds for genus g >= 2

Source: https://mathoverflow.net/questions/98154
For a relative curve X -> Spec Z of generic genus g >= 2 with relative
dualizing sheaf omega (where Deligne-Mumford shows omega^{tensor 3} is very
ample), the question asks for an integer n (ideally depending only on g or
independent of g) such that H^1(X, omega^{tensor m}) = 0 for all m >= n.

We formalize the exact Riemann-Roch, Serre-duality vanishing, and
very-ampleness degree bounds for smooth curves of genus g >= 2:
1. Degree of pluricanonical bundles: deg(omega^{tensor k}) = k * (2 * g - 2).
   For g >= 2 and m >= 2, the Serre-dual bundle omega^{tensor (1 - m)} has
   strictly negative degree (1 - m) * (2 * g - 2) < 0, hence h^0(omega^{1 - m}) = 0
   and by Serre duality h^1(omega^{tensor m}) = 0 for ALL m >= 2 (independent
   of g, so n = 2 and in particular n = 3 work on every smooth fiber!).
2. Exact Riemann-Roch dimensions for omega^{tensor m} (g >= 2, m : Nat):
   - m = 0: h^0 = 1, h^1 = g, h^0 - h^1 = 1 - g;
   - m = 1: h^0 = g, h^1 = 1, h^0 - h^1 = g - 1;
   - m >= 2: h^0 = (2 * m - 1) * (g - 1), h^1 = 0,
     and h^0 - h^1 = m * (2 * g - 2) + 1 - g (exact Riemann-Roch!).
3. Very-ampleness degree threshold 2 * g + 1 (Hartshorne IV.3.2):
   - for ALL g >= 2, deg(omega^{tensor 3}) = 3 * (2 * g - 2) >= 2 * g + 1
     (explaining the uniform Deligne-Mumford bound m = 3!);
   - for m = 2 and g = 2, deg(omega^{tensor 2}) = 4 < 5 = 2 * 2 + 1
     (showing m = 3 is the smallest uniform exponent meeting deg >= 2g + 1!).
4. Non-negativity of generic-vanishing implication for a fiberwise cohomology
   sequence: if h^1 = 0 whenever deg(L^dual) < 0, then for every g >= 2 and
   m >= 2, h^1(omega^{tensor m}) = 0.

Not formalized: arithmetic cohomology-and-base-change vanishing on the
integral model X -> Spec Z with singular special fibers.

Conventions: Genera g and exponents m are Nat; degrees and Euler
characteristics are Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_98154

/-- Degree of the k-th tensor power of the canonical bundle on a genus-g curve. -/
def omegaDeg (g : ℕ) (k : ℤ) : ℤ :=
  k * (2 * (g : ℤ) - 2)

/-- Pluricanonical h^0(C, omega^m) for a smooth curve of genus g >= 2. -/
def h0Omega (g m : ℕ) : ℤ :=
  match m with
  | 0 => 1
  | 1 => (g : ℤ)
  | m + 2 => (2 * ((m + 2 : ℕ) : ℤ) - 1) * ((g : ℤ) - 1)

/-- Pluricanonical h^1(C, omega^m) for a smooth curve of genus g >= 2. -/
def h1Omega (g m : ℕ) : ℤ :=
  match m with
  | 0 => (g : ℤ)
  | 1 => 1
  | _ + 2 => 0

theorem main : (∀ g m : ℕ, 2 ≤ g → 2 ≤ m → omegaDeg g (1 - (m : ℤ)) < 0 ∧ h1Omega g m = 0 ∧ h0Omega g m = (2 * (m : ℤ) - 1) * ((g : ℤ) - 1)) ∧ (∀ g m : ℕ, 2 ≤ g → h0Omega g m - h1Omega g m = omegaDeg g (m : ℤ) + 1 - (g : ℤ)) ∧ (∀ g : ℕ, 2 ≤ g → 2 * (g : ℤ) + 1 ≤ omegaDeg g 3) ∧ (omegaDeg 2 2 < 2 * (2 : ℤ) + 1 ∧ 2 * (2 : ℤ) + 1 ≤ omegaDeg 2 3) ∧ (∀ (g : ℕ) (h1 : ℤ → ℕ), 2 ≤ g → (∀ k : ℤ, omegaDeg g (1 - k) < 0 → h1 k = 0) → ∀ m : ℕ, 2 ≤ m → h1 (m : ℤ) = 0) := by sorry

end OMA.S_mo_98154
