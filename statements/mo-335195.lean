import Mathlib

/-!
Source: https://mathoverflow.net/questions/335195
Credit: @Kay0k1

Why O/m^k is not a D-module and what survives: in Q[X] with m = (X), the derivation maps m^k into m^(k-1) but not into m^k (the derivative of X^k is not divisible by X^k for k >= 1). Hence d/dX only induces maps O/m^k -> O/m^(k-1), so truncated solutions form a pro-system rather than a single Hom of D-modules. Scope: one variable, polynomial ring over Q; no derived Hom or holonomic modules are formalized.
-/

namespace OMA.S_mo_335195

open Polynomial

theorem main :
  ∀ k : ℕ, 1 ≤ k →
    (∀ f : ℚ[X], X ^ k ∣ f → X ^ (k - 1) ∣ derivative f) ∧
    ¬ ((X : ℚ[X]) ^ k ∣ derivative ((X : ℚ[X]) ^ k)) := by
  sorry

end OMA.S_mo_335195
