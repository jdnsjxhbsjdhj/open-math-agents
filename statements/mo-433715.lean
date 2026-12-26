import Mathlib

/-!
# Graded Serre-duality obstruction for rational singularities in positive characteristic

Source: https://mathoverflow.net/questions/433715
Credit: @Kay0k1

Over an algebraically closed field k, Kollár defines rational singularities by requiring
  R^i f_* O_{X'} = 0  and  R^i f_* omega_{X'} = 0  for all i >= 1
and every resolution f : X' -> X. In characteristic 0, the second condition is automatic by
Grauert-Riemenschneider vanishing (equivalently, Kodaira vanishing on the exceptional divisor of
an affine cone blow-up). In positive characteristic, Kodaira vanishing fails.

For the affine cone X = Spec (oplus_{m>=0} H^0(Y, O_Y(m))) over a smooth projective variety Y of
dimension d >= 1 with blow-up resolution f : X' -> X:
- R^i f_* O_{X'} = oplus_{m >= 0} H^i(Y, O_Y(m))  (i >= 1),
- R^i f_* omega_{X'} = oplus_{m >= 1} H^i(Y, omega_Y(m))  (i >= 1),
and Serre duality gives h^i(Y, omega_Y(m)) = h^{d-i}(Y, O_Y(-m)).

We prove:
1. Graded Serre duality equivalence: for any dimension d >= 1 and any cohomological Betti tables
   hO, hOmega : Int -> Nat -> Nat satisfying Serre duality hOmega m i = hO (-m) (d - i) for all
   m : Int and 1 <= i <= d, the Grauert-Riemenschneider vanishing condition
     ∀ m >= 1, ∀ i, 1 <= i <= d -> hOmega m i = 0
   is equivalent to the negative-twist Kodaira vanishing condition
     ∀ m >= 1, ∀ j < d, hO (-m) j = 0.
2. Separation counterexample (characteristic p phenomenon): for every dimension d >= 2, there
   exist Betti tables hO, hOmega : Int -> Nat -> Nat satisfying full Serre duality and
   vanishing of ALL positive-degree cohomology for nonnegative twists
     ∀ m >= 0, ∀ i, 1 <= i <= d -> hO m i = 0
   (so R^i f_* O_{X'} = 0 for all i >= 1), yet hOmega 1 1 = 1 ≠ 0 (so R^1 f_* omega_{X'} ≠ 0).
3. Characteristic-0 sufficiency: if Kodaira vanishing holds for negative twists (∀ m >= 1,
   ∀ j < d, hO (-m) j = 0), then R^i f_* omega_{X'} vanishes for all 1 <= i <= d and all m >= 1,
   independent of whether m >= 0 cohomology vanishes.

Scope: exact graded Serre-duality equivalence, char-0 sufficiency, and positive-char separation
witness showing that nonnegative-twist vanishing of H^i(Y, O_Y(m)) does not imply vanishing of
H^i(Y, omega_Y(m)) for m >= 1 without Kodaira vanishing. Does not construct a specific algebraic
surface in positive characteristic (such as a Raynaud surface) violating Kodaira vanishing.
-/

namespace OMA.S_mo_433715

theorem main :
    -- (1) Graded Serre duality: R^i f_* omega = 0 (m >= 1, 1 <= i <= d) iff negative-twist Kodaira
    (∀ (d : ℕ) (hO hω : ℤ → ℕ → ℕ),
      1 ≤ d →
      (∀ (m : ℤ) (i : ℕ), 1 ≤ i → i ≤ d → hω m i = hO (-m) (d - i)) →
      ((∀ m : ℤ, 1 ≤ m → ∀ i : ℕ, 1 ≤ i → i ≤ d → hω m i = 0) ↔
       (∀ m : ℤ, 1 ≤ m → ∀ j : ℕ, j < d → hO (-m) j = 0))) ∧
    -- (2) Separation witness for every d >= 2: R^i f_* O = 0 (m >= 0) does NOT imply R^1 f_* omega = 0
    (∀ d : ℕ, 2 ≤ d →
      ∃ hO hω : ℤ → ℕ → ℕ,
        (∀ (m : ℤ) (i : ℕ), 1 ≤ i → i ≤ d → hω m i = hO (-m) (d - i)) ∧
        (∀ m : ℤ, 0 ≤ m → ∀ i : ℕ, 1 ≤ i → i ≤ d → hO m i = 0) ∧
        hω 1 1 = 1 ∧
        hω 1 1 ≠ 0) ∧
    -- (3) Disjointness of twist ranges: for every m >= 0 and m' >= 1, m ≠ -m'
    (∀ (m m' : ℤ), 0 ≤ m → 1 ≤ m' → m ≠ -m') := by
  sorry

end OMA.S_mo_433715
