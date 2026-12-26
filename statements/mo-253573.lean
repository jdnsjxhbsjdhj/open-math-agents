import Mathlib

/-!
Source: https://mathoverflow.net/questions/253573
Credit: @Student, @Kay0k1

Hilbert series and weighted partition counts for weighted projective spaces
P(w_0, ..., w_{m-1}) and complete intersections inside them.

For positive integer weights w : Fin m -> N (w_i >= 1), the Hilbert series
H_w(t) = prod_i 1/(1 - t^{w_i}) in PowerSeries Z satisfies:
1. (prod_i (1 - X^{w_i})) * H_w = 1.
2. The d-th coefficient of H_w equals the exact weighted partition count
   #{e : Fin m -> N | sum_i w_i * e_i = d}.
3. For a complete intersection of weighted homogeneous degrees deg : Fin r -> N,
   the Koszul-weighted Hilbert series H_CI = (prod_j (1 - X^{deg_j})) * H_w
   satisfies (prod_i (1 - X^{w_i})) * H_CI = prod_j (1 - X^{deg_j}).
4. For standard projective space (all weights equal to 1), the Hilbert function
   equals C(d + m - 1, m - 1) for m >= 1.

Scope caveat: Formalizes the exact graded Hilbert series, weighted partition
counts, and complete intersection rational-function identity for weighted
projective spaces. Does not formalize the scheme-theoretic Hilbert scheme
moduli functor or smoothness/connectedness of components.
-/

namespace OMA.S_mo_253573

/-- Formal power series 1 / (1 - X^w) = sum_{k >= 0} X^{k w}. -/
noncomputable def geomSeries (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if w ∣ d then 1 else 0

/-- Hilbert series of the weighted polynomial ring with weights w : Fin m -> N. -/
noncomputable def wpsSeries {m : ℕ} (w : Fin m → ℕ) : PowerSeries ℤ :=
  ∏ i : Fin m, geomSeries (w i)

/-- Hilbert series of a complete intersection of degrees deg in P(w). -/
noncomputable def ciSeries {m r : ℕ} (w : Fin m → ℕ) (deg : Fin r → ℕ) : PowerSeries ℤ :=
  (∏ j : Fin r, (1 - PowerSeries.X ^ deg j)) * wpsSeries w

/-- Number of weighted exponent tuples e : Fin m -> N of weighted degree d. -/
noncomputable def weightedCount {m : ℕ} (w : Fin m → ℕ) (d : ℕ) : ℕ :=
  Nat.card {e : Fin m → ℕ // ∑ i : Fin m, w i * e i = d}

theorem main :
    (∀ w : ℕ, 1 ≤ w →
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ w) * geomSeries w = 1) ∧
    (∀ {m : ℕ} (w : Fin m → ℕ), (∀ i, 1 ≤ w i) →
      (∏ i : Fin m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) * wpsSeries w = 1) ∧
    (∀ {m r : ℕ} (w : Fin m → ℕ) (deg : Fin r → ℕ), (∀ i, 1 ≤ w i) →
      (∏ i : Fin m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) * ciSeries w deg =
      ∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ) ^ deg j)) ∧
    (∀ {m : ℕ} (w : Fin m → ℕ) (d : ℕ), (∀ i, 1 ≤ w i) →
      PowerSeries.coeff d (wpsSeries w) = (weightedCount w d : ℤ)) ∧
    (∀ (m d : ℕ), 1 ≤ m →
      weightedCount (fun _ : Fin m => 1) d = (d + m - 1).choose (m - 1)) := by
  sorry

end OMA.S_mo_253573
