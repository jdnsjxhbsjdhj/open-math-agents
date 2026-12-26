import OMAStatements.S_mo_513226

/-!
# Ihara-type point-count bound for a Jacobian that splits into elliptic curves

Source: https://mathoverflow.net/questions/513226
Credit: @Kay0k1

The post asks for which primes the reduction of a fixed curve has Jacobian isogenous to a product
of elliptic curves, or to a power of a supersingular one, and recalls the Ihara genus bound
q(q-1)/2. If the Jacobian of a genus g curve over the field with q elements is isogenous to a
product of elliptic curves with Frobenius traces a_i, then the curve has q + 1 - sum a_i points
over that field and q^2 + 1 + 2 g q - sum a_i^2 points over the quadratic extension. Main proves
the two constraints forced by the first count not exceeding the second: (1) by Cauchy-Schwarz,
(sum a_i)^2 is at most g (q^2 - q + 2 g q + sum a_i), the Ihara bound for a split Jacobian; (2) in
the supersingular-power case, written over the field with q^2 elements where all traces equal -2q,
the same comparison gives 2 g at most q (q - 1), the bound quoted in the post.
Scope: only the point-count mechanism that makes split reduction rare for large genus. The point
count formulas are taken as hypotheses; no curves, reductions or a classification of the primes
are formalized. Partial fit, flagged.
-/

open OMA.S_mo_513226

theorem OMA.solution : type_of% @OMA.S_mo_513226.main := by
  intro g a q
  constructor
  · intro h
    have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin g))) (f := a)
    simp only [Finset.card_univ, Fintype.card_fin] at cs
    calc (∑ i, a i) ^ 2 ≤ (g : ℝ) * ∑ i, a i ^ 2 := cs
      _ ≤ g * (q ^ 2 - q + 2 * g * q + ∑ i, a i) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg g)
  · intro ha hq h
    have e1 : ∑ i, a i = (g : ℝ) * (-2 * q) := by
      rw [Finset.sum_congr rfl (fun i _ => ha i)]
      simp
    have e2 : ∑ i, a i ^ 2 = (g : ℝ) * (-2 * q) ^ 2 := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [ha i])]
      simp
    rw [e1, e2] at h
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : 0 < q * (q + 1) := by positivity
    have := mul_lt_mul_of_pos_right hc hp
    nlinarith
