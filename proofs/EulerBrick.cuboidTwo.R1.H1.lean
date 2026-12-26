import OMAReductions.R_EulerBrick_cuboidTwo_R1

-- Credit: @josephabickel
-- Proves EulerBrick.cuboidTwo.R1.H1: Capelli lift from the monic integer quintic Q(X)
-- to Q(X ^ 2) = EulerBrick.CuboidTwoFor a b using Q(-b^4) ≥ 0 > Q(0), where
-- Q(-b^4) = 4 b^10 (a^2 - b^2)^4 (a^2 + b^2).

open Polynomial IntermediateField in
/-- A monic irreducible `f : ℤ[X]` with `f(-y ^ 4) ≥ 0 > f(0)` has a negative real root `r`.
For `K` the fraction field of `ℤ` and a root `x` of `f`, the real embedding of `K⟮x⟯`
sending `x` to `r` shows that `x` is not a square, so `f(X ^ 2) = expand ℤ 2 f` is
irreducible (Capelli, `Polynomial.irreducible_comp`). -/
private lemma cuboidTwoCapelli {K : Type*} [Field K] [IsFractionRing ℤ K] [Algebra K ℝ]
    {f : ℤ[X]} (hf : Irreducible f) (hm : f.Monic) (y : ℝ) (h1 : 0 ≤ aeval (-y ^ 4) f)
    (h0 : aeval (0 : ℝ) f < 0) : Irreducible (expand ℤ 2 f) := by
  -- a root `r ∈ [-y ^ 4, 0)` by the intermediate value theorem
  obtain ⟨r, ⟨-, hr⟩, _⟩ := intermediate_value_Ico' (neg_nonpos.2 (by positivity))
    f.continuous_aeval.continuousOn ⟨h0, h1⟩
  -- Gauss: it suffices to work over `K`
  refine (hm.expand two_pos).irreducible_of_irreducible_map (algebraMap ℤ K) _ ?_
  rw [map_expand]
  refine irreducible_comp (hm.map _) (monic_X_pow 2)
    (hm.irreducible_iff_irreducible_map_fraction_map.1 hf) fun E _ _ x hx => ?_
  have hi : IsIntegral K x := ⟨_, hm.map (algebraMap ℤ K), hx ▸ minpoly.aeval K x⟩
  -- the `K`-algebra map `K⟮x⟯ → ℝ` with `x ↦ r < 0`; a square root of `x` would map to one of `r`
  let φ := (adjoin.powerBasis hi).lift r (by simpa [minpoly_gen, hx, -algebraMap_int_eq])
  have : φ (AdjoinSimple.gen K x) = r := (adjoin.powerBasis hi).lift_gen _ _
  rw [Polynomial.map_pow, map_X]
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_two fun z h => by
    rw [← h, map_pow] at this
    nlinarith

theorem OMA.solution : OMA.R_EulerBrick_cuboidTwo_R1.H1 := by
  intro a b _ _ _ h
  show Irreducible _
  -- apply the lift with `K = ℚ` and `y = b`; the identity for `Q(-b^4)` is checked by `linarith`
  convert cuboidTwoCapelli (K := ℚ) h (by monicity!) b (by
    simp [map_ofNat]
    linarith [show (0 : ℝ) ≤ b ^ 10 * (a ^ 2 - b ^ 2) ^ 4 * (a ^ 2 + b ^ 2) by positivity])
    (by simp; positivity)
  simp [map_ofNat]
  ring
