import OMAStatements.S_mo_312953

/-!
# A formal power series with zero radius of convergence

Source: https://mathoverflow.net/questions/312953
Credit: @Kay0k1

The post asks how the cohomology of the formal neighbourhood of a compact submanifold Z
compares with the cohomology of a small open (tubular) neighbourhood U. The comparison map
goes from convergent data on U to formal data along Z, and the basic reason it cannot be
an isomorphism in general is that formal power series in the normal coordinate need not
converge on any neighbourhood. Main proves the sharpest one-variable instance: the formal
series with coefficients n! diverges at every nonzero complex point z, so it is a formal
function along the origin that is the expansion of no holomorphic function on any open
neighbourhood (its radius of convergence is zero).
Scope: only this one-variable divergence fact, which shows that formal functions are
strictly more than germs of holomorphic functions. No sheaf cohomology, no formal
neighbourhood of a projective line and no vanishing comparison is formalized; the question
about deducing vanishing in one group from the other is not decided. Weak fit, flagged.
-/

open OMA.S_mo_312953

theorem OMA.solution : type_of% @OMA.S_mo_312953.main := by
  intro z hz hs
  have h0 := hs.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun n : ℕ => ‖(n.factorial : ℂ) * z ^ n‖) Filter.atTop (nhds 0) := by
    simpa using h0.norm
  have h3 := h1.mul (FloorSemiring.tendsto_pow_div_factorial_atTop (‖z‖⁻¹))
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have he : (fun n : ℕ => ‖(n.factorial : ℂ) * z ^ n‖ * (‖z‖⁻¹ ^ n / (n.factorial : ℝ)))
      = fun _ => (1 : ℝ) := by
    funext n
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [norm_mul, norm_pow, Complex.norm_natCast, inv_pow]
    field_simp
  rw [he] at h3
  have := tendsto_nhds_unique h3 tendsto_const_nhds
  norm_num at this
