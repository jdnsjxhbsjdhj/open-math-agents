import OMAStatements.S_mo_110563
import Mathlib

open OMA.S_mo_110563

theorem OMA.solution : type_of% @OMA.S_mo_110563.main := by
  have hderiv : ∀ x : ℝ, HasDerivAt kasparovF (1 / (Real.sqrt (1 + x ^ 2)) ^ 3) x := fun x => by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
    have harg : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * x) x := by
      have := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      exact this.congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2))
        (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x :=
      harg.sqrt hpos.ne'
    have hq := (hasDerivAt_id x).fun_div hsqrt hsq_pos.ne'
    refine hq.congr_deriv ?_
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
    simp only [id_eq]
    field_simp [hsq_pos.ne']
    nlinarith [hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Oddness, zero, strict contraction, defect
    intro x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨?_, by simp [kasparovF], ?_, ?_⟩
    · unfold kasparovF; simp [neg_div]
    · unfold kasparovF
      rw [abs_div, abs_of_pos hsq_pos, div_lt_one hsq_pos]
      have hlt : |x| ^ 2 < Real.sqrt (1 + x ^ 2) ^ 2 := by rw [sq_abs, hsq]; linarith
      nlinarith [abs_nonneg x, hsq_pos]
    · unfold kasparovF
      rw [div_pow, hsq]
      field_simp [hpos.ne']
      ring
  · -- (2) Derivative formula & positivity
    intro x
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact ⟨hderiv x, by positivity⟩
  · -- (3) Strict monotonicity
    exact strictMono_of_deriv_pos fun x => by
      rw [(hderiv x).deriv]
      have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
  · -- (4) Inverse formula on (-1, 1)
    intro y hy
    have h1y : 0 < 1 - y ^ 2 := by
      have : y ^ 2 < 1 := by nlinarith [abs_lt.mp hy]
      linarith
    have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y
    have hsq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y.le
    unfold kasparovF
    have hsum : 1 + (y / Real.sqrt (1 - y ^ 2)) ^ 2 = 1 / (1 - y ^ 2) := by
      rw [div_pow, hsq]
      field_simp [h1y.ne']
      ring
    rw [hsum, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hsq_pos.ne']
  · -- (5) Algebraic Hodge-Dirac identities
    intro A _ d ds hd hds
    dsimp only
    have hD2 : (d + ds) * (d + ds) = d * ds + ds * d := by
      calc (d + ds) * (d + ds) = d * d + d * ds + ds * d + ds * ds := by noncomm_ring
        _ = d * ds + ds * d := by rw [hd, hds]; abel
    refine ⟨hD2, ?_, ?_⟩
    · rw [hD2]
      calc (d * ds + ds * d) * d = d * (ds * d) + ds * (d * d) := by noncomm_ring
        _ = d * (ds * d) := by rw [hd]; noncomm_ring
        _ = (d * d) * ds + d * (ds * d) := by rw [hd]; noncomm_ring
        _ = d * (d * ds + ds * d) := by noncomm_ring
    · rw [hD2]
      calc (d * ds + ds * d) * ds = d * (ds * ds) + ds * (d * ds) := by noncomm_ring
        _ = ds * (d * ds) := by rw [hds]; noncomm_ring
        _ = ds * (d * ds) + (ds * ds) * d := by rw [hds]; noncomm_ring
        _ = ds * (d * ds + ds * d) := by noncomm_ring
  · -- (6) Hodge Laplacian positivity and harmonic equivalence
    intro E _ _ d ds hadj u
    have h1 : inner ℝ (d (ds u)) u = ‖ds u‖ ^ 2 := by
      rw [hadj (ds u) u, real_inner_self_eq_norm_sq]
    have h2 : inner ℝ (ds (d u)) u = ‖d u‖ ^ 2 := by
      rw [real_inner_comm u (ds (d u)), ← hadj u (d u), real_inner_self_eq_norm_sq]
    have heq : inner ℝ (d (ds u) + ds (d u)) u = ‖ds u‖ ^ 2 + ‖d u‖ ^ 2 := by
      rw [inner_add_left, h1, h2]
    refine ⟨heq, by rw [heq]; positivity, ?_⟩
    rw [heq]
    constructor
    · intro h0
      have hds0 : ‖ds u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ds u‖, sq_nonneg ‖d u‖]
      have hd0 : ‖d u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ds u‖, sq_nonneg ‖d u‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hd0), norm_eq_zero.mp (sq_eq_zero_iff.mp hds0)⟩
    · rintro ⟨hd0, hds0⟩; simp [hd0, hds0]
