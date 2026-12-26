import OMAStatements.S_mo_214816

open OMA.S_mo_214816
open Filter Set

private theorem mulPower (x p : ℝ) (hx : 0 < x) :
    x * x ^ (p - 1) = x ^ p := by
  calc
    x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
    _ = x ^ (1 + (p - 1)) := (Real.rpow_add hx _ _).symm
    _ = x ^ p := by ring_nf

private theorem posNear (x : ℝ) (hx : 0 < x) : ∀ᶠ t in nhds x, 0 < t :=
  lt_mem_nhds hx

private theorem powerIntegral (p a b : ℝ) (hp : 0 < p)
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, t ^ (p - 1)) = (b ^ p - a ^ p) / p := by
  rw [integral_rpow]
  · rw [sub_add_cancel]
  · left
    linarith

private theorem powerLimit (p : ℝ) (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h := (Real.continuous_rpow_const (show 0 ≤ p by positivity)).continuousAt (x := 0)
  rw [ContinuousAt, Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem OMA.solution : type_of% @OMA.S_mo_214816.main := by
  have area (β a b : ℝ) (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) :
      (∫ t in a..b, 2 * Real.pi * t * coneDens β t) =
        Real.pi / β * (b ^ (2 * β) - a ^ (2 * β)) := by
    calc
      (∫ t in a..b, 2 * Real.pi * t * coneDens β t) =
          ∫ t in a..b, (2 * Real.pi) * t ^ (2 * β - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : 0 < t := ha.trans_le ((by simpa [Set.uIcc_of_le hab] using ht : t ∈ Icc a b).1)
        change 2 * Real.pi * t * coneDens β t = (2 * Real.pi) * t ^ (2 * β - 1)
        rw [coneDens, mul_assoc, show 2 * (β - 1) = (2 * β - 1) - 1 by ring,
          mulPower _ _ ht']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, powerIntegral _ _ _ (by positivity) ha hab]
        field_simp
        <;> ring
  refine ⟨?_, ?_, area, ?_, ?_⟩
  · intro β r hβ hr
    unfold radLap
    have hEq : (fun s => s * deriv (conePot β) s) =ᶠ[nhds r]
        (fun s => (2 * β / β ^ 2) * s ^ (2 * β)) := by
      filter_upwards [posNear r hr] with s hs
      have h := ((Real.hasDerivAt_rpow_const (x := s) (p := 2 * β)
        (Or.inl hs.ne')).div_const (β ^ 2)).deriv
      change deriv (conePot β) s = _ at h
      rw [h]
      calc
        s * ((2 * β * s ^ (2 * β - 1)) / β ^ 2) =
            (2 * β / β ^ 2) * (s * s ^ (2 * β - 1)) := by ring
        _ = _ := by rw [mulPower _ _ hs]
    rw [hEq.deriv_eq, ((Real.hasDerivAt_rpow_const (x := r) (p := 2 * β)
      (Or.inl hr.ne')).const_mul (2 * β / β ^ 2)).deriv]
    unfold coneDens
    rw [show 2 * β - 1 = (2 * (β - 1)) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    field_simp
    <;> ring
  · intro β r _ hr
    unfold radLap
    have hEq : (fun s => s * deriv (fun t => Real.log (coneDens β t)) s) =ᶠ[nhds r]
        (fun _ => 2 * (β - 1)) := by
      filter_upwards [posNear r hr] with s hs
      have hlog : (fun t => Real.log (coneDens β t)) =ᶠ[nhds s]
          (fun t => (2 * (β - 1)) * Real.log t) := by
        filter_upwards [posNear s hs] with t ht
        exact Real.log_rpow ht _
      rw [hlog.deriv_eq, ((Real.hasDerivAt_log hs.ne').const_mul _).deriv]
      field_simp
    rw [hEq.deriv_eq, deriv_const, mul_zero]
  · intro β b hβ hb
    have hc : Tendsto (fun _ : ℝ => b ^ (2 * β)) (nhdsWithin 0 (Ioi 0))
        (nhds (b ^ (2 * β))) := tendsto_const_nhds
    have h := hc.sub (powerLimit (2 * β) (by positivity))
    have h' := h.const_mul (Real.pi / β)
    rw [sub_zero, show Real.pi / β * b ^ (2 * β) = Real.pi * b ^ (2 * β) / β by ring] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with a ha hab
    exact (area β a b hβ ha hab.le).symm
  · intro β a ρ hβ ha haρ
    have hρ := ha.trans_le haρ
    refine ⟨powerIntegral β a ρ hβ ha haρ, ?_, ?_⟩
    · have hc : Tendsto (fun _ : ℝ => ρ ^ β) (nhdsWithin 0 (Ioi 0))
          (nhds (ρ ^ β)) := tendsto_const_nhds
      have h := (hc.sub (powerLimit β hβ)).div_const β
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with t ht htρ
      exact (powerIntegral β t ρ hβ ht htρ.le).symm
    · rw [mul_assoc, mulPower _ _ hρ]
      have hpow : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ _
      field_simp
