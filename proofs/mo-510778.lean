import OMAStatements.S_mo_510778
open OMA.S_mo_510778 Real Matrix

lemma key (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (h : Hᵀ = H) (u w : Fin n → ℝ) :
    H *ᵥ u ⬝ᵥ w = H *ᵥ w ⬝ᵥ u := by
  rw [dotProduct_comm, dotProduct_mulVec]
  conv_lhs => rw [← h, vecMul_transpose]

lemma kpos (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) : 0 < heatKern ν x t := by
  unfold heatKern
  have := pi_pos
  positivity

lemma kx (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun u => heatKern ν u t) (heatKern ν s t * (-s / (2*ν*t))) s := by
  unfold heatKern
  have := ((((hasDerivAt_id' s).fun_pow 2).fun_neg.div_const (4*ν*t)).exp).const_mul (√(4 * π * ν * t))⁻¹
  refine this.congr_deriv ?_
  rw [← mul_assoc]
  congr 1
  field_simp
  norm_num
  try ring

lemma kt (ν x t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun u => heatKern ν x u) (heatKern ν x t * (x^2/(4*ν*t^2) - 1/(2*t))) t := by
  unfold heatKern
  have hp := pi_pos
  have hc : 0 < 4 * π * ν * t := by positivity
  have hw : 0 < √(4 * π * ν * t) := sqrt_pos.2 hc
  have hs := sq_sqrt hc.le
  have a := (((hasDerivAt_id' t).const_mul (4 * π * ν)).sqrt hc.ne').fun_inv hw.ne'
  have b := ((hasDerivAt_const t (-(x^2))).fun_div ((hasDerivAt_id' t).const_mul (4*ν)) (by positivity)).exp
  refine (a.fun_mul b).congr_deriv ?_
  rw [hs]
  generalize √(4 * π * ν * t) = w at *
  generalize exp (-(x ^ 2) / (4 * ν * t)) = E
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_510778.main := by
  refine ⟨fun n H h => ⟨fun u w => ?_, fun w v hv => ?_⟩, fun n q t ht => ?_, fun ν x t hν ht => ⟨kpos ν x t hν ht, ?_, ?_⟩, fun n r0 t hn hr => ?_, fun A B ν t k => ⟨?_, fun hν hk => ?_⟩⟩
  · unfold sympForm
    rw [key n H h u w, sub_self]
  · funext i
    have h1 := hv (Pi.single i 1)
    unfold sympForm at h1
    rw [key n H h, dotProduct_single_one, dotProduct_single_one] at h1
    linarith
  · have h1 : deriv (fun τ : ℝ => freeHJ n q τ) t = -(∑ i, (q i)^2) / (2 * t^2) := by
      unfold freeHJ
      have := (hasDerivAt_const t (∑ i, (q i)^2)).fun_div ((hasDerivAt_id' t).const_mul 2) (by positivity)
      rw [this.deriv]
      field_simp
      ring
    have h2 : ∀ i, deriv (fun s : ℝ => freeHJ n (Function.update q i s) t) (q i) = q i / t := by
      intro i
      have e : (fun s : ℝ => freeHJ n (Function.update q i s) t) = fun s => (s^2 + ∑ j ∈ Finset.univ.erase i, (q j)^2) / (2*t) := by
        funext s
        unfold freeHJ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 2
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [e]
      have := (((hasDerivAt_id' (q i)).fun_pow 2).add_const (∑ j ∈ Finset.univ.erase i, (q j)^2)).div_const (2*t)
      rw [this.deriv]
      field_simp
      try simp
    simp only [h1, h2, div_pow]
    rw [← Finset.sum_div]
    field_simp
    ring
  · have e : (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) = fun s => heatKern ν s t * (-s / (2*ν*t)) := funext fun s => (kx ν t hν ht s).deriv
    rw [e, (kt ν x t hν ht).deriv, ((kx ν t hν ht x).fun_mul ((hasDerivAt_id' x).fun_neg.div_const (2*ν*t))).deriv]
    field_simp
    ring
  · have hx : ∀ s, deriv (fun u : ℝ => hopfCole ν u t) s = s / t := by
      intro s
      have hk := (kpos ν s t hν ht).ne'
      have := ((kx ν t hν ht s).log hk).const_mul (-2*ν)
      unfold hopfCole
      rw [this.deriv]
      field_simp
    have h1 : deriv (fun τ : ℝ => hopfCole ν x τ) t = -2*ν*(x^2/(4*ν*t^2) - 1/(2*t)) := by
      have hk := (kpos ν x t hν ht).ne'
      have := ((kt ν x t hν ht).log hk).const_mul (-2*ν)
      unfold hopfCole
      rw [this.deriv, mul_div_cancel_left₀ _ hk]
    simp only [hx, h1]
    rw [((hasDerivAt_id' x).div_const t).deriv]
    field_simp
    ring
  · intro g T
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hm : 0 < 2 * ((n:ℝ) - 1) := by linarith
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · refine (((hasDerivAt_id' t).const_mul (2 * ((n:ℝ) - 1))).const_sub (r0^2)).congr_deriv ?_
      ring
    · intro h
      have := (lt_div_iff₀ hm).1 h
      show 0 < r0 ^ 2 - 2 * ((n : ℝ) - 1) * t
      linarith
    · show r0 ^ 2 - 2 * ((n : ℝ) - 1) * (r0 ^ 2 / (2 * ((n : ℝ) - 1))) = 0
      rw [mul_div_cancel₀ _ hm.ne', sub_self]
  · have e : (fun τ : ℝ => (( -A * sin τ + B * cos τ) ^ 2 + (A * cos τ + B * sin τ) ^ 2) / 2) = fun _ => (A^2+B^2)/2 := by
      funext τ
      linear_combination (A^2+B^2)/2 * sin_sq_add_cos_sq τ
    rw [e]
    exact hasDerivAt_const _ _
  · have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have hI : ∫ x in (0 : ℝ)..π, (sin ((k : ℝ) * x)) ^ 2 = π / 2 := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hk0.ne', integral_sin_sq, sin_nat_mul_pi]
      simp
      field_simp
    have e : (fun τ : ℝ => ∫ x in (0 : ℝ)..π, (exp (-ν * (k : ℝ) ^ 2 * τ) * sin ((k : ℝ) * x)) ^ 2) = fun τ => exp (-ν * (k : ℝ) ^ 2 * τ) ^ 2 * (π / 2) := by
      funext τ
      simp only [mul_pow]
      rw [intervalIntegral.integral_const_mul, hI]
    rw [e, ((((hasDerivAt_id' t).const_mul (-ν * (k : ℝ) ^ 2)).exp.fun_pow 2).mul_const (π/2)).deriv]
    have hE := exp_pos (-ν * (k : ℝ) ^ 2 * t)
    generalize exp (-ν * (k : ℝ) ^ 2 * t) = E at *
    have hp := pi_pos
    have : 0 < E^2 * ν * k^2 * π := by positivity
    norm_num
    nlinarith
