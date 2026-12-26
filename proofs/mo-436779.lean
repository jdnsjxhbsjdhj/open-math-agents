import OMAStatements.S_mo_436779

open OMA.S_mo_436779

theorem OMA.solution : type_of% @OMA.S_mo_436779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E u Estar c θ T hc hθ hθ' hT H hu
    let A : ℝ → ℝ := fun t => (E (u t) - Estar) ^ (1 - θ)
    let D : ℝ → ℝ := fun t =>
      (1 - θ) * (E (u t) - Estar) ^ (-θ) * (|deriv u t| * |deriv u t|)
    have hp : 0 < 1 - θ := sub_pos.mpr hθ'
    have he (t : ℝ) (ht : t ∈ Set.uIcc 0 T) :
        HasDerivAt (fun s => E (u s) - Estar)
          (deriv E (u t) * deriv u t) t :=
      (((H t ht).2.1.hasDerivAt).comp t (H t ht).1.hasDerivAt).sub_const Estar
    have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 T) : HasDerivAt A (-D t) t := by
      obtain ⟨_, _, hf, hpos, _⟩ := H t ht
      have hh := (he t ht).rpow_const (p := 1 - θ) (Or.inl (sub_ne_zero.mpr hpos.ne'))
      convert hh using 1
      dsimp [D]
      rw [show 1 - θ - 1 = -θ by ring, ← abs_mul, abs_of_nonneg (mul_self_nonneg _), hf]
      ring
    have hD : ContinuousOn D (Set.uIcc 0 T) := by
      have hE : ContinuousOn (fun t => E (u t) - Estar) (Set.uIcc 0 T) :=
        fun t ht => (he t ht).continuousAt.continuousWithinAt
      exact (continuousOn_const.mul
        (hE.rpow_const fun t ht => Or.inl (sub_ne_zero.mpr (H t ht).2.2.2.1.ne'))).mul
          (hu.mul hu)
    have hbound (t : ℝ) (ht : t ∈ Set.uIcc 0 T) : c * (1 - θ) * |deriv u t| ≤ D t := by
      obtain ⟨_, _, hf, hpos, hgrad⟩ := H t ht
      rw [hf, abs_neg] at ⊢
      have hh := mul_le_mul_of_nonneg_left hgrad
        (Real.rpow_nonneg (sub_nonneg.mpr hpos.le) (-θ))
      rw [← mul_assoc, mul_comm ((E (u t) - Estar) ^ (-θ)) c, mul_assoc,
        ← Real.rpow_add (sub_pos.mpr hpos), neg_add_cancel, Real.rpow_zero, mul_one] at hh
      dsimp [D]
      rw [hf, abs_neg]
      calc
        c * (1 - θ) * |deriv E (u t)| =
            (1 - θ) * c * |deriv E (u t)| := by ring
        _ ≤ (1 - θ) * ((E (u t) - Estar) ^ (-θ) * |deriv E (u t)|) *
            |deriv E (u t)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hp.le) (abs_nonneg _)
        _ = _ := by ring
    have hFTC : (∫ t in (0 : ℝ)..T, -D t) = A T - A 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hD.neg.intervalIntegrable
    have hmono : (∫ t in (0 : ℝ)..T, c * (1 - θ) * |deriv u t|) ≤ ∫ t in (0 : ℝ)..T, D t :=
      intervalIntegral.integral_mono_on hT
        (continuousOn_const.mul hu).intervalIntegrable hD.intervalIntegrable
        (fun t ht => hbound t (by simpa [Set.uIcc_of_le hT] using ht))
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [intervalIntegral.integral_neg] at hFTC
    have ha : 0 ≤ A T :=
      Real.rpow_nonneg (sub_nonneg.mpr (H T Set.right_mem_uIcc).2.2.2.1.le) _
    apply (le_div_iff₀ (mul_pos hc hp)).2
    linarith
  · intro k x hk
    change |deriv (fun s : ℝ => s ^ (2 * k)) x| = _
    rw [deriv_pow_field, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    push_cast
    congr 1
    have hn : (2 : ℕ) * k ≠ 0 := by omega
    have hcast : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsub : (((2 * k - 1 : ℕ) : ℝ)) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hpow : x ^ (2 * k) = |x| ^ (2 * k) := by
      rw [pow_mul, pow_mul, sq_abs]
    change |x| ^ (2 * k - 1) = (x ^ (2 * k)) ^ _
    rw [hpow, ← Real.rpow_natCast |x| (2 * k), ← Real.rpow_mul (abs_nonneg x),
      ← Real.rpow_natCast |x| (2 * k - 1), hsub]
    congr 1
    push_cast at hcast ⊢
    field_simp [hcast] <;> ring
  · intro h hh hh'
    have hpos : 0 ≤ 1 - h ^ 2 := by nlinarith
    have hs := Real.sq_sqrt hpos
    have hn := Real.sqrt_nonneg (1 - h ^ 2)
    constructor <;> nlinarith [sq_nonneg (Real.sqrt (1 - h ^ 2) - 1)]
  · have hf : Continuous (fun h : ℝ => 2 * Real.sqrt (1 - h ^ 2)) :=
      continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt
    have ht := (hf.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Set.Ioi 0)
    unfold ContinuousWithinAt at ht
    simpa using ht
