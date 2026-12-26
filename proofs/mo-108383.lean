import OMAStatements.S_mo_108383

open OMA.S_mo_108383 MeasureTheory Finset

namespace OMA.EisensteinEstimate

variable {n R : ℕ} {σ : ℝ}

private def height (v : Fin n → ℤ) : ℕ :=
  univ.sup fun i => (v i).natAbs

private noncomputable def majorant (σ : ℝ) (v : Fin n → ℤ) : ℝ :=
  (height v : ℝ) ^ (2 * (-σ)) / 2

private lemma majorant_nonneg (σ : ℝ) (v : Fin n → ℤ) : 0 ≤ majorant σ v := by
  unfold majorant
  positivity

private lemma mem_cube (hR : 0 < R) (v : Fin n → ℤ) :
    v ∈ cube n R ↔ height v < R := by
  unfold cube height
  rw [Fintype.mem_piFinset, Finset.sup_lt_iff (show (⊥ : ℕ) < R from hR)]
  simp only [mem_univ, forall_const, mem_Ioo]
  exact forall_congr' fun i => by omega

private lemma term_bound {s : ℂ} (hs : 0 < s.re)
    {Q : QuadraticForm ℝ (Fin n → ℝ)} {c : ℝ} (hc : 0 < c)
    (hQ : ∀ (v : Fin n → ℤ) (i : Fin n), c * (v i : ℝ) ^ 2 ≤ Q (fun j => (v j : ℝ)))
    (v : Fin n → ℤ) :
    ‖eisTerm Q s v‖ ≤ c ^ (-s.re) * majorant s.re v := by
  unfold eisTerm
  split
  next hv =>
    obtain ⟨j, hj, hj'⟩ := Finset.gcd_ne_zero_iff.mp (ne_zero_of_eq_one hv)
    have ht : 0 < height v := lt_of_lt_of_le (Nat.pos_of_ne_zero hj')
      (Finset.le_sup (f := fun i => (v i).natAbs) hj)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup univ ⟨j, hj⟩ (fun k => (v k).natAbs)
    have hlow : c * (height v : ℝ) ^ 2 ≤ Q (fun j => (v j : ℝ)) := by
      rw [height, hi, Nat.cast_natAbs, Int.cast_abs, sq_abs]
      exact hQ v i
    have hp : 0 < c * (height v : ℝ) ^ 2 := by positivity
    rw [norm_div, Complex.norm_two, Complex.norm_cpow_eq_rpow_re_of_pos (hp.trans_le hlow),
      Complex.neg_re]
    calc
      _ ≤ (c * (height v : ℝ) ^ 2) ^ (-s.re) / 2 :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hp hlow (by linarith)) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hc.le (sq_nonneg _), majorant, ← mul_div_assoc,
          ← Real.rpow_natCast_mul (Nat.cast_nonneg (height v)) 2]
        norm_num
  next =>
    rw [norm_zero]
    exact mul_nonneg (by positivity) (majorant_nonneg _ _)

private lemma denom_pos (hs : (n : ℝ) < 2 * σ) :
    0 < 1 - (2 : ℝ) ^ ((n : ℝ) - 2 * σ) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs))

private lemma shell_bound (hs : (n : ℝ) < 2 * σ) (hR : 0 < R) :
    (∑ v ∈ cube n (2 * R) \ cube n R, majorant σ v) ≤
      (4 : ℝ) ^ n / 2 * (R : ℝ) ^ ((n : ℝ) - 2 * σ) := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hσ : 0 < σ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcard : (cube n (2 * R) \ cube n R).card ≤ (4 * R) ^ n := by
    refine (card_le_card sdiff_subset).trans ?_
    rw [cube, Fintype.card_piFinset_const, Int.card_Ioo]
    exact Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ ∑ _v ∈ cube n (2 * R) \ cube n R, (R : ℝ) ^ (2 * (-σ)) / 2 := by
      refine sum_le_sum fun v hv => ?_
      have hv' : R ≤ height v := le_of_not_gt fun h =>
        (mem_sdiff.mp hv).2 ((mem_cube hR v).mpr h)
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr (by exact_mod_cast hv') (by linarith)) (by norm_num)
    _ ≤ (4 * (R : ℝ)) ^ n * ((R : ℝ) ^ (2 * (-σ)) / 2) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by
      rw [mul_pow, show (n : ℝ) - 2 * σ = n + 2 * (-σ) by ring,
        Real.rpow_add hr, Real.rpow_natCast]
      ring

-- 将下一层的误差预算与当前层的估计相加，恰好得到本层的误差预算。
private lemma double_step (hs : (n : ℝ) < 2 * σ) (hR : 0 < R) :
    (∑ v ∈ cube n (2 * R), majorant σ v) + tailBound n σ (2 * R) ≤
      (∑ v ∈ cube n R, majorant σ v) + tailBound n σ R := by
  have hsub : cube n R ⊆ cube n (2 * R) := by
    intro v hv
    rw [mem_cube (by omega : 0 < 2 * R)]
    exact lt_of_lt_of_le ((mem_cube hR v).mp hv) (by omega)
  have heq : (4 : ℝ) ^ n / 2 * (R : ℝ) ^ ((n : ℝ) - 2 * σ) +
      tailBound n σ (2 * R) = tailBound n σ R := by
    unfold tailBound
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (Nat.cast_nonneg R)]
    have hd := denom_pos hs
    field_simp
    ring
  rw [← sum_sdiff hsub]
  linarith only [shell_bound hs hR, heq]

private lemma majorant_tail (hs : (n : ℝ) < 2 * σ) (hR : 0 < R) :
    Summable (majorant σ : (Fin n → ℤ) → ℝ) ∧
    (∑' v : {v // v ∉ cube n R}, majorant σ v.val) ≤ tailBound n σ R := by
  have hdyadic (k : ℕ) :
      (∑ v ∈ cube n (2 ^ k * R), majorant σ v) + tailBound n σ (2 ^ k * R) ≤
        (∑ v ∈ cube n R, majorant σ v) + tailBound n σ R := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (double_step hs (by positivity)).trans ih
  have hfin (t : Finset (Fin n → ℤ)) :
      ∑ v ∈ t, majorant σ v ≤ (∑ v ∈ cube n R, majorant σ v) + tailBound n σ R := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t.sup height) (by decide : 1 < (2 : ℕ))
    have hsub : t ⊆ cube n (2 ^ k * R) := by
      intro v hv
      rw [mem_cube (by positivity : 0 < 2 ^ k * R)]
      exact lt_of_le_of_lt (le_sup hv)
        (hk.trans_le (Nat.le_mul_of_pos_right _ hR))
    have hpos : 0 ≤ tailBound n σ (2 ^ k * R) := by
      unfold tailBound
      exact div_nonneg (by positivity) (denom_pos hs).le
    exact (sum_mono_set_of_nonneg (majorant_nonneg σ) hsub).trans
      ((le_add_of_nonneg_right hpos).trans (hdyadic k))
  have hsum := summable_of_sum_le (majorant_nonneg σ) hfin
  refine ⟨hsum, ?_⟩
  have htot := hsum.tsum_le_of_sum_le hfin
  rw [← hsum.sum_add_tsum_subtype_compl (cube n R)] at htot
  exact le_of_add_le_add_left htot

-- 级数本身和逐项积分后的级数共用这个估计。
private lemma truncate {ι : Type} {b : ι → ℝ} {f : ι → ℂ} {A B : ℝ} {t : Finset ι}
    (hA : 0 ≤ A) (hb : Summable b) (ht : (∑' i : {i // i ∉ t}, b i.val) ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ A * b i) :
    Summable (fun i => ‖f i‖) ∧ ‖(∑' i, f i) - ∑ i ∈ t, f i‖ ≤ A * B := by
  have hs : Summable (fun i => ‖f i‖) :=
    (hb.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hf
  refine ⟨hs, ?_⟩
  rw [← hs.of_norm.sum_add_tsum_subtype_compl t, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hs.subtype _)).trans ?_
  calc
    _ ≤ ∑' i : {i // i ∉ t}, A * b i.val :=
      (hs.subtype _).tsum_le_tsum (fun i => hf i.val) ((hb.mul_left A).subtype _)
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left ht hA

end OMA.EisensteinEstimate

open OMA.EisensteinEstimate

theorem OMA.solution : type_of% @OMA.S_mo_108383.main := by
  intro n s R hs hR
  have hσ : 0 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hb, ht⟩ := majorant_tail hs hR
  constructor
  · intro Q c hc hQ
    exact truncate (by positivity) hb ht (term_bound hσ hc hQ)
  intro X m μ Q c w hmeas hc hQ hw hD
  let D (x : X) := ‖w x‖ * c x ^ (-s.re)
  let F (v : Fin n → ℤ) (x : X) := w x * eisTerm (Q x) s v
  have hbound (v : Fin n → ℤ) (x : X) : ‖F v x‖ ≤ D x * majorant s.re v := by
    unfold F D
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (term_bound hσ (hc x) (hQ x) v) (norm_nonneg _)
  have hterm (v : Fin n → ℤ) : Measurable fun x => eisTerm (Q x) s v := by
    unfold eisTerm
    split
    · exact ((Complex.measurable_ofReal.comp (hmeas v)).pow_const (-s)).div_const _
    · exact measurable_const
  have hF (v : Fin n → ℤ) : AEStronglyMeasurable (F v) μ :=
    hw.mul (hterm v).aestronglyMeasurable
  have hlim (x : X) : HasSum (fun v => F v x) (w x * ∑' v, eisTerm (Q x) s v) := by
    have hx := (hb.mul_left (c x ^ (-s.re))).of_norm_bounded (term_bound hσ (hc x) (hQ x))
    exact hx.hasSum.mul_left (w x)
  have hdom : Integrable (fun x => ∑' v : Fin n → ℤ, D x * majorant s.re v) μ := by
    simp_rw [tsum_mul_left]
    exact hD.mul_const _
  have hint : Integrable (fun x => w x * ∑' v, eisTerm (Q x) s v) μ := by
    refine hdom.mono' (hw.mul (Measurable.tsum hterm).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [← (hlim x).tsum_eq]
    have hsx := (hlim x).summable.norm
    exact (norm_tsum_le_tsum_norm hsx).trans
      (hsx.tsum_le_tsum (fun v => hbound v x) (hb.mul_left (D x)))
  have hsum : HasSum (fun v => ∫ x, F v x ∂μ)
      (∫ x, w x * ∑' v, eisTerm (Q x) s v ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun v x => D x * majorant s.re v) hF
      (fun v => Filter.Eventually.of_forall (hbound v))
      (Filter.Eventually.of_forall fun x => hb.mul_left (D x)) hdom
      (Filter.Eventually.of_forall hlim)
  refine ⟨hint, hsum, ?_⟩
  have hi (v : Fin n → ℤ) :
      ‖∫ x, F v x ∂μ‖ ≤ (∫ x, D x ∂μ) * majorant s.re v := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hD.mul_const _) (Filter.Eventually.of_forall (hbound v))
  have hnonneg : 0 ≤ ∫ x, D x ∂μ := by
    apply integral_nonneg
    intro x
    unfold D
    have := hc x
    positivity
  have htail := (truncate hnonneg hb ht hi).2
  rw [hsum.tsum_eq] at htail
  exact htail
