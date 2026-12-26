import OMAStatements.S_mo_84687

open MeasureTheory OMA.S_mo_84687
open scoped Matrix

namespace OMA_Helpers

variable {m : ℕ}

abbrev D (p : UpperIdx m) := p.val.1 = p.val.2

lemma diagSum (f : UpperIdx m → ℝ) :
    (∑ p with D p, f p) = ∑ i : Fin m, f ⟨(i,i), le_rfl⟩ := by
  symm
  apply Finset.sum_bij (fun i _ => (⟨(i,i), le_rfl⟩ : UpperIdx m))
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · simp
  · rintro ⟨⟨i,j⟩,h⟩ hp
    simp [D] at hp
    subst j
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intros; rfl

lemma twice (f : Fin m → Fin m → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * (∑ p : UpperIdx m, f p.val.1 p.val.2) =
    (∑ i, ∑ j, f i j) + ∑ i, f i i := by
  have h : (∑ p : UpperIdx m, f p.val.1 p.val.2) =
      ∑ i, ∑ j, if i ≤ j then f i j else 0 := by
    rw [← Fintype.sum_prod_type (fun p : Fin m × Fin m =>
      if p.1 ≤ p.2 then f p.1 p.2 else 0), ← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun p : Fin m × Fin m => p.1 ≤ p.2)
      (Finset.univ.filter fun p => p.1 ≤ p.2) (by simp) (fun p => f p.1 p.2)).symm
  rw [h, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  conv_rhs =>
    rhs
    rw [← Finset.sum_ite_eq_of_mem (s := Finset.univ) i (fun j => f i j) (Finset.mem_univ i)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h.le, h.not_ge, h.ne]
  · subst j; simp
  · simp [h.le, h.not_ge, h.ne', hf j i]

noncomputable def b (p : UpperIdx m) : ℝ := if D p then 1/2 else 1

lemma base (a : UpperIdx m → ℝ) :
    weight 0 a = ∏ p, Real.exp (-b p * a p ^ 2) := by
  have hs (i j : Fin m) : toSymm a i j = toSymm a j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [toSymm, h.le, h.not_ge]
    · subst j; rfl
    · simp [toSymm, h.le, h.not_ge]
  have h := twice (fun i j => toSymm a i j * toSymm a j i) (fun i j => mul_comm _ _)
  have he (p : UpperIdx m) :
      toSymm a p.val.1 p.val.2 * toSymm a p.val.2 p.val.1 = a p ^ 2 := by
    rw [hs p.val.2 p.val.1]; simp [toSymm, p.property, sq]
  simp_rw [he] at h
  have hd : (∑ p with D p, a p ^ 2) = ∑ i, toSymm a i i * toSymm a i i := by
    rw [diagSum]; simp [toSymm, sq]
  rw [← hd, Finset.sum_filter] at h
  rw [← Real.exp_sum]
  simp only [weight, zero_mul, sub_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  congr 1
  have e (p : UpperIdx m) : -b p * a p ^ 2 =
      -(a p ^ 2) + (1/2) * (if D p then a p ^ 2 else 0) := by
    unfold b; split <;> ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  linarith

lemma normZ (m : ℕ) : Z m 0 = (2 * Real.pi) ^ ((m : ℝ) / 2) *
    Real.pi ^ ((m * (m - 1) : ℕ) / 4 : ℝ) := by
  have hd : ((Finset.univ.filter (@D m)).card : ℝ) = m := by
    simpa using diagSum (m := m) (fun _ => 1)
  have hc := twice (m := m) (fun _ _ => 1) (by intros; rfl)
  simp at hc
  have ho : ((Finset.univ.filter (fun p : UpperIdx m => ¬D p)).card : ℝ) =
      ((m * (m - 1) : ℕ) : ℝ) / 2 := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (@D m))
    rw [Nat.cast_add, Finset.card_univ] at hh
    rw [Nat.mul_sub, mul_one, Nat.cast_sub (by nlinarith : m ≤ m*m), Nat.cast_mul]
    linarith
  unfold Z
  simp_rw [base]
  rw [integral_fintype_prod_volume_eq_prod (f := fun p (t : ℝ) => Real.exp (-b p * t ^ 2))]
  have e (p : UpperIdx m) : Real.sqrt (Real.pi / b p) =
      if D p then Real.sqrt (2 * Real.pi) else Real.sqrt Real.pi := by
    unfold b; split <;> congr 1 <;> ring
  simp_rw [integral_gaussian, e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast Real.pi_pos.le, hd, ho]
  ring_nf

noncomputable def u (c : ℝ) (p : UpperIdx m) : ℝ := if D p then c else 0

noncomputable def T (m : ℕ) (c : ℝ) : Matrix (UpperIdx m) (UpperIdx m) ℝ :=
  1 + Matrix.replicateCol Unit (u c) * Matrix.replicateRow Unit (u 1)

lemma dot (a : UpperIdx m → ℝ) :
    u 1 ⬝ᵥ a = (toSymm a).trace := by
  simp only [dotProduct, u, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, diagSum]
  simp [Matrix.trace, toSymm]

lemma shift (c : ℝ) (a : UpperIdx m → ℝ) :
    toSymm ((T m c).toLin' a) =
      toSymm a + (c * (toSymm a).trace) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have e (p : UpperIdx m) : (T m c).toLin' a p = a p + u c p * (toSymm a).trace := by
    rw [← dot, Matrix.toLin'_apply, T, Matrix.add_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, toSymm]
  split <;> rw [e] <;> simp [u, D, eq_comm]

lemma density (x c : ℝ) (hc : 2*c + m*c^2 = 2*x) (a : UpperIdx m → ℝ) :
    weight x a = weight 0 ((T m c).toLin' a) := by
  simp only [weight, shift, zero_mul, sub_zero, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  congr 1
  linear_combination ((toSymm a).trace ^ 2 / 2) * hc

lemma ratio (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Z m x = (Real.sqrt (1 + 2 * m * x))⁻¹ * Z m 0 := by
  let s := Real.sqrt (1 + 2 * m * x)
  have hs : 0 < s := by unfold s; positivity
  have sqs : s^2 = 1 + 2 * m * x := Real.sq_sqrt (by positivity)
  let c := 2*x/(s+1)
  have h : 1 + m*c = s := by
    unfold c
    field_simp
    linarith
  have hc : 2*c + m*c^2 = 2*x := by
    calc
      _ = c * (s+1) := by rw [← h]; ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hd : (T m c).det = s := by
    rw [T, Matrix.det_one_add_replicateCol_mul_replicateRow, dot]
    simpa [Matrix.trace, toSymm, u, D] using h
  have hm : Measurable (@weight m 0) := by
    simp_rw [funext (@base m)]
    fun_prop
  unfold Z
  simp_rw [density x c hc]
  rw [← integral_map (φ := (T m c).toLin') (by fun_prop) hm.aestronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (hd ▸ hs.ne' : (T m c).det ≠ 0),
    integral_smul_measure, hd, abs_of_pos (inv_pos.mpr hs), ENNReal.toReal_ofReal (by positivity)]
  rfl

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_84687.main := by
  intro m x y hx
  have h0 : 0 < Z m 0 := by rw [normZ]; positivity
  have hp : 0 < Z m x := by rw [ratio m x hx]; positivity
  refine ⟨hp, normZ m, ?_, ?_⟩
  · rw [ratio m x hx, mul_div_cancel_right₀ _ h0.ne']
  unfold Fm expDet
  rw [← mul_assoc, div_eq_mul_inv, mul_right_comm (Z m x), mul_inv_cancel₀ hp.ne', one_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  rw [mul_assoc, weight, weight, ← Real.exp_add]
  simp only [zero_mul, sub_zero]
  ring_nf
