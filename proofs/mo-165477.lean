import OMAStatements.S_mo_165477

noncomputable section
open OMA.S_mo_165477
open Finset MeasureTheory
open scoped Classical
namespace TVS
variable {n m : ℕ}
theorem mass_nn (q : Dist n) (x : Obs n m) : 0 ≤ mass q x :=
  prod_nonneg fun _ _ => q.property.1 _


/-- Separation from the target orthant gives a nonnegative prior. -/
theorem prior_sep {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (hc : Convex ℝ S)
    (hk : IsCompact S) (c : ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      ∃ v ∈ S, (∑ i, w i * c) ≤ ∑ i, w i * v i) :
    ∃ v ∈ S, ∀ i, c ≤ v i := by
  by_contra hn
  let d : ι → ℝ := fun _ => c
  obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed hc hk (convex_Ici d)
    isClosed_Ici (Set.disjoint_left.2 fun x hx h' => hn ⟨x, hx, h'⟩)
  let E : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  have dot (v : ι → ℝ) : f v = ∑ i, f (E i) * v i := by
    nth_rw 1 [pi_eq_sum_univ v]
    simp [E, mul_comm]
  obtain ⟨v, hv, hle⟩ := h (fun i => f (E i)) fun i => by
    by_contra! hi
    have := hb (d + ((b - f d) / f (E i)) • E i) fun j => le_add_of_nonneg_right
      (mul_nonneg (div_nonneg_of_nonpos (by linarith [hb d (le_refl d)]) hi.le)
        (ite_nonneg zero_le_one le_rfl))
    simp [div_mul_cancel₀ _ hi.ne] at this
  rw [← dot, ← dot] at hle
  linarith [ha v hv, hb d (le_refl d)]

theorem closed_win {X : Type} [Fintype X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (A : Set I) (hA : IsClosed A) (c : ℝ) :
    IsClosed {μ : X → ProbabilityMeasure I | c ≤ ∑ x, a x * ((μ x : Measure I).real A)} := by
  have hu (x : X) : UpperSemicontinuous fun μ : X → ProbabilityMeasure I => (μ x : Measure I).real A :=
    fun μ b hb => (Filter.eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ((continuous_apply x).tendsto μ) hA).trans_lt
        ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hb))).mono
      fun _ => ENNReal.toReal_lt_of_lt_ofReal
  exact (upperSemicontinuous_sum (a := univ) fun x _ =>
    (continuous_const_mul (a x)).comp_upperSemicontinuous (hu x)
      fun _ _ h => mul_le_mul_of_nonneg_left h (ha x)).isClosed_preimage c

theorem mass_sum (q : Dist n) (m : ℕ) : ∑ x : Obs n m, mass q x = 1 := by
  simpa [mass, q.property.2] using
    (Fintype.prod_sum (κ := fun _ : Fin m => Fin n) (fun _ a => q.val a)).symm

theorem tv_mem (p q : Dist n) : tv p q ∈ Set.Icc (0:ℝ) 1 := by
  unfold tv
  refine ⟨by positivity, ?_⟩
  have h : ∑ i, |p.val i - q.val i| ≤ ∑ i, (p.val i + q.val i) := by
    apply Finset.sum_le_sum
    intro i _
    exact abs_le.mpr ⟨by linarith [p.property.1 i], by linarith [q.property.1 i]⟩
  rw [sum_add_distrib, p.property.2, q.property.2] at h
  linarith

private def residual (q : Dist n) (x : Obs n m) (i : Fin n) : ℝ :=
  ∑ k, ((if x k = i then (1:ℝ) else 0) - q.val i)

private lemma one_draw (q : Dist n) (i : Fin n) (u : ℝ) :
    (∑ a, q.val a * (((if a = i then (1:ℝ) else 0) - q.val i) + u)^2) =
      u^2 + (q.val i - q.val i ^ 2) := by
  calc
    _ = ∑ a, (q.val a * (u - q.val i)^2 +
        (if a = i then q.val i * (1 + 2 * (u - q.val i)) else 0)) := by
      apply sum_congr rfl
      intro a _
      by_cases ha : a = i
      · subst a
        simp
        ring
      · simp only [if_neg ha]
        ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, q.property.2]
      simp
      ring

private lemma residual_second (q : Dist n) (i : Fin n) (m : ℕ) :
    (∑ x : Obs n m, mass q x * residual q x i ^ 2) =
      (m : ℝ) * (q.val i - q.val i ^ 2) := by
  induction m with
  | zero => simp [residual]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m+1) => Fin n).sum_comp, Fintype.sum_prod_type_right]
    trans ∑ x : Obs n m, (mass q x * residual q x i ^ 2 + mass q x * (q.val i - q.val i ^ 2))
    · refine sum_congr rfl fun x _ => ?_
      rw [← mul_add, ← one_draw q i, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [mass, residual, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      ring
    · rw [sum_add_distrib, ih, ← sum_mul, mass_sum, Nat.cast_succ]
      ring


private def frequencies (hm : 0 < m) (x : Obs n m) : Dist n :=
  ⟨fun i => (∑ k, if x k = i then (1:ℝ) else 0) / m, fun _ => by positivity, by
    rw [← sum_div, sum_comm]
    simp [hm.ne']⟩

private lemma tv_residual_bound (p q : Dist n) (hm : 0 < m) (x : Obs n m) :
    4 * (m:ℝ)^2 * |tv p (frequencies hm x) - tv p q|^2 ≤
      (n:ℝ) * ∑ i, residual q x i ^ 2 := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [abs_sub_comm]
  calc _ = ((m:ℝ) * |∑ i, (|p.val i - q.val i| - |p.val i - (frequencies hm x).val i|)|)^2 := by
        rw [tv, tv, ← sub_div, ← sum_sub_distrib, abs_div, abs_two]
        ring
    _ ≤ (∑ i, |residual q x i|)^2 := by
      refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (abs_sum_le_sum_abs _ _) m.cast_nonneg).trans ?_) 2
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hr : residual q x i = m * ((frequencies hm x).val i - q.val i) := by
        simp only [frequencies, residual, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [hr, abs_mul, Nat.abs_cast]
      have := abs_abs_sub_abs_le_abs_sub (p.val i - q.val i) (p.val i - (frequencies hm x).val i)
      exact mul_le_mul_of_nonneg_left (by simpa using this) m.cast_nonneg
    _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans_eq (by simp)

lemma hit_closed (p q : Dist n) (e : ℝ) : IsClosed (hit p q e) :=
  isClosed_le (by fun_prop) continuous_const

def atom (z : I) : ProbabilityMeasure I := ⟨Measure.dirac z, inferInstance⟩

lemma atom_real (z : I) (A : Set I) :
    (atom z : Measure I).real A = A.indicator (fun _ => (1:ℝ)) z := by
  change (Measure.dirac z).real A = _
  by_cases h : z ∈ A <;> simp [measureReal_def, Measure.dirac_apply, Set.indicator, h]

lemma blend (μ ν : ProbabilityMeasure I) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∃ ρ : ProbabilityMeasure I, ∀ A : Set I,
      (ρ : Measure I).real A = a * (μ : Measure I).real A + b * (ν : Measure I).real A :=
  ⟨⟨ENNReal.ofReal a • μ.1 + ENNReal.ofReal b • ν.1, ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩⟩,
    fun A => by
      rw [ProbabilityMeasure.coe_mk, measureReal_add_apply (by simp [ENNReal.mul_eq_top])
        (by simp [ENNReal.mul_eq_top])]
      simp [ha, hb]⟩

variable (p : Dist n) (e : ℝ) (s : Finset (Dist n))

def score (w : s → ℝ) (x : Obs n m) (z : I) : ℝ :=
  ∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1:ℝ)) z

lemma finite_score (w : s → ℝ) (x : Obs n m) :
    (Set.range (score p e s w x)).Finite := by
  refine (Set.finite_range (fun b : s → Bool =>
    ∑ q : s, (w q * mass q.val x) * (if b q then (1:ℝ) else 0))).subset ?_
  rintro _ ⟨z,rfl⟩
  refine ⟨fun q => decide (z ∈ hit p q.val e), ?_⟩
  simp [score, Set.indicator]

lemma avg_le (w : s → ℝ) (x : Obs n m) (μ : ProbabilityMeasure I) :
    (∑ q : s, (w q * mass q.val x) * (μ : Measure I).real (hit p q.val e)) ≤
      peak p e s w x := by
  let g := fun (q : s) (z : I) =>
    (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1:ℝ)) z
  have hi : ∀ q ∈ univ, Integrable (g q) (μ : Measure I) :=
    fun q _ => ((integrable_const _).indicator (hit_closed p q.val e).measurableSet).const_mul _
  have h : (∫ z, ∑ q, g q z ∂(μ : Measure I)) ≤
      ∫ _ : I, peak p e s w x ∂(μ : Measure I) :=
    integral_mono (integrable_finsetSum _ hi) (integrable_const _) fun z =>
      le_csSup (finite_score p e s w x).bddAbove (Set.mem_range_self z)
  rw [integral_finsetSum _ hi] at h
  simpa [g, integral_const_mul, integral_indicator_const, (hit_closed p _ e).measurableSet] using h


lemma necessary (h : sufficient p e m) : passes p e m := fun t w hw => by
  obtain ⟨μ,hμ⟩ := h
  refine le_trans (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hμ q) (hw q)) ?_
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_le_sum fun x _ => avg_le p e t w x (μ x)

def perf (μ : Obs n m → ProbabilityMeasure I) (q : s) :=
  ∑ x, mass q.val x * (μ x : Measure I).real (hit p q.val e)

def purePerf (f : Obs n m → I) := perf p e s (fun x => atom (f x))

lemma finite_perf : (Set.range (purePerf (m := m) p e s)).Finite := by
  refine (Set.finite_range (fun b : Obs n m → s → Bool => fun q : s =>
    ∑ x, mass q.val x * (if b x q then (1:ℝ) else 0))).subset ?_
  rintro _ ⟨f,rfl⟩
  refine ⟨fun x q => decide (f x ∈ hit p q.val e), ?_⟩
  funext q
  simp only [purePerf, perf, atom_real, Set.indicator, decide_eq_true_eq]

lemma perf_convex : Convex ℝ (Set.range (perf (m := m) p e s)) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb hab
  choose ρ hρ using fun x => blend (μ x) (ν x) a b ha hb hab
  refine ⟨ρ, ?_⟩
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perf, hρ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma finite_game (h : passes p e m) :
    ∃ μ : Obs n m → ProbabilityMeasure I, ∀ q : s, (2:ℝ)/3 ≤ perf p e s μ q := by
  obtain ⟨v, hv, hw⟩ := prior_sep _ (convex_convexHull ℝ _)
      ((finite_perf (m := m) p e s).isCompact_convexHull ℝ) (2/3) fun w hw => by
    choose f hf using fun x =>
      Set.mem_range.1 ((Set.range_nonempty _).csSup_mem (finite_score p e s w x))
    refine ⟨purePerf p e s f, subset_convexHull ℝ _ ⟨f, rfl⟩, (h s w hw).trans ?_⟩
    simp only [purePerf, perf, atom_real, mul_sum, ← mul_assoc]
    rw [sum_comm (s := (univ : Finset s))]
    exact sum_le_sum fun x _ => (hf x).ge
  obtain ⟨μ, rfl⟩ := convexHull_min (by rintro _ ⟨f, rfl⟩; exact ⟨_, rfl⟩) (perf_convex p e s) hv
  exact ⟨μ, hw⟩

lemma enough (h : passes p e m) : sufficient p e m := by
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty
      (fun q => closed_win _ (mass_nn (m := m) q) _ (hit_closed p q e) (2/3)) fun t => by
    obtain ⟨μ,hμ⟩ := finite_game p e t h
    exact ⟨μ, Set.mem_iInter₂.2 fun q hq => hμ ⟨q,hq⟩⟩
  exact ⟨μ, Set.mem_iInter.1 hμ⟩

lemma extra (h : sufficient p e m) : sufficient p e (m+1) := by
  obtain ⟨μ,hμ⟩ := h
  refine ⟨fun x => μ fun i => x i.succ, fun q => (hμ q).trans_eq ?_⟩
  rw [← (Fin.consEquiv fun _ : Fin (m+1) => Fin n).sum_comp, Fintype.sum_prod_type_right]
  simp [mass, Fin.prod_univ_succ, ← sum_mul, q.property.2]

lemma upper (he : 0 < e) (hm : 0 < m) (hb : 3 * (n : ℝ) ≤ 4 * (m : ℝ) * e^2) :
    sufficient p e m := by
  refine ⟨fun x => atom ⟨_, tv_mem p (frequencies hm x)⟩, fun q => ?_⟩
  let good (x : Obs n m) : ℝ := if |tv p (frequencies hm x) - tv p q| ≤ e then 1 else 0
  have h : 4 * (m:ℝ)^2 * e^2 * (1 - ∑ x, mass q x * good x) ≤ (n:ℝ) * m := by
    calc
      _ = ∑ x : Obs n m, mass q x * (4 * (m:ℝ)^2 * e^2 * (1 - good x)) := by
        conv_lhs => rw [← mass_sum q m, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : Obs n m, mass q x * ((n:ℝ) * ∑ i, residual q x i ^ 2) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (mass_nn q x)
        unfold good
        split
        · rw [sub_self, mul_zero]
          positivity
        · rename_i hfail
          rw [sub_zero, mul_one]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (le_of_not_ge hfail) 2)
            (by positivity)).trans (tv_residual_bound p q hm x)
      _ = (n:ℝ) * ∑ i, (m:ℝ) * (q.val i - q.val i ^ 2) := by
        simp_rw [mul_left_comm (mass q (_ : Obs n m)) (n:ℝ)]
        rw [← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        simp_rw [residual_second]
      _ ≤ _ := by
        rw [← mul_sum, sum_sub_distrib, q.property.2]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (sub_le_self _ (by positivity))) (by positivity)
  have : (2:ℝ)/3 ≤ ∑ x, mass q x * good x :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hb m.cast_nonneg])
      (by positivity : (0:ℝ) < 4 * m^2 * e^2)
  simpa only [atom_real, Set.indicator, hit, Set.mem_ofPred_eq] using this


end TVS
open TVS

theorem OMA.solution : type_of% @OMA.S_mo_165477.main := by
  intro n p e he
  have hn : {k | passes p e k}.Nonempty := by
    obtain ⟨k,hk⟩ := exists_nat_gt (3 * n / (4 * e^2))
    refine ⟨k+1, necessary p e (upper p e he k.succ_pos ?_)⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    push_cast
    nlinarith [sq_nonneg e]
  exact ⟨fun m => ⟨necessary p e, enough p e⟩, fun m => upper p e he, fun m =>
    ⟨fun h => Nat.sInf_le (necessary p e h),
      fun h => Nat.le_induction (enough p e (Nat.sInf_mem hn)) (fun _ _ => extra p e) m h⟩⟩

end
