import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R2

/-!
# Determinant covers and the obstruction under CH

The reduction maps bounded pairs in the ring to their slopes. The determinant
bounds the distance between slopes once both denominators have absolute value
at least one. The Hausdorff covering criterion is proved in `covering_bound`.

The continuum hypothesis is an explicit premise of `obstruction_under_CH`.
Under that premise a ring of dimension strictly below one can have every real
as a ratio of two of its elements. This also refutes the determinant bound
under the same premise.
-/

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R2_H2_R1

open scoped ENNReal NNReal
open Set MeasureTheory

/-- A multiscale covering problem in the ring. Each cluster has small
pairwise determinants, with no restriction on its radial extent. -/
def H1 : Prop :=
  ∀ (R : Subring ℝ) (n : ℕ) (s : ℝ≥0), dimH (R : Set ℝ) < s →
    ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ (U : ℕ → Set (ℝ × ℝ)) (r : ℕ → ℝ≥0∞),
      {p : ℝ × ℝ | p.1 ∈ R ∧ p.2 ∈ R ∧ |p.1| ≤ (n : ℝ) ∧ 1 ≤ |p.2| ∧ |p.2| ≤ (n : ℝ)} ⊆
        ⋃ i, U i ∧
      (∀ i, r i ≤ δ) ∧
      (∑' i, (r i) ^ (s : ℝ)) ≤ 1 ∧
      ∀ i, ∀ p ∈ U i, ∀ q ∈ U i,
        ENNReal.ofReal |p.1 * q.2 - p.2 * q.1| ≤ r i

/-- Uniformly bounded covering costs at every mesh give a dimension bound. -/
def H2 : Prop :=
  ∀ (A : Set ℝ) (s : ℝ≥0),
    (∀ δ : ℝ≥0∞, 0 < δ →
      ∃ (V : ℕ → Set ℝ) (r : ℕ → ℝ≥0∞),
        A ⊆ ⋃ i, V i ∧ (∀ i, r i ≤ δ) ∧
        (∑' i, (r i) ^ (s : ℝ)) ≤ 1 ∧
        ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, edist x y ≤ r i) →
    dimH A ≤ s

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_ii_R2.H2 := by
  intro hc hd R
  refine ⟨Subfield.closure (R : Set ℝ), Subfield.subset_closure, ?_⟩
  let slope : ℝ × ℝ → ℝ := fun p => p.1 / p.2
  let boxPairs (R : Subring ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ R ∧ p.2 ∈ R ∧ |p.1| ≤ (n : ℝ) ∧ 1 ≤ |p.2| ∧ |p.2| ≤ (n : ℝ)}
  have cover : (Subfield.closure (R : Set ℝ) : Set ℝ) ⊆
      ⋃ n : ℕ, slope '' boxPairs R n := by
    intro x hx
    rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    by_cases hb0 : b = 0
    · subst b
      exact mem_iUnion.mpr ⟨1, (0, 1), by simp [boxPairs], by simp [slope]⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |b|)
    have hk' := (div_lt_iff₀ (abs_pos.mpr hb0)).mp hk
    have kp : 0 < (k : ℝ) := lt_trans (by positivity) hk
    obtain ⟨n, hn⟩ := exists_nat_gt (max |(k : ℝ) * a| |(k : ℝ) * b|)
    refine mem_iUnion.mpr ⟨n, ((k : ℝ) * a, (k : ℝ) * b),
      ⟨R.mul_mem (natCast_mem R k) ha, R.mul_mem (natCast_mem R k) hb,
        (le_max_left _ _).trans hn.le, ?_, (le_max_right _ _).trans hn.le⟩, ?_⟩
    · simpa [abs_mul, abs_of_pos kp] using hk'.le
    · exact mul_div_mul_left a b kp.ne'
  refine (dimH_mono cover).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun n => dimH_le fun d htop => le_of_not_gt fun hlt => ?_
  obtain ⟨s, hs, hsd⟩ := exists_between hlt
  have sf : s ≠ ∞ := (hsd.trans ENNReal.coe_lt_top).ne
  rw [← ENNReal.coe_toNNReal sf] at hs hsd
  apply hsd.not_ge
  refine (le_dimH_of_hausdorffMeasure_eq_top htop).trans (hd _ _ ?_)
  intro δ hδ
  obtain ⟨U, r, hu, hr, cost, det⟩ := hc R n _ hs δ hδ
  refine ⟨fun i => slope '' (U i ∩ boxPairs R n), r, ?_, hr, cost, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu hp)
    exact mem_iUnion.mpr ⟨i, p, ⟨hi, hp⟩, rfl⟩
  · rintro i _ ⟨p, ⟨hp, bp⟩, rfl⟩ _ ⟨q, ⟨hq, bq⟩, rfl⟩
    have lp : 1 ≤ |p.2| := bp.2.2.2.1
    have lq : 1 ≤ |q.2| := bq.2.2.2.1
    have np := abs_pos.mp (zero_lt_one.trans_le lp)
    have nq := abs_pos.mp (zero_lt_one.trans_le lq)
    change edist (p.1 / p.2) (q.1 / q.2) ≤ r i
    rw [edist_dist, Real.dist_eq, div_sub_div _ _ np nq, abs_div, abs_mul]
    exact (ENNReal.ofReal_le_ofReal (div_le_self (abs_nonneg _)
      (one_le_mul_of_one_le_of_one_le lp lq))).trans (det i p hp q hq)

/-- The general covering step follows from the defining infimum for Hausdorff measure. -/
lemma covering_bound : H2 := by
  intro A s h
  apply dimH_le_of_hausdorffMeasure_ne_top
  suffices μH[(s : ℝ)] A ≤ 1 from (this.trans_lt ENNReal.one_lt_top).ne
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨V, r, hv, hr, hc, hd⟩ := h δ hδ
  have he (i : ℕ) : Metric.ediam (V i) ≤ r i := Metric.ediam_le (hd i)
  exact iInf₂_le_of_le V hv <| iInf_le_of_le (fun i => (he i).trans (hr i)) <|
    (ENNReal.tsum_le_tsum fun i => iSup_le fun _ =>
      ENNReal.rpow_le_rpow (he i) s.coe_nonneg).trans hc

/- Obstruction under the continuum hypothesis

A countable subring in a fixed intersection of dense open sets can be enlarged
inside that intersection to realize any one prescribed ratio. With countable
initial segments we can therefore realize every real ratio. -/

open scoped Cardinal
open Polynomial Filter

lemma thin_dense_opens (s : ℝ≥0) (hs : 0 < s) :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧
      ((⊥ : Subring ℝ) : Set ℝ) ⊆ ⋂ n, U n ∧ dimH (⋂ n, U n) ≤ s := by
  obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let r (n i : ℕ) : ℝ≥0∞ := min (n : ℝ≥0∞)⁻¹ ((w i) ^ (s : ℝ)⁻¹)
  let V (n i : ℕ) := Metric.eball (q i : ℝ) (r n i / 2)
  have hrat (n : ℕ) : range ((↑) : ℚ → ℝ) ⊆ ⋃ i, V n i := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨i, rfl⟩ := hq a
    refine mem_iUnion.mpr ⟨i, Metric.mem_eball_self (ENNReal.half_pos ?_)⟩
    exact (lt_min (ENNReal.inv_pos.mpr (by simp))
      (ENNReal.rpow_pos_of_nonneg (hw i) (inv_nonneg.mpr s.coe_nonneg))).ne'
  refine ⟨fun n => ⋃ i, V n i, fun n => isOpen_iUnion fun i => Metric.isOpen_eball,
    fun n => Rat.denseRange_cast.mono (hrat n), ?_, covering_bound _ _ ?_⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := Subring.mem_bot.mp hx
    exact mem_iInter.mpr fun n => hrat n ⟨z, by simp⟩
  · intro δ hδ
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine ⟨V n, r n, iInter_subset _ n, fun i => (min_le_left _ _).trans hn.le,
      ?_, ?_⟩
    · refine (ENNReal.tsum_le_tsum fun i => ?_).trans hsum.le
      exact (ENNReal.rpow_le_rpow (min_le_right _ _) s.coe_nonneg).trans_eq
        (ENNReal.rpow_inv_rpow (NNReal.coe_pos.mpr hs).ne' (w i))
    · intro i x hx y hy
      exact (Metric.edist_le_ediam_of_mem hx hy).trans <| Metric.ediam_eball_le.trans
        (ENNReal.mul_div_cancel (by norm_num) (by simp)).le

lemma dense_eval_preimage (p : ℝ[X]) (U : Set ℝ) (hd : Dense U) (h0 : p.eval 0 ∈ U) :
    Dense {t : ℝ | p.eval t ∈ U} := by
  rw [Metric.dense_iff]
  intro x r hr
  rw [Real.ball_eq_Ioo]
  let I := Ioo (x - r) (x + r)
  have hx : x ∈ I := ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  by_cases h : ∀ y ∈ I, p.eval y = p.eval x
  · have he : p = C (p.eval x) := p.eq_of_infinite_eval_eq _ <|
      (Ioo_infinite (lt_trans hx.1 hx.2)).mono fun y hy => by
        simp only [mem_ofPred_eq, eval_C, h y hy]
    have eq : p.eval x = p.eval 0 := by rw [he, eval_C, eval_C]
    exact ⟨x, hx, show p.eval x ∈ U from eq.symm ▸ h0⟩
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  have meet (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : p.eval a < p.eval b) :
      (I ∩ {t : ℝ | p.eval t ∈ U}).Nonempty := by
    obtain ⟨z, hz, hu⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hab)
    obtain ⟨t, ht, rfl⟩ := isPreconnected_Ioo.intermediate_value ha hb
      p.continuous.continuousOn (Ioo_subset_Icc_self hz)
    exact ⟨t, ht, hu⟩
  exact hne.lt_or_gt.elim (meet y x hy hx) (meet x y hx hy)

/-- Adjoin two multiples of one generic parameter. Evaluation at zero
sends every polynomial in the generated ring back to the old ring. -/
lemma extend_ring (U : ℕ → Set ℝ) (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n))
    (R : Subring ℝ) (x : ℝ) :
    ∃ S : Subring ℝ, R ≤ S ∧ (∃ b ∈ S, b ≠ 0 ∧ x * b ∈ S) ∧
      ((R : Set ℝ).Countable → (R : Set ℝ) ⊆ ⋂ n, U n →
        (S : Set ℝ).Countable ∧ (S : Set ℝ) ⊆ ⋂ n, U n) := by
  by_cases hg : (R : Set ℝ).Countable ∧ (R : Set ℝ) ⊆ ⋂ n, U n
  case neg =>
    exact ⟨⊤, le_top, ⟨1, by simp⟩, fun hc hu => (hg ⟨hc, hu⟩).elim⟩
  let A : Set ℝ[X] := C '' (R : Set ℝ) ∪ {X, C x * X}
  let P := Subring.closure A
  have hc : A.Countable := (hg.1.image C).union (by simp)
  have hp : (P : Set ℝ[X]).Countable := by
    have hle : P ≤ (Algebra.adjoin ℤ A).toSubring := Subring.closure_le.mpr
      (Algebra.subset_adjoin (R := ℤ))
    have h : (Algebra.adjoin ℤ A : Set ℝ[X]).Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp <| (Algebra.cardinalMk_adjoin_le ℤ A).trans
        (max_le (max_le Cardinal.mk_le_aleph0
          (Cardinal.le_aleph0_iff_set_countable.mpr hc)) le_rfl)
    exact h.mono hle
  have he : P ≤ R.comap (evalRingHom 0) := by
    refine Subring.closure_le.mpr ?_
    rintro p (⟨a, ha, rfl⟩ | hp')
    · simpa [Subring.mem_comap, coe_evalRingHom] using ha
    · rcases hp' with rfl | hp'
      · simp [coe_evalRingHom]
      · obtain rfl := mem_singleton_iff.mp hp'
        simp [coe_evalRingHom]
  let : Countable P := hp
  have hres : ∀ᶠ t in residual ℝ, ∀ p : P, ∀ n : ℕ, eval t p.val ∈ U n := by
    refine eventually_countable_forall.mpr fun p => eventually_countable_forall.mpr fun n => ?_
    exact residual_of_dense_open ((ho n).preimage p.val.continuous)
      (dense_eval_preimage p.val _ (hd n) (mem_iInter.mp (hg.2 (he p.property)) n))
  obtain ⟨b, hb, hgood⟩ := (dense_of_mem_residual hres).inter_open_nonempty
    ({0}ᶜ : Set ℝ) isOpen_compl_singleton ⟨1, one_ne_zero⟩
  refine ⟨P.map (evalRingHom b), ?_, ⟨b, ?_, hb, ?_⟩, fun _ _ => ⟨hp.image _, ?_⟩⟩
  · intro a ha
    exact Subring.mem_map.mpr ⟨C a, Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩),
      by simp [coe_evalRingHom]⟩
  · exact Subring.mem_map.mpr ⟨X, Subring.subset_closure (Or.inr (by simp)),
      by simp [coe_evalRingHom]⟩
  · exact Subring.mem_map.mpr ⟨C x * X, Subring.subset_closure (Or.inr (by simp)),
      by simp [coe_evalRingHom]⟩
  · intro a ha
    obtain ⟨p, hp', rfl⟩ := Subring.mem_map.mp ha
    exact mem_iInter.mpr (hgood ⟨p, hp'⟩)

lemma ring_of_enumeration {ι : Type} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (e : ι ≃ ℝ) (hc : ∀ i : ι, (Iio i).Countable)
    (U : ℕ → Set ℝ) (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n))
    (hb : ((⊥ : Subring ℝ) : Set ℝ) ⊆ ⋂ n, U n) :
    ∃ R : Subring ℝ, (R : Set ℝ) ⊆ ⋂ n, U n ∧ ∀ x : ℝ, ∃ b ∈ R, b ≠ 0 ∧ x * b ∈ R := by
  choose extend hle hratio hstay using extend_ring U ho hd
  let step (i : ι) (prev : ∀ j : ι, j < i → Subring ℝ) : Subring ℝ :=
    extend (⨆ j : Iio i, prev j j.property) (e i)
  let S : ι → Subring ℝ := wellFounded_lt.fix step
  have hstep (i : ι) : S i = extend (⨆ j : Iio i, S j) (e i) :=
    wellFounded_lt.fix_eq step i
  have hm : Monotone S := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    rw [hstep j]
    exact (le_iSup (fun k : Iio j => S k) ⟨i, hij⟩).trans (hle _ _)
  have good (i : ι) : (S i : Set ℝ).Countable ∧ (S i : Set ℝ) ⊆ ⋂ n, U n := by
    have wf : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
    induction i using wf.induction with
    | h i ih =>
      rw [hstep]
      suffices h : ((⨆ j : Iio i, S j : Subring ℝ) : Set ℝ).Countable ∧
          ((⨆ j : Iio i, S j : Subring ℝ) : Set ℝ) ⊆ ⋂ n, U n from
        hstay _ _ h.1 h.2
      cases isEmpty_or_nonempty (Iio i) with
      | inl h =>
        rw [iSup_of_empty]
        exact ⟨by rw [Subring.coe_bot]; exact countable_range _, hb⟩
      | inr h =>
        let : Countable (Iio i) := hc i
        have hm' : Monotone (fun j : Iio i => S j) := fun _ _ h => hm h
        rw [Subring.coe_iSup_of_directed hm'.directed_le]
        exact ⟨countable_iUnion fun j => (ih j j.property).1,
          iUnion_subset fun j => (ih j j.property).2⟩
  refine ⟨⨆ i, S i, ?_, ?_⟩
  · rw [Subring.coe_iSup_of_directed hm.directed_le]
    exact iUnion_subset fun i => (good i).2
  · intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    have hr : ∃ b ∈ S i, b ≠ 0 ∧ e i * b ∈ S i := by
      rw [hstep]
      exact hratio _ _
    obtain ⟨b, hmem, hn, hx⟩ := hr
    exact ⟨b, le_iSup S i hmem, hn, le_iSup S i hx⟩

/-- Under CH the parent claim fails even when the only possible field is the whole line. -/
theorem obstruction_under_CH (ch : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ¬ OMA.R_Erdos1154_erdos_1154_parts_ii_R2.H2 := by
  let ι : Type := (ℵ₁).ord.ToType
  have he : Cardinal.mk ι = Cardinal.mk ℝ :=
    (Cardinal.mk_ord_toType _).trans (ch.trans Cardinal.mk_real.symm)
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let : Nonempty ι := ⟨e.symm 0⟩
  have hc (i : ι) : (Iio i).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    have h := Cardinal.mk_Iio_lt i (by simp [ι])
    exact h.trans_eq (Cardinal.mk_ord_toType _)
  obtain ⟨s, hs, hs'⟩ := exists_between (zero_lt_one : (0 : ℝ≥0) < 1)
  obtain ⟨U, ho, hd, hb, hdim⟩ := thin_dense_opens s hs
  obtain ⟨R, hr, hratio⟩ := ring_of_enumeration e hc U ho hd hb
  intro h
  obtain ⟨F, hRF, hf⟩ := h R
  have hall : (F : Set ℝ) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨b, hmem, hn, hx⟩ := hratio x
    change x ∈ F
    simpa only [mul_div_cancel_right₀ x hn] using F.div_mem (hRF hx) (hRF hmem)
  rw [hall, Real.dimH_univ] at hf
  exact hs'.not_ge (ENNReal.coe_le_coe.mp (by
    rw [ENNReal.coe_one]
    exact hf.trans ((dimH_mono hr).trans hdim)))

/-- The obstruction is specifically in the determinant covering hypothesis. -/
theorem no_determinant_cover_under_CH (ch : (ℵ₁ : Cardinal.{0}) = 𝔠) : ¬ H1 :=
  fun h => obstruction_under_CH ch (main h covering_bound)

end OMA.R_Erdos1154_erdos_1154_parts_ii_R2_H2_R1
