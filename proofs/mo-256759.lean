import OMAStatements.S_mo_256759
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_256759

lemma ht : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

lemma bil {d : ℕ} {a b w : E d → E d} (ha : MemLp a 4 volume) (hb : MemLp b 4 volume)
    (hw : MemLp (fderiv ℝ w) 2 volume) :
    Integrable (fun x => inner ℝ (a x) (fderiv ℝ w x (b x))) volume ∧
      |∫ x, inner ℝ (a x) (fderiv ℝ w x (b x))| ≤ norm4 a * norm4 b * gradNorm w := by
  haveI := ht
  have hm : AEStronglyMeasurable (fun x => inner ℝ (a x) (fderiv ℝ w x (b x))) volume :=
    ha.1.inner (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hw.1.prodMk hb.1))
  have hab : MemLp (fun x => ‖a x‖ * ‖b x‖) 2 volume := hb.norm.mul' ha.norm
  have h1 : eLpNorm (fun x => ‖a x‖ * ‖b x‖) 2 volume ≤ eLpNorm a 4 volume * eLpNorm b 4 volume := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hb.norm.1 ha.norm.1
    rw [eLpNorm_norm, eLpNorm_norm] at this
    exact this
  have h2 : eLpNorm (fun x => (‖a x‖ * ‖b x‖) * ‖fderiv ℝ w x‖) 1 volume ≤
      eLpNorm (fun x => ‖a x‖ * ‖b x‖) 2 volume * eLpNorm (fderiv ℝ w) 2 volume := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hw.norm.1 hab.1
    rw [eLpNorm_norm] at this
    exact this
  have h3 : eLpNorm (fun x => inner ℝ (a x) (fderiv ℝ w x (b x))) 1 volume ≤
      eLpNorm (fun x => (‖a x‖ * ‖b x‖) * ‖fderiv ℝ w x‖) 1 volume := by
    refine eLpNorm_mono_real fun x => ?_
    calc ‖inner ℝ (a x) (fderiv ℝ w x (b x))‖ ≤ ‖a x‖ * ‖fderiv ℝ w x (b x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖a x‖ * (‖fderiv ℝ w x‖ * ‖b x‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  have h4 : eLpNorm (fun x => inner ℝ (a x) (fderiv ℝ w x (b x))) 1 volume ≤
      eLpNorm a 4 volume * eLpNorm b 4 volume * eLpNorm (fderiv ℝ w) 2 volume :=
    h3.trans (h2.trans (by gcongr))
  have hfin : eLpNorm a 4 volume * eLpNorm b 4 volume * eLpNorm (fderiv ℝ w) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ha.2.ne hb.2.ne) hw.2.ne
  have hi : Integrable (fun x => inner ℝ (a x) (fderiv ℝ w x (b x))) volume :=
    memLp_one_iff_integrable.1 ⟨hm, h4.trans_lt hfin.lt_top⟩
  refine ⟨hi, ?_⟩
  have h5 := ENNReal.toReal_mono hfin h4
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hm] at h5
  exact (norm_integral_le_integral_norm _).trans h5

lemma norm4_eq {d : ℕ} {a : E d → E d} (ha : MemLp a 4 volume) : norm4 a = ‖ha.toLp a‖ :=
  (Lp.norm_toLp a ha).symm

lemma lip {d : ℕ} {u v w : E d → E d} (hu : MemLp u 4 volume) (hv : MemLp v 4 volume)
    (hw : MemLp (fderiv ℝ w) 2 volume) :
    |F u w - F v w| ≤ (norm4 u + norm4 v) * norm4 (u - v) * gradNorm w := by
  have huv := hu.sub hv
  have e : F u w - F v w = -((∫ x, inner ℝ ((u - v) x) (fderiv ℝ w x (u x))) +
      ∫ x, inner ℝ (v x) (fderiv ℝ w x ((u - v) x))) := by
    rw [← integral_add (bil huv hu hw).1 (bil hv huv hw).1]
    unfold F
    rw [← neg_sub_neg, neg_neg, neg_neg, ← neg_sub,
      ← integral_sub (bil hu hu hw).1 (bil hv hv hw).1]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have h1 := (bil huv hu hw).2
  have h2 := (bil hv huv hw).2
  nlinarith

lemma ibp {d : ℕ} {Λ : Set (E d)} {u : E d → E d} (hu : IsTest Λ u) {φ : E d → ℝ}
    (hφ : ContDiff ℝ 1 φ) : ∫ x, fderiv ℝ φ x (u x) = 0 := by
  obtain ⟨hs, hc, -, hdiv⟩ := hu
  have hd : Differentiable ℝ u := hs.differentiable (by simp)
  have hu' : Continuous (fderiv ℝ u) := hs.continuous_fderiv (by simp)
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hci (i : Fin d) : HasCompactSupport (fun x => u x i) :=
    hc.comp_left (g := fun y : E d => y i) rfl
  have hdi (i : Fin d) (x v : E d) : fderiv ℝ (fun x => u x i) x v = (fderiv ℝ u x v) i := by
    have := ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt.comp x (hd x).hasFDerivAt)
    have h2 := this.fderiv
    exact congrArg (fun L => L v) h2
  have hui (i : Fin d) : Continuous (fun x => u x i) :=
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp hs.continuous
  have hdc (i : Fin d) : Continuous
      (fun x => fderiv ℝ (fun x => u x i) x (EuclideanSpace.single i 1)) := by
    simp_rw [hdi]
    exact (EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp
      (hu'.clm_apply continuous_const)
  have hpc (i : Fin d) : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))) :=
    hφ'.clm_apply continuous_const
  have i1 (i : Fin d) : Integrable (fun x => fderiv ℝ (fun x => u x i) x
      (EuclideanSpace.single i 1) * φ x) volume :=
    ((hdc i).mul hφ.continuous).integrable_of_hasCompactSupport
      (((hci i).fderiv_apply (𝕜 := ℝ) _).mul_right)
  have i2 (i : Fin d) : Integrable (fun x => u x i *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) volume :=
    ((hui i).mul (hpc i)).integrable_of_hasCompactSupport (hci i).mul_right
  have i3 (i : Fin d) : Integrable (fun x => u x i * φ x) volume :=
    ((hui i).mul hφ.continuous).integrable_of_hasCompactSupport (hci i).mul_right
  have key (i : Fin d) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i) (i3 i)
    (fun x _ => ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).differentiableAt.comp x (hd x)))
    (fun x _ => hφ.differentiable (by simp) x)
  have e (x : E d) : fderiv ℝ φ x (u x) =
      ∑ i, u x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have h : u x = ∑ i, u x i • EuclideanSpace.single i (1:ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    simp [map_sum]
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => i2 i), Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_neg_distrib, ← integral_finset_sum _ (fun i _ => i1 i)]
  simp_rw [← Finset.sum_mul, hdi]
  have : ∀ x, ∑ i, (fderiv ℝ u x (EuclideanSpace.single i 1)) i = 0 := hdiv
  simp [this]

lemma part1 {d : ℕ} {Λ : Set (E d)} {u w : E d → E d} (hu : IsTest Λ u) (hw : IsTest Λ w) :
    ∫ x, inner ℝ (fderiv ℝ u x (u x)) (w x) = F u w := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by exact_mod_cast le_top)
  have hw1 : ContDiff ℝ 1 w := hw.1.of_le (by exact_mod_cast le_top)
  have h := ibp hu (hu1.inner ℝ hw1)
  have e (x : E d) : fderiv ℝ (fun x => inner ℝ (u x) (w x)) x (u x) =
      inner ℝ (u x) (fderiv ℝ w x (u x)) + inner ℝ (fderiv ℝ u x (u x)) (w x) :=
    fderiv_inner_apply ℝ (hu1.differentiable (by simp) x) (hw1.differentiable (by simp) x) _
  simp_rw [e] at h
  have cu := hu1.continuous
  have cu' := hu1.continuous_fderiv (by simp)
  have cw' := hw1.continuous_fderiv (by simp)
  rw [integral_add] at h
  · unfold F; linarith
  · refine (cu.inner (cw'.clm_apply cu)).integrable_of_hasCompactSupport
      (hu.2.1.mono fun x hx => ?_)
    contrapose! hx
    simp_all
  · refine ((cu'.clm_apply cu).inner hw1.continuous).integrable_of_hasCompactSupport
      (hu.2.1.mono fun x hx => ?_)
    contrapose! hx
    simp_all

lemma F_smul {d : ℕ} (c : ℝ) (u w : E d → E d) : F (c • u) w = c ^ 2 * F u w := by
  unfold F
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.smul_apply, map_smul, inner_smul_left, inner_smul_right]
  simp
  ring

lemma test_smul {d : ℕ} {Λ : Set (E d)} (c : ℝ) {u : E d → E d} (hu : IsTest Λ u) :
    IsTest Λ (c • u) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨h1.const_smul c, h2.smul_left (f := fun _ => c), ?_, fun x => ?_⟩
  · exact (closure_mono (Function.support_const_smul_subset c u)).trans h3
  · have := h4 x
    unfold div at this ⊢
    rw [fderiv_const_smul (h1.differentiable (by simp) x)]
    simp [← Finset.mul_sum, this]

lemma retr_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ} (hR : 0 < R) (a b : V)
    (hb : ‖b‖ ≤ ‖a‖) :
    ‖(if ‖a‖ ≤ R then 1 else R / ‖a‖) • a - (if ‖b‖ ≤ R then 1 else R / ‖b‖) • b‖ ≤
      2 * ‖a - b‖ := by
  have h5 := norm_nonneg (a - b)
  by_cases ha : ‖a‖ ≤ R
  · rw [if_pos ha, if_pos (hb.trans ha), one_smul, one_smul]
    linarith
  rw [if_neg ha]
  push Not at ha
  have hp : 0 < ‖a‖ := hR.trans ha
  have hs : 0 < R / ‖a‖ := by positivity
  obtain ⟨t, hte, ht, h1, h2⟩ : ∃ t, t = (if ‖b‖ ≤ R then 1 else R / ‖b‖) ∧ t * ‖b‖ ≤ R ∧ t ≤ 1 ∧
      R / ‖a‖ ≤ t := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with h
    · exact ⟨by linarith, le_rfl, (div_le_one hp).2 ha.le⟩
    · push Not at h
      have hq : 0 < ‖b‖ := hR.trans h
      exact ⟨(div_mul_cancel₀ _ hq.ne').le, (div_le_one hq).2 h.le, by gcongr⟩
  rw [← hte]
  have e : (R / ‖a‖) • a - t • b = t • (a - b) - (t - R / ‖a‖) • a := by module
  have h3 := norm_sub_le (t • (a - b)) ((t - R / ‖a‖) • a)
  rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg (hs.le.trans h2),
    Real.norm_of_nonneg (sub_nonneg.2 h2), sub_mul, div_mul_cancel₀ _ hp.ne'] at h3
  have h4 := norm_sub_norm_le a b
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) h5]

lemma retr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ} (hR : 0 < R) (a b : V) :
    ‖(if ‖a‖ ≤ R then 1 else R / ‖a‖) • a‖ ≤ R ∧
    ‖(if ‖a‖ ≤ R then 1 else R / ‖a‖) • a - (if ‖b‖ ≤ R then 1 else R / ‖b‖) • b‖ ≤
      2 * ‖a - b‖ := by
  constructor
  · split_ifs with h
    · simpa using h
    · push Not at h
      have hp : 0 < ‖a‖ := hR.trans h
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  · rcases le_total ‖b‖ ‖a‖ with h | h
    · exact retr_aux hR a b h
    · rw [norm_sub_rev, norm_sub_rev a b]
      exact retr_aux hR b a h

end OMA_Helpers

open MeasureTheory OMA.S_mo_256759 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_256759.main := by
  intro d Λ
  refine ⟨fun u w hu hw => ⟨part1 hu hw, ?_⟩, fun u v w hu hv hw => ⟨(bil hu hu hw).1, lip hu hv hw⟩,
    ?_, ?_⟩
  · have h := part1 hu hu
    have e : ∫ x, inner ℝ (fderiv ℝ u x (u x)) (u x) = - F u u := by
      unfold F
      rw [neg_neg]
      exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
    linarith
  · intro N M hN h u w hu hw
    have key (c : ℝ) : c ^ 2 * |F u w| ≤ |c| * (N u * M w) := by
      have := h (c • u) ((0:ℝ) • u) w (test_smul c hu) (test_smul 0 hu) hw
      rw [F_smul, F_smul, zero_smul, sub_zero, hN] at this
      simpa [abs_mul, mul_assoc] using this
    by_contra hne
    have hp : 0 < |F u w| := abs_pos.2 hne
    generalize |F u w| = a at key hp
    generalize N u * M w = b at key
    have h1 := key 1
    simp only [one_pow, abs_one, one_mul] at h1
    have hpos : 0 < b := hp.trans_le h1
    have hc : 0 < 2 * b / a := by positivity
    have h2 := key (2 * b / a)
    rw [abs_of_pos hc] at h2
    have : (2 * b / a) ^ 2 * a = 2 * (2 * b / a * b) := by field_simp
    have h3 : 0 < 2 * b / a * b := by positivity
    linarith
  · intro R hR u v w hu hv hw
    haveI : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
    refine ⟨fun h => by simp [cut, h], ?_⟩
    have cu : MemLp (cut R u) 4 volume := hu.const_smul _
    have cv : MemLp (cut R v) 4 volume := hv.const_smul _
    have eu : norm4 (cut R u) ≤ R := by
      rw [norm4_eq cu]
      have := (retr hR (hu.toLp u) (hv.toLp v)).1
      rw [← norm4_eq hu] at this
      exact this
    have ev : norm4 (cut R v) ≤ R := by
      rw [norm4_eq cv]
      have := (retr hR (hv.toLp v) (hu.toLp u)).1
      rw [← norm4_eq hv] at this
      exact this
    have euv : norm4 (cut R u - cut R v) ≤ 2 * norm4 (u - v) := by
      rw [norm4_eq (cu.sub cv), norm4_eq (hu.sub hv)]
      have := (retr hR (hu.toLp u) (hv.toLp v)).2
      rw [← norm4_eq hu, ← norm4_eq hv] at this
      exact this
    refine (lip cu cv hw).trans ?_
    have g0 : 0 ≤ gradNorm w := ENNReal.toReal_nonneg
    have n0 : 0 ≤ norm4 (cut R u - cut R v) := ENNReal.toReal_nonneg
    calc _ ≤ (R + R) * (2 * norm4 (u - v)) * gradNorm w := by gcongr
      _ = _ := by ring
