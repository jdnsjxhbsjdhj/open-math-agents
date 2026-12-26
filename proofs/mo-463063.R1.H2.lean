import OMAReductions.R_mo_463063_R1
import Mathlib

-- Credit: @longvvy

namespace OMA_mo_463063_R1_H2

open OMA.S_mo_463063
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

/-! ### Section 1: Spherical cone null-set reduction to Hausdorff measure -/

private noncomputable def hemiChart {n : ℕ} (ρ : ℝ) (p : Fin n × Fin 2) (sgn : Bool)
    (y : {q : Fin n × Fin 2 // q ≠ p} → ℝ) : Config n :=
  (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun q =>
    if h : q = p then (if sgn then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ∑ r, (y r) ^ 2)
    else y ⟨q, h⟩

private def hemiDom {n : ℕ} (ρ c : ℝ) (p : Fin n × Fin 2) :
    Set ({q : Fin n × Fin 2 // q ≠ p} → ℝ) :=
  {y | ∑ q, (y q) ^ 2 ≤ ρ ^ 2 - c ^ 2}

private lemma hemiChart_lip {n : ℕ} (hn : 0 < n) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (p : Fin n × Fin 2) (sgn : Bool) :
    ∃ K : NNReal, LipschitzOnWith K (hemiChart ρ p sgn) (hemiDom ρ c p) := by
  let ι' := {q : Fin n × Fin 2 // q ≠ p}
  let s_sgn : ℝ := if sgn then 1 else -1
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hs_abs : |s_sgn| = 1 := by cases sgn <;> norm_num [s_sgn]
  have hcard' : (Fintype.card ι' : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : Fintype.card ι' = Fintype.card (Fin n × Fin 2) - 1 :=
      Fintype.card_subtype_compl (fun q => q = p)
    have h2 : Fintype.card (Fin n × Fin 2) = 2 * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    rw [h1, h2, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; ring
  let K : NNReal := ⟨Real.sqrt (2 * (n : ℝ)) * (1 + (2 * (n : ℝ) * ρ) / c), by positivity⟩
  refine ⟨K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y₁ hy₁ y₂ hy₂
  change ∑ r : ι', (y₁ r) ^ 2 ≤ ρ ^ 2 - c ^ 2 at hy₁
  change ∑ r : ι', (y₂ r) ^ 2 ≤ ρ ^ 2 - c ^ 2 at hy₂
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ q : Fin n × Fin 2,
      |(hemiChart ρ p sgn y₁ - hemiChart ρ p sgn y₂) q| ≤
        (1 + (2 * (n : ℝ) * ρ) / c) * ‖y₁ - y₂‖ := by
    intro q
    change |(if h : q = p then s_sgn * Real.sqrt (ρ ^ 2 - ∑ r : ι', (y₁ r) ^ 2) else y₁ ⟨q, h⟩) -
      (if h : q = p then s_sgn * Real.sqrt (ρ ^ 2 - ∑ r : ι', (y₂ r) ^ 2) else y₂ ⟨q, h⟩)| ≤ _
    split_ifs with hqp
    · set a₁ := ρ ^ 2 - ∑ r : ι', (y₁ r) ^ 2
      set a₂ := ρ ^ 2 - ∑ r : ι', (y₂ r) ^ 2
      have ha₁ : c ^ 2 ≤ a₁ := by dsimp only [a₁]; linarith
      have ha₂ : c ^ 2 ≤ a₂ := by dsimp only [a₂]; linarith
      have hs₁ : c ≤ Real.sqrt a₁ := by
        rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_le_sqrt ha₁
      have hs₂ : c ≤ Real.sqrt a₂ := by
        rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_le_sqrt ha₂
      have hden : 0 < Real.sqrt a₁ + Real.sqrt a₂ := by linarith
      have hdiff : |Real.sqrt a₁ - Real.sqrt a₂| = |a₁ - a₂| / (Real.sqrt a₁ + Real.sqrt a₂) := by
        rw [eq_div_iff hden.ne', ← abs_of_pos hden, ← abs_mul]
        congr 1
        have hsq1 : Real.sqrt a₁ * Real.sqrt a₁ = a₁ := Real.mul_self_sqrt (by nlinarith)
        have hsq2 : Real.sqrt a₂ * Real.sqrt a₂ = a₂ := Real.mul_self_sqrt (by nlinarith)
        nlinarith
      have hbound_y : ∀ y : ι' → ℝ, ∑ r : ι', (y r) ^ 2 ≤ ρ ^ 2 - c ^ 2 → ∀ r : ι', |y r| ≤ ρ := by
        intro y hy r
        have hr : (y r) ^ 2 ≤ ∑ r' : ι', (y r') ^ 2 :=
          Finset.single_le_sum (fun r' _ => sq_nonneg (y r')) (Finset.mem_univ r)
        have hr2 : (y r) ^ 2 ≤ ρ ^ 2 := by nlinarith
        rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hr2
      have ha_diff : |a₁ - a₂| ≤ (2 * (n : ℝ)) * (2 * ρ) * ‖y₁ - y₂‖ := by
        have h1 : a₁ - a₂ = ∑ r : ι', ((y₂ r) ^ 2 - (y₁ r) ^ 2) := by
          simp only [a₁, a₂, Finset.sum_sub_distrib]; ring
        rw [h1]
        calc |∑ r : ι', ((y₂ r) ^ 2 - (y₁ r) ^ 2)|
            ≤ ∑ r : ι', |(y₂ r) ^ 2 - (y₁ r) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : ι', (2 * ρ) * ‖y₁ - y₂‖ := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hfac : (y₂ r) ^ 2 - (y₁ r) ^ 2 = (y₂ r - y₁ r) * (y₂ r + y₁ r) := by ring
              rw [hfac, abs_mul]
              have h1 : |y₂ r - y₁ r| ≤ ‖y₁ - y₂‖ := by
                rw [abs_sub_comm]; exact norm_le_pi_norm (y₁ - y₂) r
              have h2 : |y₂ r + y₁ r| ≤ 2 * ρ := by
                calc |y₂ r + y₁ r| ≤ |y₂ r| + |y₁ r| := abs_add_le _ _
                  _ ≤ ρ + ρ := add_le_add (hbound_y y₂ hy₂ r) (hbound_y y₁ hy₁ r)
                  _ = 2 * ρ := by ring
              nlinarith [abs_nonneg (y₂ r - y₁ r), norm_nonneg (y₁ - y₂)]
          _ = (Fintype.card ι' : ℝ) * ((2 * ρ) * ‖y₁ - y₂‖) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 * (n : ℝ)) * (2 * ρ) * ‖y₁ - y₂‖ := by
              rw [hcard', ← mul_assoc]
              have : 0 ≤ (2 * ρ) * ‖y₁ - y₂‖ := by positivity
              nlinarith
      calc |s_sgn * Real.sqrt a₁ - s_sgn * Real.sqrt a₂|
          = |s_sgn| * |Real.sqrt a₁ - Real.sqrt a₂| := by rw [← mul_sub, abs_mul]
        _ = |a₁ - a₂| / (Real.sqrt a₁ + Real.sqrt a₂) := by rw [hs_abs, one_mul, hdiff]
        _ ≤ |a₁ - a₂| / (2 * c) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ ≤ ((2 * (n : ℝ)) * (2 * ρ) * ‖y₁ - y₂‖) / (2 * c) :=
            div_le_div_of_nonneg_right ha_diff (by positivity)
        _ = ((2 * (n : ℝ) * ρ) / c) * ‖y₁ - y₂‖ := by ring
        _ ≤ (1 + (2 * (n : ℝ) * ρ) / c) * ‖y₁ - y₂‖ := by nlinarith [norm_nonneg (y₁ - y₂)]
    · have h1 : |y₁ ⟨q, hqp⟩ - y₂ ⟨q, hqp⟩| ≤ ‖y₁ - y₂‖ := norm_le_pi_norm (y₁ - y₂) ⟨q, hqp⟩
      have h2 : 0 ≤ (2 * (n : ℝ) * ρ) / c := by positivity
      nlinarith [norm_nonneg (y₁ - y₂)]
  have hnorm_sq : ‖hemiChart ρ p sgn y₁ - hemiChart ρ p sgn y₂‖ ^ 2 ≤ ((K : ℝ) * ‖y₁ - y₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc ∑ q : Fin n × Fin 2, ((hemiChart ρ p sgn y₁ - hemiChart ρ p sgn y₂) q) ^ 2
        ≤ ∑ _q : Fin n × Fin 2, ((1 + (2 * (n : ℝ) * ρ) / c) * ‖y₁ - y₂‖) ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [← sq_abs ((hemiChart ρ p sgn y₁ - hemiChart ρ p sgn y₂) q)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord q) 2
      _ = (2 * (n : ℝ)) * ((1 + (2 * (n : ℝ) * ρ) / c) * ‖y₁ - y₂‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = ((K : ℝ) * ‖y₁ - y₂‖) ^ 2 := by
          have hK : (K : ℝ) = Real.sqrt (2 * (n : ℝ)) * (1 + (2 * (n : ℝ) * ρ) / c) := rfl
          rw [hK, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2n_pos.le]
          ring
  have h0 : 0 ≤ (K : ℝ) * ‖y₁ - y₂‖ := mul_nonneg K.coe_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (hemiChart ρ p sgn y₁ - hemiChart ρ p sgn y₂)]

private lemma proj_null_of_cone_null {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (p : Fin n × Fin 2) (E₀ : Set (Config n))
    (hE₀ : E₀ ⊆ Metric.sphere (0 : Config n) ρ)
    (hC₀ : volume {w : Config n | ∃ s ∈ Ioo (1 : ℝ) 2, ∃ v ∈ E₀, s • v = w} = 0) :
    volume ((fun (v : Config n) (q : {q : Fin n × Fin 2 // q ≠ p}) => v q.1) '' E₀) = 0 := by
  let ι' := {q : Fin n × Fin 2 // q ≠ p}
  let π : Config n → (ι' → ℝ) := fun v q => v q.1
  let e_split : Config n ≃L[ℝ] ℝ × (ι' → ℝ) :=
    { toFun := fun w => (w p, fun q : ι' => w q.1)
      invFun := fun z => (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun q =>
        if h : q = p then z.1 else z.2 ⟨q, h⟩
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl
      left_inv := fun w => by ext q; dsimp; split_ifs with h <;> simp [h]
      right_inv := fun z => by
        ext
        · simp
        · rename_i q
          change (if h : q.1 = p then z.1 else z.2 ⟨q.1, h⟩) = z.2 q
          rw [dif_neg q.2]
      continuous_toFun :=
        (EuclideanSpace.proj p).continuous.prodMk
          (continuous_pi fun q => (EuclideanSpace.proj q.1).continuous)
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 2 => ℝ)).comp (continuous_pi fun q => ?_)
        split_ifs with h
        · exact continuous_fst
        · exact (continuous_apply _).comp continuous_snd }
  have hmp_split : MeasurePreserving (e_split : Config n → ℝ × (ι' → ℝ)) volume volume := by
    have mp1 := PiLp.volume_preserving_ofLp (ι := Fin n × Fin 2)
    have mp2 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin 2 => ℝ)
      (fun q => q = p)
    have mp3 : MeasurePreserving
        (fun z : ({q : Fin n × Fin 2 // q = p} → ℝ) × (ι' → ℝ) => (z.1 ⟨p, rfl⟩, z.2))
        volume volume :=
      (MeasureTheory.volume_preserving_funUnique {q : Fin n × Fin 2 // q = p} ℝ).prod
        (MeasurePreserving.id volume)
    have hvol_eq : @volume (({q : Fin n × Fin 2 // q = p} → ℝ) × ({q : Fin n × Fin 2 // ¬q = p} → ℝ))
        (@Measure.prod.measureSpace _ _
          (@MeasureSpace.pi _ (Subtype.fintype (fun q => q = p)) (fun _ => ℝ) _) MeasureSpace.pi) =
        volume := by
      change Measure.prod (@Measure.pi _ _ (Subtype.fintype (fun q => q = p)) _ _) _ =
        Measure.prod (@Measure.pi _ _ (Fintype.subtypeEq p) _ _) _
      congr 1; congr! 1
    rw [hvol_eq] at mp2
    exact (mp3.comp mp2).comp mp1
  let F : Config n → ℝ × (ι' → ℝ) := fun w => (‖w‖ / ρ, fun q : ι' => (ρ / ‖w‖) * w q.1)
  let F_self : Config n → Config n := e_split.symm ∘ F
  set C₀ : Set (Config n) := {w : Config n | ∃ s ∈ Ioo (1 : ℝ) 2, ∃ v ∈ E₀, s • v = w}
  have hC₀_ne : ∀ w ∈ C₀, w ≠ 0 := by
    rintro w ⟨s, hs, v, hv, rfl⟩
    have hvs : ‖v‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hE₀ hv
    intro h0
    have := congrArg norm h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]), hvs, norm_zero] at this
    nlinarith [hs.1]
  have hF_diff : DifferentiableOn ℝ F_self C₀ := by
    intro w hw
    have hw0 : w ≠ 0 := hC₀_ne w hw
    have hnorm : DifferentiableAt ℝ (fun x : Config n => ‖x‖) w :=
      differentiableAt_id.norm ℝ hw0
    have hF_at : DifferentiableAt ℝ F w := by
      refine DifferentiableAt.prodMk ?_ ?_
      · simpa [div_eq_mul_inv] using hnorm.mul_const ρ⁻¹
      · refine differentiableAt_pi.mpr fun q => ?_
        have h1 : DifferentiableAt ℝ (fun x : Config n => ρ / ‖x‖) w := by
          simpa [div_eq_mul_inv] using (hnorm.inv (norm_ne_zero_iff.mpr hw0)).const_mul ρ
        exact h1.mul (EuclideanSpace.proj (𝕜 := ℝ) q.1).differentiableAt
    exact (e_split.symm.differentiableAt.comp w hF_at).differentiableWithinAt
  have hF_self_zero : volume (F_self '' C₀) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hF_diff hC₀
  have hF_eq : F '' C₀ = e_split '' (F_self '' C₀) := by
    rw [← Set.image_comp]
    congr 1; funext w; exact (e_split.apply_symm_apply (F w)).symm
  have hF_zero : volume (F '' C₀) = 0 := by
    rw [hF_eq]
    have hme : MeasurePreserving e_split.toHomeomorph.toMeasurableEquiv volume volume := hmp_split
    rw [← hme.measure_preimage_equiv]
    change volume (e_split ⁻¹' (e_split '' (F_self '' C₀))) = 0
    rw [Set.preimage_image_eq _ e_split.injective]
    exact hF_self_zero
  have hF_img : F '' C₀ = Ioo (1 : ℝ) 2 ×ˢ (π '' E₀) := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨w, ⟨s, hs, v, hv, rfl⟩, hFw⟩
      have hvs : ‖v‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hE₀ hv
      have hns : ‖s • v‖ = s * ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]), hvs]
      have ht : t = s := by
        have := congrArg Prod.fst hFw
        dsimp only [F] at this
        rw [hns, mul_div_cancel_right₀ _ hρ.ne'] at this
        exact this.symm
      have hy : y = π v := by
        have := congrArg Prod.snd hFw
        dsimp only [F] at this
        ext q
        have hq := congrFun this q
        rw [hns] at hq
        change ((ρ / (s * ρ)) * (s * v q.1)) = y q at hq
        have hs0 : s ≠ 0 := by linarith [hs.1]
        have hsimp : (ρ / (s * ρ)) * (s * v q.1) = v q.1 := by field_simp [hρ.ne', hs0]
        rw [hsimp] at hq
        exact hq.symm
      exact ⟨ht ▸ hs, ⟨v, hv, hy.symm⟩⟩
    · rintro ⟨ht, v, hv, rfl⟩
      have hvs : ‖v‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hE₀ hv
      refine ⟨t • v, ⟨t, ht, v, hv, rfl⟩, ?_⟩
      have hnt : ‖t • v‖ = t * ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), hvs]
      ext
      · dsimp only [F]; rw [hnt, mul_div_cancel_right₀ _ hρ.ne']
      · rename_i q
        dsimp only [F, π]
        rw [hnt]
        change (ρ / (t * ρ)) * (t * v q.1) = v q.1
        have ht0 : t ≠ 0 := by linarith [ht.1]
        field_simp [hρ.ne', ht0]
  rw [hF_img, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo] at hF_zero
  norm_num at hF_zero
  exact hF_zero

private lemma sphere_cone_null_imp_hausdorff_zero {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ)
    (E : Set (Config n)) (hE : E ⊆ Metric.sphere (0 : Config n) ρ)
    (hcone : volume {w : Config n | ∃ s ∈ Ioo (1 : ℝ) 2, ∃ v ∈ E, s • v = w} = 0) :
    Measure.hausdorffMeasure (2 * (n : ℝ) - 1) E = 0 := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set c : ℝ := ρ / Real.sqrt (2 * (n : ℝ)) with hc_def
  have hc_pos : 0 < c := div_pos hρ (Real.sqrt_pos.mpr h2n_pos)
  let H : Fin n × Fin 2 → Bool → Set (Config n) := fun p sgn =>
    {v ∈ Metric.sphere (0 : Config n) ρ | if sgn then c ≤ v p else v p ≤ -c}
  have hcover : E ⊆ ⋃ p : Fin n × Fin 2, ⋃ sgn : Bool, E ∩ H p sgn := by
    intro v hv
    have hvs : v ∈ Metric.sphere (0 : Config n) ρ := hE hv
    rw [Metric.mem_sphere, dist_zero_right] at hvs
    have hsum : ∑ p : Fin n × Fin 2, (v p) ^ 2 = ρ ^ 2 := by
      have h1 := EuclideanSpace.norm_sq_eq v
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [← h1, hvs]
    have hex : ∃ p : Fin n × Fin 2, c ^ 2 ≤ (v p) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ p : Fin n × Fin 2, (v p) ^ 2 < ∑ _p : Fin n × Fin 2, c ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty ?_ (fun p _ => hall p)
        exact ⟨(⟨0, hn⟩, 0), Finset.mem_univ _⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, hc_def, div_pow, Real.sq_sqrt h2n_pos.le] at hlt
      have hcard : ((n * 2 : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      rw [hcard, mul_div_cancel₀ _ h2n_pos.ne'] at hlt
      linarith
    rcases hex with ⟨p, hp⟩
    have habs : c ≤ |v p| := by
      rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hp
    rw [le_abs] at habs
    refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ?_⟩
    rcases habs with hpos | hneg
    · exact ⟨true, hv, by simpa [H, Metric.mem_sphere, dist_zero_right] using ⟨hvs, hpos⟩⟩
    · exact ⟨false, hv, by simpa [H, Metric.mem_sphere, dist_zero_right] using ⟨hvs, by linarith⟩⟩
  refine measure_mono_null hcover ?_
  refine measure_iUnion_null fun p => measure_iUnion_null fun sgn => ?_
  set E₀ : Set (Config n) := E ∩ H p sgn
  let ι' := {q : Fin n × Fin 2 // q ≠ p}
  have hcard' : (Fintype.card ι' : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : Fintype.card ι' = Fintype.card (Fin n × Fin 2) - 1 :=
      Fintype.card_subtype_compl (fun q => q = p)
    have h2 : Fintype.card (Fin n × Fin 2) = 2 * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    rw [h1, h2, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; ring
  let π : Config n → (ι' → ℝ) := fun v q => v q.1
  have hsplit_sum : ∀ v : Config n, (v p) ^ 2 + ∑ q : ι', (v q.1) ^ 2 = ∑ q : Fin n × Fin 2, (v q) ^ 2 := by
    intro v
    have h1 := Finset.add_sum_erase Finset.univ (fun q : Fin n × Fin 2 => (v q) ^ 2) (Finset.mem_univ p)
    rw [← h1]
    congr 1
    exact (Finset.sum_subtype (Finset.univ.erase p) (fun q => by simp) (fun q => (v q) ^ 2)).symm
  have hπ_sub : π '' E₀ ⊆ hemiDom ρ c p := by
    rintro _ ⟨v, ⟨_, hvs, hvp⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hvs
    have hsum : ∑ q : Fin n × Fin 2, (v q) ^ 2 = ρ ^ 2 := by
      have h1 := EuclideanSpace.norm_sq_eq v
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [← h1, hvs]
    have hsplit : (v p) ^ 2 + ∑ q : ι', (v q.1) ^ 2 = ρ ^ 2 := (hsplit_sum v).trans hsum
    have hc2 : c ^ 2 ≤ (v p) ^ 2 := by
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvp; nlinarith
      · simp only [↓reduceIte] at hvp; nlinarith
    show ∑ q : ι', (v q.1) ^ 2 ≤ ρ ^ 2 - c ^ 2
    linarith
  have hg_left : ∀ v ∈ E₀, hemiChart ρ p sgn (π v) = v := by
    intro v ⟨_, hvs, hvp⟩
    rw [Metric.mem_sphere, dist_zero_right] at hvs
    have hsum : ∑ q : Fin n × Fin 2, (v q) ^ 2 = ρ ^ 2 := by
      have h1 := EuclideanSpace.norm_sq_eq v
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [← h1, hvs]
    have hsplit : (v p) ^ 2 + ∑ q : ι', (v q.1) ^ 2 = ρ ^ 2 := (hsplit_sum v).trans hsum
    ext q
    change (if h : q = p then (if sgn then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ∑ r : ι', (v r.1) ^ 2)
      else v q) = v q
    by_cases hqp : q = p
    · rw [dif_pos hqp]
      subst hqp
      have hsub : ρ ^ 2 - ∑ r : ι', (v r.1) ^ 2 = (v q) ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq_eq_abs]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvp ⊢
        rw [abs_of_neg (by linarith : v q < 0)]; ring
      · simp only [↓reduceIte] at hvp ⊢
        rw [abs_of_pos (by linarith : 0 < v q)]; ring
    · rw [dif_neg hqp]
  obtain ⟨K, hg_lip⟩ := hemiChart_lip hn hρ hc_pos p sgn
  have hC₀_zero : volume {w : Config n | ∃ s ∈ Ioo (1 : ℝ) 2, ∃ v ∈ E₀, s • v = w} = 0 := by
    refine measure_mono_null (fun w hw => ?_) hcone
    rcases hw with ⟨s, hs, v, hv, rfl⟩
    exact ⟨s, hs, v, hv.1, rfl⟩
  have hvol_proj : volume (π '' E₀) = 0 :=
    proj_null_of_cone_null hρ p E₀ (fun v hv => hv.2.1) hC₀_zero
  have hsub : E₀ ⊆ hemiChart ρ p sgn '' (π '' E₀) := fun v hv => ⟨π v, ⟨v, hv, rfl⟩, hg_left v hv⟩
  have hd : 0 ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hle : Measure.hausdorffMeasure (2 * (n : ℝ) - 1) E₀ ≤
      (K : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) * Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (π '' E₀) :=
    (measure_mono hsub).trans ((hg_lip.mono hπ_sub).hausdorffMeasure_image_le hd)
  have hH_zero : Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (π '' E₀) = 0 := by
    rw [← hcard', MeasureTheory.hausdorffMeasure_pi_real]
    exact hvol_proj
  rw [hH_zero, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ### Section 2: 4D single-disk billiard Liouville measure preservation -/

private abbrev E4 := Fin 4 → ℝ

private noncomputable def Φ_minus (ε : ℝ) (p : E4) : E4 :=
  ![(ε + p 0 * p 2) * Real.cos (p 1) + p 0 * p 3 * Real.sin (p 1),
    (ε + p 0 * p 2) * Real.sin (p 1) - p 0 * p 3 * Real.cos (p 1),
    -p 2 * Real.cos (p 1) - p 3 * Real.sin (p 1),
    -p 2 * Real.sin (p 1) + p 3 * Real.cos (p 1)]

private noncomputable def Φ_plus (ε δ : ℝ) (p : E4) : E4 :=
  ![(ε + (δ - p 0) * p 2) * Real.cos (p 1) - (δ - p 0) * p 3 * Real.sin (p 1),
    (ε + (δ - p 0) * p 2) * Real.sin (p 1) + (δ - p 0) * p 3 * Real.cos (p 1),
    p 2 * Real.cos (p 1) - p 3 * Real.sin (p 1),
    p 2 * Real.sin (p 1) + p 3 * Real.cos (p 1)]

private def D4 (δ : ℝ) : Set E4 :=
  {p | 0 < p 0 ∧ p 0 < δ ∧ 0 ≤ p 1 ∧ p 1 < 2 * Real.pi ∧ 0 < p 2}

private lemma measurableSet_D4 (δ : ℝ) : MeasurableSet (D4 δ) := by
  have h0 : Measurable (fun p : E4 => p 0) := measurable_pi_apply 0
  have h1 : Measurable (fun p : E4 => p 1) := measurable_pi_apply 1
  have h2 : Measurable (fun p : E4 => p 2) := measurable_pi_apply 2
  exact (measurableSet_lt measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter
        ((measurableSet_lt h1 measurable_const).inter
          (measurableSet_lt measurable_const h2))))

private noncomputable def J_minus (ε : ℝ) (p : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let τ := p 0; let θ := p 1; let a := p 2; let b := p 3
  let c := Real.cos θ; let s := Real.sin θ
  ![![a * c + b * s, -(ε + τ * a) * s + τ * b * c, τ * c, τ * s],
    ![a * s - b * c,  (ε + τ * a) * c + τ * b * s, τ * s, -τ * c],
    ![0,               a * s - b * c,              -c,     -s],
    ![0,              -a * c - b * s,              -s,      c]]

private noncomputable def J_plus (ε δ : ℝ) (p : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s_t := δ - p 0; let θ := p 1; let a := p 2; let b := p 3
  let c := Real.cos θ; let s := Real.sin θ
  ![![-a * c + b * s, -(ε + s_t * a) * s - s_t * b * c, s_t * c, -s_t * s],
    ![-a * s - b * c,  (ε + s_t * a) * c - s_t * b * s, s_t * s,  s_t * c],
    ![0,              -a * s - b * c,                   c,       -s],
    ![0,               a * c - b * s,                   s,        c]]

private noncomputable def Rot4 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := Real.cos θ; let s := Real.sin θ
  ![![c, -s, 0, 0],
    ![s,  c, 0, 0],
    ![0,  0, c, -s],
    ![0,  0, s,  c]]

private noncomputable def Shear4 (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, t, 0],
    ![0, 1, 0, t],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

private lemma det_Rot4 (θ : ℝ) : (Rot4 θ).det = 1 := by
  let R2 : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i => match i with
        | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
      invFun := fun s => match s with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  have heq : (Rot4 θ).submatrix e.symm e.symm = Matrix.fromBlocks R2 0 0 R2 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_reindex_self e (Rot4 θ), Matrix.reindex_apply, heq,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two]
  simp only [R2, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * Real.sin_sq_add_cos_sq θ

private lemma det_Shear4 (t : ℝ) : (Shear4 t).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Shear4])]
  simp [Fin.prod_univ_four, Shear4]

private lemma det_J_minus (ε : ℝ) (p : E4) : (J_minus ε p).det = -ε * p 2 := by
  let L : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![p 2, 0, 0, 0],
      ![-p 3, ε, 0, 0],
      ![0, -p 3, -1, 0],
      ![0, -p 2, 0, 1]]
  have hfac : J_minus ε p = Rot4 (p 1) * Shear4 (-p 0) * L := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [J_minus, Rot4, Shear4, L] <;> ring
  have hL : L.det = -ε * p 2 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular
      (fun i j hij => by rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp_all [L])]
    simp only [Fin.prod_univ_four, Matrix.transpose_apply]
    simp [L]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, det_Rot4, det_Shear4, hL]; ring

private lemma det_J_plus (ε δ : ℝ) (p : E4) : (J_plus ε δ p).det = -ε * p 2 := by
  let L : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![-p 2, 0, 0, 0],
      ![-p 3, ε, 0, 0],
      ![0, -p 3, 1, 0],
      ![0, p 2, 0, 1]]
  have hfac : J_plus ε δ p = Rot4 (p 1) * Shear4 (δ - p 0) * L := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [J_plus, Rot4, Shear4, L] <;> ring
  have hL : L.det = -ε * p 2 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular
      (fun i j hij => by rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp_all [L])]
    simp only [Fin.prod_univ_four, Matrix.transpose_apply]
    simp [L]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, det_Rot4, det_Shear4, hL]; ring

private noncomputable def clmOfMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) : E4 →L[ℝ] E4 :=
  (Matrix.toLin' M).toContinuousLinearMap

private lemma det_clmOfMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (clmOfMatrix M).det = M.det := by
  change (Matrix.toLin' M).det = M.det
  exact LinearMap.det_toLin' M

private noncomputable def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private lemma hasFDerivAt_pi_fin4 {f : E4 → E4} {M : Matrix (Fin 4) (Fin 4) ℝ} {p : E4}
    (h : ∀ i : Fin 4, HasFDerivAt (fun x => f x i) (∑ j : Fin 4, M i j • proj4 j) p) :
    HasFDerivAt f (clmOfMatrix M) p := by
  have heq : clmOfMatrix M = ContinuousLinearMap.pi fun i => ∑ j : Fin 4, M i j • proj4 j := by
    ext v i
    simp [clmOfMatrix, proj4, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact hasFDerivAt_pi.mpr h

private lemma hasFDerivAt_Φ_minus (ε : ℝ) (p : E4) :
    HasFDerivAt (Φ_minus ε) (clmOfMatrix (J_minus ε p)) p := by
  have h0 : HasFDerivAt (fun x : E4 => x 0) (proj4 0) p := (proj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : E4 => x 1) (proj4 1) p := (proj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E4 => x 2) (proj4 2) p := (proj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : E4 => x 3) (proj4 3) p := (proj4 3).hasFDerivAt
  have hcos : HasFDerivAt (fun x : E4 => Real.cos (x 1)) ((-Real.sin (p 1)) • proj4 1) p := by
    have hc := ((Real.hasDerivAt_cos (p 1)).hasFDerivAt).comp p h1
    refine hc.congr_fderiv ?_
    ext v; simp [proj4]; ring
  have hsin : HasFDerivAt (fun x : E4 => Real.sin (x 1)) ((Real.cos (p 1)) • proj4 1) p := by
    have hs := ((Real.hasDerivAt_sin (p 1)).hasFDerivAt).comp p h1
    refine hs.congr_fderiv ?_
    ext v; simp [proj4]; ring
  refine hasFDerivAt_pi_fin4 fun i => ?_
  fin_cases i
  · dsimp only [Φ_minus, Matrix.cons_val_zero]
    refine ((((hasFDerivAt_const ε p).add (h0.mul h2)).mul hcos).add ((h0.mul h3).mul hsin)).congr_fderiv ?_
    ext v; simp [J_minus, proj4, Fin.sum_univ_four]; ring
  · dsimp only [Φ_minus, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine ((((hasFDerivAt_const ε p).add (h0.mul h2)).mul hsin).sub ((h0.mul h3).mul hcos)).congr_fderiv ?_
    ext v; simp [J_minus, proj4, Fin.sum_univ_four]; ring
  · dsimp only [Φ_minus, Matrix.cons_val, Matrix.cons_val_zero]
    refine (((h2.neg).mul hcos).sub (h3.mul hsin)).congr_fderiv ?_
    ext v; simp [J_minus, proj4, Fin.sum_univ_four]; ring
  · dsimp only [Φ_minus, Matrix.cons_val, Matrix.cons_val_zero]
    refine (((h2.neg).mul hsin).add (h3.mul hcos)).congr_fderiv ?_
    ext v; simp [J_minus, proj4, Fin.sum_univ_four]; ring

private lemma hasFDerivAt_Φ_plus (ε δ : ℝ) (p : E4) :
    HasFDerivAt (Φ_plus ε δ) (clmOfMatrix (J_plus ε δ p)) p := by
  have h0 : HasFDerivAt (fun x : E4 => x 0) (proj4 0) p := (proj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : E4 => x 1) (proj4 1) p := (proj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E4 => x 2) (proj4 2) p := (proj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : E4 => x 3) (proj4 3) p := (proj4 3).hasFDerivAt
  have hs0 : HasFDerivAt (fun x : E4 => δ - x 0) (-(proj4 0)) p := by
    refine ((hasFDerivAt_const δ p).sub h0).congr_fderiv ?_
    ext v; simp [proj4]
  have hcos : HasFDerivAt (fun x : E4 => Real.cos (x 1)) ((-Real.sin (p 1)) • proj4 1) p := by
    have hc := ((Real.hasDerivAt_cos (p 1)).hasFDerivAt).comp p h1
    refine hc.congr_fderiv ?_
    ext v; simp [proj4]; ring
  have hsin : HasFDerivAt (fun x : E4 => Real.sin (x 1)) ((Real.cos (p 1)) • proj4 1) p := by
    have hs := ((Real.hasDerivAt_sin (p 1)).hasFDerivAt).comp p h1
    refine hs.congr_fderiv ?_
    ext v; simp [proj4]; ring
  refine hasFDerivAt_pi_fin4 fun i => ?_
  fin_cases i
  · dsimp only [Φ_plus, Matrix.cons_val_zero]
    refine ((((hasFDerivAt_const ε p).add (hs0.mul h2)).mul hcos).sub ((hs0.mul h3).mul hsin)).congr_fderiv ?_
    ext v; simp [J_plus, proj4, Fin.sum_univ_four]; ring
  · dsimp only [Φ_plus, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine ((((hasFDerivAt_const ε p).add (hs0.mul h2)).mul hsin).add ((hs0.mul h3).mul hcos)).congr_fderiv ?_
    ext v; simp [J_plus, proj4, Fin.sum_univ_four]; ring
  · dsimp only [Φ_plus, Matrix.cons_val, Matrix.cons_val_zero]
    refine ((h2.mul hcos).sub (h3.mul hsin)).congr_fderiv ?_
    ext v; simp [J_plus, proj4, Fin.sum_univ_four]; ring
  · dsimp only [Φ_plus, Matrix.cons_val, Matrix.cons_val_zero]
    refine ((h2.mul hsin).add (h3.mul hcos)).congr_fderiv ?_
    ext v; simp [J_plus, proj4, Fin.sum_univ_four]; ring

private lemma cos_sin_injOn {θ₁ θ₂ : ℝ} (h1a : 0 ≤ θ₁) (h1b : θ₁ < 2 * Real.pi)
    (h2a : 0 ≤ θ₂) (h2b : θ₂ < 2 * Real.pi)
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) : θ₁ = θ₂ := by
  have hsub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ₂
  rw [Real.cos_eq_one_iff] at hsub
  rcases hsub with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have hlt : -(2 * Real.pi) < θ₁ - θ₂ := by linarith
    have hgt : θ₁ - θ₂ < 2 * Real.pi := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  simp at hk
  linarith

private lemma injOn_Φ_minus {ε δ : ℝ} (hε : 0 < ε) : InjOn (Φ_minus ε) (D4 δ) := by
  intro p hp q hq heq
  have hr0 : Φ_minus ε p 0 = Φ_minus ε q 0 := congrFun heq 0
  have hr1 : Φ_minus ε p 1 = Φ_minus ε q 1 := congrFun heq 1
  have hw0 : Φ_minus ε p 2 = Φ_minus ε q 2 := congrFun heq 2
  have hw1 : Φ_minus ε p 3 = Φ_minus ε q 3 := congrFun heq 3
  simp only [Φ_minus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hw0 hw1
  obtain ⟨r0, hr0_def⟩ : ∃ r0, r0 = (ε + p 0 * p 2) * Real.cos (p 1) + p 0 * p 3 * Real.sin (p 1) := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ r1, r1 = (ε + p 0 * p 2) * Real.sin (p 1) - p 0 * p 3 * Real.cos (p 1) := ⟨_, rfl⟩
  obtain ⟨w0, hw0_def⟩ : ∃ w0, w0 = -p 2 * Real.cos (p 1) - p 3 * Real.sin (p 1) := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ w1, w1 = -p 2 * Real.sin (p 1) + p 3 * Real.cos (p 1) := ⟨_, rfl⟩
  rw [← hr0_def] at hr0; rw [← hr1_def] at hr1; rw [← hw0_def] at hw0; rw [← hw1_def] at hw1
  have hqp0 : r0 + p 0 * w0 = ε * Real.cos (p 1) := by rw [hr0_def, hw0_def]; ring
  have hqp1 : r1 + p 0 * w1 = ε * Real.sin (p 1) := by rw [hr1_def, hw1_def]; ring
  have hqq0 : r0 + q 0 * w0 = ε * Real.cos (q 1) := by rw [hr0, hw0]; ring
  have hqq1 : r1 + q 0 * w1 = ε * Real.sin (q 1) := by rw [hr1, hw1]; ring
  have hnorm_p : (r0 + p 0 * w0) ^ 2 + (r1 + p 0 * w1) ^ 2 = ε ^ 2 := by
    rw [hqp0, hqp1]; linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq (p 1)
  have hnorm_q : (r0 + q 0 * w0) ^ 2 + (r1 + q 0 * w1) ^ 2 = ε ^ 2 := by
    rw [hqq0, hqq1]; linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq (q 1)
  have hdot_p : (r0 + p 0 * w0) * w0 + (r1 + p 0 * w1) * w1 = -ε * p 2 := by
    rw [hqp0, hqp1, hw0_def, hw1_def]
    linear_combination -ε * p 2 * Real.sin_sq_add_cos_sq (p 1)
  have hdot_q : (r0 + q 0 * w0) * w0 + (r1 + q 0 * w1) * w1 = -ε * q 2 := by
    rw [hqq0, hqq1, hw0, hw1]
    linear_combination -ε * q 2 * Real.sin_sq_add_cos_sq (q 1)
  have hτ : p 0 = q 0 := by
    have hdiff : (p 0 - q 0) * (-ε * p 2 + -ε * q 2) = 0 := by
      rw [← hdot_p, ← hdot_q]
      linear_combination hnorm_p - hnorm_q
    have hneg : -ε * p 2 + -ε * q 2 < 0 := by
      have h1 : 0 < ε * p 2 := mul_pos hε hp.2.2.2.2
      have h2 : 0 < ε * q 2 := mul_pos hε hq.2.2.2.2
      linarith
    have hsub0 : p 0 - q 0 = 0 := (mul_eq_zero.mp hdiff).resolve_right hneg.ne
    linarith
  have hcos : Real.cos (p 1) = Real.cos (q 1) := by
    have : ε * Real.cos (p 1) = ε * Real.cos (q 1) := by rw [← hqp0, ← hqq0, hτ]
    exact mul_left_cancel₀ hε.ne' this
  have hsin : Real.sin (p 1) = Real.sin (q 1) := by
    have : ε * Real.sin (p 1) = ε * Real.sin (q 1) := by rw [← hqp1, ← hqq1, hτ]
    exact mul_left_cancel₀ hε.ne' this
  have hθ : p 1 = q 1 := cos_sin_injOn hp.2.2.1 hp.2.2.2.1 hq.2.2.1 hq.2.2.2.1 hcos hsin
  have ha : p 2 = q 2 := by
    have : -ε * p 2 = -ε * q 2 := by rw [← hdot_p, ← hdot_q, hτ]
    exact mul_left_cancel₀ (neg_ne_zero.mpr hε.ne') this
  have hb : p 3 = q 3 := by
    have h1 : p 3 = -w0 * Real.sin (p 1) + w1 * Real.cos (p 1) := by
      rw [hw0_def, hw1_def]; linear_combination -p 3 * Real.sin_sq_add_cos_sq (p 1)
    have h2 : q 3 = -w0 * Real.sin (q 1) + w1 * Real.cos (q 1) := by
      rw [hw0, hw1]; linear_combination -q 3 * Real.sin_sq_add_cos_sq (q 1)
    rw [h1, h2, hθ]
  funext i; fin_cases i
  · exact hτ
  · exact hθ
  · exact ha
  · exact hb

private lemma injOn_Φ_plus {ε δ : ℝ} (hε : 0 < ε) : InjOn (Φ_plus ε δ) (D4 δ) := by
  intro p hp q hq heq
  have hr0 : Φ_plus ε δ p 0 = Φ_plus ε δ q 0 := congrFun heq 0
  have hr1 : Φ_plus ε δ p 1 = Φ_plus ε δ q 1 := congrFun heq 1
  have hw0 : Φ_plus ε δ p 2 = Φ_plus ε δ q 2 := congrFun heq 2
  have hw1 : Φ_plus ε δ p 3 = Φ_plus ε δ q 3 := congrFun heq 3
  simp only [Φ_plus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hw0 hw1
  obtain ⟨r0, hr0_def⟩ : ∃ r0, r0 = (ε + (δ - p 0) * p 2) * Real.cos (p 1) - (δ - p 0) * p 3 * Real.sin (p 1) := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ r1, r1 = (ε + (δ - p 0) * p 2) * Real.sin (p 1) + (δ - p 0) * p 3 * Real.cos (p 1) := ⟨_, rfl⟩
  obtain ⟨w0, hw0_def⟩ : ∃ w0, w0 = p 2 * Real.cos (p 1) - p 3 * Real.sin (p 1) := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ w1, w1 = p 2 * Real.sin (p 1) + p 3 * Real.cos (p 1) := ⟨_, rfl⟩
  rw [← hr0_def] at hr0; rw [← hr1_def] at hr1; rw [← hw0_def] at hw0; rw [← hw1_def] at hw1
  have hqp0 : r0 - (δ - p 0) * w0 = ε * Real.cos (p 1) := by rw [hr0_def, hw0_def]; ring
  have hqp1 : r1 - (δ - p 0) * w1 = ε * Real.sin (p 1) := by rw [hr1_def, hw1_def]; ring
  have hqq0 : r0 - (δ - q 0) * w0 = ε * Real.cos (q 1) := by rw [hr0, hw0]; ring
  have hqq1 : r1 - (δ - q 0) * w1 = ε * Real.sin (q 1) := by rw [hr1, hw1]; ring
  have hnorm_p : (r0 - (δ - p 0) * w0) ^ 2 + (r1 - (δ - p 0) * w1) ^ 2 = ε ^ 2 := by
    rw [hqp0, hqp1]; linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq (p 1)
  have hnorm_q : (r0 - (δ - q 0) * w0) ^ 2 + (r1 - (δ - q 0) * w1) ^ 2 = ε ^ 2 := by
    rw [hqq0, hqq1]; linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq (q 1)
  have hdot_p : (r0 - (δ - p 0) * w0) * w0 + (r1 - (δ - p 0) * w1) * w1 = ε * p 2 := by
    rw [hqp0, hqp1, hw0_def, hw1_def]
    linear_combination ε * p 2 * Real.sin_sq_add_cos_sq (p 1)
  have hdot_q : (r0 - (δ - q 0) * w0) * w0 + (r1 - (δ - q 0) * w1) * w1 = ε * q 2 := by
    rw [hqq0, hqq1, hw0, hw1]
    linear_combination ε * q 2 * Real.sin_sq_add_cos_sq (q 1)
  have hτ : p 0 = q 0 := by
    have hdiff : (p 0 - q 0) * (ε * p 2 + ε * q 2) = 0 := by
      rw [← hdot_p, ← hdot_q]
      linear_combination hnorm_p - hnorm_q
    have hpos : 0 < ε * p 2 + ε * q 2 := by
      have h1 : 0 < ε * p 2 := mul_pos hε hp.2.2.2.2
      have h2 : 0 < ε * q 2 := mul_pos hε hq.2.2.2.2
      linarith
    have hsub0 : p 0 - q 0 = 0 := (mul_eq_zero.mp hdiff).resolve_right hpos.ne'
    linarith
  have hcos : Real.cos (p 1) = Real.cos (q 1) := by
    have : ε * Real.cos (p 1) = ε * Real.cos (q 1) := by rw [← hqp0, ← hqq0, hτ]
    exact mul_left_cancel₀ hε.ne' this
  have hsin : Real.sin (p 1) = Real.sin (q 1) := by
    have : ε * Real.sin (p 1) = ε * Real.sin (q 1) := by rw [← hqp1, ← hqq1, hτ]
    exact mul_left_cancel₀ hε.ne' this
  have hθ : p 1 = q 1 := cos_sin_injOn hp.2.2.1 hp.2.2.2.1 hq.2.2.1 hq.2.2.2.1 hcos hsin
  have ha : p 2 = q 2 := by
    have : ε * p 2 = ε * q 2 := by rw [← hdot_p, ← hdot_q, hτ]
    exact mul_left_cancel₀ hε.ne' this
  have hb : p 3 = q 3 := by
    have h1 : p 3 = -w0 * Real.sin (p 1) + w1 * Real.cos (p 1) := by
      rw [hw0_def, hw1_def]; linear_combination -p 3 * Real.sin_sq_add_cos_sq (p 1)
    have h2 : q 3 = -w0 * Real.sin (q 1) + w1 * Real.cos (q 1) := by
      rw [hw0, hw1]; linear_combination -q 3 * Real.sin_sq_add_cos_sq (q 1)
    rw [h1, h2, hθ]
  funext i; fin_cases i
  · exact hτ
  · exact hθ
  · exact ha
  · exact hb

private lemma volume_Φ_plus_eq_Φ_minus {ε δ : ℝ} (hε : 0 < ε) {P : Set E4}
    (hPm : MeasurableSet P) (hPsub : P ⊆ D4 δ) :
    volume (Φ_plus ε δ '' P) = volume (Φ_minus ε '' P) := by
  have h1 := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E4) hPm
    (fun p _ => (hasFDerivAt_Φ_plus ε δ p).hasFDerivWithinAt) ((injOn_Φ_plus hε).mono hPsub)
  have h2 := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E4) hPm
    (fun p _ => (hasFDerivAt_Φ_minus ε p).hasFDerivWithinAt) ((injOn_Φ_minus hε).mono hPsub)
  rw [← h1, ← h2]
  congr 1; funext p
  rw [det_clmOfMatrix, det_clmOfMatrix, det_J_plus, det_J_minus]

private lemma exists_D4_of_pair_hit {ε δ r0 r1 w0 w1 τ : ℝ}
    (hε : 0 < ε) (hτ0 : 0 < τ) (hτδ : τ < δ)
    (hnorm : (r0 + τ * w0) ^ 2 + (r1 + τ * w1) ^ 2 = ε ^ 2)
    (hdot : (r0 + τ * w0) * w0 + (r1 + τ * w1) * w1 < 0) :
    let q0 := r0 + τ * w0
    let q1 := r1 + τ * w1
    let d := q0 * w0 + q1 * w1
    let w0' := w0 - (2 * d / ε ^ 2) * q0
    let w1' := w1 - (2 * d / ε ^ 2) * q1
    ∃ p ∈ D4 δ,
      Φ_minus ε p = ![r0, r1, w0, w1] ∧
      Φ_plus ε δ p = ![q0 + (δ - τ) * w0', q1 + (δ - τ) * w1', w0', w1'] := by
  intro q0 q1 d w0' w1'
  let c : ℂ := ⟨q0, q1⟩
  have hcnorm : ‖c‖ = ε := by
    have hnsq : ‖c‖ ^ 2 = ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change q0 * q0 + q1 * q1 = ε ^ 2
      linarith
    nlinarith [norm_nonneg c]
  have hcne : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcnorm; linarith
  let θ : ℝ := if 0 ≤ c.arg then c.arg else c.arg + 2 * Real.pi
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg c, Real.pi_pos]
  have hθ2 : θ < 2 * Real.pi := by
    dsimp only [θ]; split_ifs with h
    · linarith [Complex.arg_le_pi c, Real.pi_pos]
    · linarith [not_le.mp h]
  have hcos : ε * Real.cos θ = q0 := by
    have hc1 : Real.cos θ = Real.cos c.arg := by
      dsimp only [θ]; split_ifs
      · rfl
      · exact Real.cos_add_two_pi c.arg
    rw [hc1, Complex.cos_arg hcne, hcnorm]
    change ε * (q0 / ε) = q0
    exact mul_div_cancel₀ q0 hε.ne'
  have hsin : ε * Real.sin θ = q1 := by
    have hs1 : Real.sin θ = Real.sin c.arg := by
      dsimp only [θ]; split_ifs
      · rfl
      · exact Real.sin_add_two_pi c.arg
    rw [hs1, Complex.sin_arg, hcnorm]
    change ε * (q1 / ε) = q1
    exact mul_div_cancel₀ q1 hε.ne'
  let a : ℝ := -(w0 * Real.cos θ + w1 * Real.sin θ)
  let b : ℝ := -w0 * Real.sin θ + w1 * Real.cos θ
  have ha_pos : 0 < a := by
    have hεa : ε * a = -d := by
      dsimp only [a, d]; rw [← hcos, ← hsin]; ring
    nlinarith
  refine ⟨![τ, θ, a, b], ⟨hτ0, hτδ, hθ0, hθ2, ha_pos⟩, ?_, ?_⟩
  · have hsc := Real.sin_sq_add_cos_sq θ
    have hw0_eq : -a * Real.cos θ - b * Real.sin θ = w0 := by
      dsimp only [a, b]; linear_combination w0 * hsc
    have hw1_eq : -a * Real.sin θ + b * Real.cos θ = w1 := by
      dsimp only [a, b]; linear_combination w1 * hsc
    funext k; fin_cases k
    · change (ε + τ * a) * Real.cos θ + τ * b * Real.sin θ = r0
      have : (ε + τ * a) * Real.cos θ + τ * b * Real.sin θ =
          ε * Real.cos θ - τ * (-a * Real.cos θ - b * Real.sin θ) := by ring
      rw [this, hcos, hw0_eq]; dsimp only [q0]; ring
    · change (ε + τ * a) * Real.sin θ - τ * b * Real.cos θ = r1
      have : (ε + τ * a) * Real.sin θ - τ * b * Real.cos θ =
          ε * Real.sin θ - τ * (-a * Real.sin θ + b * Real.cos θ) := by ring
      rw [this, hsin, hw1_eq]; dsimp only [q1]; ring
    · change -a * Real.cos θ - b * Real.sin θ = w0
      exact hw0_eq
    · change -a * Real.sin θ + b * Real.cos θ = w1
      exact hw1_eq
  · have hsc := Real.sin_sq_add_cos_sq θ
    have hεa : ε * a = -d := by dsimp only [a, d]; rw [← hcos, ← hsin]; ring
    have h2d : 2 * d / ε ^ 2 * q0 = -2 * a * Real.cos θ := by
      rw [← hcos]
      have hd_eq : d = -(ε * a) := by linarith
      rw [hd_eq]; field_simp [hε.ne']
    have h2d1 : 2 * d / ε ^ 2 * q1 = -2 * a * Real.sin θ := by
      rw [← hsin]
      have hd_eq : d = -(ε * a) := by linarith
      rw [hd_eq]; field_simp [hε.ne']
    have hw0'_eq : a * Real.cos θ - b * Real.sin θ = w0' := by
      dsimp only [w0']; rw [h2d]; dsimp only [a, b]; linear_combination w0 * hsc
    have hw1'_eq : a * Real.sin θ + b * Real.cos θ = w1' := by
      dsimp only [w1']; rw [h2d1]; dsimp only [a, b]; linear_combination w1 * hsc
    funext k; fin_cases k
    · change (ε + (δ - τ) * a) * Real.cos θ - (δ - τ) * b * Real.sin θ = q0 + (δ - τ) * w0'
      have : (ε + (δ - τ) * a) * Real.cos θ - (δ - τ) * b * Real.sin θ =
          ε * Real.cos θ + (δ - τ) * (a * Real.cos θ - b * Real.sin θ) := by ring
      rw [this, hcos, hw0'_eq]
    · change (ε + (δ - τ) * a) * Real.sin θ + (δ - τ) * b * Real.cos θ = q1 + (δ - τ) * w1'
      have : (ε + (δ - τ) * a) * Real.sin θ + (δ - τ) * b * Real.cos θ =
          ε * Real.sin θ + (δ - τ) * (a * Real.sin θ + b * Real.cos θ) := by ring
      rw [this, hsin, hw1'_eq]
    · change a * Real.cos θ - b * Real.sin θ = w0'
      exact hw0'_eq
    · change a * Real.sin θ + b * Real.cos θ = w1'
      exact hw1'_eq

/-! ### Section 3: Fubini peeling and elementary geometric measure bounds -/

private lemma volume_prod_isAddHaarMeasure {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)] :
    Measure.IsAddHaarMeasure (volume : Measure (E × F)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma cle_volume_eq_of_image_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    (e : E ≃L[ℝ] F) {A B : Set E}
    (h : volume (e '' A) = volume (e '' B)) : volume A = volume B := by
  have hcocomp : Filter.Tendsto (e : E → F) (Filter.cocompact E) (Filter.cocompact F) := by
    intro s hs
    rcases Filter.mem_cocompact.mp hs with ⟨K, hK, hKs⟩
    exact Filter.mem_cocompact.mpr ⟨e ⁻¹' K, e.toHomeomorph.isCompact_preimage.mpr hK,
      fun x hx => hKs (by simpa using hx)⟩
  have hhaar : (volume.map (e : E → F)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toAddEquiv.toAddMonoidHom e.continuous e.surjective hcocomp
  have hsmul := Measure.isAddLeftInvariant_eq_smul (volume.map (e : E → F)) (volume : Measure F)
  have hmap : ∀ S : Set E, (volume.map (e : E → F)) (e '' S) = volume S := by
    intro S
    have heq : (e : E → F) = (e.toHomeomorph.toMeasurableEquiv : E → F) := rfl
    rw [heq, MeasurableEquiv.map_apply]
    change volume (e ⁻¹' (e '' S)) = volume S
    rw [Set.preimage_image_eq S e.injective]
  rw [← hmap A, ← hmap B, hsmul, Measure.smul_apply, Measure.smul_apply, h]

private lemma volume_annulus_fin2 {ε h : ℝ} (hε : 0 < ε) (hh0 : 0 ≤ h) (hh : h ≤ ε) (c : Fin 2 → ℝ) :
    volume {z : Fin 2 → ℝ | |Real.sqrt ((z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2) - ε| ≤ h} ≤
      ENNReal.ofReal (4 * Real.pi * ε * h) := by
  let e := PiLp.volume_preserving_toLp (ι := Fin 2)
  let c' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 c
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall c' (ε + h) \ Metric.ball c' (ε - h)
  have hsub : {z : Fin 2 → ℝ | |Real.sqrt ((z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2) - ε| ≤ h} ⊆
      (WithLp.toLp 2) ⁻¹' S := by
    intro z hz
    simp only [mem_ofPred_eq, abs_le] at hz
    have hdist : dist (WithLp.toLp 2 z) c' = Real.sqrt ((z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, c']
    simp only [mem_preimage, S, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt, hdist]
    exact ⟨by linarith, by linarith⟩
  calc volume {z : Fin 2 → ℝ | |Real.sqrt ((z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2) - ε| ≤ h}
      ≤ volume ((WithLp.toLp 2) ⁻¹' S) := measure_mono hsub
    _ = volume S := e.measure_preimage (measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet
    _ = volume (Metric.closedBall c' (ε + h)) - volume (Metric.ball c' (ε - h)) := by
        rw [measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))
          measurableSet_ball.nullMeasurableSet (measure_ball_lt_top.ne)]
    _ = ENNReal.ofReal (ε + h) ^ 2 * ENNReal.ofReal Real.pi -
        ENNReal.ofReal (ε - h) ^ 2 * ENNReal.ofReal Real.pi := by
        rw [EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two]
    _ = ENNReal.ofReal (4 * Real.pi * ε * h) := by
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_sub _ (by positivity)]
        congr 1; ring

private lemma volume_circle_fin2 {ε : ℝ} (hε : 0 < ε) (c : Fin 2 → ℝ) :
    volume {z : Fin 2 → ℝ | (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 = ε ^ 2} = 0 := by
  have hle : ∀ k : ℕ, 0 < k →
      volume {z : Fin 2 → ℝ | (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 = ε ^ 2} ≤
        ENNReal.ofReal (4 * Real.pi * ε * (ε / k)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh : ε / k ≤ ε := div_le_self hε.le hk1
    refine (measure_mono ?_).trans (volume_annulus_fin2 hε (by positivity) hh c)
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hz, Real.sqrt_sq hε.le, sub_self, abs_zero]
    positivity
  have htend : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (4 * Real.pi * ε * (ε / (k : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ => 4 * Real.pi * ε * (ε / (k : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (4 * Real.pi * ε)
    have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h0
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun k hk => hle k hk⟩))

private lemma volume_two_lines_fin2 {w0 w1 c : ℝ} (hw : w0 ≠ 0 ∨ w1 ≠ 0) :
    volume {z : Fin 2 → ℝ | (z 0 * w1 - z 1 * w0) ^ 2 = c ^ 2} = 0 := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_piFinTwo (fun _ => ℝ)
  have hpre_eq : volume {z : Fin 2 → ℝ | (z 0 * w1 - z 1 * w0) ^ 2 = c ^ 2} =
      volume (e.symm ⁻¹' {z : Fin 2 → ℝ | (z 0 * w1 - z 1 * w0) ^ 2 = c ^ 2}) :=
    (hmp.symm.measure_preimage_equiv _).symm
  rw [hpre_eq]
  have hpre : e.symm ⁻¹' {z : Fin 2 → ℝ | (z 0 * w1 - z 1 * w0) ^ 2 = c ^ 2} =
      {p : ℝ × ℝ | p.1 * w1 - p.2 * w0 = c ∨ p.1 * w1 - p.2 * w0 = -c} := by
    ext ⟨a, b⟩
    simp [e, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hpre]
  have hline : ∀ d : ℝ, volume {p : ℝ × ℝ | p.1 * w1 - p.2 * w0 = d} = 0 := by
    intro d
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 * w1 - p.2 * w0 = d} :=
      (isClosed_eq ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const))
        continuous_const).measurableSet
    rcases hw with hw0 | hw1
    · rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable).mpr ?_
      refine Filter.Eventually.of_forall fun a => ?_
      dsimp only [Pi.zero_apply]
      have hsec : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 * w1 - p.2 * w0 = d} = {(a * w1 - d) / w0} := by
        ext b; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        rw [eq_div_iff hw0]; constructor <;> intro h <;> linarith
      rw [hsec, Real.volume_singleton]
    · rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hmeas).aemeasurable).mpr ?_
      refine Filter.Eventually.of_forall fun b => ?_
      dsimp only [Pi.zero_apply]
      have hsec : (fun a => (a, b)) ⁻¹' {p : ℝ × ℝ | p.1 * w1 - p.2 * w0 = d} = {(b * w0 + d) / w1} := by
        ext a; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        rw [eq_div_iff hw1]; constructor <;> intro h <;> linarith
      rw [hsec, Real.volume_singleton]
  exact measure_union_null (hline c) (hline (-c))

private noncomputable def peelOneEquiv {ι : Type*} [DecidableEq ι] (p₀ : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p₀} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun q => q = p₀)).trans
    ((MeasurableEquiv.funUnique {q : ι // q = p₀} ℝ).prodCongr (MeasurableEquiv.refl _))

private lemma volume_preserving_peelOne {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ι) :
    MeasurePreserving (peelOneEquiv p₀) volume volume := by
  have mp1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun q => q = p₀)
  have mp2 : MeasurePreserving
      (Prod.map (MeasurableEquiv.funUnique {q : ι // q = p₀} ℝ) (id : ({q : ι // q ≠ p₀} → ℝ) → _))
      (volume.prod volume) (volume.prod volume) :=
    (MeasureTheory.volume_preserving_funUnique {q : ι // q = p₀} ℝ).prod
      (MeasurePreserving.id (volume : Measure ({q : ι // q ≠ p₀} → ℝ)))
  have hvol_eq : @volume (({q : ι // q = p₀} → ℝ) × ({q : ι // ¬q = p₀} → ℝ))
      (@Measure.prod.measureSpace _ _
        (@MeasureSpace.pi _ (Subtype.fintype (fun q => q = p₀)) (fun _ => ℝ) _) MeasureSpace.pi) =
      volume := by
    change Measure.prod (@Measure.pi _ _ (Subtype.fintype (fun q => q = p₀)) _ _) _ =
      Measure.prod (@Measure.pi _ _ (Fintype.subtypeEq p₀) _ _) _
    congr 1; congr! 1
  rw [hvol_eq] at mp1
  exact mp2.comp mp1

private lemma volume_pi_le_of_peelOne {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ι)
    {S : Set (ι → ℝ)} (hSm : MeasurableSet S)
    {S_rest : Set ({q : ι // q ≠ p₀} → ℝ)} {C : ℝ≥0∞}
    (hslice : ∀ y : {q : ι // q ≠ p₀} → ℝ,
      volume {t : ℝ | (peelOneEquiv p₀).symm (t, y) ∈ S} ≤ S_rest.indicator (fun _ => C) y) :
    volume S ≤ C * volume S_rest := by
  have hmp := volume_preserving_peelOne p₀
  have hS' : MeasurableSet ((peelOneEquiv p₀).symm ⁻¹' S) := hSm.preimage (peelOneEquiv p₀).symm.measurable
  rw [← hmp.symm.measure_preimage_equiv S, Measure.volume_eq_prod, Measure.prod_apply_symm hS']
  calc ∫⁻ y, volume ((fun t => (t, y)) ⁻¹' ((peelOneEquiv p₀).symm ⁻¹' S)) ∂volume
      ≤ ∫⁻ y, S_rest.indicator (fun _ => C) y ∂volume := lintegral_mono hslice
    _ ≤ C * volume S_rest := lintegral_indicator_const_le S_rest C

private def pairSubtypeEquiv {ι : Type*} [DecidableEq ι] {p₁ p₂ : ι} (h12 : p₁ ≠ p₂) :
    {q : ι // q = p₁ ∨ q = p₂} ≃ Fin 2 where
  toFun q := if q.1 = p₁ then 0 else 1
  invFun k := if k = 0 then ⟨p₁, Or.inl rfl⟩ else ⟨p₂, Or.inr rfl⟩
  left_inv q := by
    rcases q with ⟨q, rfl | rfl⟩
    · simp
    · simp [h12.symm]
  right_inv k := by
    fin_cases k
    · simp
    · simp [h12.symm]

private def pairComplEquiv {ι : Type*} [DecidableEq ι] (p₁ p₂ : ι) :
    {q : ι // ¬(q = p₁ ∨ q = p₂)} ≃ {q : ι // q ≠ p₁ ∧ q ≠ p₂} where
  toFun q := ⟨q.1, not_or.mp q.2⟩
  invFun q := ⟨q.1, not_or.mpr q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def peelTwoEquiv {ι : Type*} [DecidableEq ι] {p₁ p₂ : ι} (h12 : p₁ ≠ p₂) :
    (ι → ℝ) ≃ᵐ (Fin 2 → ℝ) × ({q : ι // q ≠ p₁ ∧ q ≠ p₂} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun q => q = p₁ ∨ q = p₂)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairSubtypeEquiv h12)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairComplEquiv p₁ p₂)))

private lemma volume_preserving_peelTwo {ι : Type*} [Fintype ι] [DecidableEq ι] {p₁ p₂ : ι} (h12 : p₁ ≠ p₂) :
    MeasurePreserving (peelTwoEquiv h12) volume volume := by
  have mp1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ)
    (fun q => q = p₁ ∨ q = p₂)
  have mp2 : MeasurePreserving
      (Prod.map (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairSubtypeEquiv h12))
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairComplEquiv p₁ p₂)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ))
        (pairSubtypeEquiv h12)).prod
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ))
        (pairComplEquiv p₁ p₂))
  exact mp2.comp mp1

private lemma volume_pi_le_of_peelTwo {ι : Type*} [Fintype ι] [DecidableEq ι] {p₁ p₂ : ι} (h12 : p₁ ≠ p₂)
    {S : Set (ι → ℝ)} (hSm : MeasurableSet S)
    {S_rest : Set ({q : ι // q ≠ p₁ ∧ q ≠ p₂} → ℝ)} {C : ℝ≥0∞}
    (hslice : ∀ y : {q : ι // q ≠ p₁ ∧ q ≠ p₂} → ℝ,
      volume {z : Fin 2 → ℝ | (peelTwoEquiv h12).symm (z, y) ∈ S} ≤
        S_rest.indicator (fun _ => C) y) :
    volume S ≤ C * volume S_rest := by
  have hmp := volume_preserving_peelTwo h12
  have hS' : MeasurableSet ((peelTwoEquiv h12).symm ⁻¹' S) :=
    hSm.preimage (peelTwoEquiv h12).symm.measurable
  rw [← hmp.symm.measure_preimage_equiv S, Measure.volume_eq_prod, Measure.prod_apply_symm hS']
  calc ∫⁻ y, volume ((fun z => (z, y)) ⁻¹' ((peelTwoEquiv h12).symm ⁻¹' S)) ∂volume
      ≤ ∫⁻ y, S_rest.indicator (fun _ => C) y ∂volume := lintegral_mono hslice
    _ ≤ C * volume S_rest := lintegral_indicator_const_le S_rest C

private lemma peelOneEquiv_symm_apply {ι : Type*} [DecidableEq ι] (p₀ : ι) (t : ℝ)
    (y : {q : ι // q ≠ p₀} → ℝ) (q : ι) :
    (peelOneEquiv p₀).symm (t, y) q = if h : q = p₀ then t else y ⟨q, h⟩ := by
  change (if h : q = p₀ then
      (MeasurableEquiv.funUnique {q_1 // q_1 = p₀} ℝ).symm t ⟨q, h⟩
    else
      (MeasurableEquiv.refl ({q_1 // q_1 ≠ p₀} → ℝ)).symm y ⟨q, h⟩) = _
  by_cases h : q = p₀
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

private lemma peelTwoEquiv_symm_apply {ι : Type*} [DecidableEq ι] {p₁ p₂ : ι} (h12 : p₁ ≠ p₂)
    (z : Fin 2 → ℝ) (y : {q : ι // q ≠ p₁ ∧ q ≠ p₂} → ℝ) (q : ι) :
    (peelTwoEquiv h12).symm (z, y) q =
      if q = p₁ then z 0 else if q = p₂ then z 1 else
      if h : q ≠ p₁ ∧ q ≠ p₂ then y ⟨q, h⟩ else 0 := by
  change (if h : q = p₁ ∨ q = p₂ then
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairSubtypeEquiv h12)).symm z ⟨q, h⟩
    else
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (pairComplEquiv p₁ p₂)).symm y ⟨q, h⟩) = _
  by_cases h1 : q = p₁
  · rw [dif_pos (Or.inl h1), if_pos h1]
    subst h1
    change z (if q = q then 0 else 1) = z 0
    simp
  · by_cases h2 : q = p₂
    · rw [dif_pos (Or.inr h2), if_neg h1, if_pos h2]
      subst h2
      change z (if q = p₁ then 0 else 1) = z 1
      simp [h1]
    · rw [dif_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2, dif_pos ⟨h1, h2⟩]
      rfl

private lemma volume_pi_box {ι : Type*} [Fintype ι] (M : ℝ) :
    volume {y : ι → ℝ | ∀ q : ι, |y q| ≤ M} = ENNReal.ofReal (2 * M) ^ Fintype.card ι := by
  have heq : {y : ι → ℝ | ∀ q : ι, |y q| ≤ M} = Set.univ.pi (fun _ : ι => Icc (-M) M) := by
    ext y; simp [Pi.le_def, abs_le, forall_and]
  rw [heq, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ]

/-! ### Section 4: Deterministic collision-by-collision billiard flow -/

private abbrev PairIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
private abbrev ContactIdx (n : ℕ) := (Fin n × Fin 2 × Bool) ⊕ PairIdx n

private def IntAdmissible {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x : Config n) : Prop :=
  (∀ i d, |x (i, d)| < R d - ε) ∧ ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j

private noncomputable def pairDot {n : ℕ} (x v : Config n) (i j : Fin n) : ℝ :=
  ∑ d : Fin 2, (x (i, d) - x (j, d)) * (v (i, d) - v (j, d))

private lemma separationSq_add_smul {n : ℕ} (x v : Config n) (s : ℝ) (i j : Fin n) :
    separationSq (x + s • v) i j =
      separationSq x i j + 2 * s * pairDot x v i j + s ^ 2 * separationSq v i j := by
  simp only [separationSq, pairDot, Fin.sum_univ_two]
  change ((x (i, 0) + s * v (i, 0)) - (x (j, 0) + s * v (j, 0))) ^ 2 +
      ((x (i, 1) + s * v (i, 1)) - (x (j, 1) + s * v (j, 1))) ^ 2 = _
  ring

private noncomputable def contactNormal {n : ℕ} (α : ContactIdx n) (x : Config n) : Config n :=
  match α with
  | Sum.inl (i, d, _) =>
      (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p => if p = (i, d) then 1 else 0
  | Sum.inr ⟨(i, j), _⟩ =>
      (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
        if p.1 = i then x (i, p.2) - x (j, p.2)
        else if p.1 = j then x (j, p.2) - x (i, p.2) else 0

private noncomputable def reflectContact {n : ℕ} (α : ContactIdx n) (q v : Config n) : Config n :=
  let u := contactNormal α q
  v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u

private def IsActive {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (α : ContactIdx n) (x : Config n) : Prop :=
  match α with
  | Sum.inl (i, d, true) => x (i, d) = R d - ε
  | Sum.inl (i, d, false) => x (i, d) = -(R d - ε)
  | Sum.inr ⟨(i, j), _⟩ => separationSq x i j = ε ^ 2

private def IsSeparating {n : ℕ} (α : ContactIdx n) (x v : Config n) : Prop :=
  match α with
  | Sum.inl (i, d, true) => v (i, d) < 0
  | Sum.inl (i, d, false) => 0 < v (i, d)
  | Sum.inr ⟨(i, j), _⟩ => 0 < pairDot x v i j

private def CanDepart {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x v : Config n) : Prop :=
  Admissible R ε x ∧ ∀ α : ContactIdx n, IsActive R ε α x → IsSeparating α x v

private lemma not_isActive_of_intAdmissible {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x : Config n} (hx : IntAdmissible R ε x) (α : ContactIdx n) : ¬ IsActive R ε α x := by
  intro hact
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · have h1 := abs_lt.mp (hx.1 i d)
    cases sgn <;> simp only [IsActive] at hact <;> linarith
  · have h2 := hx.2 i j (ne_of_lt hij)
    simp only [IsActive] at hact; linarith

private lemma canDepart_of_intAdmissible {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} {x v : Config n}
    (hx : IntAdmissible R ε x) : CanDepart R ε x v :=
  ⟨⟨fun i d => (hx.1 i d).le, fun i j hij => (hx.2 i j hij).le⟩,
    fun α hact => absurd hact (not_isActive_of_intAdmissible hx α)⟩

private lemma config_mk_apply {n : ℕ} (f : Fin n × Fin 2 → ℝ) (p : Fin n × Fin 2) :
    ((WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm f) p = f p := rfl

private lemma inner_contactNormal_wall {n : ℕ} (i : Fin n) (d : Fin 2) (sgn : Bool) (q v : Config n) :
    ⟪v, contactNormal (Sum.inl (i, d, sgn)) q⟫_ℝ = v (i, d) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, contactNormal, config_mk_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma norm_sq_contactNormal_wall {n : ℕ} (i : Fin n) (d : Fin 2) (sgn : Bool) (q : Config n) :
    ‖contactNormal (Sum.inl (i, d, sgn)) q‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [contactNormal]

private lemma inner_contactNormal_pair {n : ℕ} (p : PairIdx n) (q v : Config n) :
    ⟪v, contactNormal (Sum.inr p) q⟫_ℝ = pairDot q v p.1.1 p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hne : i ≠ j := ne_of_lt hij
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, contactNormal, config_mk_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ k : Fin n,
      ∑ d : Fin 2, (if k = i then q (i, d) - q (j, d) else if k = j then q (j, d) - q (i, d) else 0) * v (k, d) =
        if k = i then ∑ d : Fin 2, (q (i, d) - q (j, d)) * v (i, d)
        else if k = j then ∑ d : Fin 2, (q (j, d) - q (i, d)) * v (j, d)
        else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hne.symm]
      · simp [hki, hkj]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
  have h2 : ∑ k ∈ Finset.univ.erase i,
      (if k = i then ∑ d : Fin 2, (q (i, d) - q (j, d)) * v (i, d)
       else if k = j then ∑ d : Fin 2, (q (j, d) - q (i, d)) * v (j, d) else 0) =
      ∑ d : Fin 2, (q (j, d) - q (i, d)) * v (j, d) := by
    calc _ = ∑ k ∈ Finset.univ.erase i,
            (if k = j then ∑ d : Fin 2, (q (j, d) - q (i, d)) * v (j, d) else 0) :=
          Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
      _ = _ := by rw [Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
  rw [h2, ← Finset.sum_add_distrib]
  simp only [pairDot]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma norm_sq_contactNormal_pair {n : ℕ} (p : PairIdx n) (q : Config n) :
    ‖contactNormal (Sum.inr p) q‖ ^ 2 = 2 * separationSq q p.1.1 p.1.2 := by
  have h := inner_contactNormal_pair p q (contactNormal (Sum.inr p) q)
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hne : i ≠ j := ne_of_lt hij
  simp only [pairDot, separationSq, contactNormal, config_mk_apply, ↓reduceIte,
    if_neg hne.symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma norm_reflectContact {n : ℕ} (α : ContactIdx n) (q v : Config n) :
    ‖reflectContact α q v‖ = ‖v‖ := by
  set u := contactNormal α q
  have hsq : ‖v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u‖ ^ 2 = ‖v‖ ^ 2 := by
    by_cases hu : u = 0
    · simp [hu]
    · have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hu2]
      ring
  change ‖v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u‖ = ‖v‖
  nlinarith [norm_nonneg (v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u), norm_nonneg v]

private lemma reflectContact_smul {n : ℕ} (α : ContactIdx n) (q v : Config n) (s : ℝ) :
    reflectContact α q (s • v) = s • reflectContact α q v := by
  simp only [reflectContact, inner_smul_left, conj_trivial, smul_sub, smul_smul]
  congr 2; ring

private lemma reflectContact_neg {n : ℕ} (α : ContactIdx n) (q v : Config n) :
    reflectContact α q (-v) = -reflectContact α q v := by
  simpa using reflectContact_smul α q v (-1)

private lemma inner_reflectContact {n : ℕ} {α : ContactIdx n} {q v : Config n}
    (hu : contactNormal α q ≠ 0) :
    ⟪reflectContact α q v, contactNormal α q⟫_ℝ = -⟪v, contactNormal α q⟫_ℝ := by
  set u := contactNormal α q
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  change ⟪v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u, u⟫_ℝ = -⟪v, u⟫_ℝ
  simp only [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  field_simp [hu2]
  ring

private lemma reflectContact_involutive {n : ℕ} {α : ContactIdx n} {q v : Config n}
    (hu : contactNormal α q ≠ 0) :
    reflectContact α q (reflectContact α q v) = v := by
  set u := contactNormal α q
  have h1 : ⟪reflectContact α q v, u⟫_ℝ = -⟪v, u⟫_ℝ := inner_reflectContact hu
  change (v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u) -
    (2 * ⟪reflectContact α q v, u⟫_ℝ / ‖u‖ ^ 2) • u = v
  rw [h1, sub_sub, ← add_smul]
  have : 2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2 + 2 * -⟪v, u⟫_ℝ / ‖u‖ ^ 2 = 0 := by ring
  rw [this, zero_smul, sub_zero]

private lemma contactNormal_ne_zero_of_isActive {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    {α : ContactIdx n} {q : Config n} (hact : IsActive R ε α q) : contactNormal α q ≠ 0 := by
  intro h0
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · have := norm_sq_contactNormal_wall i d sgn q
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    norm_num at this
  · have h1 := norm_sq_contactNormal_pair ⟨(i, j), hij⟩ q
    simp only [IsActive] at hact
    rw [h0, norm_zero, zero_pow two_ne_zero, hact] at h1
    nlinarith

private lemma isContactNormal_of_isActive {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    (hR : ∀ d, ε < R d) {α : ContactIdx n} {x : Config n}
    (hact : IsActive R ε α x) : IsContactNormal R ε x (contactNormal α x) := by
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · refine Or.inl ⟨i, d, ?_, fun p => rfl⟩
    cases sgn
    · simp only [IsActive] at hact
      rw [hact, abs_neg, abs_of_pos (by linarith [hR d])]
    · simp only [IsActive] at hact
      rw [hact, abs_of_pos (by linarith [hR d])]
  · exact Or.inr ⟨i, j, ne_of_lt hij, hact, fun p => rfl⟩

private lemma isContactNormal_unique_of_unique_active {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    (hR : ∀ d, ε < R d) {α : ContactIdx n} {x : Config n}
    (huniq : ∀ β : ContactIdx n, IsActive R ε β x → β = α)
    {u' : Config n} (hu' : IsContactNormal R ε x u') :
    ∃ c : ℝ, u' = c • contactNormal α x := by
  rcases hu' with ⟨i, d, hwall, hu_eq⟩ | ⟨i, j, hij, hsep, hu_eq⟩
  · rcases abs_eq (by linarith [hR d] : 0 ≤ R d - ε) |>.mp hwall with hpos | hneg
    · have hα : Sum.inl (i, d, true) = α := huniq _ hpos
      subst hα
      refine ⟨1, ?_⟩
      ext p; simp [hu_eq, contactNormal]
    · have hα : Sum.inl (i, d, false) = α := huniq _ hneg
      subst hα
      refine ⟨1, ?_⟩
      ext p; simp [hu_eq, contactNormal]
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hα : Sum.inr ⟨(i, j), hlt⟩ = α := huniq _ hsep
      subst hα
      refine ⟨1, ?_⟩
      ext p; simp [hu_eq, contactNormal]
    · have hsep' : separationSq x j i = ε ^ 2 := by
        rw [← hsep]; simp only [separationSq]; refine Finset.sum_congr rfl fun d _ => by ring
      have hα : Sum.inr ⟨(j, i), hgt⟩ = α := huniq _ hsep'
      subst hα
      refine ⟨1, ?_⟩
      ext p
      change u' p = 1 * (contactNormal (Sum.inr ⟨(j, i), hgt⟩) x) p
      rw [one_mul, hu_eq p]
      simp only [contactNormal, config_mk_apply]
      by_cases h1 : p.1 = i
      · simp [h1, hij]
      · by_cases h2 : p.1 = j
        · simp [h2, hij.symm]
        · simp [h1, h2]

private noncomputable def hitTime {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (α : ContactIdx n)
    (x v : Config n) : ℝ≥0∞ :=
  match α with
  | Sum.inl (i, d, true) =>
      if x (i, d) < R d - ε ∧ 0 < v (i, d) then
        ENNReal.ofReal ((R d - ε - x (i, d)) / v (i, d))
      else ⊤
  | Sum.inl (i, d, false) =>
      if -(R d - ε) < x (i, d) ∧ v (i, d) < 0 then
        ENNReal.ofReal ((-(R d - ε) - x (i, d)) / v (i, d))
      else ⊤
  | Sum.inr ⟨(i, j), _⟩ =>
      let A := separationSq v i j
      let B := pairDot x v i j
      let C := separationSq x i j - ε ^ 2
      if 0 < C ∧ B < 0 ∧ 0 ≤ B ^ 2 - A * C then
        ENNReal.ofReal ((-B - Real.sqrt (B ^ 2 - A * C)) / A)
      else ⊤

private noncomputable def nextTime {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x v : Config n) : ℝ≥0∞ :=
  Finset.univ.inf fun α : ContactIdx n => hitTime R ε α x v

private lemma hitTime_pos {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (α : ContactIdx n) (x v : Config n) :
    0 < hitTime R ε α x v := by
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · cases sgn
    · simp only [hitTime]
      split_ifs with h
      · exact ENNReal.ofReal_pos.mpr (div_pos_of_neg_of_neg (by linarith [h.1]) h.2)
      · exact ENNReal.zero_lt_top
    · simp only [hitTime]
      split_ifs with h
      · exact ENNReal.ofReal_pos.mpr (div_pos (by linarith [h.1]) h.2)
      · exact ENNReal.zero_lt_top
  · simp only [hitTime]
    split_ifs with h
    · rcases h with ⟨hC, hB, hΔ⟩
      set A := separationSq v i j
      set B := pairDot x v i j
      set C := separationSq x i j - ε ^ 2
      have hA_pos : 0 < A := by
        have hcs : B ^ 2 ≤ separationSq x i j * A := by
          simp only [B, A, pairDot, separationSq, Fin.sum_univ_two]
          nlinarith [sq_nonneg ((x (i, 0) - x (j, 0)) * (v (i, 1) - v (j, 1)) -
            (x (i, 1) - x (j, 1)) * (v (i, 0) - v (j, 0)))]
        have hA0 : 0 ≤ A := Finset.sum_nonneg fun d _ => sq_nonneg _
        rcases eq_or_lt_of_le hA0 with h0 | hpos
        · rw [← h0, mul_zero] at hcs; nlinarith
        · exact hpos
      have hsq_lt : Real.sqrt (B ^ 2 - A * C) < -B := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith [mul_pos hA_pos hC]
      exact ENNReal.ofReal_pos.mpr (div_pos (by linarith) hA_pos)
    · exact ENNReal.zero_lt_top

private lemma nextTime_pos {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x v : Config n) :
    0 < nextTime R ε x v := by
  unfold nextTime
  refine Finset.induction_on (Finset.univ : Finset (ContactIdx n)) (by simp) fun α s _ ih => ?_
  simp only [Finset.inf_insert]
  exact lt_min (hitTime_pos R ε α x v) ih

private lemma hitTime_smul {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (α : ContactIdx n)
    (x v : Config n) {s : ℝ} (hs : 0 < s) :
    hitTime R ε α x (s • v) = (ENNReal.ofReal s)⁻¹ * hitTime R ε α x v := by
  have hstop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_inv : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (r / s) = (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal r := by
    intro r hr
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ENNReal.ofReal_inv_of_pos hs]
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · cases sgn
    · simp only [hitTime]
      change (if -(R d - ε) < x (i, d) ∧ s * v (i, d) < 0 then
          ENNReal.ofReal ((-(R d - ε) - x (i, d)) / (s * v (i, d))) else ⊤) = _
      have hiff : s * v (i, d) < 0 ↔ v (i, d) < 0 := mul_neg_iff.trans (by
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
        · intro h; exact Or.inl ⟨hs, h⟩)
      simp_rw [hiff]
      split_ifs with h
      · have hpos : 0 ≤ (-(R d - ε) - x (i, d)) / v (i, d) :=
          div_nonneg_of_nonpos (by linarith [h.1]) h.2.le
        rw [← hmul_inv _ hpos]
        congr 1; ring
      · rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hstop)]
    · simp only [hitTime]
      change (if x (i, d) < R d - ε ∧ 0 < s * v (i, d) then
          ENNReal.ofReal ((R d - ε - x (i, d)) / (s * v (i, d))) else ⊤) = _
      have hiff : 0 < s * v (i, d) ↔ 0 < v (i, d) := mul_pos_iff.trans (by
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
        · intro h; exact Or.inl ⟨hs, h⟩)
      simp_rw [hiff]
      split_ifs with h
      · have hpos : 0 ≤ (R d - ε - x (i, d)) / v (i, d) :=
          div_nonneg (by linarith [h.1]) h.2.le
        rw [← hmul_inv _ hpos]
        congr 1; ring
      · rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hstop)]
  · simp only [hitTime]
    have hA : separationSq (s • v) i j = s ^ 2 * separationSq v i j := by
      simp only [separationSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (s * v (i, d) - s * v (j, d)) ^ 2 = s ^ 2 * (v (i, d) - v (j, d)) ^ 2; ring
    have hB : pairDot x (s • v) i j = s * pairDot x v i j := by
      simp only [pairDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (x (i, d) - x (j, d)) * (s * v (i, d) - s * v (j, d)) =
        s * ((x (i, d) - x (j, d)) * (v (i, d) - v (j, d))); ring
    rw [hA, hB]
    have hB_iff : s * pairDot x v i j < 0 ↔ pairDot x v i j < 0 := mul_neg_iff.trans (by
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
      · intro h; exact Or.inl ⟨hs, h⟩)
    have hΔ_eq : (s * pairDot x v i j) ^ 2 - s ^ 2 * separationSq v i j * (separationSq x i j - ε ^ 2) =
        s ^ 2 * (pairDot x v i j ^ 2 - separationSq v i j * (separationSq x i j - ε ^ 2)) := by ring
    rw [hΔ_eq]
    have hΔ_iff : 0 ≤ s ^ 2 * (pairDot x v i j ^ 2 - separationSq v i j * (separationSq x i j - ε ^ 2)) ↔
        0 ≤ pairDot x v i j ^ 2 - separationSq v i j * (separationSq x i j - ε ^ 2) :=
      mul_nonneg_iff_of_pos_left (sq_pos_of_pos hs)
    simp_rw [hB_iff, hΔ_iff]
    split_ifs with h
    · rcases h with ⟨hC, hBneg, hΔ⟩
      set A := separationSq v i j
      set B := pairDot x v i j
      set C := separationSq x i j - ε ^ 2
      have hA_pos : 0 < A := by
        have hcs : B ^ 2 ≤ separationSq x i j * A := by
          simp only [B, A, pairDot, separationSq, Fin.sum_univ_two]
          nlinarith [sq_nonneg ((x (i, 0) - x (j, 0)) * (v (i, 1) - v (j, 1)) -
            (x (i, 1) - x (j, 1)) * (v (i, 0) - v (j, 0)))]
        have hA0 : 0 ≤ A := Finset.sum_nonneg fun d _ => sq_nonneg _
        rcases eq_or_lt_of_le hA0 with h0 | hpos
        · rw [← h0, mul_zero] at hcs; nlinarith
        · exact hpos
      have hsq_lt : Real.sqrt (B ^ 2 - A * C) < -B := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith [mul_pos hA_pos hC]
      have hpos : 0 ≤ (-B - Real.sqrt (B ^ 2 - A * C)) / A :=
        div_nonneg (by linarith) hA_pos.le
      rw [← hmul_inv _ hpos, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
      congr 1
      field_simp [hs.ne', hA_pos.ne']
    · rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hstop)]

private lemma nextTime_smul {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x v : Config n) {s : ℝ} (hs : 0 < s) :
    nextTime R ε x (s • v) = (ENNReal.ofReal s)⁻¹ * nextTime R ε x v := by
  unfold nextTime
  simp_rw [hitTime_smul R ε _ x v hs]
  have hinv_ne0 : (ENNReal.ofReal s)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  refine Finset.induction_on (Finset.univ : Finset (ContactIdx n)) ?_ ?_
  · simp [ENNReal.mul_top hinv_ne0]
  · intro α t _ ih
    simp only [Finset.inf_insert, ih]
    exact (Monotone.map_min (f := fun a : ℝ≥0∞ => (ENNReal.ofReal s)⁻¹ * a)
      (fun a b hab => mul_le_mul_right hab _)).symm

private lemma admissible_and_active_along_segment {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x v : Config n} (hdep : CanDepart R ε x v)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t ≤ nextTime R ε x v) :
    (∀ s ∈ Icc (0 : ℝ) t, Admissible R ε (x + s • v)) ∧
    (∀ s ∈ Ioo (0 : ℝ) t, IntAdmissible R ε (x + s • v)) ∧
    (0 < t → ∀ α : ContactIdx n, IsActive R ε α (x + t • v) ↔ hitTime R ε α x v = ENNReal.ofReal t) := by
  have hle_α : ∀ α : ContactIdx n, ENNReal.ofReal t ≤ hitTime R ε α x v :=
    fun α => ht.trans (Finset.inf_le (Finset.mem_univ α))
  have hwall_pos : ∀ (i : Fin n) (d : Fin 2) (s : ℝ), 0 ≤ s → s ≤ t →
      x (i, d) + s * v (i, d) ≤ R d - ε ∧
      (0 < s → s < t → x (i, d) + s * v (i, d) < R d - ε) ∧
      (0 < t → (x (i, d) + t * v (i, d) = R d - ε ↔ hitTime R ε (Sum.inl (i, d, true)) x v = ENNReal.ofReal t)) := by
    intro i d s hs0 hst
    have hax : x (i, d) ≤ R d - ε := (abs_le.mp (hdep.1.1 i d)).2
    have hα := hle_α (Sum.inl (i, d, true))
    simp only [hitTime] at hα ⊢
    rcases eq_or_lt_of_le hax with heq | hlt
    · have hsep : v (i, d) < 0 := hdep.2 (Sum.inl (i, d, true)) heq
      refine ⟨by nlinarith, fun hs _ => by nlinarith, fun htpos => ?_⟩
      rw [if_neg (fun h => by linarith [h.1])]
      exact ⟨fun h => by nlinarith, fun h => absurd h ENNReal.top_ne_ofReal⟩
    · by_cases hv : 0 < v (i, d)
      · rw [if_pos ⟨hlt, hv⟩] at hα ⊢
        have htle : t ≤ (R d - ε - x (i, d)) / v (i, d) :=
          (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by linarith) hv.le)).mp hα
        have hprod : t * v (i, d) ≤ R d - ε - x (i, d) := (le_div_iff₀ hv).mp htle
        refine ⟨by nlinarith, fun _ hs => by nlinarith, fun _ => ?_⟩
        rw [ENNReal.ofReal_eq_ofReal_iff (div_nonneg (by linarith) hv.le) ht0]
        rw [div_eq_iff hv.ne']
        constructor <;> intro h <;> linarith
      · rw [if_neg (fun h => hv h.2)]
        have hv' : v (i, d) ≤ 0 := not_lt.mp hv
        refine ⟨by nlinarith, fun _ _ => by nlinarith, fun _ => ?_⟩
        exact ⟨fun h => by nlinarith, fun h => absurd h ENNReal.top_ne_ofReal⟩
  have hwall_neg : ∀ (i : Fin n) (d : Fin 2) (s : ℝ), 0 ≤ s → s ≤ t →
      -(R d - ε) ≤ x (i, d) + s * v (i, d) ∧
      (0 < s → s < t → -(R d - ε) < x (i, d) + s * v (i, d)) ∧
      (0 < t → (x (i, d) + t * v (i, d) = -(R d - ε) ↔ hitTime R ε (Sum.inl (i, d, false)) x v = ENNReal.ofReal t)) := by
    intro i d s hs0 hst
    have hax : -(R d - ε) ≤ x (i, d) := (abs_le.mp (hdep.1.1 i d)).1
    have hα := hle_α (Sum.inl (i, d, false))
    simp only [hitTime] at hα ⊢
    rcases eq_or_lt_of_le hax with heq | hlt
    · have hsep : 0 < v (i, d) := hdep.2 (Sum.inl (i, d, false)) heq.symm
      refine ⟨by nlinarith, fun hs _ => by nlinarith, fun htpos => ?_⟩
      rw [if_neg (fun h => by linarith [h.1])]
      exact ⟨fun h => by nlinarith, fun h => absurd h ENNReal.top_ne_ofReal⟩
    · by_cases hv : v (i, d) < 0
      · rw [if_pos ⟨hlt, hv⟩] at hα ⊢
        have hdiv_nn : 0 ≤ (-(R d - ε) - x (i, d)) / v (i, d) :=
          div_nonneg_of_nonpos (by linarith) hv.le
        have htle : t ≤ (-(R d - ε) - x (i, d)) / v (i, d) :=
          (ENNReal.ofReal_le_ofReal_iff hdiv_nn).mp hα
        have hprod : -(R d - ε) - x (i, d) ≤ t * v (i, d) := (le_div_iff_of_neg hv).mp htle
        refine ⟨by nlinarith, fun _ hs => by nlinarith, fun _ => ?_⟩
        rw [ENNReal.ofReal_eq_ofReal_iff hdiv_nn ht0, div_eq_iff hv.ne]
        constructor <;> intro h <;> linarith
      · rw [if_neg (fun h => hv h.2)]
        have hv' : 0 ≤ v (i, d) := not_lt.mp hv
        refine ⟨by nlinarith, fun _ _ => by nlinarith, fun _ => ?_⟩
        exact ⟨fun h => by nlinarith, fun h => absurd h ENNReal.top_ne_ofReal⟩
  have hpair : ∀ (p : PairIdx n) (s : ℝ), 0 ≤ s → s ≤ t →
      ε ^ 2 ≤ separationSq (x + s • v) p.1.1 p.1.2 ∧
      (0 < s → s < t → ε ^ 2 < separationSq (x + s • v) p.1.1 p.1.2) ∧
      (0 < t → (separationSq (x + t • v) p.1.1 p.1.2 = ε ^ 2 ↔ hitTime R ε (Sum.inr p) x v = ENNReal.ofReal t)) := by
    intro p s hs0 hst
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hα := hle_α (Sum.inr ⟨(i, j), hij⟩)
    simp only [hitTime] at hα ⊢
    set A := separationSq v i j
    set B := pairDot x v i j
    set C := separationSq x i j - ε ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun d _ => sq_nonneg _
    have hC_nn : 0 ≤ C := by
      have := hdep.1.2 i j (ne_of_lt hij); dsimp only [C]; linarith
    have hquad : ∀ u : ℝ, separationSq (x + u • v) i j - ε ^ 2 = A * u ^ 2 + 2 * B * u + C := by
      intro u; rw [separationSq_add_smul]; dsimp only [A, B, C]; ring
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · have hact : separationSq x i j = ε ^ 2 := by dsimp only [C] at hC0; linarith
      have hBpos : 0 < B := hdep.2 (Sum.inr ⟨(i, j), hij⟩) hact
      rw [if_neg (fun h => by linarith [h.1])]
      refine ⟨?_, fun hs _ => ?_, fun htpos => ?_⟩
      · have := hquad s; nlinarith [mul_nonneg hA_nn (sq_nonneg s)]
      · have := hquad s; nlinarith [mul_nonneg hA_nn (sq_nonneg s)]
      · constructor
        · intro heq; have := hquad t; nlinarith [mul_nonneg hA_nn (sq_nonneg t)]
        · intro htop; exact absurd htop ENNReal.top_ne_ofReal
    · by_cases hcond : B < 0 ∧ 0 ≤ B ^ 2 - A * C
      · rcases hcond with ⟨hBneg, hΔ⟩
        rw [if_pos ⟨hCpos, hBneg, hΔ⟩] at hα ⊢
        have hA_pos : 0 < A := by
          have hcs : B ^ 2 ≤ separationSq x i j * A := by
            simp only [B, A, pairDot, separationSq, Fin.sum_univ_two]
            nlinarith [sq_nonneg ((x (i, 0) - x (j, 0)) * (v (i, 1) - v (j, 1)) -
              (x (i, 1) - x (j, 1)) * (v (i, 0) - v (j, 0)))]
          rcases eq_or_lt_of_le hA_nn with h0 | hpos
          · rw [← h0, mul_zero] at hcs; nlinarith
          · exact hpos
        set r₁ := (-B - Real.sqrt (B ^ 2 - A * C)) / A
        set r₂ := (-B + Real.sqrt (B ^ 2 - A * C)) / A
        have hsq_lt : Real.sqrt (B ^ 2 - A * C) < -B := by
          rw [Real.sqrt_lt' (by linarith)]; nlinarith [mul_pos hA_pos hCpos]
        have hr1_pos : 0 < r₁ := div_pos (by linarith) hA_pos
        have hr1_le_r2 : r₁ ≤ r₂ :=
          div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (B ^ 2 - A * C)]) hA_pos.le
        have htle : t ≤ r₁ := (ENNReal.ofReal_le_ofReal_iff hr1_pos.le).mp hα
        have hfac : ∀ u : ℝ, A * u ^ 2 + 2 * B * u + C = A * (u - r₁) * (u - r₂) := by
          intro u
          have hsq : Real.sqrt (B ^ 2 - A * C) ^ 2 = B ^ 2 - A * C := Real.sq_sqrt hΔ
          dsimp only [r₁, r₂]
          field_simp [hA_pos.ne']
          linear_combination hsq
        refine ⟨?_, fun _ hs => ?_, fun _ => ?_⟩
        · have := hquad s; rw [hfac s] at this
          have h1 : s - r₁ ≤ 0 := by linarith
          have h2 : s - r₂ ≤ 0 := by linarith
          nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
        · have := hquad s; rw [hfac s] at this
          have h1 : s - r₁ < 0 := by linarith
          have h2 : s - r₂ < 0 := by linarith
          nlinarith [mul_pos_of_neg_of_neg h1 h2]
        · rw [ENNReal.ofReal_eq_ofReal_iff hr1_pos.le ht0]
          have := hquad t; rw [hfac t] at this
          constructor
          · intro heq
            have hprod0 : (t - r₁) * (t - r₂) = 0 := by
              have : A * ((t - r₁) * (t - r₂)) = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left hA_pos.ne'
            rcases mul_eq_zero.mp hprod0 with h1 | h2
            · linarith
            · linarith
          · intro heq; subst heq; linarith
      · rw [if_neg (fun h => hcond ⟨h.2.1, h.2.2⟩)]
        have hpos_all : ∀ u : ℝ, 0 ≤ u → 0 < A * u ^ 2 + 2 * B * u + C := by
          intro u hu
          by_cases hB : B < 0
          · have hΔ_neg : B ^ 2 - A * C < 0 := not_le.mp fun h => hcond ⟨hB, h⟩
            have hA_pos : 0 < A := by
              rcases eq_or_lt_of_le hA_nn with h0 | hpos
              · rw [← h0, zero_mul, sub_zero] at hΔ_neg; nlinarith [sq_nonneg B]
              · exact hpos
            have : A * (A * u ^ 2 + 2 * B * u + C) = (A * u + B) ^ 2 + (A * C - B ^ 2) := by ring
            nlinarith [sq_nonneg (A * u + B)]
          · have hBnn : 0 ≤ B := not_lt.mp hB
            nlinarith [mul_nonneg hA_nn (sq_nonneg u)]
        refine ⟨by have := hquad s; linarith [hpos_all s hs0],
          fun _ _ => by have := hquad s; linarith [hpos_all s hs0], fun _ => ?_⟩
        exact ⟨fun heq => by have := hquad t; linarith [hpos_all t ht0],
          fun htop => absurd htop ENNReal.top_ne_ofReal⟩
  refine ⟨fun s hs => ⟨fun i d => ?_, fun i j hij => ?_⟩,
          fun s hs => ⟨fun i d => ?_, fun i j hij => ?_⟩,
          fun htpos α => ?_⟩
  · exact abs_le.mpr ⟨(hwall_neg i d s hs.1 hs.2).1, (hwall_pos i d s hs.1 hs.2).1⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hpair ⟨(i, j), hlt⟩ s hs.1 hs.2).1
    · have hsym : separationSq (x + s • v) i j = separationSq (x + s • v) j i := by
        simp only [separationSq]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hsym]; exact (hpair ⟨(j, i), hgt⟩ s hs.1 hs.2).1
  · exact abs_lt.mpr ⟨(hwall_neg i d s hs.1.le hs.2.le).2.1 hs.1 hs.2,
      (hwall_pos i d s hs.1.le hs.2.le).2.1 hs.1 hs.2⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hpair ⟨(i, j), hlt⟩ s hs.1.le hs.2.le).2.1 hs.1 hs.2
    · have hsym : separationSq (x + s • v) i j = separationSq (x + s • v) j i := by
        simp only [separationSq]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hsym]; exact (hpair ⟨(j, i), hgt⟩ s hs.1.le hs.2.le).2.1 hs.1 hs.2
  · rcases α with ⟨i, d, sgn⟩ | p
    · cases sgn
      · exact (hwall_neg i d t ht0 le_rfl).2.2 htpos
      · exact (hwall_pos i d t ht0 le_rfl).2.2 htpos
    · exact (hpair p t ht0 le_rfl).2.2 htpos

private lemma canDepart_after_reflection {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    (hε : 0 < ε) {x v : Config n} (hdep : CanDepart R ε x v)
    {α : ContactIdx n} {t : ℝ} (htpos : 0 < t)
    (hhit : hitTime R ε α x v = ENNReal.ofReal t)
    (huniq : ∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v)
    (htrans : ⟪v, contactNormal α (x + t • v)⟫_ℝ ≠ 0) :
    CanDepart R ε (x + t • v) (reflectContact α (x + t • v) v) := by
  have hnext : nextTime R ε x v = ENNReal.ofReal t := by
    rw [← hhit]
    refine le_antisymm (Finset.inf_le (Finset.mem_univ α)) (Finset.le_inf fun β _ => ?_)
    by_cases hβα : β = α
    · subst hβα; exact le_rfl
    · exact (huniq β hβα).le
  have hseg := admissible_and_active_along_segment hdep htpos.le hnext.ge
  set q := x + t • v
  set v' := reflectContact α q v
  have hadm_q : Admissible R ε q := hseg.1 t ⟨htpos.le, le_rfl⟩
  have hact_iff : ∀ β, IsActive R ε β q ↔ β = α := by
    intro β
    rw [hseg.2.2 htpos β]
    constructor
    · intro hβ
      by_contra hne
      have := huniq β hne
      rw [hhit, hβ] at this
      exact lt_irrefl _ this
    · rintro rfl; exact hhit
  refine ⟨hadm_q, fun β hβ => ?_⟩
  have hβα : β = α := (hact_iff β).mp hβ
  subst hβα
  rcases β with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · have hu0 : contactNormal (Sum.inl (i, d, sgn)) q ≠ 0 :=
      contactNormal_ne_zero_of_isActive hε hβ
    have href : v' (i, d) = -v (i, d) := by
      have h1 := inner_reflectContact (v := v) hu0
      rwa [inner_contactNormal_wall, inner_contactNormal_wall] at h1
    cases sgn
    · simp only [hitTime] at hhit
      split_ifs at hhit with h
      · simp only [IsSeparating]; linarith [h.2, href]
      · exact absurd hhit ENNReal.top_ne_ofReal
    · simp only [hitTime] at hhit
      split_ifs at hhit with h
      · simp only [IsSeparating]; linarith [h.2, href]
      · exact absurd hhit ENNReal.top_ne_ofReal
  · have hu0 : contactNormal (Sum.inr ⟨(i, j), hij⟩) q ≠ 0 :=
      contactNormal_ne_zero_of_isActive hε hβ
    have href : pairDot q v' i j = -pairDot q v i j := by
      have h1 := inner_reflectContact (v := v) hu0
      rwa [inner_contactNormal_pair, inner_contactNormal_pair] at h1
    have hdot_le : pairDot q v i j ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set b := pairDot q v i j
      set a := separationSq v i j
      have ha : 0 ≤ a := Finset.sum_nonneg fun d _ => sq_nonneg _
      have hact_q : separationSq q i j = ε ^ 2 := (hact_iff _).mpr rfl
      set r := min t (b / (a + 1))
      have hr_pos : 0 < r := lt_min htpos (div_pos hpos (by linarith))
      have hr_le : r ≤ t := min_le_left _ _
      have hra : r * a < b := by
        have h1 : r ≤ b / (a + 1) := min_le_right _ _
        have h2 : r * (a + 1) ≤ b := (le_div_iff₀ (by linarith)).mp h1
        linarith
      have hpt : x + (t - r) • v = q + (-r) • v := by
        dsimp only [q]; rw [add_assoc, ← add_smul, sub_eq_add_neg]
      have hadm_r := (hseg.1 (t - r) ⟨by linarith, by linarith⟩).2 i j (ne_of_lt hij)
      rw [hpt, separationSq_add_smul, hact_q] at hadm_r
      nlinarith
    have hdot_ne : pairDot q v i j ≠ 0 := by
      rwa [← inner_contactNormal_pair ⟨(i, j), hij⟩ q v]
    have hdot_lt : pairDot q v i j < 0 := lt_of_le_of_ne hdot_le hdot_ne
    simp only [IsSeparating]
    linarith

private abbrev StepState (n : ℕ) := Config n × Config n × ℝ × Fin 3

private noncomputable def stepOnce {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (st : StepState n) : StepState n :=
  if st.2.2.2 ≠ 0 then st
  else
    let x := st.1
    let v := st.2.1
    let t := st.2.2.1
    if ENNReal.ofReal t ≤ nextTime R ε x v then
      (x + t • v, v, 0, 1)
    else
      let contacts : List (ContactIdx n) := (Finset.univ : Finset (ContactIdx n)).toList
      contacts.foldr (fun α acc =>
        if hitTime R ε α x v < ENNReal.ofReal t ∧
           (∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v) ∧
           ⟪v, contactNormal α (x + (hitTime R ε α x v).toReal • v)⟫_ℝ ≠ 0 then
          let t₁ := (hitTime R ε α x v).toReal
          let q := x + t₁ • v
          (q, reflectContact α q v, t - t₁, 0)
        else acc) (0, 0, 0, 2)

private lemma measurable_contactNormal {n : ℕ} (α : ContactIdx n) :
    Measurable (contactNormal α : Config n → Config n) := by
  refine Continuous.measurable ?_
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · exact continuous_const
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 2 => ℝ)).comp (continuous_pi fun p => ?_)
    by_cases h1 : p.1 = i
    · simp only [h1, ↓reduceIte]
      exact (EuclideanSpace.proj (i, p.2)).continuous.sub (EuclideanSpace.proj (j, p.2)).continuous
    · by_cases h2 : p.1 = j
      · have hji : j ≠ i := ne_of_gt hij
        simp only [h2, hji, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (j, p.2)).continuous.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (i, p.2)).continuous
      · simp only [h1, h2, ↓reduceIte]; exact continuous_const

private lemma measurable_reflectContact {n : ℕ} (α : ContactIdx n) :
    Measurable (fun z : Config n × Config n => reflectContact α z.1 z.2) := by
  have hu : Measurable (fun z : Config n × Config n => contactNormal α z.1) :=
    (measurable_contactNormal α).comp measurable_fst
  have hinn : Measurable (fun z : Config n × Config n => ⟪z.2, contactNormal α z.1⟫_ℝ) :=
    continuous_inner.measurable.comp (measurable_snd.prodMk hu)
  have hnorm : Measurable (fun z : Config n × Config n => ‖contactNormal α z.1‖ ^ 2) :=
    (hu.norm).pow_const 2
  exact measurable_snd.sub (((hinn.const_mul 2).div hnorm).smul hu)

private lemma measurable_separationSq {n : ℕ} (i j : Fin n) :
    Measurable (fun x : Config n => separationSq x i j) := by
  refine Finset.measurable_sum _ fun d _ => ?_
  exact (((EuclideanSpace.proj (i, d)).continuous.sub
    (EuclideanSpace.proj (j, d)).continuous).pow 2).measurable

private lemma measurable_pairDot {n : ℕ} (i j : Fin n) :
    Measurable (fun z : Config n × Config n => pairDot z.1 z.2 i j) := by
  refine Finset.measurable_sum _ fun d _ => ?_
  have h1 : Measurable (fun z : Config n × Config n => z.1 (i, d) - z.1 (j, d)) :=
    ((EuclideanSpace.proj (i, d)).continuous.sub (EuclideanSpace.proj (j, d)).continuous).measurable.comp measurable_fst
  have h2 : Measurable (fun z : Config n × Config n => z.2 (i, d) - z.2 (j, d)) :=
    ((EuclideanSpace.proj (i, d)).continuous.sub (EuclideanSpace.proj (j, d)).continuous).measurable.comp measurable_snd
  exact h1.mul h2

private lemma measurable_hitTime {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (α : ContactIdx n) :
    Measurable (fun z : Config n × Config n => hitTime R ε α z.1 z.2) := by
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · have hx : Measurable (fun z : Config n × Config n => z.1 (i, d)) :=
      (EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_fst
    have hv : Measurable (fun z : Config n × Config n => z.2 (i, d)) :=
      (EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_snd
    cases sgn
    · simp only [hitTime]
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const hx).inter (measurableSet_lt hv measurable_const)
      · exact ENNReal.measurable_ofReal.comp ((measurable_const.sub hx).div hv)
    · simp only [hitTime]
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt hx measurable_const).inter (measurableSet_lt measurable_const hv)
      · exact ENNReal.measurable_ofReal.comp ((measurable_const.sub hx).div hv)
  · simp only [hitTime]
    have hA : Measurable (fun z : Config n × Config n => separationSq z.2 i j) :=
      (measurable_separationSq i j).comp measurable_snd
    have hB : Measurable (fun z : Config n × Config n => pairDot z.1 z.2 i j) :=
      measurable_pairDot i j
    have hC : Measurable (fun z : Config n × Config n => separationSq z.1 i j - ε ^ 2) :=
      ((measurable_separationSq i j).comp measurable_fst).sub measurable_const
    have hΔ : Measurable (fun z : Config n × Config n =>
        pairDot z.1 z.2 i j ^ 2 - separationSq z.2 i j * (separationSq z.1 i j - ε ^ 2)) :=
      (hB.pow_const 2).sub (hA.mul hC)
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const hC).inter
        ((measurableSet_lt hB measurable_const).inter (measurableSet_le measurable_const hΔ))
    · exact ENNReal.measurable_ofReal.comp ((hB.neg.sub (Real.continuous_sqrt.measurable.comp hΔ)).div hA)

private lemma measurable_nextTime {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) :
    Measurable (fun z : Config n × Config n => nextTime R ε z.1 z.2) := by
  unfold nextTime
  refine Finset.induction_on (Finset.univ : Finset (ContactIdx n)) ?_ ?_
  · simp [measurable_const]
  · intro α s _ ih
    simp only [Finset.inf_insert]
    exact (measurable_hitTime R ε α).min ih

private lemma measurable_stepOnce {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) :
    Measurable (stepOnce R ε : StepState n → StepState n) := by
  have hx : Measurable (fun st : StepState n => st.1) := measurable_fst
  have hv : Measurable (fun st : StepState n => st.2.1) := measurable_fst.comp measurable_snd
  have ht : Measurable (fun st : StepState n => st.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hs : Measurable (fun st : StepState n => st.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hxv : Measurable (fun st : StepState n => (st.1, st.2.1)) := hx.prodMk hv
  unfold stepOnce
  refine Measurable.ite (measurableSet_eq_fun hs measurable_const).compl measurable_id ?_
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_le (ENNReal.measurable_ofReal.comp ht)
      ((measurable_nextTime R ε).comp hxv)
  · exact (hx.add (ht.smul hv)).prodMk (hv.prodMk (measurable_const.prodMk measurable_const))
  · suffices ∀ l : List (ContactIdx n),
        Measurable (fun st : StepState n => l.foldr (fun α acc =>
          if hitTime R ε α st.1 st.2.1 < ENNReal.ofReal st.2.2.1 ∧
             (∀ β : ContactIdx n, β ≠ α → hitTime R ε α st.1 st.2.1 < hitTime R ε β st.1 st.2.1) ∧
             ⟪st.2.1, contactNormal α (st.1 + (hitTime R ε α st.1 st.2.1).toReal • st.2.1)⟫_ℝ ≠ 0 then
            let t₁ := (hitTime R ε α st.1 st.2.1).toReal
            let q := st.1 + t₁ • st.2.1
            (q, reflectContact α q st.2.1, st.2.2.1 - t₁, (0 : Fin 3))
          else acc) (0, 0, 0, (2 : Fin 3))) by
      exact this _
    intro l
    induction l with
    | nil => exact measurable_const
    | cons α tl ih =>
      simp only [List.foldr_cons]
      have hα : Measurable (fun st : StepState n => hitTime R ε α st.1 st.2.1) :=
        (measurable_hitTime R ε α).comp hxv
      have ht₁ : Measurable (fun st : StepState n => (hitTime R ε α st.1 st.2.1).toReal) :=
        ENNReal.measurable_toReal.comp hα
      have hq : Measurable (fun st : StepState n =>
          st.1 + (hitTime R ε α st.1 st.2.1).toReal • st.2.1) :=
        hx.add (ht₁.smul hv)
      have hcond1 : MeasurableSet {st : StepState n | hitTime R ε α st.1 st.2.1 < ENNReal.ofReal st.2.2.1} :=
        measurableSet_lt hα (ENNReal.measurable_ofReal.comp ht)
      have hcond2 : MeasurableSet {st : StepState n |
          ∀ β : ContactIdx n, β ≠ α → hitTime R ε α st.1 st.2.1 < hitTime R ε β st.1 st.2.1} := by
        have heq : {st : StepState n | ∀ β : ContactIdx n, β ≠ α →
              hitTime R ε α st.1 st.2.1 < hitTime R ε β st.1 st.2.1} =
            ⋂ β : ContactIdx n, ⋂ (_ : β ≠ α),
              {st : StepState n | hitTime R ε α st.1 st.2.1 < hitTime R ε β st.1 st.2.1} := by
          ext st; simp
        rw [heq]
        exact MeasurableSet.iInter fun β => MeasurableSet.iInter fun _ =>
          measurableSet_lt hα ((measurable_hitTime R ε β).comp hxv)
      have hcond3 : MeasurableSet {st : StepState n |
          ⟪st.2.1, contactNormal α (st.1 + (hitTime R ε α st.1 st.2.1).toReal • st.2.1)⟫_ℝ ≠ 0} := by
        have hinn : Measurable (fun st : StepState n =>
            ⟪st.2.1, contactNormal α (st.1 + (hitTime R ε α st.1 st.2.1).toReal • st.2.1)⟫_ℝ) :=
          continuous_inner.measurable.comp (hv.prodMk ((measurable_contactNormal α).comp hq))
        exact (measurableSet_eq_fun hinn measurable_const).compl
      refine Measurable.ite (hcond1.inter (hcond2.inter hcond3)) ?_ ih
      have href : Measurable (fun st : StepState n =>
          reflectContact α (st.1 + (hitTime R ε α st.1 st.2.1).toReal • st.2.1) st.2.1) :=
        (measurable_reflectContact α).comp (hq.prodMk hv)
      exact hq.prodMk (href.prodMk ((ht.sub ht₁).prodMk measurable_const))

private lemma foldr_unique_hit {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x v : Config n) (t : ℝ)
    (l : List (ContactIdx n)) (α : ContactIdx n) (hmem : α ∈ l)
    (h1 : hitTime R ε α x v < ENNReal.ofReal t)
    (h2 : ∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v)
    (h3 : ⟪v, contactNormal α (x + (hitTime R ε α x v).toReal • v)⟫_ℝ ≠ 0) :
    l.foldr (fun γ acc =>
      if hitTime R ε γ x v < ENNReal.ofReal t ∧
         (∀ β : ContactIdx n, β ≠ γ → hitTime R ε γ x v < hitTime R ε β x v) ∧
         ⟪v, contactNormal γ (x + (hitTime R ε γ x v).toReal • v)⟫_ℝ ≠ 0 then
        let t₁ := (hitTime R ε γ x v).toReal
        let q := x + t₁ • v
        (q, reflectContact γ q v, t - t₁, (0 : Fin 3))
      else acc) (0, 0, 0, (2 : Fin 3)) =
    (x + (hitTime R ε α x v).toReal • v,
      reflectContact α (x + (hitTime R ε α x v).toReal • v) v,
      t - (hitTime R ε α x v).toReal, 0) := by
  induction l with
  | nil => simp at hmem
  | cons γ tl ih =>
    simp only [List.foldr_cons]
    by_cases hγα : γ = α
    · subst hγα; rw [if_pos ⟨h1, h2, h3⟩]
    · have hnot : ¬ (hitTime R ε γ x v < ENNReal.ofReal t ∧
          (∀ β : ContactIdx n, β ≠ γ → hitTime R ε γ x v < hitTime R ε β x v) ∧
          ⟪v, contactNormal γ (x + (hitTime R ε γ x v).toReal • v)⟫_ℝ ≠ 0) := by
        rintro ⟨_, hγ2, _⟩
        exact lt_asymm (h2 γ hγα) (hγ2 α (Ne.symm hγα))
      rw [if_neg hnot]
      exact ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm hγα))

private lemma foldr_eq_either {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x v : Config n) (t : ℝ)
    (l : List (ContactIdx n)) :
    (l.foldr (fun γ acc =>
      if hitTime R ε γ x v < ENNReal.ofReal t ∧
         (∀ β : ContactIdx n, β ≠ γ → hitTime R ε γ x v < hitTime R ε β x v) ∧
         ⟪v, contactNormal γ (x + (hitTime R ε γ x v).toReal • v)⟫_ℝ ≠ 0 then
        let t₁ := (hitTime R ε γ x v).toReal
        let q := x + t₁ • v
        (q, reflectContact γ q v, t - t₁, (0 : Fin 3))
      else acc) (0, 0, 0, (2 : Fin 3))).2.2.2 = 2 ∨
    ∃ α ∈ l,
      hitTime R ε α x v < ENNReal.ofReal t ∧
      (∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v) ∧
      ⟪v, contactNormal α (x + (hitTime R ε α x v).toReal • v)⟫_ℝ ≠ 0 ∧
      l.foldr (fun γ acc =>
        if hitTime R ε γ x v < ENNReal.ofReal t ∧
           (∀ β : ContactIdx n, β ≠ γ → hitTime R ε γ x v < hitTime R ε β x v) ∧
           ⟪v, contactNormal γ (x + (hitTime R ε γ x v).toReal • v)⟫_ℝ ≠ 0 then
          let t₁ := (hitTime R ε γ x v).toReal
          let q := x + t₁ • v
          (q, reflectContact γ q v, t - t₁, (0 : Fin 3))
        else acc) (0, 0, 0, (2 : Fin 3)) =
      (x + (hitTime R ε α x v).toReal • v,
        reflectContact α (x + (hitTime R ε α x v).toReal • v) v,
        t - (hitTime R ε α x v).toReal, 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons γ tl ih =>
    simp only [List.foldr_cons]
    split_ifs with h
    · exact Or.inr ⟨γ, List.mem_cons_self, h.1, h.2.1, h.2.2, rfl⟩
    · rcases ih with hfail | ⟨α, hmem, h1, h2, h3, heq⟩
      · exact Or.inl hfail
      · exact Or.inr ⟨α, List.mem_cons_of_mem _ hmem, h1, h2, h3, heq⟩

private lemma stepOnce_done_fixed {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (st : StepState n)
    (h : st.2.2.2 ≠ 0) : stepOnce R ε st = st := by
  simp [stepOnce, h]

private lemma stepOnce_iterate_done {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (st : StepState n) (k m : ℕ)
    (h : ((stepOnce R ε)^[k] st).2.2.2 ≠ 0) (hkm : k ≤ m) :
    (stepOnce R ε)^[m] st = (stepOnce R ε)^[k] st := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih (by omega)]
    exact stepOnce_done_fixed R ε _ h

private lemma reaches_prepend {n : ℕ} {R : Fin 2 → ℝ} {ε t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    {x v q v' y u : Config n}
    (hq : q = x + t₁ • v)
    (hadm : ∀ s ∈ Icc (0 : ℝ) t₁, Admissible R ε (x + s • v))
    (hu : IsContactNormal R ε q u)
    (hne : ⟪v, u⟫_ℝ ≠ 0)
    (huniq : ∀ u', IsContactNormal R ε q u' → ∃ c : ℝ, u' = c • u)
    (hv' : v' = v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u)
    (hrest : Reaches R ε t₂ q v' y) :
    Reaches R ε (t₁ + t₂) x v y := by
  rcases hrest with ⟨m, t, qs, ws, hmono, ht0, ht_last, hq0, hqy, hw0, hseg, hcol⟩
  let t' : Fin (m + 3) → ℝ := Fin.cons 0 (fun i => t₁ + t i)
  let q' : Fin (m + 3) → Config n := Fin.cons x qs
  let w' : Fin (m + 2) → Config n := Fin.cons v ws
  refine ⟨m + 1, t', q', w', ?_, rfl, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : ℝ) < t₁ + t 0; rw [ht0]; linarith
    · change t₁ + t j.castSucc < t₁ + t j.succ
      linarith [hmono j.castSucc_lt_succ]
  · change t₁ + t (Fin.last (m + 1)) = t₁ + t₂; rw [ht_last]
  · exact hqy
  · intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨?_, fun s hs => ?_⟩
      · change qs 0 = x + (t₁ + t 0 - 0) • v
        rw [hq0, ht0, add_zero, sub_zero, hq]
      · change Admissible R ε (x + (s - 0) • v)
        rw [sub_zero]
        have hs' : s ∈ Icc (0 : ℝ) t₁ := by
          change s ∈ Icc (0 : ℝ) (t₁ + t 0) at hs; rw [ht0, add_zero] at hs; exact hs
        exact hadm s hs'
    · obtain ⟨hstep, hseg_adm⟩ := hseg j
      refine ⟨?_, fun s hs => ?_⟩
      · change qs j.succ = qs j.castSucc + ((t₁ + t j.succ) - (t₁ + t j.castSucc)) • ws j
        rw [add_sub_add_left_eq_sub]; exact hstep
      · change Admissible R ε (qs j.castSucc + (s - (t₁ + t j.castSucc)) • ws j)
        have hs' : s - t₁ ∈ Icc (t j.castSucc) (t j.succ) := by
          change t₁ + t j.castSucc ≤ s ∧ s ≤ t₁ + t j.succ at hs
          exact ⟨by linarith, by linarith⟩
        have hsub : s - (t₁ + t j.castSucc) = (s - t₁) - t j.castSucc := by ring
        rw [hsub]
        exact hseg_adm (s - t₁) hs'
  · intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨u, ?_, hne, ?_, ?_⟩
      · change IsContactNormal R ε (qs 0) u; rwa [hq0]
      · intro u' hu'; change IsContactNormal R ε (qs 0) u' at hu'; rw [hq0] at hu'; exact huniq u' hu'
      · change ws 0 = v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u; rw [hw0]; exact hv'
    · exact hcol j

private lemma reaches_zero_collisions {n : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} (hT : 0 < T)
    {x v : Config n} (hadm : ∀ s ∈ Icc (0 : ℝ) T, Admissible R ε (x + s • v)) :
    Reaches R ε T x v (x + T • v) := by
  refine ⟨0, ![0, T], ![x, x + T • v], ![v], ?_, rfl, rfl, rfl, rfl, rfl, ?_, fun k => Fin.elim0 k⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i; exact hT
  · intro k; fin_cases k
    refine ⟨by simp, fun s hs => ?_⟩
    simpa using hadm s hs

private lemma reaches_of_stepOnce_done {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hR : ∀ d, ε < R d) :
    ∀ (k : ℕ) (x v : Config n) (t : ℝ), 0 < t → CanDepart R ε x v →
      ((stepOnce R ε)^[k] (x, v, t, 0)).2.2.2 = 1 →
      Reaches R ε t x v ((stepOnce R ε)^[k] (x, v, t, 0)).1 := by
  intro k
  induction k with
  | zero => intro x v t _ _ h; simp at h
  | succ k ih =>
    intro x v t ht hdep hdone
    rw [Function.iterate_succ_apply] at hdone ⊢
    by_cases hle : ENNReal.ofReal t ≤ nextTime R ε x v
    · have hst : stepOnce R ε (x, v, t, 0) = (x + t • v, v, 0, 1) := by
        simp [stepOnce, hle]
      rw [hst] at hdone ⊢
      have hfix := stepOnce_iterate_done R ε (x + t • v, v, 0, 1) 0 k (by simp) (Nat.zero_le k)
      rw [hfix]
      exact reaches_zero_collisions ht
        (admissible_and_active_along_segment hdep ht.le hle).1
    · have hst_eq : stepOnce R ε (x, v, t, 0) =
          (Finset.univ : Finset (ContactIdx n)).toList.foldr (fun α acc =>
            if hitTime R ε α x v < ENNReal.ofReal t ∧
               (∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v) ∧
               ⟪v, contactNormal α (x + (hitTime R ε α x v).toReal • v)⟫_ℝ ≠ 0 then
              let t₁ := (hitTime R ε α x v).toReal
              let q := x + t₁ • v
              (q, reflectContact α q v, t - t₁, (0 : Fin 3))
            else acc) (0, 0, 0, (2 : Fin 3)) := by
        simp [stepOnce, hle]
      rcases foldr_eq_either R ε x v t (Finset.univ : Finset (ContactIdx n)).toList with
        hfail | ⟨α, _, h1, h2, h3, hfold⟩
      · rw [← hst_eq] at hfail
        have hfix := stepOnce_iterate_done R ε (stepOnce R ε (x, v, t, 0)) 0 k
          (by simp [hfail]) (Nat.zero_le k)
        rw [hfix, Function.iterate_zero_apply, hfail] at hdone
        exact absurd hdone (by decide)
      · rw [hst_eq, hfold] at hdone ⊢
        set t₁ := (hitTime R ε α x v).toReal
        set q := x + t₁ • v
        set v' := reflectContact α q v
        have hlt_top : hitTime R ε α x v ≠ ⊤ := ne_top_of_lt (h1.trans_le le_top)
        have hhit : hitTime R ε α x v = ENNReal.ofReal t₁ := (ENNReal.ofReal_toReal hlt_top).symm
        have ht₁_pos : 0 < t₁ := ENNReal.toReal_pos (hitTime_pos R ε α x v).ne' hlt_top
        have ht₁_lt : t₁ < t := by
          have := h1; rw [hhit] at this
          exact (ENNReal.ofReal_lt_ofReal_iff ht).mp this
        have hnext : nextTime R ε x v = ENNReal.ofReal t₁ := by
          rw [← hhit]
          refine le_antisymm (Finset.inf_le (Finset.mem_univ α)) (Finset.le_inf fun β _ => ?_)
          by_cases hβα : β = α
          · subst hβα; exact le_rfl
          · exact (h2 β hβα).le
        have hseg := admissible_and_active_along_segment hdep ht₁_pos.le hnext.ge
        have hdep' : CanDepart R ε q v' :=
          canDepart_after_reflection hε hdep ht₁_pos hhit h2 h3
        have hrest := ih q v' (t - t₁) (by linarith) hdep' hdone
        have hact_α : IsActive R ε α q := (hseg.2.2 ht₁_pos α).mpr hhit
        have huniq_act : ∀ β, IsActive R ε β q → β = α := by
          intro β hβ
          have hβ' := (hseg.2.2 ht₁_pos β).mp hβ
          by_contra hne
          have := h2 β hne
          rw [hhit, hβ'] at this
          exact lt_irrefl _ this
        have hprep := reaches_prepend ht₁_pos rfl hseg.1
          (isContactNormal_of_isActive hR hact_α) h3
          (fun u' hu' => isContactNormal_unique_of_unique_active hR huniq_act hu')
          rfl hrest
        rwa [add_sub_cancel] at hprep

private lemma stepOnce_done_scale_mono {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} {s : ℝ} (hs : 0 < s) :
    ∀ (k : ℕ) (x v : Config n) (t₁ t₂ : ℝ), 0 < t₁ → 0 < t₂ → t₂ ≤ s * t₁ →
      ((stepOnce R ε)^[k] (x, s • v, t₁, 0)).2.2.2 = 1 →
      ∃ m : ℕ, ((stepOnce R ε)^[m] (x, v, t₂, 0)).2.2.2 = 1 := by
  intro k
  induction k with
  | zero => intro x v t₁ t₂ _ _ _ h; simp at h
  | succ k ih =>
    intro x v t₁ t₂ ht₁ ht₂ hle_t hdone
    rw [Function.iterate_succ_apply] at hdone
    by_cases hle1 : ENNReal.ofReal t₁ ≤ nextTime R ε x (s • v)
    · have hle2 : ENNReal.ofReal t₂ ≤ nextTime R ε x v := by
        rw [nextTime_smul R ε x v hs] at hle1
        have hmul : ENNReal.ofReal s * ENNReal.ofReal t₁ ≤
            ENNReal.ofReal s * ((ENNReal.ofReal s)⁻¹ * nextTime R ε x v) :=
          mul_le_mul_right hle1 (ENNReal.ofReal s)
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top,
          one_mul, ← ENNReal.ofReal_mul hs.le] at hmul
        exact (ENNReal.ofReal_le_ofReal hle_t).trans hmul
      refine ⟨1, ?_⟩
      simp [stepOnce, hle2]
    · have hst_eq : stepOnce R ε (x, s • v, t₁, 0) =
          (Finset.univ : Finset (ContactIdx n)).toList.foldr (fun α acc =>
            if hitTime R ε α x (s • v) < ENNReal.ofReal t₁ ∧
               (∀ β : ContactIdx n, β ≠ α → hitTime R ε α x (s • v) < hitTime R ε β x (s • v)) ∧
               ⟪s • v, contactNormal α (x + (hitTime R ε α x (s • v)).toReal • (s • v))⟫_ℝ ≠ 0 then
              let τ := (hitTime R ε α x (s • v)).toReal
              let q := x + τ • (s • v)
              (q, reflectContact α q (s • v), t₁ - τ, (0 : Fin 3))
            else acc) (0, 0, 0, (2 : Fin 3)) := by
        simp [stepOnce, hle1]
      rcases foldr_eq_either R ε x (s • v) t₁ (Finset.univ : Finset (ContactIdx n)).toList with
        hfail | ⟨α, _, h1, h2, h3, hfold⟩
      · rw [← hst_eq] at hfail
        have hfix := stepOnce_iterate_done R ε (stepOnce R ε (x, s • v, t₁, 0)) 0 k
          (by simp [hfail]) (Nat.zero_le k)
        rw [hfix, Function.iterate_zero_apply, hfail] at hdone
        exact absurd hdone (by decide)
      · rw [hst_eq, hfold] at hdone
        set τ₁ := (hitTime R ε α x (s • v)).toReal
        have hlt_top1 : hitTime R ε α x (s • v) ≠ ⊤ := ne_top_of_lt (h1.trans_le le_top)
        have hhit_v : hitTime R ε α x v = ENNReal.ofReal s * hitTime R ε α x (s • v) := by
          rw [hitTime_smul R ε α x v hs, ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top, one_mul]
        have hlt_top2 : hitTime R ε α x v ≠ ⊤ := by
          rw [hhit_v]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_top1
        have hτ2 : (hitTime R ε α x v).toReal = s * τ₁ := by
          rw [hhit_v, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]
        have hq_eq : x + (hitTime R ε α x v).toReal • v = x + τ₁ • (s • v) := by
          rw [hτ2, smul_smul, mul_comm]
        have h2_v : ∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v := by
          intro β hβ
          have hlt := h2 β hβ
          have hmul : hitTime R ε α x (s • v) * ENNReal.ofReal s <
              hitTime R ε β x (s • v) * ENNReal.ofReal s :=
            ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top hlt
          rw [mul_comm, mul_comm (hitTime R ε β x (s • v)),
            hitTime_smul R ε α x v hs, hitTime_smul R ε β x v hs, ← mul_assoc, ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top,
            one_mul, one_mul] at hmul
          exact hmul
        have h3_v : ⟪v, contactNormal α (x + (hitTime R ε α x v).toReal • v)⟫_ℝ ≠ 0 := by
          rw [hq_eq]
          intro h0
          apply h3
          rw [inner_smul_left, conj_trivial, h0, mul_zero]
        by_cases hle2 : ENNReal.ofReal t₂ ≤ nextTime R ε x v
        · refine ⟨1, ?_⟩
          simp [stepOnce, hle2]
        · have hnext_v : nextTime R ε x v = hitTime R ε α x v := by
            refine le_antisymm (Finset.inf_le (Finset.mem_univ α)) (Finset.le_inf fun β _ => ?_)
            by_cases hβα : β = α
            · subst hβα; exact le_rfl
            · exact (h2_v β hβα).le
          have h1_v : hitTime R ε α x v < ENNReal.ofReal t₂ := by
            rw [← hnext_v]; exact not_le.mp hle2
          have hstep2 : stepOnce R ε (x, v, t₂, 0) =
              (x + (hitTime R ε α x v).toReal • v,
               reflectContact α (x + (hitTime R ε α x v).toReal • v) v,
               t₂ - (hitTime R ε α x v).toReal, 0) := by
            simp only [stepOnce, ne_eq, not_true_eq_false, ↓reduceIte, hle2]
            exact foldr_unique_hit R ε x v t₂ _ α (Finset.mem_toList.mpr (Finset.mem_univ α))
              h1_v h2_v h3_v
          have hτ1_lt : τ₁ < t₁ := by
            have := h1; rw [← ENNReal.ofReal_toReal hlt_top1] at this
            exact (ENNReal.ofReal_lt_ofReal_iff ht₁).mp this
          have hτ2_lt : s * τ₁ < t₂ := by
            have := h1_v; rw [← ENNReal.ofReal_toReal hlt_top2, hτ2] at this
            exact (ENNReal.ofReal_lt_ofReal_iff ht₂).mp this
          rw [reflectContact_smul] at hdone
          obtain ⟨m, hm⟩ := ih (x + τ₁ • (s • v)) (reflectContact α (x + τ₁ • (s • v)) v)
            (t₁ - τ₁) (t₂ - s * τ₁) (by linarith) (by linarith) (by nlinarith) hdone
          refine ⟨m + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep2, hq_eq, hτ2]
          exact hm

private noncomputable def flowGood {n : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) : Set (Config n × Config n) :=
  {z | ∃ k : ℕ, ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 = 1}

private noncomputable def flowPos {n : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) (z : Config n × Config n) : Config n := by
  classical
  exact if h : ∃ k : ℕ, ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 = 1 then
    ((stepOnce R ε)^[Nat.find h] (z.1, z.2, T, 0)).1
  else 0

private lemma measurableSet_flowGood {n : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) :
    MeasurableSet (flowGood R ε T : Set (Config n × Config n)) := by
  have heq : flowGood R ε T = ⋃ k : ℕ,
      {z : Config n × Config n | ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 = 1} := by
    ext z; simp [flowGood]
  rw [heq]
  refine MeasurableSet.iUnion fun k => ?_
  have hm : Measurable (fun z : Config n × Config n => ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2) := by
    have hinit : Measurable (fun z : Config n × Config n => (z.1, z.2, T, (0 : Fin 3))) :=
      measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
    have hiter : Measurable ((stepOnce (n := n) R ε)^[k]) := (measurable_stepOnce (n := n) R ε).iterate k
    exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (hiter.comp hinit)
  exact measurableSet_eq_fun hm measurable_const

private lemma measurable_flowPos {n : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) :
    Measurable (flowPos R ε T : Config n × Config n → Config n) := by
  let f : ℕ → Config n × Config n → Config n := fun k z =>
    if ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 = 1 then
      ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).1
    else 0
  have hf_meas : ∀ k, Measurable (f k) := by
    intro k
    have hinit : Measurable (fun z : Config n × Config n => (z.1, z.2, T, (0 : Fin 3))) :=
      measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
    have hiter : Measurable (fun z : Config n × Config n => (stepOnce R ε)^[k] (z.1, z.2, T, 0)) :=
      ((measurable_stepOnce (n := n) R ε).iterate k).comp hinit
    exact Measurable.ite
      (measurableSet_eq_fun ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hiter) measurable_const)
      (measurable_fst.comp hiter) measurable_const
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun z => ?_)
  classical
  by_cases h : ∃ k : ℕ, ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 = 1
  · refine tendsto_atTop_of_eventually_const (i₀ := Nat.find h) fun k hk => ?_
    have hspec : ((stepOnce R ε)^[Nat.find h] (z.1, z.2, T, 0)).2.2.2 = 1 := Nat.find_spec h
    have hfix := stepOnce_iterate_done R ε (z.1, z.2, T, 0) (Nat.find h) k (by rw [hspec]; decide) hk
    simp only [f, flowPos, dif_pos h, hfix, hspec, ↓reduceIte]
  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ => ?_
    have hne : ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 ≠ 1 := fun hk => h ⟨k, hk⟩
    simp only [f, flowPos, dif_neg h, hne, ↓reduceIte]

private lemma reaches_flowPos_of_mem_flowGood {n : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hR : ∀ d, ε < R d) (hT : 0 < T)
    {z : Config n × Config n} (hx : IntAdmissible R ε z.1) (hz : z ∈ flowGood R ε T) :
    Reaches R ε T z.1 z.2 (flowPos R ε T z) := by
  classical
  have hz' : ∃ k : ℕ, ((stepOnce R ε)^[k] (z.1, z.2, T, 0)).2.2.2 = 1 := hz
  unfold flowPos
  rw [dif_pos hz']
  exact reaches_of_stepOnce_done hε hR (Nat.find hz') z.1 z.2 T hT
    (canDepart_of_intAdmissible hx) (Nat.find_spec hz')

/-! ### Section 5A: Time-`δ` partial billiard flow and Liouville measure preservation -/

private lemma exists_hitTime_eq_nextTime {n : ℕ} (hn : 0 < n) (R : Fin 2 → ℝ) (ε : ℝ)
    (x v : Config n) :
    ∃ α : ContactIdx n, hitTime R ε α x v = nextTime R ε x v := by
  have hne : (Finset.univ : Finset (ContactIdx n)).Nonempty :=
    ⟨Sum.inl (⟨0, hn⟩, 0, true), Finset.mem_univ _⟩
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_inf Finset.univ hne (fun α => hitTime R ε α x v)
  exact ⟨α, hα.symm⟩

private lemma lt_nextTime_of_forall_intAdmissible {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε : ℝ}
    {x v : Config n} (hdep : CanDepart R ε x v) {t : ℝ} (ht0 : 0 ≤ t)
    (hint : ∀ s ∈ Ioo (0 : ℝ) t, IntAdmissible R ε (x + s • v))
    (hend : IntAdmissible R ε (x + t • v)) :
    ENNReal.ofReal t < nextTime R ε x v := by
  by_contra hle
  push Not at hle
  have htop : nextTime R ε x v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set t₀ := (nextTime R ε x v).toReal
  have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos (nextTime_pos R ε x v).ne' htop
  have ht₀_eq : ENNReal.ofReal t₀ = nextTime R ε x v := ENNReal.ofReal_toReal htop
  have ht₀_le : t₀ ≤ t := (ENNReal.ofReal_le_ofReal_iff ht0).mp (ht₀_eq.le.trans hle)
  obtain ⟨α, hα⟩ := exists_hitTime_eq_nextTime hn R ε x v
  have hseg := admissible_and_active_along_segment hdep ht₀_pos.le ht₀_eq.le
  have hact : IsActive R ε α (x + t₀ • v) := (hseg.2.2 ht₀_pos α).mpr (hα.trans ht₀_eq.symm)
  rcases eq_or_lt_of_le ht₀_le with rfl | hlt
  · exact not_isActive_of_intAdmissible hend α hact
  · exact not_isActive_of_intAdmissible (hint t₀ ⟨ht₀_pos, hlt⟩) α hact

private lemma hitTime_eq_of_first_active {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε : ℝ}
    {x v : Config n} (hdep : CanDepart R ε x v) {t : ℝ} (htpos : 0 < t)
    (hint : ∀ s ∈ Ioo (0 : ℝ) t, IntAdmissible R ε (x + s • v))
    {α : ContactIdx n} (hact : IsActive R ε α (x + t • v))
    (huniq : ∀ β : ContactIdx n, IsActive R ε β (x + t • v) → β = α) :
    nextTime R ε x v = ENNReal.ofReal t ∧
    hitTime R ε α x v = ENNReal.ofReal t ∧
    ∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v := by
  have hle : ENNReal.ofReal t ≤ nextTime R ε x v := by
    by_contra hlt
    push Not at hlt
    have htop : nextTime R ε x v ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
    set t₀ := (nextTime R ε x v).toReal
    have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos (nextTime_pos R ε x v).ne' htop
    have ht₀_eq : ENNReal.ofReal t₀ = nextTime R ε x v := ENNReal.ofReal_toReal htop
    have ht₀_lt : t₀ < t := (ENNReal.ofReal_lt_ofReal_iff htpos).mp (ht₀_eq.trans_lt hlt)
    obtain ⟨γ, hγ⟩ := exists_hitTime_eq_nextTime hn R ε x v
    have hseg := admissible_and_active_along_segment hdep ht₀_pos.le ht₀_eq.le
    have hact_γ : IsActive R ε γ (x + t₀ • v) := (hseg.2.2 ht₀_pos γ).mpr (hγ.trans ht₀_eq.symm)
    exact not_isActive_of_intAdmissible (hint t₀ ⟨ht₀_pos, ht₀_lt⟩) γ hact_γ
  have hseg := admissible_and_active_along_segment hdep htpos.le hle
  have hα : hitTime R ε α x v = ENNReal.ofReal t := (hseg.2.2 htpos α).mp hact
  have hnext : nextTime R ε x v = ENNReal.ofReal t :=
    le_antisymm ((Finset.inf_le (Finset.mem_univ α)).trans hα.le) hle
  refine ⟨hnext, hα, fun β hβα => ?_⟩
  have hβ_le : ENNReal.ofReal t ≤ hitTime R ε β x v := hle.trans (Finset.inf_le (Finset.mem_univ β))
  have hβ_ne : hitTime R ε β x v ≠ ENNReal.ofReal t := fun heq =>
    hβα (huniq β ((hseg.2.2 htpos β).mpr heq))
  rw [hα]
  exact lt_of_le_of_ne hβ_le hβ_ne.symm

private lemma hitTime_add_smul {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x v : Config n} (hdep : CanDepart R ε x v) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < nextTime R ε x v) (α : ContactIdx n) :
    hitTime R ε α x v = ENNReal.ofReal s + hitTime R ε α (x + s • v) v := by
  have hlt_α : ENNReal.ofReal s < hitTime R ε α x v :=
    hlt.trans_le (Finset.inf_le (Finset.mem_univ α))
  have hint_s : IntAdmissible R ε (x + s • v) := by
    -- Pick s' > s with ofReal s' ≤ nextTime
    have hex : ∃ s' : ℝ, s < s' ∧ ENNReal.ofReal s' ≤ nextTime R ε x v := by
      by_cases htop : nextTime R ε x v = ⊤
      · exact ⟨s + 1, by linarith, by rw [htop]; exact le_top⟩
      · refine ⟨(s + (nextTime R ε x v).toReal) / 2, ?_, ?_⟩
        · have hs_lt : s < (nextTime R ε x v).toReal := by
            rw [← ENNReal.ofReal_toReal htop] at hlt
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (nextTime_pos R ε x v).ne' htop)).mp hlt
          linarith
        · have hs_lt : s < (nextTime R ε x v).toReal := by
            rw [← ENNReal.ofReal_toReal htop] at hlt
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (nextTime_pos R ε x v).ne' htop)).mp hlt
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_toReal htop).le
    rcases hex with ⟨s', hs', hs'_le⟩
    exact (admissible_and_active_along_segment hdep (by linarith) hs'_le).2.1 s ⟨hs, hs'⟩
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · cases sgn
    · simp only [hitTime] at hlt_α ⊢
      have hxs' : -(R d - ε) < x (i, d) + s * v (i, d) := (abs_lt.mp (hint_s.1 i d)).1
      change (if -(R d - ε) < x (i, d) ∧ v (i, d) < 0 then
        ENNReal.ofReal ((-(R d - ε) - x (i, d)) / v (i, d)) else ⊤) =
        ENNReal.ofReal s + if -(R d - ε) < x (i, d) + s * v (i, d) ∧ v (i, d) < 0 then
          ENNReal.ofReal ((-(R d - ε) - (x (i, d) + s * v (i, d))) / v (i, d)) else ⊤
      by_cases hv : v (i, d) < 0
      · have hx : -(R d - ε) < x (i, d) := by nlinarith
        rw [if_pos ⟨hx, hv⟩, if_pos ⟨hxs', hv⟩, ← ENNReal.ofReal_add hs.le
          (div_nonneg_of_nonpos (by linarith) hv.le)]
        congr 1; field_simp [hv.ne]; ring
      · rw [if_neg (fun h => hv h.2), if_neg (fun h => hv h.2), add_top]
    · simp only [hitTime] at hlt_α ⊢
      have hxs' : x (i, d) + s * v (i, d) < R d - ε := (abs_lt.mp (hint_s.1 i d)).2
      change (if x (i, d) < R d - ε ∧ 0 < v (i, d) then
        ENNReal.ofReal ((R d - ε - x (i, d)) / v (i, d)) else ⊤) =
        ENNReal.ofReal s + if x (i, d) + s * v (i, d) < R d - ε ∧ 0 < v (i, d) then
          ENNReal.ofReal ((R d - ε - (x (i, d) + s * v (i, d))) / v (i, d)) else ⊤
      by_cases hv : 0 < v (i, d)
      · have hx : x (i, d) < R d - ε := by nlinarith
        rw [if_pos ⟨hx, hv⟩, if_pos ⟨hxs', hv⟩, ← ENNReal.ofReal_add hs.le
          (div_nonneg (by linarith) hv.le)]
        congr 1; field_simp [hv.ne']; ring
      · rw [if_neg (fun h => hv h.2), if_neg (fun h => hv h.2), add_top]
  · simp only [hitTime] at hlt_α ⊢
    set A := separationSq v i j
    set B := pairDot x v i j
    set C := separationSq x i j - ε ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun d _ => sq_nonneg _
    have hB' : pairDot (x + s • v) v i j = B + s * A := by
      simp only [pairDot, separationSq, B, A, Fin.sum_univ_two]
      change ((x (i, 0) + s * v (i, 0)) - (x (j, 0) + s * v (j, 0))) * (v (i, 0) - v (j, 0)) +
          ((x (i, 1) + s * v (i, 1)) - (x (j, 1) + s * v (j, 1))) * (v (i, 1) - v (j, 1)) = _
      ring
    have hC' : separationSq (x + s • v) i j - ε ^ 2 = C + 2 * s * B + s ^ 2 * A := by
      rw [separationSq_add_smul]; dsimp only [A, B, C]; ring
    have hΔ_eq : (B + s * A) ^ 2 - A * (C + 2 * s * B + s ^ 2 * A) = B ^ 2 - A * C := by ring
    have hC'_pos : 0 < C + 2 * s * B + s ^ 2 * A := by
      rw [← hC']; have := hint_s.2 i j (ne_of_lt hij); linarith
    rw [hB', hC', hΔ_eq]
    by_cases hcond1 : 0 < C ∧ B < 0 ∧ 0 ≤ B ^ 2 - A * C
    · rcases hcond1 with ⟨hC, hB, hΔ⟩
      rw [if_pos ⟨hC, hB, hΔ⟩] at hlt_α ⊢
      have hA_pos : 0 < A := by
        have hcs : B ^ 2 ≤ separationSq x i j * A := by
          simp only [B, A, pairDot, separationSq, Fin.sum_univ_two]
          nlinarith [sq_nonneg ((x (i, 0) - x (j, 0)) * (v (i, 1) - v (j, 1)) -
            (x (i, 1) - x (j, 1)) * (v (i, 0) - v (j, 0)))]
        rcases eq_or_lt_of_le hA_nn with h0 | hpos
        · rw [← h0, mul_zero] at hcs; nlinarith
        · exact hpos
      have hsq_lt : Real.sqrt (B ^ 2 - A * C) < -B := by
        rw [Real.sqrt_lt' (by linarith)]; nlinarith [mul_pos hA_pos hC]
      have hs_lt : s < (-B - Real.sqrt (B ^ 2 - A * C)) / A :=
        (ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hA_pos)).mp hlt_α
      have hsA : s * A < -B - Real.sqrt (B ^ 2 - A * C) := (lt_div_iff₀ hA_pos).mp hs_lt
      have hB'_neg : B + s * A < 0 := by linarith [Real.sqrt_nonneg (B ^ 2 - A * C)]
      rw [if_pos ⟨hC'_pos, hB'_neg, hΔ⟩, ← ENNReal.ofReal_add hs.le
        (div_nonneg (by linarith) hA_pos.le)]
      congr 1; field_simp [hA_pos.ne']; ring
    · rw [if_neg hcond1]
      have hcond2 : ¬ (0 < C + 2 * s * B + s ^ 2 * A ∧ B + s * A < 0 ∧ 0 ≤ B ^ 2 - A * C) := by
        rintro ⟨_, hB'n, hΔ⟩
        apply hcond1
        have hB_neg : B < 0 := by nlinarith
        have hC_pos : 0 < C := by
          have hC_nn : 0 ≤ C := by have := hdep.1.2 i j (ne_of_lt hij); dsimp only [C]; linarith
          rcases eq_or_lt_of_le hC_nn with hC0 | hCp
          · have hB_pos : 0 < B := hdep.2 (Sum.inr ⟨(i, j), hij⟩)
              (by show separationSq x i j = ε ^ 2; dsimp only [C] at hC0; linarith)
            linarith
          · exact hCp
        exact ⟨hC_pos, hB_neg, hΔ⟩
      rw [if_neg hcond2, add_top]

private lemma nextTime_add_smul {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x v : Config n} (hdep : CanDepart R ε x v) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < nextTime R ε x v) :
    nextTime R ε x v = ENNReal.ofReal s + nextTime R ε (x + s • v) v := by
  unfold nextTime
  simp_rw [hitTime_add_smul hdep hs hlt]
  refine Finset.induction_on (Finset.univ : Finset (ContactIdx n)) (by simp) fun α t _ ih => ?_
  simp only [Finset.inf_insert, ih]
  exact (Monotone.map_min (f := fun a : ℝ≥0∞ => ENNReal.ofReal s + a)
    (fun a b hab => add_le_add_right hab _)).symm

private def Ω_set {n : ℕ} (R : Fin 2 → ℝ) (ε ρ : ℝ) : Set (Config n × Config n) :=
  {z | IntAdmissible R ε z.1 ∧ ρ < ‖z.2‖ ∧ ‖z.2‖ < 2 * ρ}

private def U0_set {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) : Set (Config n × Config n) :=
  {z ∈ Ω_set R ε ρ | ENNReal.ofReal δ < nextTime R ε z.1 z.2}

private def U1_set {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) (α : ContactIdx n) :
    Set (Config n × Config n) :=
  {z ∈ Ω_set R ε ρ |
    hitTime R ε α z.1 z.2 < ENNReal.ofReal δ ∧
    (∀ β : ContactIdx n, β ≠ α → hitTime R ε α z.1 z.2 < hitTime R ε β z.1 z.2) ∧
    ⟪z.2, contactNormal α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2)⟫_ℝ ≠ 0 ∧
    ENNReal.ofReal (δ - (hitTime R ε α z.1 z.2).toReal) <
      nextTime R ε (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2)
        (reflectContact α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2) z.2)}

private def G_set {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) : Set (Config n × Config n) :=
  U0_set R ε ρ δ ∪ ⋃ α : ContactIdx n, U1_set R ε ρ δ α

private noncomputable def Ψ_step {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ)
    (z : Config n × Config n) : Config n × Config n := by
  classical
  exact if z ∈ U0_set R ε ρ δ then
    (z.1 + δ • z.2, z.2)
  else
    ((Finset.univ : Finset (ContactIdx n)).toList).foldr (fun α acc =>
      if z ∈ U1_set R ε ρ δ α then
        let t₁ := (hitTime R ε α z.1 z.2).toReal
        let q := z.1 + t₁ • z.2
        let v' := reflectContact α q z.2
        (q + (δ - t₁) • v', v')
      else acc) (0, 0)

private def revVel {n : ℕ} (z : Config n × Config n) : Config n × Config n := (z.1, -z.2)

private lemma revVel_involutive {n : ℕ} (z : Config n × Config n) : revVel (revVel z) = z := by
  simp [revVel]

private lemma measurableSet_intAdmissible {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) :
    MeasurableSet {x : Config n | IntAdmissible R ε x} := by
  have h1 : MeasurableSet {x : Config n | ∀ i d, |x (i, d)| < R d - ε} := by
    have heq : {x : Config n | ∀ i d, |x (i, d)| < R d - ε} =
        ⋂ i : Fin n, ⋂ d : Fin 2, {x : Config n | |x (i, d)| < R d - ε} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun d =>
      measurableSet_lt (continuous_abs.comp (EuclideanSpace.proj (i, d)).continuous).measurable
        measurable_const
  have h2 : MeasurableSet {x : Config n | ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j} := by
    have heq : {x : Config n | ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {x : Config n | ε ^ 2 < separationSq x i j} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_separationSq i j)
  exact h1.inter h2

private lemma measurableSet_Ω {n : ℕ} (R : Fin 2 → ℝ) (ε ρ : ℝ) :
    MeasurableSet (Ω_set (n := n) R ε ρ) :=
  ((measurableSet_intAdmissible R ε).preimage measurable_fst).inter
    ((measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd)).inter
      (measurableSet_lt (continuous_norm.measurable.comp measurable_snd) measurable_const))

private lemma measurableSet_U0 {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) :
    MeasurableSet (U0_set (n := n) R ε ρ δ) :=
  (measurableSet_Ω R ε ρ).inter (measurableSet_lt measurable_const (measurable_nextTime R ε))

private lemma measurableSet_U1 {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) (α : ContactIdx n) :
    MeasurableSet (U1_set (n := n) R ε ρ δ α) := by
  have hα : Measurable (fun z : Config n × Config n => hitTime R ε α z.1 z.2) :=
    measurable_hitTime R ε α
  have ht₁ : Measurable (fun z : Config n × Config n => (hitTime R ε α z.1 z.2).toReal) :=
    ENNReal.measurable_toReal.comp hα
  have hq : Measurable (fun z : Config n × Config n =>
      z.1 + (hitTime R ε α z.1 z.2).toReal • z.2) :=
    measurable_fst.add (ht₁.smul measurable_snd)
  have hv' : Measurable (fun z : Config n × Config n =>
      reflectContact α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2) z.2) :=
    (measurable_reflectContact α).comp (hq.prodMk measurable_snd)
  have h1 : MeasurableSet {z : Config n × Config n | hitTime R ε α z.1 z.2 < ENNReal.ofReal δ} :=
    measurableSet_lt hα measurable_const
  have h2 : MeasurableSet {z : Config n × Config n |
      ∀ β : ContactIdx n, β ≠ α → hitTime R ε α z.1 z.2 < hitTime R ε β z.1 z.2} := by
    have heq : {z : Config n × Config n | ∀ β : ContactIdx n, β ≠ α →
          hitTime R ε α z.1 z.2 < hitTime R ε β z.1 z.2} =
        ⋂ β : ContactIdx n, ⋂ (_ : β ≠ α),
          {z : Config n × Config n | hitTime R ε α z.1 z.2 < hitTime R ε β z.1 z.2} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun β => MeasurableSet.iInter fun _ =>
      measurableSet_lt hα (measurable_hitTime R ε β)
  have h3 : MeasurableSet {z : Config n × Config n |
      ⟪z.2, contactNormal α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2)⟫_ℝ ≠ 0} := by
    have hinn : Measurable (fun z : Config n × Config n =>
        ⟪z.2, contactNormal α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2)⟫_ℝ) :=
      continuous_inner.measurable.comp (measurable_snd.prodMk ((measurable_contactNormal α).comp hq))
    exact (measurableSet_eq_fun hinn measurable_const).compl
  have h4 : MeasurableSet {z : Config n × Config n |
      ENNReal.ofReal (δ - (hitTime R ε α z.1 z.2).toReal) <
        nextTime R ε (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2)
          (reflectContact α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2) z.2)} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.sub ht₁))
      ((measurable_nextTime R ε).comp (hq.prodMk hv'))
  exact (measurableSet_Ω R ε ρ).inter (h1.inter (h2.inter (h3.inter h4)))

private lemma measurableSet_G {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) :
    MeasurableSet (G_set (n := n) R ε ρ δ) :=
  (measurableSet_U0 R ε ρ δ).union (MeasurableSet.iUnion fun α => measurableSet_U1 R ε ρ δ α)

private lemma measurable_Ψ_step {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) :
    Measurable (Ψ_step (n := n) R ε ρ δ) := by
  classical
  unfold Ψ_step
  refine Measurable.ite (measurableSet_U0 R ε ρ δ)
    ((measurable_fst.add (measurable_snd.const_smul δ)).prodMk measurable_snd) ?_
  suffices ∀ l : List (ContactIdx n),
      Measurable (fun z : Config n × Config n => l.foldr (fun α acc =>
        if z ∈ U1_set R ε ρ δ α then
          let t₁ := (hitTime R ε α z.1 z.2).toReal
          let q := z.1 + t₁ • z.2
          let v' := reflectContact α q z.2
          (q + (δ - t₁) • v', v')
        else acc) (0, 0)) by exact this _
  intro l
  induction l with
  | nil => exact measurable_const
  | cons α tl ih =>
    simp only [List.foldr_cons]
    refine Measurable.ite (measurableSet_U1 R ε ρ δ α) ?_ ih
    have ht₁ : Measurable (fun z : Config n × Config n => (hitTime R ε α z.1 z.2).toReal) :=
      ENNReal.measurable_toReal.comp (measurable_hitTime R ε α)
    have hq : Measurable (fun z : Config n × Config n =>
        z.1 + (hitTime R ε α z.1 z.2).toReal • z.2) :=
      measurable_fst.add (ht₁.smul measurable_snd)
    have hv' : Measurable (fun z : Config n × Config n =>
        reflectContact α (z.1 + (hitTime R ε α z.1 z.2).toReal • z.2) z.2) :=
      (measurable_reflectContact α).comp (hq.prodMk measurable_snd)
    exact (hq.add ((measurable_const.sub ht₁).smul hv')).prodMk hv'

private lemma disjoint_U0_U1 {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) (α : ContactIdx n) :
    Disjoint (U0_set R ε ρ δ) (U1_set R ε ρ δ α) := by
  rw [Set.disjoint_left]
  intro z h0 h1
  have hle : nextTime R ε z.1 z.2 ≤ hitTime R ε α z.1 z.2 := Finset.inf_le (Finset.mem_univ α)
  exact lt_asymm h0.2 (h1.2.1.trans_le' hle)

private lemma pairwise_disjoint_U1 {n : ℕ} (R : Fin 2 → ℝ) (ε ρ δ : ℝ) :
    Pairwise (fun α β : ContactIdx n => Disjoint (U1_set R ε ρ δ α) (U1_set R ε ρ δ β)) := by
  intro α β hne
  rw [Set.disjoint_left]
  intro z hα hβ
  exact lt_asymm (hα.2.2.1 β hne.symm) (hβ.2.2.1 α hne)

private lemma Ψ_step_eq_of_mem_U0 {n : ℕ} {R : Fin 2 → ℝ} {ε ρ δ : ℝ} {z : Config n × Config n}
    (hz : z ∈ U0_set R ε ρ δ) : Ψ_step R ε ρ δ z = (z.1 + δ • z.2, z.2) := by
  classical
  simp [Ψ_step, hz]

private lemma Ψ_step_eq_of_mem_U1 {n : ℕ} {R : Fin 2 → ℝ} {ε ρ δ : ℝ} {α : ContactIdx n}
    {z : Config n × Config n} (hz : z ∈ U1_set R ε ρ δ α) :
    Ψ_step R ε ρ δ z =
      let t₁ := (hitTime R ε α z.1 z.2).toReal
      let q := z.1 + t₁ • z.2
      let v' := reflectContact α q z.2
      (q + (δ - t₁) • v', v') := by
  classical
  have hnot0 : z ∉ U0_set R ε ρ δ := Set.disjoint_right.mp (disjoint_U0_U1 R ε ρ δ α) hz
  simp only [Ψ_step, if_neg hnot0]
  have hfold : ∀ l : List (ContactIdx n), α ∈ l →
      l.foldr (fun γ acc =>
        if z ∈ U1_set R ε ρ δ γ then
          let t₁ := (hitTime R ε γ z.1 z.2).toReal
          let q := z.1 + t₁ • z.2
          let v' := reflectContact γ q z.2
          (q + (δ - t₁) • v', v')
        else acc) (0, 0) =
      let t₁ := (hitTime R ε α z.1 z.2).toReal
      let q := z.1 + t₁ • z.2
      let v' := reflectContact α q z.2
      (q + (δ - t₁) • v', v') := by
    intro l hmem
    induction l with
    | nil => simp at hmem
    | cons γ tl ih =>
      simp only [List.foldr_cons]
      by_cases hγα : γ = α
      · subst hγα; rw [if_pos hz]
      · have hnot : z ∉ U1_set R ε ρ δ γ :=
          Set.disjoint_right.mp (pairwise_disjoint_U1 R ε ρ δ hγα) hz
        rw [if_neg hnot]
        exact ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm hγα))
  exact hfold _ (Finset.mem_toList.mpr (Finset.mem_univ α))

private lemma Ψ_step_U0_rev {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε ρ δ : ℝ} (hδ : 0 < δ)
    {z : Config n × Config n} (hz : z ∈ U0_set R ε ρ δ) :
    Ψ_step R ε ρ δ z ∈ Ω_set R ε ρ ∧
    revVel (Ψ_step R ε ρ δ z) ∈ U0_set R ε ρ δ ∧
    Ψ_step R ε ρ δ (revVel (Ψ_step R ε ρ δ z)) = revVel z := by
  rw [Ψ_step_eq_of_mem_U0 hz]
  rcases hz with ⟨⟨hx, hv1, hv2⟩, hlt⟩
  have hdep := canDepart_of_intAdmissible (v := z.2) hx
  -- Pick δ' > δ with ofReal δ' ≤ nextTime
  have hex : ∃ δ' : ℝ, δ < δ' ∧ ENNReal.ofReal δ' ≤ nextTime R ε z.1 z.2 := by
    by_cases htop : nextTime R ε z.1 z.2 = ⊤
    · exact ⟨δ + 1, by linarith, by rw [htop]; exact le_top⟩
    · have hδ_lt : δ < (nextTime R ε z.1 z.2).toReal := by
        rw [← ENNReal.ofReal_toReal htop] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (nextTime_pos R ε z.1 z.2).ne' htop)).mp hlt
      refine ⟨(δ + (nextTime R ε z.1 z.2).toReal) / 2, by linarith, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_toReal htop).le
  rcases hex with ⟨δ', hδ', hδ'_le⟩
  have hseg := admissible_and_active_along_segment hdep (by linarith) hδ'_le
  have hx' : IntAdmissible R ε (z.1 + δ • z.2) := hseg.2.1 δ ⟨hδ, hδ'⟩
  have hΩ' : (z.1 + δ • z.2, z.2) ∈ Ω_set R ε ρ := ⟨hx', hv1, hv2⟩
  have hrev_U0 : revVel (z.1 + δ • z.2, z.2) ∈ U0_set R ε ρ δ := by
    simp only [revVel]
    refine ⟨⟨hx', by simpa [norm_neg] using hv1, by simpa [norm_neg] using hv2⟩, ?_⟩
    refine lt_nextTime_of_forall_intAdmissible hn (canDepart_of_intAdmissible hx') hδ.le ?_ ?_
    · intro s hs
      have hpt : (z.1 + δ • z.2) + s • (-z.2) = z.1 + (δ - s) • z.2 := by
        rw [smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul]
      rw [hpt]
      exact hseg.2.1 (δ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · have hpt : (z.1 + δ • z.2) + δ • (-z.2) = z.1 := by simp
      rwa [hpt]
  refine ⟨hΩ', hrev_U0, ?_⟩
  rw [Ψ_step_eq_of_mem_U0 hrev_U0]
  ext <;> simp [revVel]

private lemma Ψ_step_U1_rev {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε ρ δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {α : ContactIdx n}
    {z : Config n × Config n} (hz : z ∈ U1_set R ε ρ δ α) :
    Ψ_step R ε ρ δ z ∈ Ω_set R ε ρ ∧
    revVel (Ψ_step R ε ρ δ z) ∈ U1_set R ε ρ δ α ∧
    Ψ_step R ε ρ δ (revVel (Ψ_step R ε ρ δ z)) = revVel z := by
  rw [Ψ_step_eq_of_mem_U1 hz]
  rcases hz with ⟨⟨hx, hv1, hv2⟩, hltδ, huniq, htrans, hlt_next⟩
  set t₁ := (hitTime R ε α z.1 z.2).toReal
  set q := z.1 + t₁ • z.2
  set v' := reflectContact α q z.2
  have htop1 : hitTime R ε α z.1 z.2 ≠ ⊤ := ne_top_of_lt (hltδ.trans_le le_top)
  have hhit1 : hitTime R ε α z.1 z.2 = ENNReal.ofReal t₁ := (ENNReal.ofReal_toReal htop1).symm
  have ht₁_pos : 0 < t₁ := ENNReal.toReal_pos (hitTime_pos R ε α z.1 z.2).ne' htop1
  have ht₁_lt : t₁ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (hhit1 ▸ hltδ)
  have hnext1 : nextTime R ε z.1 z.2 = ENNReal.ofReal t₁ := by
    rw [← hhit1]
    refine le_antisymm (Finset.inf_le (Finset.mem_univ α)) (Finset.le_inf fun β _ => ?_)
    by_cases hβα : β = α
    · subst hβα; exact le_rfl
    · exact (huniq β hβα).le
  have hseg1 := admissible_and_active_along_segment (canDepart_of_intAdmissible hx) ht₁_pos.le hnext1.ge
  have hdep_q : CanDepart R ε q v' :=
    canDepart_after_reflection hε (canDepart_of_intAdmissible hx) ht₁_pos hhit1 huniq htrans
  have hact_α : IsActive R ε α q := (hseg1.2.2 ht₁_pos α).mpr hhit1
  have huniq_act : ∀ β, IsActive R ε β q → β = α := by
    intro β hβ
    by_contra hne
    have h1 := (hseg1.2.2 ht₁_pos β).mp hβ
    have h2 := huniq β hne
    rw [hhit1, h1] at h2
    exact lt_irrefl _ h2
  have hu0 : contactNormal α q ≠ 0 := contactNormal_ne_zero_of_isActive hε hact_α
  -- Second segment: from q with v' for time δ - t₁ < nextTime q v'
  have hex2 : ∃ s' : ℝ, δ - t₁ < s' ∧ ENNReal.ofReal s' ≤ nextTime R ε q v' := by
    by_cases htop2 : nextTime R ε q v' = ⊤
    · exact ⟨δ - t₁ + 1, by linarith, by rw [htop2]; exact le_top⟩
    · have hs_lt : δ - t₁ < (nextTime R ε q v').toReal := by
        rw [← ENNReal.ofReal_toReal htop2] at hlt_next
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (nextTime_pos R ε q v').ne' htop2)).mp hlt_next
      refine ⟨(δ - t₁ + (nextTime R ε q v').toReal) / 2, by linarith, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_toReal htop2).le
  rcases hex2 with ⟨s', hs', hs'_le⟩
  have hseg2 := admissible_and_active_along_segment hdep_q (by linarith) hs'_le
  set x' := q + (δ - t₁) • v'
  have hx' : IntAdmissible R ε x' := hseg2.2.1 (δ - t₁) ⟨by linarith, hs'⟩
  have hnorm_v' : ‖v'‖ = ‖z.2‖ := norm_reflectContact α q z.2
  have hΩ' : (x', v') ∈ Ω_set R ε ρ := ⟨hx', hnorm_v'.symm ▸ hv1, hnorm_v'.symm ▸ hv2⟩
  -- Analyze reversed trajectory (x', -v')
  have hq_rev : x' + (δ - t₁) • (-v') = q := by
    dsimp only [x']; rw [smul_neg, add_neg_cancel_right]
  have hrev_hit := hitTime_eq_of_first_active hn (canDepart_of_intAdmissible (v := -v') hx')
    (by linarith : 0 < δ - t₁)
    (fun s hs => by
      have hpt : x' + s • (-v') = q + (δ - t₁ - s) • v' := by
        dsimp only [x']; rw [smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul]
      rw [hpt]
      exact hseg2.2.1 (δ - t₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (by rwa [hq_rev]) (fun β hβ => huniq_act β (by rwa [← hq_rev]))
  have hrev_toReal : (hitTime R ε α x' (-v')).toReal = δ - t₁ := by
    rw [hrev_hit.2.1, ENNReal.toReal_ofReal (by linarith)]
  have hrev_q : x' + (hitTime R ε α x' (-v')).toReal • (-v') = q := by
    rw [hrev_toReal, hq_rev]
  have hrev_trans : ⟪-v', contactNormal α q⟫_ℝ ≠ 0 := by
    rw [inner_neg_left, inner_reflectContact hu0, neg_neg]; exact htrans
  have hrev_refl : reflectContact α q (-v') = -z.2 := by
    rw [reflectContact_neg, reflectContact_involutive hu0]
  have hrev_dep : CanDepart R ε q (-z.2) := by
    have h := canDepart_after_reflection hε (canDepart_of_intAdmissible (v := -v') hx')
      (by linarith : 0 < δ - t₁) hrev_hit.2.1 hrev_hit.2.2 (by rwa [hq_rev])
    rwa [hq_rev, hrev_refl] at h
  have hrev_next : ENNReal.ofReal t₁ < nextTime R ε q (-z.2) := by
    refine lt_nextTime_of_forall_intAdmissible hn hrev_dep ht₁_pos.le ?_ ?_
    · intro s hs
      have hpt : q + s • (-z.2) = z.1 + (t₁ - s) • z.2 := by
        dsimp only [q]; rw [smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul]
      rw [hpt]
      exact hseg1.2.1 (t₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · have hpt : q + t₁ • (-z.2) = z.1 := by dsimp only [q]; rw [smul_neg, add_neg_cancel_right]
      rwa [hpt]
  have hrev_U1 : revVel (x', v') ∈ U1_set R ε ρ δ α := by
    simp only [revVel]
    refine ⟨⟨hx', by simpa [norm_neg, hnorm_v'] using hv1, by simpa [norm_neg, hnorm_v'] using hv2⟩,
      ?_, hrev_hit.2.2, ?_, ?_⟩
    · rw [hrev_hit.2.1]; exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
    · rwa [hrev_q]
    · change ENNReal.ofReal (δ - (hitTime R ε α x' (-v')).toReal) <
        nextTime R ε (x' + (hitTime R ε α x' (-v')).toReal • (-v'))
          (reflectContact α (x' + (hitTime R ε α x' (-v')).toReal • (-v')) (-v'))
      rw [hrev_q, hrev_refl, hrev_toReal]
      have : δ - (δ - t₁) = t₁ := by ring
      rwa [this]
  refine ⟨hΩ', hrev_U1, ?_⟩
  rw [Ψ_step_eq_of_mem_U1 hrev_U1]
  change (x' + (hitTime R ε α x' (-v')).toReal • (-v') +
      (δ - (hitTime R ε α x' (-v')).toReal) •
        reflectContact α (x' + (hitTime R ε α x' (-v')).toReal • (-v')) (-v'),
      reflectContact α (x' + (hitTime R ε α x' (-v')).toReal • (-v')) (-v')) = (z.1, -z.2)
  rw [hrev_q, hrev_refl, hrev_toReal]
  have hsub : δ - (δ - t₁) = t₁ := by ring
  rw [hsub]
  ext p
  · dsimp only [q]; simp [smul_neg]
  · rfl

private lemma volume_Ψ_step_U0 {n : ℕ} {R : Fin 2 → ℝ} {ε ρ δ : ℝ}
    {E : Set (Config n × Config n)} (_hEm : MeasurableSet E) (hE : E ⊆ U0_set R ε ρ δ) :
    volume (Ψ_step R ε ρ δ '' E) = volume E := by
  let L : (Config n × Config n) ≃ᵐ (Config n × Config n) :=
    { toFun := fun z => (z.1 + δ • z.2, z.2)
      invFun := fun z => (z.1 - δ • z.2, z.2)
      left_inv := fun ⟨x, v⟩ => by simp
      right_inv := fun ⟨x, v⟩ => by simp
      measurable_toFun := (measurable_fst.add (measurable_snd.const_smul δ)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub (measurable_snd.const_smul δ)).prodMk measurable_snd }
  have hmp : MeasurePreserving L volume volume := by
    refine ⟨L.measurable, ?_⟩
    ext s hs
    rw [L.map_apply, Measure.volume_eq_prod, Measure.prod_apply_symm (hs.preimage L.measurable),
      Measure.prod_apply_symm hs]
    refine lintegral_congr fun v => ?_
    have hpre : (fun x => (x, v)) ⁻¹' (L ⁻¹' s) =
        (fun x => x + δ • v) ⁻¹' ((fun x => (x, v)) ⁻¹' s) := rfl
    rw [hpre, measure_preimage_add_right]
  have himg : Ψ_step R ε ρ δ '' E = L '' E := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (Ψ_step_eq_of_mem_U0 (hE hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, Ψ_step_eq_of_mem_U0 (hE hz)⟩
  rw [himg, ← hmp.measure_preimage_equiv]
  rw [Set.preimage_image_eq E L.injective]

private lemma volume_Ψ_step_wall {n : ℕ} {R : Fin 2 → ℝ} {ε ρ δ : ℝ}
    (i : Fin n) (d : Fin 2) (sgn : Bool)
    {E : Set (Config n × Config n)} (_hEm : MeasurableSet E)
    (hE : E ⊆ U1_set R ε ρ δ (Sum.inl (i, d, sgn))) :
    volume (Ψ_step R ε ρ δ '' E) = volume E := by
  let c : ℝ := if sgn then R d - ε else -(R d - ε)
  let flipCoord : Config n ≃ₗᵢ[ℝ] Config n :=
    { toFun := fun x => (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
        if p = (i, d) then -x p else x p
      invFun := fun x => (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
        if p = (i, d) then -x p else x p
      left_inv := fun x => by ext p; change (if p = (i, d) then -(if p = (i, d) then -x p else x p) else if p = (i, d) then -x p else x p) = x p; split_ifs <;> ring
      right_inv := fun x => by ext p; change (if p = (i, d) then -(if p = (i, d) then -x p else x p) else if p = (i, d) then -x p else x p) = x p; split_ifs <;> ring
      map_add' := fun x y => by ext p; change (if p = (i, d) then -(x p + y p) else x p + y p) = (if p = (i, d) then -x p else x p) + (if p = (i, d) then -y p else y p); split_ifs <;> ring
      map_smul' := fun r x => by ext p; change (if p = (i, d) then -(r * x p) else r * x p) = r * (if p = (i, d) then -x p else x p); split_ifs <;> ring
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_
        change ‖if p = (i, d) then -x p else x p‖ ^ 2 = ‖x p‖ ^ 2
        split_ifs <;> simp }
  let cVec : Config n := (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
    if p = (i, d) then 2 * c else 0
  have hflip_inv : ∀ u : Config n, flipCoord (flipCoord u) = u := flipCoord.left_inv
  let L : (Config n × Config n) ≃ᵐ (Config n × Config n) :=
    { toFun := fun z => (flipCoord z.1 + cVec + δ • flipCoord z.2, flipCoord z.2)
      invFun := fun z => (flipCoord (z.1 - cVec - δ • z.2), flipCoord z.2)
      left_inv := fun ⟨x, v⟩ => by
        refine Prod.ext ?_ (hflip_inv v)
        simp only [map_add, map_sub, map_smul, hflip_inv]; abel
      right_inv := fun ⟨x, v⟩ => by
        refine Prod.ext ?_ (hflip_inv v)
        simp only [map_sub, map_smul, hflip_inv]; abel
      measurable_toFun :=
        ((flipCoord.continuous.measurable.comp measurable_fst).add measurable_const |>.add
          ((flipCoord.continuous.measurable.comp measurable_snd).const_smul δ)).prodMk
          (flipCoord.continuous.measurable.comp measurable_snd)
      measurable_invFun :=
        (flipCoord.continuous.measurable.comp
          ((measurable_fst.sub measurable_const).sub (measurable_snd.const_smul δ))).prodMk
          (flipCoord.continuous.measurable.comp measurable_snd) }
  have hmp : MeasurePreserving L volume volume := by
    refine ⟨L.measurable, ?_⟩
    ext s hs
    rw [L.map_apply, Measure.volume_eq_prod, Measure.prod_apply_symm (hs.preimage L.measurable),
      Measure.prod_apply_symm hs]
    have hmp_v : MeasurePreserving flipCoord volume volume := flipCoord.measurePreserving
    have hcongr : ∀ v : Config n,
        volume ((fun x => (x, v)) ⁻¹' (L ⁻¹' s)) =
          volume ((fun x => (x, flipCoord v)) ⁻¹' s) := by
      intro v
      have hpre : (fun x => (x, v)) ⁻¹' (L ⁻¹' s) =
          flipCoord ⁻¹' ((fun x => x + (cVec + δ • flipCoord v)) ⁻¹'
            ((fun x => (x, flipCoord v)) ⁻¹' s)) := by
        ext x; simp [L, add_assoc]
      have hmeas_in : MeasurableSet
          ((fun x => x + (cVec + δ • flipCoord v)) ⁻¹' ((fun x => (x, flipCoord v)) ⁻¹' s)) :=
        (hs.preimage (measurable_id.prodMk measurable_const)).preimage (measurable_id.add measurable_const)
      rw [hpre, flipCoord.measurePreserving.measure_preimage hmeas_in.nullMeasurableSet]
      exact measure_preimage_add_right (volume : Measure (Config n)) (cVec + δ • flipCoord v)
        ((fun x => (x, flipCoord v)) ⁻¹' s)
    simp_rw [hcongr]
    exact hmp_v.lintegral_comp (measurable_measure_prodMk_right hs)
  have hEq_on : ∀ z ∈ E, Ψ_step R ε ρ δ z = L z := by
    intro z hz
    have h1 := hE hz
    rw [Ψ_step_eq_of_mem_U1 h1]
    set t₁ := (hitTime R ε (Sum.inl (i, d, sgn)) z.1 z.2).toReal
    set q := z.1 + t₁ • z.2
    set v' := reflectContact (Sum.inl (i, d, sgn)) q z.2
    have hltδ : hitTime R ε (Sum.inl (i, d, sgn)) z.1 z.2 < ENNReal.ofReal δ := h1.2.1
    have htop : hitTime R ε (Sum.inl (i, d, sgn)) z.1 z.2 ≠ ⊤ := ne_top_of_lt (hltδ.trans_le le_top)
    have ht₁_eq : t₁ * z.2 (i, d) = c - z.1 (i, d) := by
      cases sgn
      · simp only [hitTime] at htop ⊢
        by_cases hcond : -(R d - ε) < z.1 (i, d) ∧ z.2 (i, d) < 0
        · have ht_val : t₁ = (-(R d - ε) - z.1 (i, d)) / z.2 (i, d) := by
            dsimp only [t₁]; simp only [hitTime, if_pos hcond]
            exact ENNReal.toReal_ofReal (div_nonneg_of_nonpos (by linarith [hcond.1]) hcond.2.le)
          rw [ht_val, div_mul_cancel₀ _ hcond.2.ne]; simp [c]
        · exfalso; apply htop; rw [if_neg hcond]
      · simp only [hitTime] at htop ⊢
        by_cases hcond : z.1 (i, d) < R d - ε ∧ 0 < z.2 (i, d)
        · have ht_val : t₁ = (R d - ε - z.1 (i, d)) / z.2 (i, d) := by
            dsimp only [t₁]; simp only [hitTime, if_pos hcond]
            exact ENNReal.toReal_ofReal (div_nonneg (by linarith [hcond.1]) hcond.2.le)
          rw [ht_val, div_mul_cancel₀ _ hcond.2.ne']; simp [c]
        · exfalso; apply htop; rw [if_neg hcond]
    have hv'_eq : v' = flipCoord z.2 := by
      ext p
      dsimp only [v', reflectContact]
      rw [inner_contactNormal_wall, norm_sq_contactNormal_wall, div_one]
      change z.2 p - (2 * z.2 (i, d)) * (if p = (i, d) then 1 else 0) =
        if p = (i, d) then -z.2 p else z.2 p
      by_cases hp : p = (i, d)
      · subst hp; simp; ring
      · simp [hp]
    dsimp only
    change (q + (δ - t₁) • v', v') = L z
    rw [hv'_eq]
    ext p
    · change (z.1 p + t₁ * z.2 p) + (δ - t₁) * (if p = (i, d) then -z.2 p else z.2 p) =
        (if p = (i, d) then -z.1 p else z.1 p) + (if p = (i, d) then 2 * c else 0) +
          δ * (if p = (i, d) then -z.2 p else z.2 p)
      by_cases hp : p = (i, d)
      · subst hp; simp only [↓reduceIte]; linarith
      · simp only [if_neg hp]; ring
    · rfl
  have himg : Ψ_step R ε ρ δ '' E = L '' E := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hEq_on z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hEq_on z hz⟩
  rw [himg, ← hmp.measure_preimage_equiv]
  rw [Set.preimage_image_eq E L.injective]

private abbrev PairRest {n : ℕ} (i j : Fin n) :=
  (Fin 2 → ℝ) × (Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ) ×
    ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ)

private noncomputable def pairCoordEquiv {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    (Config n × Config n) ≃L[ℝ] E4 × PairRest i j where
  toFun z :=
    (![z.1 (i, 0) - z.1 (j, 0), z.1 (i, 1) - z.1 (j, 1),
       z.2 (i, 0) - z.2 (j, 0), z.2 (i, 1) - z.2 (j, 1)],
     (fun d => (z.1 (i, d) + z.1 (j, d)) / 2,
      fun d => (z.2 (i, d) + z.2 (j, d)) / 2,
      fun p => z.1 (p.1.1, p.2),
      fun p => z.2 (p.1.1, p.2)))
  invFun w :=
    ((WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
        if p.1 = i then w.2.1 p.2 + (if p.2 = 0 then w.1 0 else w.1 1) / 2
        else if p.1 = j then w.2.1 p.2 - (if p.2 = 0 then w.1 0 else w.1 1) / 2
        else if h : p.1 ≠ i ∧ p.1 ≠ j then w.2.2.2.1 (⟨p.1, h⟩, p.2) else 0,
     (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p =>
        if p.1 = i then w.2.2.1 p.2 + (if p.2 = 0 then w.1 2 else w.1 3) / 2
        else if p.1 = j then w.2.2.1 p.2 - (if p.2 = 0 then w.1 2 else w.1 3) / 2
        else if h : p.1 ≠ i ∧ p.1 ≠ j then w.2.2.2.2 (⟨p.1, h⟩, p.2) else 0)
  map_add' z₁ z₂ := by
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun d => ?_)
      (Prod.ext (funext fun d => ?_) (Prod.ext rfl rfl)))
    · fin_cases k
      · change (z₁.1 (i, 0) + z₂.1 (i, 0)) - (z₁.1 (j, 0) + z₂.1 (j, 0)) =
          (z₁.1 (i, 0) - z₁.1 (j, 0)) + (z₂.1 (i, 0) - z₂.1 (j, 0)); ring
      · change (z₁.1 (i, 1) + z₂.1 (i, 1)) - (z₁.1 (j, 1) + z₂.1 (j, 1)) =
          (z₁.1 (i, 1) - z₁.1 (j, 1)) + (z₂.1 (i, 1) - z₂.1 (j, 1)); ring
      · change (z₁.2 (i, 0) + z₂.2 (i, 0)) - (z₁.2 (j, 0) + z₂.2 (j, 0)) =
          (z₁.2 (i, 0) - z₁.2 (j, 0)) + (z₂.2 (i, 0) - z₂.2 (j, 0)); ring
      · change (z₁.2 (i, 1) + z₂.2 (i, 1)) - (z₁.2 (j, 1) + z₂.2 (j, 1)) =
          (z₁.2 (i, 1) - z₁.2 (j, 1)) + (z₂.2 (i, 1) - z₂.2 (j, 1)); ring
    · change ((z₁.1 (i, d) + z₂.1 (i, d)) + (z₁.1 (j, d) + z₂.1 (j, d))) / 2 =
        (z₁.1 (i, d) + z₁.1 (j, d)) / 2 + (z₂.1 (i, d) + z₂.1 (j, d)) / 2; ring
    · change ((z₁.2 (i, d) + z₂.2 (i, d)) + (z₁.2 (j, d) + z₂.2 (j, d))) / 2 =
        (z₁.2 (i, d) + z₁.2 (j, d)) / 2 + (z₂.2 (i, d) + z₂.2 (j, d)) / 2; ring
  map_smul' r z := by
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun d => ?_)
      (Prod.ext (funext fun d => ?_) (Prod.ext rfl rfl)))
    · fin_cases k
      · change r * z.1 (i, 0) - r * z.1 (j, 0) = r * (z.1 (i, 0) - z.1 (j, 0)); ring
      · change r * z.1 (i, 1) - r * z.1 (j, 1) = r * (z.1 (i, 1) - z.1 (j, 1)); ring
      · change r * z.2 (i, 0) - r * z.2 (j, 0) = r * (z.2 (i, 0) - z.2 (j, 0)); ring
      · change r * z.2 (i, 1) - r * z.2 (j, 1) = r * (z.2 (i, 1) - z.2 (j, 1)); ring
    · change (r * z.1 (i, d) + r * z.1 (j, d)) / 2 = r * ((z.1 (i, d) + z.1 (j, d)) / 2); ring
    · change (r * z.2 (i, d) + r * z.2 (j, d)) / 2 = r * ((z.2 (i, d) + z.2 (j, d)) / 2); ring
  left_inv := fun ⟨x, v⟩ => by
    ext ⟨k, d⟩
    · change (if k = i then (x (i, d) + x (j, d)) / 2 + (if d = 0 then x (i, 0) - x (j, 0) else x (i, 1) - x (j, 1)) / 2
        else if k = j then (x (i, d) + x (j, d)) / 2 - (if d = 0 then x (i, 0) - x (j, 0) else x (i, 1) - x (j, 1)) / 2
        else if h : k ≠ i ∧ k ≠ j then x (k, d) else 0) = x (k, d)
      by_cases h1 : k = i
      · subst h1; fin_cases d <;> simp <;> ring
      · by_cases h2 : k = j
        · subst h2; fin_cases d <;> simp [hne.symm] <;> ring
        · simp [h1, h2]
    · change (if k = i then (v (i, d) + v (j, d)) / 2 + (if d = 0 then v (i, 0) - v (j, 0) else v (i, 1) - v (j, 1)) / 2
        else if k = j then (v (i, d) + v (j, d)) / 2 - (if d = 0 then v (i, 0) - v (j, 0) else v (i, 1) - v (j, 1)) / 2
        else if h : k ≠ i ∧ k ≠ j then v (k, d) else 0) = v (k, d)
      by_cases h1 : k = i
      · subst h1; fin_cases d <;> simp <;> ring
      · by_cases h2 : k = j
        · subst h2; fin_cases d <;> simp [hne.symm] <;> ring
        · simp [h1, h2]
  right_inv := fun ⟨rw_v, Xc, Vc, xr, vr⟩ => by
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun d => ?_)
      (Prod.ext (funext fun d => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))))
    · fin_cases k
      · change (if i = i then Xc 0 + (if (0 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if i = j then Xc 0 - (if (0 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if h : i ≠ i ∧ i ≠ j then xr (⟨i, h⟩, 0) else 0) -
          (if j = i then Xc 0 + (if (0 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if j = j then Xc 0 - (if (0 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if h : j ≠ i ∧ j ≠ j then xr (⟨j, h⟩, 0) else 0) = rw_v 0
        simp [hne.symm]
      · change (if i = i then Xc 1 + (if (1 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if i = j then Xc 1 - (if (1 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if h : i ≠ i ∧ i ≠ j then xr (⟨i, h⟩, 1) else 0) -
          (if j = i then Xc 1 + (if (1 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if j = j then Xc 1 - (if (1 : Fin 2) = 0 then rw_v 0 else rw_v 1) / 2
            else if h : j ≠ i ∧ j ≠ j then xr (⟨j, h⟩, 1) else 0) = rw_v 1
        simp [hne.symm]
      · change (if i = i then Vc 0 + (if (0 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if i = j then Vc 0 - (if (0 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if h : i ≠ i ∧ i ≠ j then vr (⟨i, h⟩, 0) else 0) -
          (if j = i then Vc 0 + (if (0 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if j = j then Vc 0 - (if (0 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if h : j ≠ i ∧ j ≠ j then vr (⟨j, h⟩, 0) else 0) = rw_v 2
        simp [hne.symm]
      · change (if i = i then Vc 1 + (if (1 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if i = j then Vc 1 - (if (1 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if h : i ≠ i ∧ i ≠ j then vr (⟨i, h⟩, 1) else 0) -
          (if j = i then Vc 1 + (if (1 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if j = j then Vc 1 - (if (1 : Fin 2) = 0 then rw_v 2 else rw_v 3) / 2
            else if h : j ≠ i ∧ j ≠ j then vr (⟨j, h⟩, 1) else 0) = rw_v 3
        simp [hne.symm]
    · change ((if i = i then Xc d + (if d = 0 then rw_v 0 else rw_v 1) / 2
            else if i = j then Xc d - (if d = 0 then rw_v 0 else rw_v 1) / 2
            else if h : i ≠ i ∧ i ≠ j then xr (⟨i, h⟩, d) else 0) +
          (if j = i then Xc d + (if d = 0 then rw_v 0 else rw_v 1) / 2
            else if j = j then Xc d - (if d = 0 then rw_v 0 else rw_v 1) / 2
            else if h : j ≠ i ∧ j ≠ j then xr (⟨j, h⟩, d) else 0)) / 2 = Xc d
      simp [hne.symm]
    · change ((if i = i then Vc d + (if d = 0 then rw_v 2 else rw_v 3) / 2
            else if i = j then Vc d - (if d = 0 then rw_v 2 else rw_v 3) / 2
            else if h : i ≠ i ∧ i ≠ j then vr (⟨i, h⟩, d) else 0) +
          (if j = i then Vc d + (if d = 0 then rw_v 2 else rw_v 3) / 2
            else if j = j then Vc d - (if d = 0 then rw_v 2 else rw_v 3) / 2
            else if h : j ≠ i ∧ j ≠ j then vr (⟨j, h⟩, d) else 0)) / 2 = Vc d
      simp [hne.symm]
    · change (if p.1.1 = i then Xc p.2 + (if p.2 = 0 then rw_v 0 else rw_v 1) / 2
        else if p.1.1 = j then Xc p.2 - (if p.2 = 0 then rw_v 0 else rw_v 1) / 2
        else if h : p.1.1 ≠ i ∧ p.1.1 ≠ j then xr (⟨p.1.1, h⟩, p.2) else 0) = xr p
      rw [if_neg p.1.2.1, if_neg p.1.2.2, dif_pos p.1.2]
    · change (if p.1.1 = i then Vc p.2 + (if p.2 = 0 then rw_v 2 else rw_v 3) / 2
        else if p.1.1 = j then Vc p.2 - (if p.2 = 0 then rw_v 2 else rw_v 3) / 2
        else if h : p.1.1 ≠ i ∧ p.1.1 ≠ j then vr (⟨p.1.1, h⟩, p.2) else 0) = vr p
      rw [if_neg p.1.2.1, if_neg p.1.2.2, dif_pos p.1.2]
  continuous_toFun := by
    have hcoord : ∀ p : Fin n × Fin 2, Continuous (fun x : Config n => x p) :=
      fun p => PiLp.continuous_apply 2 (fun _ : Fin n × Fin 2 => ℝ) p
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun k => ?_
      fin_cases k
      · exact ((hcoord (i, 0)).sub (hcoord (j, 0))).comp continuous_fst
      · exact ((hcoord (i, 1)).sub (hcoord (j, 1))).comp continuous_fst
      · exact ((hcoord (i, 0)).sub (hcoord (j, 0))).comp continuous_snd
      · exact ((hcoord (i, 1)).sub (hcoord (j, 1))).comp continuous_snd
    · refine (continuous_pi fun d => (((hcoord (i, d)).add (hcoord (j, d))).div_const 2).comp continuous_fst).prodMk
        ((continuous_pi fun d => (((hcoord (i, d)).add (hcoord (j, d))).div_const 2).comp continuous_snd).prodMk
        ((continuous_pi fun (p : {k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2) => (hcoord (p.1.1, p.2)).comp continuous_fst).prodMk
          (continuous_pi fun (p : {k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2) => (hcoord (p.1.1, p.2)).comp continuous_snd)))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 2 => ℝ)).comp (continuous_pi fun p => ?_)
      by_cases h1 : p.1 = i
      · simp only [if_pos h1]
        have h01 : Continuous (fun w : E4 × PairRest i j => (if p.2 = 0 then w.1 0 else w.1 1) / 2) := by
          split_ifs
          · exact ((continuous_apply 0).comp continuous_fst).div_const 2
          · exact ((continuous_apply 1).comp continuous_fst).div_const 2
        exact ((continuous_apply p.2).comp (continuous_fst.comp continuous_snd)).add h01
      · by_cases h2 : p.1 = j
        · simp only [if_neg h1, if_pos h2]
          have h01 : Continuous (fun w : E4 × PairRest i j => (if p.2 = 0 then w.1 0 else w.1 1) / 2) := by
            split_ifs
            · exact ((continuous_apply 0).comp continuous_fst).div_const 2
            · exact ((continuous_apply 1).comp continuous_fst).div_const 2
          exact ((continuous_apply p.2).comp (continuous_fst.comp continuous_snd)).sub h01
        · simp only [if_neg h1, if_neg h2, dif_pos (And.intro h1 h2)]
          exact (continuous_apply ((⟨p.1, h1, h2⟩ : {k : Fin n // k ≠ i ∧ k ≠ j}), p.2)).comp
            (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 2 => ℝ)).comp (continuous_pi fun p => ?_)
      by_cases h1 : p.1 = i
      · simp only [if_pos h1]
        have h23 : Continuous (fun w : E4 × PairRest i j => (if p.2 = 0 then w.1 2 else w.1 3) / 2) := by
          split_ifs
          · exact ((continuous_apply 2).comp continuous_fst).div_const 2
          · exact ((continuous_apply 3).comp continuous_fst).div_const 2
        exact ((continuous_apply p.2).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).add h23
      · by_cases h2 : p.1 = j
        · simp only [if_neg h1, if_pos h2]
          have h23 : Continuous (fun w : E4 × PairRest i j => (if p.2 = 0 then w.1 2 else w.1 3) / 2) := by
            split_ifs
            · exact ((continuous_apply 2).comp continuous_fst).div_const 2
            · exact ((continuous_apply 3).comp continuous_fst).div_const 2
          exact ((continuous_apply p.2).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub h23
        · simp only [if_neg h1, if_neg h2, dif_pos (And.intro h1 h2)]
          exact (continuous_apply ((⟨p.1, h1, h2⟩ : {k : Fin n // k ≠ i ∧ k ≠ j}), p.2)).comp
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma volume_Ψ_step_pair {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε ρ δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (p_idx : PairIdx n)
    {E : Set (Config n × Config n)} (hEm : MeasurableSet E)
    (hE : E ⊆ U1_set R ε ρ δ (Sum.inr p_idx)) :
    volume (Ψ_step R ε ρ δ '' E) = volume E := by
  rcases p_idx with ⟨⟨i, j⟩, hij⟩
  have hne : i ≠ j := ne_of_lt hij
  let ι_r := {k : Fin n // k ≠ i ∧ k ≠ j}
  let T : (Config n × Config n) ≃L[ℝ] E4 × PairRest i j := pairCoordEquiv hne
  -- Rest shear map L_rest
  let L_rest : PairRest i j ≃ᵐ PairRest i j :=
    { toFun := fun y => (y.1 + δ • y.2.1, y.2.1, y.2.2.1 + δ • y.2.2.2, y.2.2.2)
      invFun := fun y => (y.1 - δ • y.2.1, y.2.1, y.2.2.1 - δ • y.2.2.2, y.2.2.2)
      left_inv := fun ⟨a, b, c, d⟩ => by simp
      right_inv := fun ⟨a, b, c, d⟩ => by simp
      measurable_toFun :=
        (measurable_fst.add ((measurable_fst.comp measurable_snd).const_smul δ)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_snd)).add
          ((measurable_snd.comp (measurable_snd.comp measurable_snd)).const_smul δ)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      measurable_invFun :=
        (measurable_fst.sub ((measurable_fst.comp measurable_snd).const_smul δ)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
          ((measurable_snd.comp (measurable_snd.comp measurable_snd)).const_smul δ)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))) }
  have hmp_rest : MeasurePreserving L_rest volume volume := by
    let e1 : PairRest i j ≃ᵐ PairRest i j :=
      { toFun := fun y => (y.1 + δ • y.2.1, y.2.1, y.2.2.1, y.2.2.2)
        invFun := fun y => (y.1 - δ • y.2.1, y.2.1, y.2.2.1, y.2.2.2)
        left_inv := fun ⟨a, b, c, d⟩ => by simp
        right_inv := fun ⟨a, b, c, d⟩ => by simp
        measurable_toFun :=
          (measurable_fst.add ((measurable_fst.comp measurable_snd).const_smul δ)).prodMk measurable_snd
        measurable_invFun :=
          (measurable_fst.sub ((measurable_fst.comp measurable_snd).const_smul δ)).prodMk measurable_snd }
    have hmp1 : MeasurePreserving e1 volume volume := by
      refine ⟨e1.measurable, ?_⟩
      ext s hs
      rw [e1.map_apply, Measure.volume_eq_prod, Measure.prod_apply_symm (hs.preimage e1.measurable),
        Measure.prod_apply_symm hs]
      refine lintegral_congr fun v => ?_
      exact measure_preimage_add_right (volume : Measure (Fin 2 → ℝ)) (δ • v.1) ((fun x => (x, v)) ⁻¹' s)
    let es : ((ι_r × Fin 2 → ℝ) × (ι_r × Fin 2 → ℝ)) ≃ᵐ ((ι_r × Fin 2 → ℝ) × (ι_r × Fin 2 → ℝ)) :=
      { toFun := fun p => (p.1 + δ • p.2, p.2)
        invFun := fun p => (p.1 - δ • p.2, p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp
        measurable_toFun := (measurable_fst.add (measurable_snd.const_smul δ)).prodMk measurable_snd
        measurable_invFun := (measurable_fst.sub (measurable_snd.const_smul δ)).prodMk measurable_snd }
    have hmp_s : MeasurePreserving es volume volume := by
      refine ⟨es.measurable, ?_⟩
      ext s hs
      rw [es.map_apply, Measure.volume_eq_prod, Measure.prod_apply_symm (hs.preimage es.measurable),
        Measure.prod_apply_symm hs]
      refine lintegral_congr fun v => ?_
      exact measure_preimage_add_right (volume : Measure (ι_r × Fin 2 → ℝ)) (δ • v) ((fun x => (x, v)) ⁻¹' s)
    have hmp2 : MeasurePreserving (Prod.map id (Prod.map id es))
        (volume : Measure (PairRest i j)) (volume : Measure (PairRest i j)) := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hmp_s)
    have hcomp_eq : (L_rest : PairRest i j → PairRest i j) =
        (e1 : PairRest i j → PairRest i j) ∘ Prod.map id (Prod.map id es) := by
      funext ⟨a, b, c, d⟩; rfl
    rw [hcomp_eq]
    exact hmp1.comp hmp2
  -- Show Ψ_step '' E is measurable via time-reversal inverse
  have hImg_meas : MeasurableSet (Ψ_step R ε ρ δ '' E) := by
    have hrev_meas : Measurable (revVel (n := n)) :=
      measurable_fst.prodMk measurable_snd.neg
    have hinv_eq : Ψ_step R ε ρ δ '' E =
        (revVel ⁻¹' U1_set R ε ρ δ (Sum.inr ⟨(i, j), hij⟩)) ∩
        ((revVel ∘ Ψ_step R ε ρ δ ∘ revVel) ⁻¹' E) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hr := Ψ_step_U1_rev hn hε hδ (hE hz)
        exact ⟨hr.2.1, by simp only [Set.mem_preimage, Function.comp_def, hr.2.2, revVel_involutive]; exact hz⟩
      · rintro ⟨hw_u1, hw_in⟩
        have hr := Ψ_step_U1_rev hn hε hδ hw_u1
        refine ⟨revVel (Ψ_step R ε ρ δ (revVel w)), hw_in, ?_⟩
        have h3 : Ψ_step R ε ρ δ (revVel (Ψ_step R ε ρ δ (revVel w))) = revVel (revVel w) := hr.2.2
        simpa [revVel_involutive] using h3
    rw [hinv_eq]
    exact ((measurableSet_U1 R ε ρ δ _).preimage hrev_meas).inter
      (hEm.preimage (hrev_meas.comp ((measurable_Ψ_step R ε ρ δ).comp hrev_meas)))
  -- Transport via T
  have : BorelSpace (({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ)) :=
    inferInstance
  have : BorelSpace ((Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ)) :=
    inferInstance
  have : BorelSpace (PairRest i j) := inferInstance
  have : BorelSpace (E4 × PairRest i j) := inferInstance
  have : Measure.IsAddHaarMeasure (volume : Measure (Config n × Config n)) :=
    volume_prod_isAddHaarMeasure
  have : Measure.IsAddHaarMeasure (volume : Measure (({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ))) :=
    volume_prod_isAddHaarMeasure
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2 → ℝ))) :=
    volume_prod_isAddHaarMeasure
  have : Measure.IsAddHaarMeasure (volume : Measure (PairRest i j)) :=
    volume_prod_isAddHaarMeasure
  have : Measure.IsAddHaarMeasure (volume : Measure (E4 × PairRest i j)) :=
    volume_prod_isAddHaarMeasure
  refine cle_volume_eq_of_image_eq T ?_
  set S : Set (E4 × PairRest i j) := T '' E
  set S' : Set (E4 × PairRest i j) := T '' (Ψ_step R ε ρ δ '' E)
  have hSm : MeasurableSet S := by
    have : S = T.symm ⁻¹' E := by
      ext w
      exact ⟨fun ⟨z, hz, hzw⟩ => by rw [Set.mem_preimage, ← hzw, T.symm_apply_apply]; exact hz,
        fun hw => ⟨T.symm w, hw, T.apply_symm_apply w⟩⟩
    rw [this]; exact hEm.preimage T.symm.continuous.measurable
  have hS'm : MeasurableSet S' := by
    have : S' = T.symm ⁻¹' (Ψ_step R ε ρ δ '' E) := by
      ext w
      exact ⟨fun ⟨z, hz, hzw⟩ => by rw [Set.mem_preimage, ← hzw, T.symm_apply_apply]; exact hz,
        fun hw => ⟨T.symm w, hw, T.apply_symm_apply w⟩⟩
    rw [this]; exact hImg_meas.preimage T.symm.continuous.measurable
  -- For every z ∈ E, describe T (Ψ_step z) in terms of Φ_minus / Φ_plus and L_rest
  have hstep_coord : ∀ z ∈ E,
      (T (Ψ_step R ε ρ δ z)).2 = L_rest (T z).2 ∧
      ∃ p ∈ D4 δ, Φ_minus ε p = (T z).1 ∧ Φ_plus ε δ p = (T (Ψ_step R ε ρ δ z)).1 := by
    intro z hz
    have h1 := hE hz
    rw [Ψ_step_eq_of_mem_U1 h1]
    set t₁ := (hitTime R ε (Sum.inr ⟨(i, j), hij⟩) z.1 z.2).toReal
    set q := z.1 + t₁ • z.2
    set v' := reflectContact (Sum.inr ⟨(i, j), hij⟩) q z.2
    set x' := q + (δ - t₁) • v'
    have htop : hitTime R ε (Sum.inr ⟨(i, j), hij⟩) z.1 z.2 ≠ ⊤ :=
      ne_top_of_lt (h1.2.1.trans_le le_top)
    have hhit : hitTime R ε (Sum.inr ⟨(i, j), hij⟩) z.1 z.2 = ENNReal.ofReal t₁ :=
      (ENNReal.ofReal_toReal htop).symm
    have ht₁_pos : 0 < t₁ := ENNReal.toReal_pos (hitTime_pos R ε _ z.1 z.2).ne' htop
    have ht₁_lt : t₁ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (hhit ▸ h1.2.1)
    have hnext : nextTime R ε z.1 z.2 = ENNReal.ofReal t₁ := by
      rw [← hhit]
      refine le_antisymm (Finset.inf_le (Finset.mem_univ _)) (Finset.le_inf fun β _ => ?_)
      by_cases hβα : β = Sum.inr ⟨(i, j), hij⟩
      · subst hβα; exact le_rfl
      · exact (h1.2.2.1 β hβα).le
    have hseg := admissible_and_active_along_segment (canDepart_of_intAdmissible h1.1.1) ht₁_pos.le hnext.ge
    have hsep_q : separationSq q i j = ε ^ 2 := (hseg.2.2 ht₁_pos (Sum.inr ⟨(i, j), hij⟩)).mpr hhit
    have hdep_q := canDepart_after_reflection hε (canDepart_of_intAdmissible h1.1.1) ht₁_pos hhit
      h1.2.2.1 h1.2.2.2.1
    have hdot_v' : 0 < pairDot q v' i j := hdep_q.2 (Sum.inr ⟨(i, j), hij⟩) hsep_q
    have hu0 : contactNormal (Sum.inr ⟨(i, j), hij⟩) q ≠ 0 :=
      contactNormal_ne_zero_of_isActive (R := R) hε hsep_q
    have hdot_neg : pairDot q z.2 i j < 0 := by
      have href := inner_reflectContact (v := z.2) hu0
      rw [inner_contactNormal_pair, inner_contactNormal_pair] at href
      linarith
    -- Explicit formulas for v' coordinates
    have hnorm_u : ‖contactNormal (Sum.inr ⟨(i, j), hij⟩) q‖ ^ 2 = 2 * ε ^ 2 := by
      rw [norm_sq_contactNormal_pair, hsep_q]
    have hv'_coord : ∀ (k : Fin n) (d : Fin 2),
        v' (k, d) = if k = i then z.2 (i, d) - (pairDot q z.2 i j / ε ^ 2) * (q (i, d) - q (j, d))
          else if k = j then z.2 (j, d) - (pairDot q z.2 i j / ε ^ 2) * (q (j, d) - q (i, d))
          else z.2 (k, d) := by
      intro k d
      dsimp only [v', reflectContact]
      rw [inner_contactNormal_pair, hnorm_u]
      change z.2 (k, d) - (2 * pairDot q z.2 i j / (2 * ε ^ 2)) *
        (if k = i then q (i, d) - q (j, d) else if k = j then q (j, d) - q (i, d) else 0) = _
      have hdiv : 2 * pairDot q z.2 i j / (2 * ε ^ 2) = pairDot q z.2 i j / ε ^ 2 := by
        field_simp [hε.ne']
      rw [hdiv]
      split_ifs with hki hkj
      · subst hki; ring
      · subst hkj; ring
      · ring
    refine ⟨?_, ?_⟩
    · -- Rest component equals L_rest (T z).2
      ext
      · rename_i d
        change (x' (i, d) + x' (j, d)) / 2 =
          (z.1 (i, d) + z.1 (j, d)) / 2 + δ * ((z.2 (i, d) + z.2 (j, d)) / 2)
        have hxi : x' (i, d) = (z.1 (i, d) + t₁ * z.2 (i, d)) + (δ - t₁) * v' (i, d) := rfl
        have hxj : x' (j, d) = (z.1 (j, d) + t₁ * z.2 (j, d)) + (δ - t₁) * v' (j, d) := rfl
        rw [hxi, hxj, hv'_coord i d, hv'_coord j d]
        simp only [↓reduceIte, if_neg hne.symm]; ring
      · rename_i d
        change (v' (i, d) + v' (j, d)) / 2 = (z.2 (i, d) + z.2 (j, d)) / 2
        rw [hv'_coord i d, hv'_coord j d]
        simp only [↓reduceIte, if_neg hne.symm]; ring
      · rename_i p
        change x' (p.1.1, p.2) = z.1 (p.1.1, p.2) + δ * z.2 (p.1.1, p.2)
        have hxk : x' (p.1.1, p.2) = (z.1 (p.1.1, p.2) + t₁ * z.2 (p.1.1, p.2)) + (δ - t₁) * v' (p.1.1, p.2) := rfl
        rw [hxk, hv'_coord p.1.1 p.2, if_neg p.1.2.1, if_neg p.1.2.2]; ring
      · rename_i p
        change v' (p.1.1, p.2) = z.2 (p.1.1, p.2)
        rw [hv'_coord p.1.1 p.2, if_neg p.1.2.1, if_neg p.1.2.2]
    · -- E4 component via exists_D4_of_pair_hit
      have hnorm4 : ((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) ^ 2 +
          ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) ^ 2 = ε ^ 2 := by
        rw [← hsep_q]; simp only [separationSq, Fin.sum_univ_two]
        change _ = ((z.1 (i, 0) + t₁ * z.2 (i, 0)) - (z.1 (j, 0) + t₁ * z.2 (j, 0))) ^ 2 +
          ((z.1 (i, 1) + t₁ * z.2 (i, 1)) - (z.1 (j, 1) + t₁ * z.2 (j, 1))) ^ 2
        ring
      have hdot4 : ((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
          ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1)) < 0 := by
        convert hdot_neg using 1
        simp only [pairDot, Fin.sum_univ_two]
        change _ = ((z.1 (i, 0) + t₁ * z.2 (i, 0)) - (z.1 (j, 0) + t₁ * z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
          ((z.1 (i, 1) + t₁ * z.2 (i, 1)) - (z.1 (j, 1) + t₁ * z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1))
        ring
      obtain ⟨p, hpD, hp_min, hp_plus⟩ := exists_D4_of_pair_hit hε ht₁_pos ht₁_lt hnorm4 hdot4
      refine ⟨p, hpD, hp_min, ?_⟩
      rw [hp_plus]
      have hdot_eq : ((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
          ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1)) =
          pairDot q z.2 i j := by
        simp only [pairDot, Fin.sum_univ_two]
        change _ = ((z.1 (i, 0) + t₁ * z.2 (i, 0)) - (z.1 (j, 0) + t₁ * z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
          ((z.1 (i, 1) + t₁ * z.2 (i, 1)) - (z.1 (j, 1) + t₁ * z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1))
        ring
      have hwd : ∀ d : Fin 2, v' (i, d) - v' (j, d) =
          (z.2 (i, d) - z.2 (j, d)) - (2 * pairDot q z.2 i j / ε ^ 2) * (q (i, d) - q (j, d)) := by
        intro d; rw [hv'_coord i d, hv'_coord j d]; simp only [↓reduceIte, if_neg hne.symm]; ring
      funext k; fin_cases k
      · change (z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0)) +
            (δ - t₁) * ((z.2 (i, 0) - z.2 (j, 0)) -
              2 * (((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
                ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1))) / ε ^ 2 *
                ((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0)))) =
          x' (i, 0) - x' (j, 0)
        rw [hdot_eq]
        have hx0 : x' (i, 0) - x' (j, 0) = (q (i, 0) - q (j, 0)) + (δ - t₁) * (v' (i, 0) - v' (j, 0)) := by
          change ((q (i, 0) + (δ - t₁) * v' (i, 0)) - (q (j, 0) + (δ - t₁) * v' (j, 0))) = _; ring
        rw [hx0, hwd 0]; change _ = ((z.1 (i, 0) + t₁ * z.2 (i, 0)) - (z.1 (j, 0) + t₁ * z.2 (j, 0))) +
          (δ - t₁) * ((z.2 (i, 0) - z.2 (j, 0)) - 2 * pairDot q z.2 i j / ε ^ 2 *
            ((z.1 (i, 0) + t₁ * z.2 (i, 0)) - (z.1 (j, 0) + t₁ * z.2 (j, 0)))); ring
      · change (z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1)) +
            (δ - t₁) * ((z.2 (i, 1) - z.2 (j, 1)) -
              2 * (((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
                ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1))) / ε ^ 2 *
                ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1)))) =
          x' (i, 1) - x' (j, 1)
        rw [hdot_eq]
        have hx1 : x' (i, 1) - x' (j, 1) = (q (i, 1) - q (j, 1)) + (δ - t₁) * (v' (i, 1) - v' (j, 1)) := by
          change ((q (i, 1) + (δ - t₁) * v' (i, 1)) - (q (j, 1) + (δ - t₁) * v' (j, 1))) = _; ring
        rw [hx1, hwd 1]; change _ = ((z.1 (i, 1) + t₁ * z.2 (i, 1)) - (z.1 (j, 1) + t₁ * z.2 (j, 1))) +
          (δ - t₁) * ((z.2 (i, 1) - z.2 (j, 1)) - 2 * pairDot q z.2 i j / ε ^ 2 *
            ((z.1 (i, 1) + t₁ * z.2 (i, 1)) - (z.1 (j, 1) + t₁ * z.2 (j, 1)))); ring
      · change (z.2 (i, 0) - z.2 (j, 0)) -
          2 * (((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
            ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1))) / ε ^ 2 *
            ((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) = v' (i, 0) - v' (j, 0)
        rw [hdot_eq, hwd 0]
        change _ = (z.2 (i, 0) - z.2 (j, 0)) - 2 * pairDot q z.2 i j / ε ^ 2 *
          ((z.1 (i, 0) + t₁ * z.2 (i, 0)) - (z.1 (j, 0) + t₁ * z.2 (j, 0))); ring
      · change (z.2 (i, 1) - z.2 (j, 1)) -
          2 * (((z.1 (i, 0) - z.1 (j, 0)) + t₁ * (z.2 (i, 0) - z.2 (j, 0))) * (z.2 (i, 0) - z.2 (j, 0)) +
            ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) * (z.2 (i, 1) - z.2 (j, 1))) / ε ^ 2 *
            ((z.1 (i, 1) - z.1 (j, 1)) + t₁ * (z.2 (i, 1) - z.2 (j, 1))) = v' (i, 1) - v' (j, 1)
        rw [hdot_eq, hwd 1]
        change _ = (z.2 (i, 1) - z.2 (j, 1)) - 2 * pairDot q z.2 i j / ε ^ 2 *
          ((z.1 (i, 1) + t₁ * z.2 (i, 1)) - (z.1 (j, 1) + t₁ * z.2 (j, 1))); ring
  -- Fubini on E4 × Rest!
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS'm, Measure.prod_apply_symm hSm]
  rw [← hmp_rest.lintegral_comp (measurable_measure_prodMk_right hS'm)]
  refine lintegral_congr fun y => ?_
  set Sy : Set E4 := (fun rw_v => (rw_v, y)) ⁻¹' S
  set S'y : Set E4 := (fun rw_v => (rw_v, L_rest y)) ⁻¹' S'
  set Py : Set E4 := D4 δ ∩ Φ_minus ε ⁻¹' Sy
  have hSym : MeasurableSet Sy := hSm.preimage (measurable_id.prodMk measurable_const)
  have hΦm_meas : Measurable (Φ_minus ε) := by
    refine measurable_pi_lambda _ fun k => ?_
    fin_cases k
    · change Measurable (fun p : E4 => (ε + p 0 * p 2) * Real.cos (p 1) + p 0 * p 3 * Real.sin (p 1))
      fun_prop
    · change Measurable (fun p : E4 => (ε + p 0 * p 2) * Real.sin (p 1) - p 0 * p 3 * Real.cos (p 1))
      fun_prop
    · change Measurable (fun p : E4 => -p 2 * Real.cos (p 1) - p 3 * Real.sin (p 1))
      fun_prop
    · change Measurable (fun p : E4 => -p 2 * Real.sin (p 1) + p 3 * Real.cos (p 1))
      fun_prop
  have hPym : MeasurableSet Py := (measurableSet_D4 δ).inter (hSym.preimage hΦm_meas)
  have hSy_eq : Φ_minus ε '' Py = Sy := by
    ext rw_v
    constructor
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact hp
    · intro hrw
      rcases hrw with ⟨z, hz, hTz⟩
      obtain ⟨_, p, hpD, hp_min, _⟩ := hstep_coord z hz
      have h1 : Φ_minus ε p = rw_v := hp_min.trans (congrArg Prod.fst hTz)
      exact ⟨p, ⟨hpD, by show (Φ_minus ε p, y) ∈ S; rw [h1]; exact ⟨z, hz, hTz⟩⟩, h1⟩
  have hS'y_eq : Φ_plus ε δ '' Py = S'y := by
    ext rw'
    constructor
    · rintro ⟨p, ⟨hpD, hp_in⟩, rfl⟩
      rcases hp_in with ⟨z, hz, hTz⟩
      obtain ⟨hrest_eq, p', hp'D, hp'_min, hp'_plus⟩ := hstep_coord z hz
      have hpp : p = p' := injOn_Φ_minus hε hpD hp'D
        (by have h1 : (T z).1 = Φ_minus ε p := congrArg Prod.fst hTz
            exact h1.symm.trans hp'_min.symm)
      subst hpp
      exact ⟨Ψ_step R ε ρ δ z, ⟨z, hz, rfl⟩,
        Prod.ext hp'_plus.symm (hrest_eq.trans (congrArg L_rest (congrArg Prod.snd hTz)))⟩
    · rintro ⟨w, ⟨z, hz, rfl⟩, hTw⟩
      obtain ⟨hrest_eq, p, hpD, hp_min, hp_plus⟩ := hstep_coord z hz
      have hy_eq : (T z).2 = y := by
        have h1 : L_rest (T z).2 = L_rest y := hrest_eq.symm.trans (congrArg Prod.snd hTw)
        exact L_rest.injective h1
      refine ⟨p, ⟨hpD, ⟨z, hz, Prod.ext hp_min.symm hy_eq⟩⟩, ?_⟩
      exact hp_plus.trans (congrArg Prod.fst hTw)
  rw [← hS'y_eq, ← hSy_eq]
  exact volume_Φ_plus_eq_Φ_minus hε hPym Set.inter_subset_left

private lemma volume_preimage_G_le {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε ρ δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {F : Set (Config n × Config n)} (hFm : MeasurableSet F) :
    volume (G_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F) ≤ volume F := by
  have hrev_meas : Measurable (revVel (n := n)) := measurable_fst.prodMk measurable_snd.neg
  have h0_meas : MeasurableSet (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F) :=
    (measurableSet_U0 R ε ρ δ).inter (hFm.preimage (measurable_Ψ_step R ε ρ δ))
  have h1_meas : ∀ α : ContactIdx n, MeasurableSet (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F) :=
    fun α => (measurableSet_U1 R ε ρ δ α).inter (hFm.preimage (measurable_Ψ_step R ε ρ δ))
  have himg0_meas : MeasurableSet (Ψ_step R ε ρ δ '' (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
    have heq : Ψ_step R ε ρ δ '' (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F) =
        (revVel ⁻¹' U0_set R ε ρ δ) ∩
        ((revVel ∘ Ψ_step R ε ρ δ ∘ revVel) ⁻¹' (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hr := Ψ_step_U0_rev hn hδ hz.1
        exact ⟨hr.2.1, by simp only [Set.mem_preimage, Function.comp_def, hr.2.2, revVel_involutive]; exact hz⟩
      · rintro ⟨hw0, hwin⟩
        have hr := Ψ_step_U0_rev hn hδ hw0
        exact ⟨revVel (Ψ_step R ε ρ δ (revVel w)), hwin, by simpa [revVel_involutive] using hr.2.2⟩
    rw [heq]
    exact ((measurableSet_U0 R ε ρ δ).preimage hrev_meas).inter
      (h0_meas.preimage (hrev_meas.comp ((measurable_Ψ_step R ε ρ δ).comp hrev_meas)))
  have himg1_meas : ∀ α : ContactIdx n,
      MeasurableSet (Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
    intro α
    have heq : Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F) =
        (revVel ⁻¹' U1_set R ε ρ δ α) ∩
        ((revVel ∘ Ψ_step R ε ρ δ ∘ revVel) ⁻¹' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hr := Ψ_step_U1_rev hn hε hδ hz.1
        exact ⟨hr.2.1, by simp only [Set.mem_preimage, Function.comp_def, hr.2.2, revVel_involutive]; exact hz⟩
      · rintro ⟨hw1, hwin⟩
        have hr := Ψ_step_U1_rev hn hε hδ hw1
        exact ⟨revVel (Ψ_step R ε ρ δ (revVel w)), hwin, by simpa [revVel_involutive] using hr.2.2⟩
    rw [heq]
    exact ((measurableSet_U1 R ε ρ δ α).preimage hrev_meas).inter
      ((h1_meas α).preimage (hrev_meas.comp ((measurable_Ψ_step R ε ρ δ).comp hrev_meas)))
  have himg1_vol : ∀ α : ContactIdx n,
      volume (Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) =
        volume (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F) := by
    intro α
    rcases α with ⟨i, d, sgn⟩ | p_idx
    · exact volume_Ψ_step_wall i d sgn (h1_meas _) Set.inter_subset_left
    · exact volume_Ψ_step_pair hn hε hδ p_idx (h1_meas _) Set.inter_subset_left
  have hsub_disj0 : ∀ α : ContactIdx n,
      Disjoint (Ψ_step R ε ρ δ '' (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F))
        (Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
    intro α
    rw [Set.disjoint_left]
    rintro w ⟨z0, hz0, rfl⟩ ⟨z1, hz1, heq⟩
    have hr0 := (Ψ_step_U0_rev hn hδ hz0.1).2.1
    have hr1 := (Ψ_step_U1_rev hn hε hδ hz1.1).2.1
    rw [heq] at hr1
    exact Set.disjoint_left.mp (disjoint_U0_U1 R ε ρ δ α) hr0 hr1
  have hsub_disj1 : Pairwise (fun α β : ContactIdx n =>
      Disjoint (Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F))
        (Ψ_step R ε ρ δ '' (U1_set R ε ρ δ β ∩ Ψ_step R ε ρ δ ⁻¹' F))) := by
    intro α β hne
    rw [Set.disjoint_left]
    rintro w ⟨zα, hzα, rfl⟩ ⟨zβ, hzβ, heq⟩
    have hrα := (Ψ_step_U1_rev hn hε hδ hzα.1).2.1
    have hrβ := (Ψ_step_U1_rev hn hε hδ hzβ.1).2.1
    rw [heq] at hrβ
    exact Set.disjoint_left.mp (pairwise_disjoint_U1 R ε ρ δ hne) hrα hrβ
  have hcover : G_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F ⊆
      (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F) ∪
      ⋃ α : ContactIdx n, (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F) := by
    rintro z ⟨hz0 | hz1, hF⟩
    · exact Or.inl ⟨hz0, hF⟩
    · rcases mem_iUnion.mp hz1 with ⟨α, hα⟩
      exact Or.inr (mem_iUnion.mpr ⟨α, hα, hF⟩)
  calc volume (G_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F)
      ≤ volume ((U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F) ∪
          ⋃ α : ContactIdx n, (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) := measure_mono hcover
    _ ≤ volume (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F) +
          ∑' α : ContactIdx n, volume (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F) :=
        (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _)
    _ = volume (Ψ_step R ε ρ δ '' (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F)) +
          ∑' α : ContactIdx n, volume (Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
        rw [volume_Ψ_step_U0 h0_meas Set.inter_subset_left]
        congr 1; exact tsum_congr fun α => (himg1_vol α).symm
    _ = volume ((Ψ_step R ε ρ δ '' (U0_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' F)) ∪
          ⋃ α : ContactIdx n, Ψ_step R ε ρ δ '' (U1_set R ε ρ δ α ∩ Ψ_step R ε ρ δ ⁻¹' F)) := by
        rw [← measure_iUnion hsub_disj1 himg1_meas, ← measure_union _ (MeasurableSet.iUnion himg1_meas)]
        exact disjoint_iUnion_right.mpr hsub_disj0
    _ ≤ volume F := by
        refine measure_mono ?_
        rintro w (⟨z, ⟨_, hF⟩, rfl⟩ | hw)
        · exact hF
        · rcases mem_iUnion.mp hw with ⟨α, z, ⟨_, hF⟩, rfl⟩
          exact hF

/-! ### Concatenation: staying in `G_set` for `M` steps implies `flowGood` -/

private lemma stepOnce_done_prepend_free {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x v : Config n} (hdep : CanDepart R ε x v) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < nextTime R ε x v) {t' : ℝ} (ht' : 0 ≤ t')
    (hrest : t' = 0 ∨ ∃ k : ℕ, ((stepOnce R ε)^[k] (x + s • v, v, t', 0)).2.2.2 = 1) :
    ∃ m : ℕ, ((stepOnce R ε)^[m] (x, v, s + t', 0)).2.2.2 = 1 := by
  rcases hrest with rfl | ⟨k, hk⟩
  · refine ⟨1, ?_⟩
    simp [stepOnce, hlt.le]
  · cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      by_cases hle' : ENNReal.ofReal t' ≤ nextTime R ε (x + s • v) v
      · have hle : ENNReal.ofReal (s + t') ≤ nextTime R ε x v := by
          rw [nextTime_add_smul hdep hs hlt, ENNReal.ofReal_add hs.le ht']
          exact add_le_add_right hle' _
        refine ⟨1, ?_⟩
        simp [stepOnce, hle]
      · have hst_eq : stepOnce R ε (x + s • v, v, t', 0) =
            (Finset.univ : Finset (ContactIdx n)).toList.foldr (fun α acc =>
              if hitTime R ε α (x + s • v) v < ENNReal.ofReal t' ∧
                 (∀ β : ContactIdx n, β ≠ α → hitTime R ε α (x + s • v) v < hitTime R ε β (x + s • v) v) ∧
                 ⟪v, contactNormal α ((x + s • v) + (hitTime R ε α (x + s • v) v).toReal • v)⟫_ℝ ≠ 0 then
                let τ := (hitTime R ε α (x + s • v) v).toReal
                let q := (x + s • v) + τ • v
                (q, reflectContact α q v, t' - τ, (0 : Fin 3))
              else acc) (0, 0, 0, (2 : Fin 3)) := by
          simp [stepOnce, hle']
        rcases foldr_eq_either R ε (x + s • v) v t' (Finset.univ : Finset (ContactIdx n)).toList with
          hfail | ⟨α, _, h1, h2, h3, hfold⟩
        · rw [← hst_eq] at hfail
          have hfix := stepOnce_iterate_done R ε (stepOnce R ε (x + s • v, v, t', 0)) 0 k
            (by simp [hfail]) (Nat.zero_le k)
          rw [hfix, Function.iterate_zero_apply, hfail] at hk
          exact absurd hk (by decide)
        · rw [hst_eq, hfold] at hk
          have hlt_s : ¬ ENNReal.ofReal (s + t') ≤ nextTime R ε x v := by
            rw [nextTime_add_smul hdep hs hlt, ENNReal.ofReal_add hs.le ht']
            intro hle
            have hle2 : ENNReal.ofReal t' ≤ nextTime R ε (x + s • v) v :=
              (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
            exact hle' hle2
          have htop' : hitTime R ε α (x + s • v) v ≠ ⊤ := ne_top_of_lt (h1.trans_le le_top)
          have hhit_shift : hitTime R ε α x v = ENNReal.ofReal s + hitTime R ε α (x + s • v) v :=
            hitTime_add_smul hdep hs hlt α
          have htoReal : (hitTime R ε α x v).toReal = s + (hitTime R ε α (x + s • v) v).toReal := by
            rw [hhit_shift, ENNReal.toReal_add ENNReal.ofReal_ne_top htop', ENNReal.toReal_ofReal hs.le]
          have hq_eq : x + (hitTime R ε α x v).toReal • v =
              (x + s • v) + (hitTime R ε α (x + s • v) v).toReal • v := by
            rw [htoReal, add_smul, add_assoc]
          have h1_s : hitTime R ε α x v < ENNReal.ofReal (s + t') := by
            rw [hhit_shift, ENNReal.ofReal_add hs.le ht']
            exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h1
          have h2_s : ∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v := by
            intro β hβα
            rw [hhit_shift, hitTime_add_smul hdep hs hlt β]
            exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (h2 β hβα)
          have h3_s : ⟪v, contactNormal α (x + (hitTime R ε α x v).toReal • v)⟫_ℝ ≠ 0 := by
            rwa [hq_eq]
          have hstep : stepOnce R ε (x, v, s + t', 0) =
              ((x + s • v) + (hitTime R ε α (x + s • v) v).toReal • v,
               reflectContact α ((x + s • v) + (hitTime R ε α (x + s • v) v).toReal • v) v,
               t' - (hitTime R ε α (x + s • v) v).toReal, 0) := by
            simp only [stepOnce, ne_eq, not_true_eq_false, ↓reduceIte, hlt_s]
            rw [foldr_unique_hit R ε x v (s + t') _ α (Finset.mem_toList.mpr (Finset.mem_univ α))
              h1_s h2_s h3_s, hq_eq, htoReal]
            congr 2; ring
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep]
          exact hk

private lemma mem_flowGood_of_iterate_G {n : ℕ} {R : Fin 2 → ℝ} {ε ρ δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ (M : ℕ), 0 < M → ∀ z : Config n × Config n,
      (∀ j < M, (Ψ_step R ε ρ δ)^[j] z ∈ G_set R ε ρ δ) →
      z ∈ flowGood R ε ((M : ℝ) * δ) := by
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    intro z hG
    have hzG : z ∈ G_set R ε ρ δ := hG 0 (Nat.zero_lt_succ M)
    have hrest : (M : ℝ) * δ = 0 ∨ ∃ k : ℕ,
        ((stepOnce R ε)^[k] ((Ψ_step R ε ρ δ z).1, (Ψ_step R ε ρ δ z).2, (M : ℝ) * δ, 0)).2.2.2 = 1 := by
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · exact Or.inl (by simp)
      · right
        exact ih hMpos (Ψ_step R ε ρ δ z) fun j hj => by
          rw [← Function.iterate_succ_apply (Ψ_step R ε ρ δ) j z]
          exact hG (j + 1) (Nat.succ_lt_succ hj)
    have htime : ((M + 1 : ℕ) : ℝ) * δ = δ + (M : ℝ) * δ := by push_cast; ring
    rw [flowGood, Set.mem_ofPred_eq, htime]
    rcases hzG with hz0 | hz1
    · rw [Ψ_step_eq_of_mem_U0 hz0] at hrest
      exact stepOnce_done_prepend_free (canDepart_of_intAdmissible hz0.1.1) hδ hz0.2
        (by positivity) hrest
    · rcases mem_iUnion.mp hz1 with ⟨α, hα⟩
      rw [Ψ_step_eq_of_mem_U1 hα] at hrest
      set t₁ := (hitTime R ε α z.1 z.2).toReal
      set q := z.1 + t₁ • z.2
      set v' := reflectContact α q z.2
      have htop : hitTime R ε α z.1 z.2 ≠ ⊤ := ne_top_of_lt (hα.2.1.trans_le le_top)
      have hhit : hitTime R ε α z.1 z.2 = ENNReal.ofReal t₁ := (ENNReal.ofReal_toReal htop).symm
      have ht₁_pos : 0 < t₁ := ENNReal.toReal_pos (hitTime_pos R ε α z.1 z.2).ne' htop
      have ht₁_lt : t₁ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (hhit ▸ hα.2.1)
      have hdep_q := canDepart_after_reflection hε (canDepart_of_intAdmissible hα.1.1) ht₁_pos
        hhit hα.2.2.1 hα.2.2.2.1
      obtain ⟨m, hm⟩ := stepOnce_done_prepend_free hdep_q (by linarith : 0 < δ - t₁)
        hα.2.2.2.2 (by positivity) hrest
      have hlt_tot : hitTime R ε α z.1 z.2 < ENNReal.ofReal (δ + (M : ℝ) * δ) :=
        hα.2.1.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
      have hnot_le : ¬ ENNReal.ofReal (δ + (M : ℝ) * δ) ≤ nextTime R ε z.1 z.2 := by
        intro hle
        exact not_le_of_gt hlt_tot (hle.trans (Finset.inf_le (Finset.mem_univ α)))
      have hstep : stepOnce R ε (z.1, z.2, δ + (M : ℝ) * δ, 0) =
          (q, v', (δ - t₁) + (M : ℝ) * δ, 0) := by
        simp only [stepOnce, ne_eq, not_true_eq_false, ↓reduceIte, hnot_le]
        rw [foldr_unique_hit R ε z.1 z.2 (δ + (M : ℝ) * δ) _ α
          (Finset.mem_toList.mpr (Finset.mem_univ α)) hlt_tot hα.2.2.1 hα.2.2.2.1]
        dsimp only [q, v', t₁]; congr 2; ring
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      exact hm

/-! ### Section 5B: Alexander `O(δ^2)` bound on `Ω \ G_δ`, Zeno/singular nullity, and `OMA.solution` -/

private lemma volume_bdry_admissible_zero {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} (hε : 0 < ε) :
    volume {x : Config n | Admissible R ε x ∧ ¬ IntAdmissible R ε x} = 0 := by
  have hcover : {x : Config n | Admissible R ε x ∧ ¬ IntAdmissible R ε x} ⊆
      ⋃ α : ContactIdx n, {x : Config n | IsActive R ε α x} := by
    intro x ⟨hadm, hnot⟩
    by_contra hnone
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnone
    apply hnot
    refine ⟨fun i d => ?_, fun i j hij => ?_⟩
    · have hle := abs_le.mp (hadm.1 i d)
      have hne1 : x (i, d) ≠ R d - ε := hnone (Sum.inl (i, d, true))
      have hne2 : x (i, d) ≠ -(R d - ε) := hnone (Sum.inl (i, d, false))
      exact abs_lt.mpr ⟨lt_of_le_of_ne hle.1 hne2.symm, lt_of_le_of_ne hle.2 hne1⟩
    · have hle := hadm.2 i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact lt_of_le_of_ne hle (Ne.symm (hnone (Sum.inr ⟨(i, j), hlt⟩)))
      · have hsym : separationSq x i j = separationSq x j i := by
          simp only [separationSq]; refine Finset.sum_congr rfl fun d _ => by ring
        rw [hsym] at hle ⊢
        exact lt_of_le_of_ne hle (Ne.symm (hnone (Sum.inr ⟨(j, i), hgt⟩)))
  refine measure_mono_null hcover (measure_iUnion_null fun α => ?_)
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin n × Fin 2)
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · let c : ℝ := if sgn then R d - ε else -(R d - ε)
    have hpre : {x : Config n | IsActive R ε (Sum.inl (i, d, sgn)) x} =
        (@WithLp.ofLp 2 (Fin n × Fin 2 → ℝ)) ⁻¹' {y : Fin n × Fin 2 → ℝ | y (i, d) = c} := by
      ext x; cases sgn <;> simp [IsActive, c]
    rw [hpre, hmp.measure_preimage
      ((isClosed_eq (continuous_apply (i, d)) continuous_const).measurableSet.nullMeasurableSet)]
    have hle := volume_pi_le_of_peelOne (i, d)
      (isClosed_eq (continuous_apply (i, d)) continuous_const).measurableSet
      (S_rest := Set.univ) (C := 0) (fun y => by
        have hsec : {t : ℝ | (peelOneEquiv (i, d)).symm (t, y) (i, d) = c} = {c} := by
          ext t; simp [peelOneEquiv_symm_apply]
        change volume {t : ℝ | (peelOneEquiv (i, d)).symm (t, y) (i, d) = c} ≤ _
        rw [hsec, Real.volume_singleton]; simp)
    simp at hle; exact hle
  · have h12 : ((i, (0 : Fin 2)) : Fin n × Fin 2) ≠ (i, (1 : Fin 2)) :=
      fun h => by have := congrArg Prod.snd h; norm_num at this
    have hne : i ≠ j := ne_of_lt hij
    have hpre : {x : Config n | IsActive R ε (Sum.inr ⟨(i, j), hij⟩) x} =
        (@WithLp.ofLp 2 (Fin n × Fin 2 → ℝ)) ⁻¹'
          {y : Fin n × Fin 2 → ℝ | (y (i, 0) - y (j, 0)) ^ 2 + (y (i, 1) - y (j, 1)) ^ 2 = ε ^ 2} := by
      ext x; simp [IsActive, separationSq, Fin.sum_univ_two]
    have hSm : MeasurableSet {y : Fin n × Fin 2 → ℝ |
        (y (i, 0) - y (j, 0)) ^ 2 + (y (i, 1) - y (j, 1)) ^ 2 = ε ^ 2} :=
      (isClosed_eq ((((continuous_apply (i, 0)).sub (continuous_apply (j, 0))).pow 2).add
        (((continuous_apply (i, 1)).sub (continuous_apply (j, 1))).pow 2))
        continuous_const).measurableSet
    rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
    have hle := volume_pi_le_of_peelTwo h12 hSm (S_rest := Set.univ) (C := 0) (fun y => by
      have hj0 : (j, (0 : Fin 2)) ≠ (i, 0) ∧ (j, (0 : Fin 2)) ≠ (i, 1) := by
        constructor <;> intro h <;> exact hne.symm (congrArg Prod.fst h)
      have hj1 : (j, (1 : Fin 2)) ≠ (i, 0) ∧ (j, (1 : Fin 2)) ≠ (i, 1) := by
        constructor <;> intro h <;> exact hne.symm (congrArg Prod.fst h)
      have hsec : {z : Fin 2 → ℝ |
          ((peelTwoEquiv h12).symm (z, y) (i, 0) - (peelTwoEquiv h12).symm (z, y) (j, 0)) ^ 2 +
          ((peelTwoEquiv h12).symm (z, y) (i, 1) - (peelTwoEquiv h12).symm (z, y) (j, 1)) ^ 2 = ε ^ 2} =
          {z : Fin 2 → ℝ | (z 0 - y ⟨(j, 0), hj0⟩) ^ 2 + (z 1 - y ⟨(j, 1), hj1⟩) ^ 2 = ε ^ 2} := by
        ext z
        simp only [mem_ofPred_eq, peelTwoEquiv_symm_apply, ↓reduceIte, if_neg h12.symm,
          if_neg hj0.1, if_neg hj0.2, if_neg hj1.1, if_neg hj1.2, dif_pos hj0, dif_pos hj1]
      change volume {z : Fin 2 → ℝ |
          ((peelTwoEquiv h12).symm (z, y) (i, 0) - (peelTwoEquiv h12).symm (z, y) (j, 0)) ^ 2 +
          ((peelTwoEquiv h12).symm (z, y) (i, 1) - (peelTwoEquiv h12).symm (z, y) (j, 1)) ^ 2 = ε ^ 2} ≤ _
      rw [hsec]
      have hc := volume_circle_fin2 hε ![y ⟨(j, 0), hj0⟩, y ⟨(j, 1), hj1⟩]
      simpa using hc.le)
    simp at hle; exact hle

private lemma volume_grazing_pair_zero {n : ℕ} {ε : ℝ} (p_idx : PairIdx n) :
    volume {z : Config n × Config n |
      separationSq z.2 p_idx.1.1 p_idx.1.2 ≠ 0 ∧
      ((z.1 (p_idx.1.1, 0) - z.1 (p_idx.1.2, 0)) * (z.2 (p_idx.1.1, 1) - z.2 (p_idx.1.2, 1)) -
       (z.1 (p_idx.1.1, 1) - z.1 (p_idx.1.2, 1)) * (z.2 (p_idx.1.1, 0) - z.2 (p_idx.1.2, 0))) ^ 2 =
        ε ^ 2 * separationSq z.2 p_idx.1.1 p_idx.1.2} = 0 := by
  rcases p_idx with ⟨⟨i, j⟩, hij⟩
  have hne : i ≠ j := ne_of_lt hij
  set S : Set (Config n × Config n) := {z |
    separationSq z.2 i j ≠ 0 ∧
    ((z.1 (i, 0) - z.1 (j, 0)) * (z.2 (i, 1) - z.2 (j, 1)) -
     (z.1 (i, 1) - z.1 (j, 1)) * (z.2 (i, 0) - z.2 (j, 0))) ^ 2 =
      ε ^ 2 * separationSq z.2 i j}
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {z : Config n × Config n | separationSq z.2 i j ≠ 0} :=
      (measurableSet_eq_fun ((measurable_separationSq i j).comp measurable_snd) measurable_const).compl
    have hlhs : Measurable (fun z : Config n × Config n =>
        ((z.1 (i, 0) - z.1 (j, 0)) * (z.2 (i, 1) - z.2 (j, 1)) -
         (z.1 (i, 1) - z.1 (j, 1)) * (z.2 (i, 0) - z.2 (j, 0))) ^ 2) := by
      have hx0 : Measurable (fun z : Config n × Config n => z.1 (i, 0) - z.1 (j, 0)) :=
        ((EuclideanSpace.proj (i, 0)).continuous.sub (EuclideanSpace.proj (j, 0)).continuous).measurable.comp measurable_fst
      have hx1 : Measurable (fun z : Config n × Config n => z.1 (i, 1) - z.1 (j, 1)) :=
        ((EuclideanSpace.proj (i, 1)).continuous.sub (EuclideanSpace.proj (j, 1)).continuous).measurable.comp measurable_fst
      have hv0 : Measurable (fun z : Config n × Config n => z.2 (i, 0) - z.2 (j, 0)) :=
        ((EuclideanSpace.proj (i, 0)).continuous.sub (EuclideanSpace.proj (j, 0)).continuous).measurable.comp measurable_snd
      have hv1 : Measurable (fun z : Config n × Config n => z.2 (i, 1) - z.2 (j, 1)) :=
        ((EuclideanSpace.proj (i, 1)).continuous.sub (EuclideanSpace.proj (j, 1)).continuous).measurable.comp measurable_snd
      exact ((hx0.mul hv1).sub (hx1.mul hv0)).pow_const 2
    have hrhs : Measurable (fun z : Config n × Config n => ε ^ 2 * separationSq z.2 i j) :=
      measurable_const.mul ((measurable_separationSq i j).comp measurable_snd)
    exact h1.inter (measurableSet_eq_fun hlhs hrhs)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSm]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hSm).aemeasurable).mpr ?_
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only [Pi.zero_apply]
  by_cases hv : separationSq v i j = 0
  · have hempty : (fun x => (x, v)) ⁻¹' S = ∅ := by ext x; simp [S, hv]
    rw [hempty, measure_empty]
  · set w0 := v (i, 0) - v (j, 0)
    set w1 := v (i, 1) - v (j, 1)
    have hw : w0 ≠ 0 ∨ w1 ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hv
      simp only [separationSq, Fin.sum_univ_two]
      change w0 ^ 2 + w1 ^ 2 = 0
      rw [hnot.1, hnot.2]; ring
    have hmp := PiLp.volume_preserving_ofLp (ι := Fin n × Fin 2)
    have h12 : ((i, (0 : Fin 2)) : Fin n × Fin 2) ≠ (i, (1 : Fin 2)) :=
      fun h => by have := congrArg Prod.snd h; norm_num at this
    set Sx : Set (Fin n × Fin 2 → ℝ) := {y |
      ((y (i, 0) - y (j, 0)) * w1 - (y (i, 1) - y (j, 1)) * w0) ^ 2 =
        ε ^ 2 * (w0 ^ 2 + w1 ^ 2)}
    have hSxm : MeasurableSet Sx :=
      (isClosed_eq (((((continuous_apply (i, 0)).sub (continuous_apply (j, 0))).mul continuous_const).sub
        (((continuous_apply (i, 1)).sub (continuous_apply (j, 1))).mul continuous_const)).pow 2)
        continuous_const).measurableSet
    have hpre : (fun x => (x, v)) ⁻¹' S = (@WithLp.ofLp 2 (Fin n × Fin 2 → ℝ)) ⁻¹' Sx := by
      ext x
      simp only [mem_preimage, S, Sx, mem_ofPred_eq, hv, ne_eq, not_false_eq_true, true_and]
      simp only [separationSq, Fin.sum_univ_two, w0, w1]
    rw [hpre, hmp.measure_preimage hSxm.nullMeasurableSet]
    have hle := volume_pi_le_of_peelTwo h12 hSxm (S_rest := Set.univ) (C := 0) (fun y => by
      have hj0 : (j, (0 : Fin 2)) ≠ (i, 0) ∧ (j, (0 : Fin 2)) ≠ (i, 1) := by
        constructor <;> intro h <;> exact hne.symm (congrArg Prod.fst h)
      have hj1 : (j, (1 : Fin 2)) ≠ (i, 0) ∧ (j, (1 : Fin 2)) ≠ (i, 1) := by
        constructor <;> intro h <;> exact hne.symm (congrArg Prod.fst h)
      set yj0 := y ⟨(j, 0), hj0⟩
      set yj1 := y ⟨(j, 1), hj1⟩
      have hsec : {z : Fin 2 → ℝ | (peelTwoEquiv h12).symm (z, y) ∈ Sx} =
          (fun z : Fin 2 → ℝ => z + ![-yj0, -yj1]) ⁻¹'
            {z : Fin 2 → ℝ | (z 0 * w1 - z 1 * w0) ^ 2 = (ε * Real.sqrt (w0 ^ 2 + w1 ^ 2)) ^ 2} := by
        ext z
        simp only [mem_ofPred_eq, mem_preimage, Sx, peelTwoEquiv_symm_apply, ↓reduceIte,
          if_neg h12.symm, if_neg hj0.1, if_neg hj0.2, if_neg hj1.1, if_neg hj1.2,
          dif_pos hj0, dif_pos hj1, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : z 0 + -yj0 = z 0 - yj0 := by ring
        have h2 : z 1 + -yj1 = z 1 - yj1 := by ring
        rw [h1, h2]
      change volume {z : Fin 2 → ℝ | (peelTwoEquiv h12).symm (z, y) ∈ Sx} ≤ _
      rw [hsec, measure_preimage_add_right, volume_two_lines_fin2 hw]
      simp)
    simp at hle; exact hle

private def NearContact {n : ℕ} (R : Fin 2 → ℝ) (ε h : ℝ) (α : ContactIdx n) (x : Config n) : Prop :=
  match α with
  | Sum.inl (i, d, true) => |x (i, d) - (R d - ε)| ≤ h
  | Sum.inl (i, d, false) => |x (i, d) - (-(R d - ε))| ≤ h
  | Sum.inr ⟨(i, j), _⟩ => |Real.sqrt (separationSq x i j) - ε| ≤ 2 * h

private lemma nearContact_of_isActive_dist_le {n : ℕ} {R : Fin 2 → ℝ} {ε h : ℝ} (hε : 0 < ε)
    {α : ContactIdx n} {x q : Config n} (hact : IsActive R ε α q) (hdist : ‖q - x‖ ≤ h) :
    NearContact R ε h α x := by
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · have hcoord : |x (i, d) - q (i, d)| ≤ ‖q - x‖ := by
      rw [abs_sub_comm]
      have h1 : ‖(q - x) (i, d)‖ ≤ ‖q - x‖ := PiLp.norm_apply_le (q - x) (i, d)
      simpa [Real.norm_eq_abs] using h1
    cases sgn
    · simp only [NearContact]; simp only [IsActive] at hact; rw [← hact]; exact hcoord.trans hdist
    · simp only [NearContact]; simp only [IsActive] at hact; rw [← hact]; exact hcoord.trans hdist
  · simp only [NearContact]
    simp only [IsActive] at hact
    let ux : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x (i, 0) - x (j, 0), x (i, 1) - x (j, 1)]
    let uq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q (i, 0) - q (j, 0), q (i, 1) - q (j, 1)]
    have hnx : ‖ux‖ = Real.sqrt (separationSq x i j) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [ux, separationSq, Fin.sum_univ_two]
    have hnq : ‖uq‖ = ε := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h1 : ‖uq.ofLp 0‖ ^ 2 + ‖uq.ofLp 1‖ ^ 2 = separationSq q i j := by
        simp [uq, separationSq, Fin.sum_univ_two]
      rw [h1, hact, Real.sqrt_sq hε.le]
    have hdiff_le : ‖ux - uq‖ ≤ 2 * ‖q - x‖ := by
      have hsq : ‖ux - uq‖ ^ 2 ≤ (2 * ‖q - x‖) ^ 2 := by
        have h1 : ‖ux - uq‖ ^ 2 =
            ((q (i, 0) - x (i, 0)) - (q (j, 0) - x (j, 0))) ^ 2 +
            ((q (i, 1) - x (i, 1)) - (q (j, 1) - x (j, 1))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [ux, uq, PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have h2 : ((q (i, 0) - x (i, 0)) - (q (j, 0) - x (j, 0))) ^ 2 +
            ((q (i, 1) - x (i, 1)) - (q (j, 1) - x (j, 1))) ^ 2 ≤
            2 * ((q (i, 0) - x (i, 0)) ^ 2 + (q (i, 1) - x (i, 1)) ^ 2 +
                 (q (j, 0) - x (j, 0)) ^ 2 + (q (j, 1) - x (j, 1)) ^ 2) := by
          nlinarith [sq_nonneg ((q (i, 0) - x (i, 0)) + (q (j, 0) - x (j, 0))),
            sq_nonneg ((q (i, 1) - x (i, 1)) + (q (j, 1) - x (j, 1)))]
        have hsum_part : ∀ k : Fin n,
            (q (k, 0) - x (k, 0)) ^ 2 + (q (k, 1) - x (k, 1)) ^ 2 ≤ ‖q - x‖ ^ 2 := by
          intro k
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          have hle := Finset.single_le_sum (f := fun m : Fin n => ∑ d : Fin 2, ‖(q - x) (m, d)‖ ^ 2)
            (fun m _ => Finset.sum_nonneg fun d _ => sq_nonneg _) (Finset.mem_univ k)
          simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hle
        linarith [hsum_part i, hsum_part j]
      nlinarith [norm_nonneg (ux - uq), norm_nonneg (q - x)]
    have htri : |‖ux‖ - ‖uq‖| ≤ ‖ux - uq‖ := abs_norm_sub_norm_le ux uq
    rw [hnx, hnq] at htri
    linarith

private lemma measurableSet_nearContact {n : ℕ} (R : Fin 2 → ℝ) (ε h : ℝ) (α : ContactIdx n) :
    MeasurableSet {x : Config n | NearContact R ε h α x} := by
  rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
  · cases sgn <;> exact (isClosed_le
      (continuous_abs.comp ((EuclideanSpace.proj (i, d)).continuous.sub continuous_const))
      continuous_const).measurableSet
  · exact measurableSet_le
      (continuous_abs.measurable.comp ((Real.continuous_sqrt.measurable.comp
        (measurable_separationSq i j)).sub measurable_const))
      measurable_const

private lemma volume_nearBoth_wall_pair {n : ℕ} {R : Fin 2 → ℝ} {ε M h : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hh0 : 0 ≤ h) (hhε : 2 * h ≤ ε)
    (i : Fin n) (d : Fin 2) (sgn : Bool) (p_idx : PairIdx n) :
    volume {x : Config n | (∀ p, |x p| ≤ M) ∧
      NearContact R ε h (Sum.inl (i, d, sgn)) x ∧ NearContact R ε h (Sum.inr p_idx) x} ≤
      ENNReal.ofReal (16 * Real.pi * ε * (2 * M) ^ (2 * n - 3) * h ^ 2) := by
  rcases p_idx with ⟨⟨j, k⟩, hjk⟩
  have hjk_ne : j ≠ k := ne_of_lt hjk
  -- Pick l ∈ {j, k} with l ≠ i and m the other element of {j, k}
  obtain ⟨l, m, hli, hlm, hsep_eq⟩ : ∃ l m : Fin n, l ≠ i ∧ l ≠ m ∧
      ∀ y : Fin n × Fin 2 → ℝ,
        (y (j, 0) - y (k, 0)) ^ 2 + (y (j, 1) - y (k, 1)) ^ 2 =
        (y (l, 0) - y (m, 0)) ^ 2 + (y (l, 1) - y (m, 1)) ^ 2 := by
    by_cases hji : j = i
    · exact ⟨k, j, hji ▸ hjk_ne.symm, hjk_ne.symm, fun y => by ring⟩
    · exact ⟨j, k, hji, hjk_ne, fun y => rfl⟩
  let c : ℝ := if sgn then R d - ε else -(R d - ε)
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin n × Fin 2)
  set S : Set (Fin n × Fin 2 → ℝ) := {y | (∀ p, |y p| ≤ M) ∧ |y (i, d) - c| ≤ h ∧
    |Real.sqrt ((y (l, 0) - y (m, 0)) ^ 2 + (y (l, 1) - y (m, 1)) ^ 2) - ε| ≤ 2 * h}
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {y : Fin n × Fin 2 → ℝ | ∀ p, |y p| ≤ M} := by
      have : {y : Fin n × Fin 2 → ℝ | ∀ p, |y p| ≤ M} = ⋂ p, {y | |y p| ≤ M} := by ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun p =>
        (isClosed_le (continuous_abs.comp (continuous_apply p)) continuous_const).measurableSet
    have h2 : MeasurableSet {y : Fin n × Fin 2 → ℝ | |y (i, d) - c| ≤ h} :=
      (isClosed_le (continuous_abs.comp ((continuous_apply (i, d)).sub continuous_const))
        continuous_const).measurableSet
    have h3 : MeasurableSet {y : Fin n × Fin 2 → ℝ |
        |Real.sqrt ((y (l, 0) - y (m, 0)) ^ 2 + (y (l, 1) - y (m, 1)) ^ 2) - ε| ≤ 2 * h} :=
      (isClosed_le (continuous_abs.comp ((Real.continuous_sqrt.comp
        ((((continuous_apply (l, 0)).sub (continuous_apply (m, 0))).pow 2).add
          (((continuous_apply (l, 1)).sub (continuous_apply (m, 1))).pow 2))).sub continuous_const))
        continuous_const).measurableSet
    exact h1.inter (h2.inter h3)
  have hpre : {x : Config n | (∀ p, |x p| ≤ M) ∧
      NearContact R ε h (Sum.inl (i, d, sgn)) x ∧ NearContact R ε h (Sum.inr ⟨(j, k), hjk⟩) x} =
      (@WithLp.ofLp 2 (Fin n × Fin 2 → ℝ)) ⁻¹' S := by
    ext x
    cases sgn <;> simp [S, c, NearContact, separationSq, Fin.sum_univ_two, hsep_eq]
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  have h12 : ((l, (0 : Fin 2)) : Fin n × Fin 2) ≠ (l, (1 : Fin 2)) :=
    fun h => by have := congrArg Prod.snd h; norm_num at this
  have hid_mem : (i, d) ≠ (l, 0) ∧ (i, d) ≠ (l, 1) :=
    ⟨fun h => hli (congrArg Prod.fst h).symm, fun h => hli (congrArg Prod.fst h).symm⟩
  have hm0 : (m, (0 : Fin 2)) ≠ (l, 0) ∧ (m, (0 : Fin 2)) ≠ (l, 1) :=
    ⟨fun h => hlm (congrArg Prod.fst h).symm, fun h => hlm (congrArg Prod.fst h).symm⟩
  have hm1 : (m, (1 : Fin 2)) ≠ (l, 0) ∧ (m, (1 : Fin 2)) ≠ (l, 1) :=
    ⟨fun h => hlm (congrArg Prod.fst h).symm, fun h => hlm (congrArg Prod.fst h).symm⟩
  let ι1 := {q : Fin n × Fin 2 // q ≠ (l, 0) ∧ q ≠ (l, 1)}
  set S1 : Set (ι1 → ℝ) := {y | (∀ q, |y q| ≤ M) ∧ |y ⟨(i, d), hid_mem⟩ - c| ≤ h}
  have hS1m : MeasurableSet S1 := by
    have h1 : MeasurableSet {y : ι1 → ℝ | ∀ q, |y q| ≤ M} := by
      have : {y : ι1 → ℝ | ∀ q, |y q| ≤ M} = ⋂ q, {y | |y q| ≤ M} := by ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun q =>
        (isClosed_le (continuous_abs.comp (continuous_apply q)) continuous_const).measurableSet
    have h2 : MeasurableSet {y : ι1 → ℝ | |y ⟨(i, d), hid_mem⟩ - c| ≤ h} :=
      (isClosed_le (continuous_abs.comp ((continuous_apply _).sub continuous_const))
        continuous_const).measurableSet
    exact h1.inter h2
  have hstep1 : volume S ≤ ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) * volume S1 := by
    refine volume_pi_le_of_peelTwo h12 hSm fun y => ?_
    by_cases hy : y ∈ S1
    · rw [Set.indicator_of_mem hy]
      refine (measure_mono ?_).trans (volume_annulus_fin2 hε (by linarith) hhε
        ![y ⟨(m, 0), hm0⟩, y ⟨(m, 1), hm1⟩])
      intro z hz
      have h3 := hz.2.2
      simp only [peelTwoEquiv_symm_apply, ↓reduceIte, if_neg h12.symm,
        if_neg hm0.1, if_neg hm0.2, if_neg hm1.1, if_neg hm1.2, dif_pos hm0, dif_pos hm1] at h3
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h3
    · rw [Set.indicator_of_notMem hy]
      have hempty : {z : Fin 2 → ℝ | (peelTwoEquiv h12).symm (z, y) ∈ S} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hz; apply hy
        refine ⟨fun q => ?_, ?_⟩
        · have hq := hz.1 q.1
          simpa [peelTwoEquiv_symm_apply, if_neg q.2.1, if_neg q.2.2, dif_pos q.2] using hq
        · have hi := hz.2.1
          rw [peelTwoEquiv_symm_apply, if_neg hid_mem.1, if_neg hid_mem.2, dif_pos hid_mem] at hi
          exact hi
      rw [hempty, measure_empty]
  let p_id : ι1 := ⟨(i, d), hid_mem⟩
  let ι2 := {q : ι1 // q ≠ p_id}
  set S2 : Set (ι2 → ℝ) := {y | ∀ q, |y q| ≤ M}
  have hstep2 : volume S1 ≤ ENNReal.ofReal (2 * h) * volume S2 := by
    refine volume_pi_le_of_peelOne p_id hS1m fun y => ?_
    by_cases hy : y ∈ S2
    · rw [Set.indicator_of_mem hy]
      have hsub : {t : ℝ | (peelOneEquiv p_id).symm (t, y) ∈ S1} ⊆ Icc (c - h) (c + h) := by
        intro t ht
        have h1 := ht.2
        rw [peelOneEquiv_symm_apply, dif_pos rfl, abs_le] at h1
        exact ⟨by linarith, by linarith⟩
      calc volume {t : ℝ | (peelOneEquiv p_id).symm (t, y) ∈ S1}
          ≤ volume (Icc (c - h) (c + h)) := measure_mono hsub
        _ = ENNReal.ofReal (2 * h) := by rw [Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hy]
      have hempty : {t : ℝ | (peelOneEquiv p_id).symm (t, y) ∈ S1} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ht; apply hy; intro q
        have hq := ht.1 q.1
        simpa [peelOneEquiv_symm_apply, dif_neg q.2] using hq
      rw [hempty, measure_empty]
  have hcard2 : Fintype.card ι2 = 2 * n - 3 := by
    have hc0 : Fintype.card (Fin n × Fin 2) = 2 * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have hc1 : Fintype.card ι1 = 2 * n - 2 := by
      have hsub : Fintype.card ι1 + Fintype.card {q : Fin n × Fin 2 // q = (l, 0) ∨ q = (l, 1)} =
          Fintype.card (Fin n × Fin 2) := by
        have := Fintype.card_subtype_compl (fun q : Fin n × Fin 2 => q = (l, 0) ∨ q = (l, 1))
        have h1 : Fintype.card ι1 = Fintype.card {q : Fin n × Fin 2 // ¬(q = (l, 0) ∨ q = (l, 1))} :=
          Fintype.card_congr (pairComplEquiv (l, 0) (l, 1)).symm
        have h2 : Fintype.card {q : Fin n × Fin 2 // q = (l, 0) ∨ q = (l, 1)} = 2 := by
          rw [Fintype.card_congr (pairSubtypeEquiv h12), Fintype.card_fin]
        have h2le : 2 ≤ 2 * n := by
          have : 2 ≤ Fintype.card (Fin n) := by
            have hne_fin : l ≠ i := hli
            exact Fintype.one_lt_card_iff.mpr ⟨l, i, hne_fin⟩
          rw [Fintype.card_fin] at this; omega
        omega
      have h2 : Fintype.card {q : Fin n × Fin 2 // q = (l, 0) ∨ q = (l, 1)} = 2 := by
        rw [Fintype.card_congr (pairSubtypeEquiv h12), Fintype.card_fin]
      omega
    have h2 : Fintype.card ι2 = Fintype.card ι1 - 1 :=
      Fintype.card_subtype_compl (fun q : ι1 => q = p_id)
    omega
  calc volume S
      ≤ ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) * (ENNReal.ofReal (2 * h) * volume S2) :=
        hstep1.trans (mul_le_mul_right hstep2 _)
    _ = ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) *
          (ENNReal.ofReal (2 * h) * ENNReal.ofReal (2 * M) ^ (2 * n - 3)) := by
        rw [volume_pi_box M, hcard2]
    _ = ENNReal.ofReal (16 * Real.pi * ε * (2 * M) ^ (2 * n - 3) * h ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma volume_nearBoth_le {n : ℕ} {R : Fin 2 → ℝ} {ε M h : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hh0 : 0 ≤ h)
    (hhε : 2 * h ≤ ε) (hhR : ∀ d, h < R d - ε)
    {α β : ContactIdx n} (hne : α ≠ β) :
    volume {x : Config n | (∀ p, |x p| ≤ M) ∧ NearContact R ε h α x ∧ NearContact R ε h β x} ≤
      ENNReal.ofReal ((4 * (2 * M) ^ (2 * n - 2) +
        16 * Real.pi * ε * (2 * M) ^ (2 * n - 3) +
        64 * Real.pi ^ 2 * ε ^ 2 * (2 * M) ^ (2 * n - 4)) * h ^ 2) := by
  have hC1_nn : 0 ≤ 4 * (2 * M) ^ (2 * n - 2) := by positivity
  have hC2_nn : 0 ≤ 16 * Real.pi * ε * (2 * M) ^ (2 * n - 3) := by positivity
  have hC3_nn : 0 ≤ 64 * Real.pi ^ 2 * ε ^ 2 * (2 * M) ^ (2 * n - 4) := by positivity
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin n × Fin 2)
  rcases α with ⟨i, d, s1⟩ | ⟨⟨i, j⟩, hij⟩ <;> rcases β with ⟨i', d', s2⟩ | ⟨⟨k, l⟩, hkl⟩
  · -- Wall-Wall
    by_cases hid : (i, d) = (i', d')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hid
      have hs : s1 ≠ s2 := fun h => hne (by subst h; rfl)
      have hempty : {x : Config n | (∀ p, |x p| ≤ M) ∧
          NearContact R ε h (Sum.inl (i, d, s1)) x ∧ NearContact R ε h (Sum.inl (i, d, s2)) x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩
        cases s1 <;> cases s2
        · exact hs rfl
        · simp only [NearContact, abs_le] at h1 h2; linarith [hhR d]
        · simp only [NearContact, abs_le] at h1 h2; linarith [hhR d]
        · exact hs rfl
      rw [hempty, measure_empty]; exact bot_le
    · let c1 : ℝ := if s1 then R d - ε else -(R d - ε)
      let c2 : ℝ := if s2 then R d' - ε else -(R d' - ε)
      set S : Set (Fin n × Fin 2 → ℝ) := {y | (∀ p, |y p| ≤ M) ∧ |y (i, d) - c1| ≤ h ∧ |y (i', d') - c2| ≤ h}
      have hSm : MeasurableSet S := by
        have h1 : MeasurableSet {y : Fin n × Fin 2 → ℝ | ∀ p, |y p| ≤ M} := by
          have : {y : Fin n × Fin 2 → ℝ | ∀ p, |y p| ≤ M} = ⋂ p, {y | |y p| ≤ M} := by ext y; simp
          rw [this]
          exact MeasurableSet.iInter fun p =>
            (isClosed_le (continuous_abs.comp (continuous_apply p)) continuous_const).measurableSet
        have h2 : MeasurableSet {y : Fin n × Fin 2 → ℝ | |y (i, d) - c1| ≤ h} :=
          (isClosed_le (continuous_abs.comp ((continuous_apply (i, d)).sub continuous_const))
            continuous_const).measurableSet
        have h3 : MeasurableSet {y : Fin n × Fin 2 → ℝ | |y (i', d') - c2| ≤ h} :=
          (isClosed_le (continuous_abs.comp ((continuous_apply (i', d')).sub continuous_const))
            continuous_const).measurableSet
        exact h1.inter (h2.inter h3)
      have hpre : {x : Config n | (∀ p, |x p| ≤ M) ∧
          NearContact R ε h (Sum.inl (i, d, s1)) x ∧ NearContact R ε h (Sum.inl (i', d', s2)) x} =
          (@WithLp.ofLp 2 (Fin n × Fin 2 → ℝ)) ⁻¹' S := by
        ext x; cases s1 <;> cases s2 <;> simp [S, c1, c2, NearContact]
      rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
      let ι1 := {q : Fin n × Fin 2 // q ≠ (i, d)}
      let p2 : ι1 := ⟨(i', d'), Ne.symm hid⟩
      set S1 : Set (ι1 → ℝ) := {y | (∀ q, |y q| ≤ M) ∧ |y p2 - c2| ≤ h}
      have hS1m : MeasurableSet S1 := by
        have h1 : MeasurableSet {y : ι1 → ℝ | ∀ q, |y q| ≤ M} := by
          have : {y : ι1 → ℝ | ∀ q, |y q| ≤ M} = ⋂ q, {y | |y q| ≤ M} := by ext y; simp
          rw [this]
          exact MeasurableSet.iInter fun q =>
            (isClosed_le (continuous_abs.comp (continuous_apply q)) continuous_const).measurableSet
        exact h1.inter (isClosed_le (continuous_abs.comp ((continuous_apply p2).sub continuous_const))
          continuous_const).measurableSet
      have hstep1 : volume S ≤ ENNReal.ofReal (2 * h) * volume S1 := by
        refine volume_pi_le_of_peelOne (i, d) hSm fun y => ?_
        by_cases hy : y ∈ S1
        · rw [Set.indicator_of_mem hy]
          have hsub : {t : ℝ | (peelOneEquiv (i, d)).symm (t, y) ∈ S} ⊆ Icc (c1 - h) (c1 + h) := by
            intro t ht; have := ht.2.1
            simp only [peelOneEquiv_symm_apply, ↓reduceDIte, abs_le] at this
            exact ⟨by linarith, by linarith⟩
          exact (measure_mono hsub).trans (by rw [Real.volume_Icc]; exact le_of_eq (by congr 1; ring))
        · rw [Set.indicator_of_notMem hy]
          have hempty : {t : ℝ | (peelOneEquiv (i, d)).symm (t, y) ∈ S} = ∅ := by
            ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro ht; apply hy; refine ⟨fun q => ?_, ?_⟩
            · simpa [peelOneEquiv_symm_apply, dif_neg q.2] using ht.1 q.1
            · have h2 := ht.2.2
              rw [peelOneEquiv_symm_apply, dif_neg p2.2] at h2
              exact h2
          rw [hempty, measure_empty]
      let ι2 := {q : ι1 // q ≠ p2}
      set S2 : Set (ι2 → ℝ) := {y | ∀ q, |y q| ≤ M}
      have hstep2 : volume S1 ≤ ENNReal.ofReal (2 * h) * volume S2 := by
        refine volume_pi_le_of_peelOne p2 hS1m fun y => ?_
        by_cases hy : y ∈ S2
        · rw [Set.indicator_of_mem hy]
          have hsub : {t : ℝ | (peelOneEquiv p2).symm (t, y) ∈ S1} ⊆ Icc (c2 - h) (c2 + h) := by
            intro t ht; have := ht.2
            simp only [peelOneEquiv_symm_apply, ↓reduceDIte, abs_le] at this
            exact ⟨by linarith, by linarith⟩
          exact (measure_mono hsub).trans (by rw [Real.volume_Icc]; exact le_of_eq (by congr 1; ring))
        · rw [Set.indicator_of_notMem hy]
          have hempty : {t : ℝ | (peelOneEquiv p2).symm (t, y) ∈ S1} = ∅ := by
            ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro ht; apply hy; intro q
            simpa [peelOneEquiv_symm_apply, dif_neg q.2] using ht.1 q.1
          rw [hempty, measure_empty]
      have hcard2 : Fintype.card ι2 = 2 * n - 2 := by
        have hc0 : Fintype.card (Fin n × Fin 2) = 2 * n := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
        have hc1 : Fintype.card ι1 = Fintype.card (Fin n × Fin 2) - 1 :=
          Fintype.card_subtype_compl (fun q => q = (i, d))
        have hc2 : Fintype.card ι2 = Fintype.card ι1 - 1 :=
          Fintype.card_subtype_compl (fun q => q = p2)
        omega
      calc volume S
          ≤ ENNReal.ofReal (2 * h) * (ENNReal.ofReal (2 * h) * volume S2) :=
            hstep1.trans (mul_le_mul_right hstep2 _)
        _ = ENNReal.ofReal (2 * h) * (ENNReal.ofReal (2 * h) * ENNReal.ofReal (2 * M) ^ (2 * n - 2)) := by
            rw [volume_pi_box M, hcard2]
        _ = ENNReal.ofReal (4 * (2 * M) ^ (2 * n - 2) * h ^ 2) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg h])
  · -- Wall-Pair
    exact (volume_nearBoth_wall_pair hε hM hh0 hhε i d s1 ⟨(k, l), hkl⟩).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg h]))
  · -- Pair-Wall (by symmetry!)
    have heq : {x : Config n | (∀ p, |x p| ≤ M) ∧
        NearContact R ε h (Sum.inr ⟨(i, j), hij⟩) x ∧ NearContact R ε h (Sum.inl (i', d', s2)) x} =
        {x : Config n | (∀ p, |x p| ≤ M) ∧
          NearContact R ε h (Sum.inl (i', d', s2)) x ∧ NearContact R ε h (Sum.inr ⟨(i, j), hij⟩) x} := by
      ext x; simp [and_comm]
    rw [heq]
    exact (volume_nearBoth_wall_pair hε hM hh0 hhε i' d' s2 ⟨(i, j), hij⟩).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg h]))
  · -- Pair-Pair
    have hij_ne : i ≠ j := ne_of_lt hij
    have hkl_ne : k ≠ l := ne_of_lt hkl
    obtain ⟨a, b, hai, haj, hab, hsep_eq⟩ : ∃ a b : Fin n, a ≠ i ∧ a ≠ j ∧ a ≠ b ∧
        ∀ y : Fin n × Fin 2 → ℝ,
          (y (k, 0) - y (l, 0)) ^ 2 + (y (k, 1) - y (l, 1)) ^ 2 =
          (y (a, 0) - y (b, 0)) ^ 2 + (y (a, 1) - y (b, 1)) ^ 2 := by
      by_cases hk : k ≠ i ∧ k ≠ j
      · exact ⟨k, l, hk.1, hk.2, hkl_ne, fun _ => rfl⟩
      · by_cases hl : l ≠ i ∧ l ≠ j
        · exact ⟨l, k, hl.1, hl.2, hkl_ne.symm, fun _ => by ring⟩
        · exfalso; apply hne
          push Not at hk hl
          have hki : k = i ∨ k = j := by by_cases h : k = i; exact Or.inl h; exact Or.inr (hk h)
          have hli : l = i ∨ l = j := by by_cases h : l = i; exact Or.inl h; exact Or.inr (hl h)
          rcases hki with rfl | rfl <;> rcases hli with rfl | rfl
          · exact absurd rfl hkl_ne
          · rfl
          · exact absurd (lt_trans hij hkl) (lt_irrefl _)
          · exact absurd rfl hkl_ne
    set S : Set (Fin n × Fin 2 → ℝ) := {y | (∀ p, |y p| ≤ M) ∧
      |Real.sqrt ((y (i, 0) - y (j, 0)) ^ 2 + (y (i, 1) - y (j, 1)) ^ 2) - ε| ≤ 2 * h ∧
      |Real.sqrt ((y (a, 0) - y (b, 0)) ^ 2 + (y (a, 1) - y (b, 1)) ^ 2) - ε| ≤ 2 * h}
    have hSm : MeasurableSet S := by
      have h1 : MeasurableSet {y : Fin n × Fin 2 → ℝ | ∀ p, |y p| ≤ M} := by
        have : {y : Fin n × Fin 2 → ℝ | ∀ p, |y p| ≤ M} = ⋂ p, {y | |y p| ≤ M} := by ext y; simp
        rw [this]
        exact MeasurableSet.iInter fun p =>
          (isClosed_le (continuous_abs.comp (continuous_apply p)) continuous_const).measurableSet
      have h2 : MeasurableSet {y : Fin n × Fin 2 → ℝ |
          |Real.sqrt ((y (i, 0) - y (j, 0)) ^ 2 + (y (i, 1) - y (j, 1)) ^ 2) - ε| ≤ 2 * h} :=
        (isClosed_le (continuous_abs.comp ((Real.continuous_sqrt.comp
          ((((continuous_apply (i, 0)).sub (continuous_apply (j, 0))).pow 2).add
            (((continuous_apply (i, 1)).sub (continuous_apply (j, 1))).pow 2))).sub continuous_const))
          continuous_const).measurableSet
      have h3 : MeasurableSet {y : Fin n × Fin 2 → ℝ |
          |Real.sqrt ((y (a, 0) - y (b, 0)) ^ 2 + (y (a, 1) - y (b, 1)) ^ 2) - ε| ≤ 2 * h} :=
        (isClosed_le (continuous_abs.comp ((Real.continuous_sqrt.comp
          ((((continuous_apply (a, 0)).sub (continuous_apply (b, 0))).pow 2).add
            (((continuous_apply (a, 1)).sub (continuous_apply (b, 1))).pow 2))).sub continuous_const))
          continuous_const).measurableSet
      exact h1.inter (h2.inter h3)
    have hpre : {x : Config n | (∀ p, |x p| ≤ M) ∧
        NearContact R ε h (Sum.inr ⟨(i, j), hij⟩) x ∧ NearContact R ε h (Sum.inr ⟨(k, l), hkl⟩) x} =
        (@WithLp.ofLp 2 (Fin n × Fin 2 → ℝ)) ⁻¹' S := by
      ext x; simp [S, NearContact, separationSq, Fin.sum_univ_two, hsep_eq]
    rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
    have ha12 : ((a, (0 : Fin 2)) : Fin n × Fin 2) ≠ (a, (1 : Fin 2)) :=
      fun h => by have := congrArg Prod.snd h; norm_num at this
    have hb0 : (b, (0 : Fin 2)) ≠ (a, 0) ∧ (b, (0 : Fin 2)) ≠ (a, 1) :=
      ⟨fun h => hab (congrArg Prod.fst h).symm, fun h => hab (congrArg Prod.fst h).symm⟩
    have hb1 : (b, (1 : Fin 2)) ≠ (a, 0) ∧ (b, (1 : Fin 2)) ≠ (a, 1) :=
      ⟨fun h => hab (congrArg Prod.fst h).symm, fun h => hab (congrArg Prod.fst h).symm⟩
    have hi0 : (i, (0 : Fin 2)) ≠ (a, 0) ∧ (i, (0 : Fin 2)) ≠ (a, 1) :=
      ⟨fun h => hai (congrArg Prod.fst h).symm, fun h => hai (congrArg Prod.fst h).symm⟩
    have hi1 : (i, (1 : Fin 2)) ≠ (a, 0) ∧ (i, (1 : Fin 2)) ≠ (a, 1) :=
      ⟨fun h => hai (congrArg Prod.fst h).symm, fun h => hai (congrArg Prod.fst h).symm⟩
    have hj0 : (j, (0 : Fin 2)) ≠ (a, 0) ∧ (j, (0 : Fin 2)) ≠ (a, 1) :=
      ⟨fun h => haj (congrArg Prod.fst h).symm, fun h => haj (congrArg Prod.fst h).symm⟩
    have hj1 : (j, (1 : Fin 2)) ≠ (a, 0) ∧ (j, (1 : Fin 2)) ≠ (a, 1) :=
      ⟨fun h => haj (congrArg Prod.fst h).symm, fun h => haj (congrArg Prod.fst h).symm⟩
    let ι1 := {q : Fin n × Fin 2 // q ≠ (a, 0) ∧ q ≠ (a, 1)}
    let pi0 : ι1 := ⟨(i, 0), hi0⟩
    let pi1 : ι1 := ⟨(i, 1), hi1⟩
    let pj0 : ι1 := ⟨(j, 0), hj0⟩
    let pj1 : ι1 := ⟨(j, 1), hj1⟩
    have hi12 : pi0 ≠ pi1 := fun h => by have := congrArg (fun x => x.1.2) h; simp [pi0, pi1] at this
    set S1 : Set (ι1 → ℝ) := {y | (∀ q, |y q| ≤ M) ∧
      |Real.sqrt ((y pi0 - y pj0) ^ 2 + (y pi1 - y pj1) ^ 2) - ε| ≤ 2 * h}
    have hS1m : MeasurableSet S1 := by
      have h1 : MeasurableSet {y : ι1 → ℝ | ∀ q, |y q| ≤ M} := by
        have : {y : ι1 → ℝ | ∀ q, |y q| ≤ M} = ⋂ q, {y | |y q| ≤ M} := by ext y; simp
        rw [this]
        exact MeasurableSet.iInter fun q =>
          (isClosed_le (continuous_abs.comp (continuous_apply q)) continuous_const).measurableSet
      have h2 : MeasurableSet {y : ι1 → ℝ |
          |Real.sqrt ((y pi0 - y pj0) ^ 2 + (y pi1 - y pj1) ^ 2) - ε| ≤ 2 * h} :=
        (isClosed_le (continuous_abs.comp ((Real.continuous_sqrt.comp
          ((((continuous_apply pi0).sub (continuous_apply pj0)).pow 2).add
            (((continuous_apply pi1).sub (continuous_apply pj1)).pow 2))).sub continuous_const))
          continuous_const).measurableSet
      exact h1.inter h2
    have hstep1 : volume S ≤ ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) * volume S1 := by
      refine volume_pi_le_of_peelTwo ha12 hSm fun y => ?_
      by_cases hy : y ∈ S1
      · rw [Set.indicator_of_mem hy]
        refine (measure_mono ?_).trans (volume_annulus_fin2 hε (by linarith) hhε
          ![y ⟨(b, 0), hb0⟩, y ⟨(b, 1), hb1⟩])
        intro z hz
        have h3 := hz.2.2
        simp only [peelTwoEquiv_symm_apply, ↓reduceIte, if_neg ha12.symm,
          if_neg hb0.1, if_neg hb0.2, if_neg hb1.1, if_neg hb1.2, dif_pos hb0, dif_pos hb1] at h3
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h3
      · rw [Set.indicator_of_notMem hy]
        have hempty : {z : Fin 2 → ℝ | (peelTwoEquiv ha12).symm (z, y) ∈ S} = ∅ := by
          ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hz; apply hy; refine ⟨fun q => ?_, ?_⟩
          · simpa [peelTwoEquiv_symm_apply, if_neg q.2.1, if_neg q.2.2, dif_pos q.2] using hz.1 q.1
          · have h2 := hz.2.1
            rw [peelTwoEquiv_symm_apply, if_neg hi0.1, if_neg hi0.2, dif_pos hi0,
              peelTwoEquiv_symm_apply, if_neg hj0.1, if_neg hj0.2, dif_pos hj0,
              peelTwoEquiv_symm_apply, if_neg hi1.1, if_neg hi1.2, dif_pos hi1,
              peelTwoEquiv_symm_apply, if_neg hj1.1, if_neg hj1.2, dif_pos hj1] at h2
            exact h2
        rw [hempty, measure_empty]
    have hpj0 : pj0 ≠ pi0 ∧ pj0 ≠ pi1 :=
      ⟨fun h => hij_ne (congrArg (fun x => x.1.1) h).symm,
       fun h => hij_ne (congrArg (fun x => x.1.1) h).symm⟩
    have hpj1 : pj1 ≠ pi0 ∧ pj1 ≠ pi1 :=
      ⟨fun h => hij_ne (congrArg (fun x => x.1.1) h).symm,
       fun h => hij_ne (congrArg (fun x => x.1.1) h).symm⟩
    let ι2 := {q : ι1 // q ≠ pi0 ∧ q ≠ pi1}
    set S2 : Set (ι2 → ℝ) := {y | ∀ q, |y q| ≤ M}
    have hstep2 : volume S1 ≤ ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) * volume S2 := by
      refine volume_pi_le_of_peelTwo hi12 hS1m fun y => ?_
      by_cases hy : y ∈ S2
      · rw [Set.indicator_of_mem hy]
        refine (measure_mono ?_).trans (volume_annulus_fin2 hε (by linarith) hhε
          ![y ⟨pj0, hpj0⟩, y ⟨pj1, hpj1⟩])
        intro z hz
        have h2 := hz.2
        simp only [peelTwoEquiv_symm_apply, ↓reduceIte, if_neg hi12.symm,
          if_neg hpj0.1, if_neg hpj0.2, if_neg hpj1.1, if_neg hpj1.2, dif_pos hpj0, dif_pos hpj1] at h2
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h2
      · rw [Set.indicator_of_notMem hy]
        have hempty : {z : Fin 2 → ℝ | (peelTwoEquiv hi12).symm (z, y) ∈ S1} = ∅ := by
          ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hz; apply hy; intro q
          simpa [peelTwoEquiv_symm_apply, if_neg q.2.1, if_neg q.2.2, dif_pos q.2] using hz.1 q.1
        rw [hempty, measure_empty]
    have hcard2 : Fintype.card ι2 = 2 * n - 4 := by
      have hc0 : Fintype.card (Fin n × Fin 2) = 2 * n := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
      have hc1 : Fintype.card ι1 = 2 * n - 2 := by
        have h1 : Fintype.card ι1 = Fintype.card {q : Fin n × Fin 2 // ¬(q = (a, 0) ∨ q = (a, 1))} :=
          Fintype.card_congr (pairComplEquiv (a, 0) (a, 1)).symm
        have h2 : Fintype.card {q : Fin n × Fin 2 // q = (a, 0) ∨ q = (a, 1)} = 2 := by
          rw [Fintype.card_congr (pairSubtypeEquiv ha12), Fintype.card_fin]
        have h3 := Fintype.card_subtype_compl (fun q : Fin n × Fin 2 => q = (a, 0) ∨ q = (a, 1))
        omega
      have hc2 : Fintype.card ι2 = Fintype.card ι1 - 2 := by
        have h1 : Fintype.card ι2 = Fintype.card {q : ι1 // ¬(q = pi0 ∨ q = pi1)} :=
          Fintype.card_congr (pairComplEquiv pi0 pi1).symm
        have h2 : Fintype.card {q : ι1 // q = pi0 ∨ q = pi1} = 2 := by
          rw [Fintype.card_congr (pairSubtypeEquiv hi12), Fintype.card_fin]
        have h3 := Fintype.card_subtype_compl (fun q : ι1 => q = pi0 ∨ q = pi1)
        omega
      omega
    calc volume S
        ≤ ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) *
            (ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) * volume S2) :=
          hstep1.trans (mul_le_mul_right hstep2 _)
      _ = ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) *
            (ENNReal.ofReal (4 * Real.pi * ε * (2 * h)) * ENNReal.ofReal (2 * M) ^ (2 * n - 4)) := by
          rw [volume_pi_box M, hcard2]
      _ = ENNReal.ofReal (64 * Real.pi ^ 2 * ε ^ 2 * (2 * M) ^ (2 * n - 4) * h ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg h])

private lemma volume_Ω_sdiff_G_le {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε ρ : ℝ}
    (hε : 0 < ε) (hR : ∀ d, ε < R d) (hρ : 0 < ρ) :
    ∃ (C δ₀ : ℝ), 0 ≤ C ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      volume (Ω_set (n := n) R ε ρ \ G_set R ε ρ δ) ≤ ENNReal.ofReal (C * δ ^ 2) := by
  set V : ℝ := 2 * ρ
  have hV_pos : 0 < V := by positivity
  set M : ℝ := max (R 0) (R 1) + 1
  have hM_nn : 0 ≤ M := by
    have : 0 < R 0 := by linarith [hR 0]
    linarith [le_max_left (R 0) (R 1)]
  set rMin : ℝ := min (R 0 - ε) (R 1 - ε)
  have hrMin_pos : 0 < rMin := lt_min (by linarith [hR 0]) (by linarith [hR 1])
  set δ₀ : ℝ := min (ε / (8 * V)) (rMin / (4 * V))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hVball_lt : volume (Metric.closedBall (0 : Config n) V) < ⊤ := measure_closedBall_lt_top
  set Bv : ℝ := (volume (Metric.closedBall (0 : Config n) V)).toReal
  have hBv_nn : 0 ≤ Bv := ENNReal.toReal_nonneg
  have hBv_eq : ENNReal.ofReal Bv = volume (Metric.closedBall (0 : Config n) V) :=
    ENNReal.ofReal_toReal hVball_lt.ne
  -- Uniform constant over all pairs α ≠ β
  let C₀ : ℝ := 4 * (2 * M) ^ (2 * n - 2) +
    16 * Real.pi * ε * (2 * M) ^ (2 * n - 3) +
    64 * Real.pi ^ 2 * ε ^ 2 * (2 * M) ^ (2 * n - 4)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hpair_C : ∀ α β : ContactIdx n, α ≠ β →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        volume {x : Config n | (∀ p, |x p| ≤ M) ∧
          NearContact R ε (2 * δ * V) α x ∧ NearContact R ε (2 * δ * V) β x} ≤
          ENNReal.ofReal (C₀ * (2 * V) ^ 2 * δ ^ 2) := by
    intro α β hne δ hδ hδ₀
    have hh0 : 0 ≤ 2 * δ * V := by positivity
    have hhε : 2 * (2 * δ * V) ≤ ε := by
      have h1 : δ ≤ ε / (8 * V) := hδ₀.trans (min_le_left _ _)
      have h2 : δ * (8 * V) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hhR : ∀ d, 2 * δ * V < R d - ε := by
      intro d
      have h1 : δ ≤ rMin / (4 * V) := hδ₀.trans (min_le_right _ _)
      have h2 : δ * (4 * V) ≤ rMin := (le_div_iff₀ (by positivity)).mp h1
      have h3 : rMin ≤ R d - ε := by fin_cases d; exact min_le_left _ _; exact min_le_right _ _
      nlinarith
    calc volume {x : Config n | (∀ p, |x p| ≤ M) ∧
            NearContact R ε (2 * δ * V) α x ∧ NearContact R ε (2 * δ * V) β x}
        ≤ ENNReal.ofReal (C₀ * (2 * δ * V) ^ 2) :=
          volume_nearBoth_le hε hM_nn hh0 hhε hhR hne
      _ = ENNReal.ofReal (C₀ * (2 * V) ^ 2 * δ ^ 2) := by congr 1; ring
  let C_ab : ContactIdx n → ContactIdx n → ℝ := fun α β => if α ≠ β then C₀ * (2 * V) ^ 2 else 0
  have hC_ab_nn : ∀ α β, 0 ≤ C_ab α β := fun α β => by dsimp only [C_ab]; split_ifs <;> positivity
  set C_tot : ℝ := Bv * ∑ α : ContactIdx n, ∑ β : ContactIdx n, C_ab α β
  refine ⟨C_tot, δ₀, mul_nonneg hBv_nn (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hC_ab_nn α β),
    hδ₀_pos, fun δ hδ hδ₀ => ?_⟩
  -- Decompose Ω \ G_δ into:
  -- (1) EndOnBoundary: x + δ • v ∈ ∂A (measure 0)
  -- (2) Grazing_{i,j} (measure 0)
  -- (3) ⋃_{α ≠ β} NearBoth_pos α β ×ˢ closedBall 0 V
  let EndBdry : Set (Config n × Config n) :=
    {z | Admissible R ε (z.1 + δ • z.2) ∧ ¬ IntAdmissible R ε (z.1 + δ • z.2)}
  let Graze (p_idx : PairIdx n) : Set (Config n × Config n) :=
    {z | separationSq z.2 p_idx.1.1 p_idx.1.2 ≠ 0 ∧
      ((z.1 (p_idx.1.1, 0) - z.1 (p_idx.1.2, 0)) * (z.2 (p_idx.1.1, 1) - z.2 (p_idx.1.2, 1)) -
       (z.1 (p_idx.1.1, 1) - z.1 (p_idx.1.2, 1)) * (z.2 (p_idx.1.1, 0) - z.2 (p_idx.1.2, 0))) ^ 2 =
        ε ^ 2 * separationSq z.2 p_idx.1.1 p_idx.1.2}
  let NearPair (α β : ContactIdx n) : Set (Config n × Config n) :=
    {x : Config n | (∀ p, |x p| ≤ M) ∧
      NearContact R ε (2 * δ * V) α x ∧ NearContact R ε (2 * δ * V) β x} ×ˢ
    Metric.closedBall (0 : Config n) V
  have hcover : Ω_set R ε ρ \ G_set R ε ρ δ ⊆
      EndBdry ∪ (⋃ p_idx : PairIdx n, Graze p_idx) ∪
      ⋃ α : ContactIdx n, ⋃ β : ContactIdx n, ⋃ (_ : α ≠ β), NearPair α β := by
    rintro ⟨x, v⟩ ⟨⟨hx, hv1, hv2⟩, hnotG⟩
    have hdep := canDepart_of_intAdmissible (v := v) hx
    have hbox : ∀ p : Fin n × Fin 2, |x p| ≤ M := by
      intro ⟨i, d⟩
      have h1 := hx.1 i d
      have h2 : R d - ε ≤ M := by
        fin_cases d
        · change R 0 - ε ≤ M; linarith [le_max_left (R 0) (R 1)]
        · change R 1 - ε ≤ M; linarith [le_max_right (R 0) (R 1)]
      linarith
    have hvball : v ∈ Metric.closedBall (0 : Config n) V := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [V]; exact hv2.le
    have hle_δ : nextTime R ε x v ≤ ENNReal.ofReal δ := by
      by_contra hlt
      push Not at hlt
      exact hnotG (Or.inl ⟨⟨hx, hv1, hv2⟩, hlt⟩)
    rcases eq_or_lt_of_le hle_δ with heqδ | hltδ
    · -- Case 1: nextTime = δ → x + δ • v ∈ EndBdry
      left; left
      have hseg := admissible_and_active_along_segment hdep hδ.le heqδ.ge
      obtain ⟨α, hα⟩ := exists_hitTime_eq_nextTime hn R ε x v
      have hact : IsActive R ε α (x + δ • v) := (hseg.2.2 hδ α).mpr (hα.trans heqδ)
      exact ⟨hseg.1 δ ⟨hδ.le, le_rfl⟩, fun hint => not_isActive_of_intAdmissible hint α hact⟩
    · -- Case 2: nextTime < δ
      have htop : nextTime R ε x v ≠ ⊤ := ne_top_of_lt (hltδ.trans_le le_top)
      set t₁ := (nextTime R ε x v).toReal
      have ht₁_pos : 0 < t₁ := ENNReal.toReal_pos (nextTime_pos R ε x v).ne' htop
      have ht₁_eq : ENNReal.ofReal t₁ = nextTime R ε x v := ENNReal.ofReal_toReal htop
      have ht₁_lt : t₁ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (ht₁_eq.trans_lt hltδ)
      obtain ⟨α, hα⟩ := exists_hitTime_eq_nextTime hn R ε x v
      have hseg1 := admissible_and_active_along_segment hdep ht₁_pos.le ht₁_eq.le
      set q₁ := x + t₁ • v
      have hact_α : IsActive R ε α q₁ := (hseg1.2.2 ht₁_pos α).mpr (hα.trans ht₁_eq.symm)
      have hdist1 : ‖q₁ - x‖ ≤ 2 * δ * V := by
        have hsub : q₁ - x = t₁ • v := by dsimp only [q₁]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos]
        nlinarith [norm_nonneg v]
      by_cases huniq : ∀ β : ContactIdx n, β ≠ α → hitTime R ε α x v < hitTime R ε β x v
      · by_cases htrans : ⟪v, contactNormal α q₁⟫_ℝ ≠ 0
        · -- Unique & transverse at q₁, so must fail nextTime q₁ v' > δ - t₁
          set v' := reflectContact α q₁ v
          have hle2 : nextTime R ε q₁ v' ≤ ENNReal.ofReal (δ - t₁) := by
            by_contra hlt2
            push Not at hlt2
            apply hnotG
            refine Or.inr (mem_iUnion.mpr ⟨α, ⟨hx, hv1, hv2⟩, ?_, huniq, ?_, ?_⟩)
            · rwa [hα]
            · simpa [hα] using htrans
            · simpa [hα] using hlt2
          have hdep_q := canDepart_after_reflection hε hdep ht₁_pos (hα.trans ht₁_eq.symm) huniq htrans
          have htop2 : nextTime R ε q₁ v' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle2
          set t₂ := (nextTime R ε q₁ v').toReal
          have ht₂_pos : 0 < t₂ := ENNReal.toReal_pos (nextTime_pos R ε q₁ v').ne' htop2
          have ht₂_eq : ENNReal.ofReal t₂ = nextTime R ε q₁ v' := ENNReal.ofReal_toReal htop2
          have ht₂_le : t₂ ≤ δ - t₁ := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (ht₂_eq.le.trans hle2)
          obtain ⟨β, hβ⟩ := exists_hitTime_eq_nextTime hn R ε q₁ v'
          have hseg2 := admissible_and_active_along_segment hdep_q ht₂_pos.le ht₂_eq.le
          set q₂ := q₁ + t₂ • v'
          have hact_β : IsActive R ε β q₂ := (hseg2.2.2 ht₂_pos β).mpr (hβ.trans ht₂_eq.symm)
          -- Show β ≠ α (because q₁ has α active and v' is separating for α!)
          have hβα : α ≠ β := by
            rintro rfl
            have h1 := (hseg2.2.2 ht₂_pos α).mp hact_β
            have hsep_α : IsSeparating α q₁ v' := hdep_q.2 α hact_α
            rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
            · cases sgn <;> simp only [IsActive, IsSeparating, hitTime] at hact_α hsep_α h1
              · rw [if_neg (fun h => by linarith [h.1])] at h1; exact ENNReal.top_ne_ofReal h1
              · rw [if_neg (fun h => by linarith [h.1])] at h1; exact ENNReal.top_ne_ofReal h1
            · simp only [IsActive, IsSeparating, hitTime] at hact_α hsep_α h1
              rw [if_neg (fun h => by linarith [h.1])] at h1; exact ENNReal.top_ne_ofReal h1
          have hdist2 : ‖q₂ - x‖ ≤ 2 * δ * V := by
            have htri : ‖q₂ - x‖ ≤ ‖q₂ - q₁‖ + ‖q₁ - x‖ := by
              have : q₂ - x = (q₂ - q₁) + (q₁ - x) := by abel
              rw [this]; exact norm_add_le _ _
            have hd2 : ‖q₂ - q₁‖ ≤ δ * V := by
              have hsub : q₂ - q₁ = t₂ • v' := by dsimp only [q₂]; abel
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht₂_pos, norm_reflectContact]
              nlinarith [norm_nonneg v]
            have hd1 : ‖q₁ - x‖ ≤ δ * V := by
              have hsub : q₁ - x = t₁ • v := by dsimp only [q₁]; abel
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos]
              nlinarith [norm_nonneg v]
            linarith
          right
          refine mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβα, ⟨hbox,
            nearContact_of_isActive_dist_le hε hact_α hdist1,
            nearContact_of_isActive_dist_le hε hact_β hdist2⟩, hvball⟩⟩⟩
        · -- Grazing: ⟪v, contactNormal α q₁⟫ = 0
          push Not at htrans
          rcases α with ⟨i, d, sgn⟩ | ⟨⟨i, j⟩, hij⟩
          · -- Wall grazing is impossible since hitTime < ⊤ requires v (i, d) ≠ 0
            rw [inner_contactNormal_wall] at htrans
            have htop_α : hitTime R ε (Sum.inl (i, d, sgn)) x v ≠ ⊤ := hα.symm ▸ htop
            cases sgn <;> simp only [hitTime] at htop_α
            · exfalso; apply htop_α; rw [if_neg (fun h => by linarith [h.2])]
            · exfalso; apply htop_α; rw [if_neg (fun h => by linarith [h.2])]
          · left; right
            refine mem_iUnion.mpr ⟨⟨(i, j), hij⟩, ?_⟩
            rw [inner_contactNormal_pair] at htrans
            simp only [IsActive] at hact_α
            have hA_ne : separationSq v i j ≠ 0 := by
              intro hA0
              have hx_gt := hx.2 i j (ne_of_lt hij)
              have hdot0 : pairDot x v i j = 0 := by
                have hcs : pairDot x v i j ^ 2 ≤ separationSq x i j * separationSq v i j := by
                  simp only [pairDot, separationSq, Fin.sum_univ_two]
                  nlinarith [sq_nonneg ((x (i, 0) - x (j, 0)) * (v (i, 1) - v (j, 1)) -
                    (x (i, 1) - x (j, 1)) * (v (i, 0) - v (j, 0)))]
                rw [hA0, mul_zero] at hcs; nlinarith [sq_nonneg (pairDot x v i j)]
              have hq_eq : separationSq q₁ i j = separationSq x i j := by
                dsimp only [q₁]; rw [separationSq_add_smul, hA0, hdot0]; ring
              linarith
            refine ⟨hA_ne, ?_⟩
            have hq0 : q₁ (i, 0) - q₁ (j, 0) = (x (i, 0) - x (j, 0)) + t₁ * (v (i, 0) - v (j, 0)) := by
              change (x (i, 0) + t₁ * v (i, 0)) - (x (j, 0) + t₁ * v (j, 0)) = _; ring
            have hq1 : q₁ (i, 1) - q₁ (j, 1) = (x (i, 1) - x (j, 1)) + t₁ * (v (i, 1) - v (j, 1)) := by
              change (x (i, 1) + t₁ * v (i, 1)) - (x (j, 1) + t₁ * v (j, 1)) = _; ring
            have hdet : (x (i, 0) - x (j, 0)) * (v (i, 1) - v (j, 1)) -
                (x (i, 1) - x (j, 1)) * (v (i, 0) - v (j, 0)) =
                (q₁ (i, 0) - q₁ (j, 0)) * (v (i, 1) - v (j, 1)) -
                (q₁ (i, 1) - q₁ (j, 1)) * (v (i, 0) - v (j, 0)) := by
              rw [hq0, hq1]; ring
            rw [hdet]
            have hlag : ((q₁ (i, 0) - q₁ (j, 0)) * (v (i, 1) - v (j, 1)) -
                (q₁ (i, 1) - q₁ (j, 1)) * (v (i, 0) - v (j, 0))) ^ 2 +
                (pairDot q₁ v i j) ^ 2 = separationSq q₁ i j * separationSq v i j := by
              simp only [pairDot, separationSq, Fin.sum_univ_two]; ring
            rw [htrans, hact_α] at hlag
            linarith
      · -- Simultaneous double contact: ∃ β ≠ α with hitTime β = hitTime α
        push Not at huniq
        rcases huniq with ⟨β, hβα, hleβ⟩
        have hβ_eq : hitTime R ε β x v = ENNReal.ofReal t₁ := by
          have h1 : ENNReal.ofReal t₁ ≤ hitTime R ε β x v :=
            ht₁_eq.le.trans (Finset.inf_le (Finset.mem_univ β))
          have h2 : hitTime R ε β x v ≤ ENNReal.ofReal t₁ := hleβ.trans (hα.trans ht₁_eq.symm).le
          exact le_antisymm h2 h1
        have hact_β : IsActive R ε β q₁ := (hseg1.2.2 ht₁_pos β).mpr hβ_eq
        right
        refine mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβα.symm, ⟨hbox,
          nearContact_of_isActive_dist_le hε hact_α hdist1,
          nearContact_of_isActive_dist_le hε hact_β hdist1⟩, hvball⟩⟩⟩
  -- Measure of EndBdry is 0
  have hEndBdry_zero : volume EndBdry = 0 := by
    have hbdry_meas : MeasurableSet {x : Config n | Admissible R ε x ∧ ¬ IntAdmissible R ε x} := by
      have hadm_m : MeasurableSet {x : Config n | Admissible R ε x} := by
        have h1 : MeasurableSet {x : Config n | ∀ i d, |x (i, d)| ≤ R d - ε} := by
          have : {x : Config n | ∀ i d, |x (i, d)| ≤ R d - ε} =
              ⋂ i, ⋂ d, {x : Config n | |x (i, d)| ≤ R d - ε} := by ext x; simp
          rw [this]
          exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun d =>
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (i, d)).continuous)
              continuous_const).measurableSet
        have h2 : MeasurableSet {x : Config n | ∀ i j, i ≠ j → ε ^ 2 ≤ separationSq x i j} := by
          have : {x : Config n | ∀ i j, i ≠ j → ε ^ 2 ≤ separationSq x i j} =
              ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Config n | ε ^ 2 ≤ separationSq x i j} := by ext x; simp
          rw [this]
          exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
            measurableSet_le measurable_const (measurable_separationSq i j)
        exact h1.inter h2
      exact hadm_m.inter (measurableSet_intAdmissible R ε).compl
    have hEndm : MeasurableSet EndBdry :=
      hbdry_meas.preimage (measurable_fst.add (measurable_snd.const_smul δ))
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hEndm]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hEndm).aemeasurable).mpr ?_
    refine Filter.Eventually.of_forall fun v => ?_
    dsimp only [Pi.zero_apply]
    have hpre : (fun x => (x, v)) ⁻¹' EndBdry =
        (fun x => x + δ • v) ⁻¹' {x : Config n | Admissible R ε x ∧ ¬ IntAdmissible R ε x} := rfl
    rw [hpre, measure_preimage_add_right, volume_bdry_admissible_zero hε]
  have hGraze_zero : volume (⋃ p_idx : PairIdx n, Graze p_idx) = 0 :=
    measure_iUnion_null fun p_idx => volume_grazing_pair_zero p_idx
  calc volume (Ω_set R ε ρ \ G_set R ε ρ δ)
      ≤ volume (EndBdry ∪ (⋃ p_idx : PairIdx n, Graze p_idx) ∪
          ⋃ α : ContactIdx n, ⋃ β : ContactIdx n, ⋃ (_ : α ≠ β), NearPair α β) := measure_mono hcover
    _ ≤ volume EndBdry + volume (⋃ p_idx : PairIdx n, Graze p_idx) +
          ∑ α : ContactIdx n, ∑ β : ContactIdx n,
            volume (⋃ (_ : α ≠ β), NearPair α β) := by
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le EndBdry _)
          ((measure_iUnion_fintype_le volume _).trans (Finset.sum_le_sum fun α _ =>
            measure_iUnion_fintype_le volume _)))
    _ = ∑ α : ContactIdx n, ∑ β : ContactIdx n, volume (⋃ (_ : α ≠ β), NearPair α β) := by
        rw [hEndBdry_zero, hGraze_zero, zero_add, zero_add]
    _ ≤ ∑ α : ContactIdx n, ∑ β : ContactIdx n,
          ENNReal.ofReal (Bv * C_ab α β * δ ^ 2) := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        by_cases h : α ≠ β
        · have hU : (⋃ (_ : α ≠ β), NearPair α β) = NearPair α β := by ext z; simp [h]
          simp only [C_ab, if_pos h]
          rw [hU]
          dsimp only [NearPair]
          rw [Measure.volume_eq_prod, Measure.prod_prod, ← hBv_eq]
          calc volume {x : Config n | (∀ p, |x p| ≤ M) ∧
                  NearContact R ε (2 * δ * V) α x ∧ NearContact R ε (2 * δ * V) β x} *
                ENNReal.ofReal Bv
              ≤ ENNReal.ofReal (C₀ * (2 * V) ^ 2 * δ ^ 2) * ENNReal.ofReal Bv :=
                mul_le_mul_left (hpair_C α β h δ hδ hδ₀) _
            _ = ENNReal.ofReal (Bv * (C₀ * (2 * V) ^ 2) * δ ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        · simp [C_ab, h]
    _ = ENNReal.ofReal (C_tot * δ ^ 2) := by
        have hsum_in : ∀ α : ContactIdx n,
            ∑ β : ContactIdx n, ENNReal.ofReal (Bv * C_ab α β * δ ^ 2) =
              ENNReal.ofReal (∑ β : ContactIdx n, Bv * C_ab α β * δ ^ 2) := fun α =>
          (ENNReal.ofReal_sum_of_nonneg fun β _ =>
            mul_nonneg (mul_nonneg hBv_nn (hC_ab_nn α β)) (sq_nonneg δ)).symm
        simp_rw [hsum_in]
        rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
          mul_nonneg (mul_nonneg hBv_nn (hC_ab_nn α β)) (sq_nonneg δ)]
        congr 1
        dsimp only [C_tot]
        simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma volume_bad_inter_Ω_zero {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε ρ T : ℝ}
    (hε : 0 < ε) (hR : ∀ d, ε < R d) (hρ : 0 < ρ) (hT : 0 < T) :
    volume ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ) = 0 := by
  obtain ⟨C, δ₀, hC, hδ₀, hbound⟩ := volume_Ω_sdiff_G_le hn hε hR hρ
  have hle_M : ∀ M : ℕ, 0 < M → T / (M : ℝ) ≤ δ₀ →
      volume ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ) ≤ ENNReal.ofReal (C * T ^ 2 / (M : ℝ)) := by
    intro M hM hδM
    set δ : ℝ := T / (M : ℝ)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hδ_pos : 0 < δ := div_pos hT hM_pos
    have hMδ : (M : ℝ) * δ = T := mul_div_cancel₀ T hM_pos.ne'
    let E : ℕ → Set (Config n × Config n) := fun j =>
      {z ∈ Ω_set R ε ρ | (∀ i < j, (Ψ_step R ε ρ δ)^[i] z ∈ G_set R ε ρ δ) ∧
        (Ψ_step R ε ρ δ)^[j] z ∈ Ω_set R ε ρ \ G_set R ε ρ δ}
    have hEm : ∀ j, MeasurableSet (E j) := by
      intro j
      have h1 : MeasurableSet {z : Config n × Config n |
          ∀ i < j, (Ψ_step R ε ρ δ)^[i] z ∈ G_set R ε ρ δ} := by
        have : {z : Config n × Config n | ∀ i < j, (Ψ_step R ε ρ δ)^[i] z ∈ G_set R ε ρ δ} =
            ⋂ i : Fin j, ((Ψ_step R ε ρ δ)^[i.1]) ⁻¹' G_set R ε ρ δ := by
          ext z; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
          exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (measurableSet_G R ε ρ δ).preimage ((measurable_Ψ_step R ε ρ δ).iterate i.1)
      have h2 : MeasurableSet {z : Config n × Config n |
          (Ψ_step R ε ρ δ)^[j] z ∈ Ω_set R ε ρ \ G_set R ε ρ δ} :=
        ((measurableSet_Ω R ε ρ).diff (measurableSet_G R ε ρ δ)).preimage
          ((measurable_Ψ_step R ε ρ δ).iterate j)
      exact (measurableSet_Ω R ε ρ).inter (h1.inter h2)
    have hE_le : ∀ j, volume (E j) ≤ volume (Ω_set (n := n) R ε ρ \ G_set R ε ρ δ) := by
      intro j
      induction j with
      | zero =>
        refine measure_mono ?_
        rintro z ⟨_, _, hz⟩; simpa using hz
      | succ j ih =>
        have hsub : E (j + 1) ⊆ G_set R ε ρ δ ∩ Ψ_step R ε ρ δ ⁻¹' E j := by
          rintro z ⟨_, hprev, hbad⟩
          have hzG : z ∈ G_set R ε ρ δ := by simpa using hprev 0 (Nat.zero_lt_succ j)
          have hΨΩ : Ψ_step R ε ρ δ z ∈ Ω_set R ε ρ := by
            rcases hzG with h0 | h1
            · exact (Ψ_step_U0_rev hn hδ_pos h0).1
            · rcases mem_iUnion.mp h1 with ⟨α, hα⟩
              exact (Ψ_step_U1_rev hn hε hδ_pos hα).1
          refine ⟨hzG, hΨΩ, fun i hi => ?_, ?_⟩
          · rw [← Function.iterate_succ_apply (Ψ_step R ε ρ δ) i z]
            exact hprev (i + 1) (Nat.succ_lt_succ hi)
          · rw [← Function.iterate_succ_apply (Ψ_step R ε ρ δ) j z]
            exact hbad
        exact (measure_mono hsub).trans ((volume_preimage_G_le hn hε hδ_pos (hEm j)).trans ih)
    have hcover : (flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ ⊆ ⋃ j : Fin M, E j.1 := by
      rintro z ⟨hnotGood, hzΩ⟩
      have hex : ∃ j < M, (Ψ_step R ε ρ δ)^[j] z ∉ G_set R ε ρ δ := by
        by_contra hall
        push Not at hall
        apply hnotGood
        rw [← hMδ]
        exact mem_flowGood_of_iterate_G hε hδ_pos M hM z hall
      classical
      let j₀ := Nat.find hex
      have hj₀_spec : j₀ < M ∧ (Ψ_step R ε ρ δ)^[j₀] z ∉ G_set R ε ρ δ := Nat.find_spec hex
      have hj₀_min : ∀ i < j₀, (Ψ_step R ε ρ δ)^[i] z ∈ G_set R ε ρ δ := by
        intro i hi
        by_contra hnot
        exact Nat.find_min hex hi ⟨lt_trans hi hj₀_spec.1, hnot⟩
      have hj₀_Ω : (Ψ_step R ε ρ δ)^[j₀] z ∈ Ω_set R ε ρ := by
        cases hj0 : j₀ with
        | zero => simpa using hzΩ
        | succ k =>
          rw [Function.iterate_succ_apply']
          have hkG := hj₀_min k (by omega)
          rcases hkG with h0 | h1
          · exact (Ψ_step_U0_rev hn hδ_pos h0).1
          · rcases mem_iUnion.mp h1 with ⟨α, hα⟩
            exact (Ψ_step_U1_rev hn hε hδ_pos hα).1
      exact mem_iUnion.mpr ⟨⟨j₀, hj₀_spec.1⟩, hzΩ, hj₀_min, hj₀_Ω, hj₀_spec.2⟩
    calc volume ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ)
        ≤ volume (⋃ j : Fin M, E j.1) := measure_mono hcover
      _ ≤ ∑ j : Fin M, volume (E j.1) := measure_iUnion_fintype_le volume _
      _ ≤ ∑ _j : Fin M, ENNReal.ofReal (C * δ ^ 2) :=
          Finset.sum_le_sum fun j _ => (hE_le j.1).trans (hbound δ hδ_pos hδM)
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (C * δ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (C * T ^ 2 / (M : ℝ)) := by
          rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [δ]; field_simp [hM_pos.ne']
  have htend : Filter.Tendsto (fun M : ℕ => ENNReal.ofReal (C * T ^ 2 / (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ => C * T ^ 2 / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h0
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend ?_)
  refine Filter.eventually_atTop.mpr ⟨⌈T / δ₀⌉₊ + 1, fun M hM => hle_M M (by omega) ?_⟩
  have hM_ge : T / δ₀ ≤ (M : ℝ) := by
    have h1 : (⌈T / δ₀⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : ⌈T / δ₀⌉₊ ≤ M)
    exact (Nat.le_ceil _).trans h1
  exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
    (by have := (div_le_iff₀ hδ₀).mp hM_ge; linarith)

private lemma initialLaw_bad_eq_zero {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hR : ∀ d, ε < R d) (hT : 0 < T) :
    initialLaw n R ε 1
      {z : Config n × Config n | ¬ (IntAdmissible R ε z.1 ∧ z ∈ flowGood R ε T)} = 0 := by
  set ρ : ℝ := Real.sqrt (2 * 1 * (n : ℝ))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  set P := {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  set V_sph := Metric.sphere (0 : Config n) ρ
  set μ₁ := OMA.S_mo_463063.normalize (volume.restrict P)
  set μ₂ := OMA.S_mo_463063.normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph)
  have hfin1 : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩; change (volume.restrict P Set.univ)⁻¹ * volume.restrict P Set.univ < ⊤
    rcases eq_or_ne (volume.restrict P Set.univ) 0 with h0 | h0
    · simp [h0]
    · rcases eq_or_ne (volume.restrict P Set.univ) ⊤ with htop | htop
      · simp [htop]
      · rw [ENNReal.inv_mul_cancel h0 htop]; exact ENNReal.one_lt_top
  have hfin2 : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    change (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph) Set.univ)⁻¹ *
      ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph) Set.univ < ⊤
    rcases eq_or_ne (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph) Set.univ) 0 with h0 | h0
    · simp [h0]
    · rcases eq_or_ne (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph) Set.univ) ⊤ with htop | htop
      · simp [htop]
      · rw [ENNReal.inv_mul_cancel h0 htop]; exact ENNReal.one_lt_top
  set Bad : Set (Config n × Config n) :=
    {z : Config n × Config n | ¬ (IntAdmissible R ε z.1 ∧ z ∈ flowGood R ε T)}
  have hBadm : MeasurableSet Bad :=
    (((measurableSet_intAdmissible R ε).preimage measurable_fst).inter
      (measurableSet_flowGood R ε T)).compl
  change (μ₁.prod μ₂) Bad = 0
  rw [Measure.prod_apply hBadm]
  -- Show for μ₁-a.e. x, μ₂ (Prod.mk x ⁻¹' Bad) = 0
  have hvol_zero : volume ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ) = 0 :=
    volume_bad_inter_Ω_zero hn hε hR hρ_pos hT
  have hOm : MeasurableSet ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ) :=
    (measurableSet_flowGood R ε T).compl.inter (measurableSet_Ω R ε ρ)
  rw [Measure.volume_eq_prod, Measure.prod_apply hOm] at hvol_zero
  have hae_vol : ∀ᵐ x ∂(volume : Measure (Config n)),
      volume (Prod.mk x ⁻¹' ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ)) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hOm)).mp hvol_zero
  have hae_int : ∀ᵐ x ∂(volume.restrict P), IntAdmissible R ε x := by
    rw [ae_iff]
    have hsub : {x : Config n | ¬ IntAdmissible R ε x} ∩ P ⊆
        {x : Config n | Admissible R ε x ∧ ¬ IntAdmissible R ε x} :=
      fun x ⟨hnot, hadm, _⟩ => ⟨hadm, hnot⟩
    have hm : MeasurableSet {x : Config n | ¬ IntAdmissible R ε x} :=
      (measurableSet_intAdmissible R ε).compl
    rw [Measure.restrict_apply hm]
    exact measure_mono_null hsub (volume_bdry_admissible_zero hε)
  have hae_μ1_1 : ∀ᵐ x ∂μ₁, volume (Prod.mk x ⁻¹' ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ)) = 0 := by
    have h1 : ∀ᵐ x ∂(volume.restrict P),
        volume (Prod.mk x ⁻¹' ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ)) = 0 :=
      ae_restrict_of_ae hae_vol
    rw [ae_iff] at h1 ⊢
    change ((volume.restrict P) Set.univ)⁻¹ * (volume.restrict P) _ = 0
    rw [h1, mul_zero]
  have hae_μ1_2 : ∀ᵐ x ∂μ₁, IntAdmissible R ε x := by
    rw [ae_iff] at hae_int ⊢
    change ((volume.restrict P) Set.univ)⁻¹ * (volume.restrict P) _ = 0
    rw [hae_int, mul_zero]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBadm)).mpr ?_
  filter_upwards [hae_μ1_1, hae_μ1_2] with x hvol_x hx_int
  dsimp only [Pi.zero_apply]
  -- Show μ₂ (Prod.mk x ⁻¹' Bad) = 0 using sphere_cone_null_imp_hausdorff_zero
  set Ex : Set (Config n) := (Prod.mk x ⁻¹' Bad) ∩ V_sph
  have hEx_cone : {w : Config n | ∃ s ∈ Ioo (1 : ℝ) 2, ∃ v ∈ Ex, s • v = w} ⊆
      Prod.mk x ⁻¹' ((flowGood (n := n) R ε T)ᶜ ∩ Ω_set R ε ρ) := by
    rintro w ⟨s, hs, v, ⟨hvBad, hvSph⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hvSph
    have hnw : ‖s • v‖ = s * ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]), hvSph]
    refine ⟨?_, hx_int, by rw [hnw]; nlinarith [hs.1], by rw [hnw]; nlinarith [hs.2]⟩
    intro hgood_sv
    rcases hgood_sv with ⟨k, hk⟩
    obtain ⟨m, hm⟩ := stepOnce_done_scale_mono (by linarith [hs.1] : 0 < s) k x v T T
      hT hT (by nlinarith [hs.1]) hk
    exact hvBad ⟨hx_int, m, hm⟩
  have hH_zero : Measure.hausdorffMeasure (2 * (n : ℝ) - 1) Ex = 0 :=
    sphere_cone_null_imp_hausdorff_zero hn hρ_pos Ex Set.inter_subset_right
      (measure_mono_null hEx_cone hvol_x)
  change (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph) Set.univ)⁻¹ *
    ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_sph) (Prod.mk x ⁻¹' Bad) = 0
  have hpre_m : MeasurableSet (Prod.mk x ⁻¹' Bad) := hBadm.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.restrict_apply hpre_m, hH_zero, mul_zero]

end OMA_mo_463063_R1_H2

theorem OMA.solution : OMA.R_mo_463063_R1.H2 := by
  intro r cMin cMax hr hcMin hcLe
  set rMin : ℝ := min 1 r
  have hrMin : 0 < rMin := lt_min one_pos hr
  refine ⟨⌈2 * cMax / rMin⌉₊ + 1, fun n ε T hN hn hcMin_le hcMax_le hT => ?_⟩
  set R : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε := by nlinarith
  have hR : ∀ d : Fin 2, ε < R d := by
    have hn_ge : 2 * cMax / rMin < (n : ℝ) := by
      have h1 : (⌈2 * cMax / rMin⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN
      linarith [Nat.le_ceil (2 * cMax / rMin)]
    have h2 : 2 * cMax < (n : ℝ) * rMin := (div_lt_iff₀ hrMin).mp hn_ge
    have hε_lt : ε < rMin / 2 := by nlinarith
    intro d; fin_cases d
    · change ε < (if (0 : Fin 2) = 0 then 1 else r); simp; linarith [min_le_left (1 : ℝ) r]
    · change ε < (if (1 : Fin 2) = 0 then 1 else r); simp; linarith [min_le_right (1 : ℝ) r]
  refine ⟨OMA_mo_463063_R1_H2.flowPos R ε T, OMA_mo_463063_R1_H2.measurable_flowPos R ε T, ?_⟩
  have hzero := OMA_mo_463063_R1_H2.initialLaw_bad_eq_zero hn hε_pos hR hT
  have hae : ∀ᵐ z ∂(OMA.S_mo_463063.initialLaw n R ε 1),
      OMA_mo_463063_R1_H2.IntAdmissible R ε z.1 ∧ z ∈ OMA_mo_463063_R1_H2.flowGood R ε T := by
    rwa [MeasureTheory.ae_iff]
  filter_upwards [hae] with z ⟨hx, hz⟩
  exact OMA_mo_463063_R1_H2.reaches_flowPos_of_mem_flowGood hε_pos hR hT hx hz

