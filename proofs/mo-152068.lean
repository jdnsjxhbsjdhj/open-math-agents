import OMAStatements.S_mo_152068
import Mathlib

namespace OMA.P_mo_152068

open OMA.S_mo_152068

private lemma scale_mem_closedBall {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1) (h : ‖(x : E)‖ ≤ (t : ℝ)) :
    (t : ℝ)⁻¹ • (x : E) ∈ Metric.closedBall (0 : E) 1 := by
  by_cases h0 : (t : ℝ) = 0
  · rw [h0, inv_zero, zero_smul]
    simp
  · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr t.2.1)]
    exact (inv_mul_le_one₀ hpos).mpr h

private lemma alexInf_cont {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (hf : Continuous f) (hfix : ∀ x : E, ‖x‖ ≤ 1 → f x = x) :
    Continuous (alexInf f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases ht : (t : ℝ) = 0
  · let U : Set (Set.Icc (0 : ℝ) 1 × E) := {p | (p.1 : ℝ) * ‖p.2‖ < 1}
    have hUopen : IsOpen U :=
      isOpen_lt ((continuous_subtype_val.comp continuous_fst).mul continuous_snd.norm) continuous_const
    have hmem : (t, x) ∈ U := by
      change (t : ℝ) * ‖x‖ < 1
      rw [ht, zero_mul]; exact one_pos
    have hEq : ∀ p ∈ U, alexInf f p = p.2 := fun p hp => by
      unfold alexInf
      split_ifs with h0
      · rfl
      · have hpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm h0)
        have hnorm : ‖(p.1 : ℝ) • p.2‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hpos)]
          exact le_of_lt hp
        rw [hfix _ hnorm, inv_smul_smul₀ h0]
    exact continuous_snd.continuousAt.congr
      (Filter.eventuallyEq_of_mem (hUopen.mem_nhds hmem) fun p hp => (hEq p hp).symm)
  · let U : Set (Set.Icc (0 : ℝ) 1 × E) := {p | (p.1 : ℝ) ≠ 0}
    have hUopen : IsOpen U := isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)
    have hcont_pos : ContinuousAt (fun p : Set.Icc (0 : ℝ) 1 × E => (p.1 : ℝ)⁻¹ • f ((p.1 : ℝ) • p.2)) (t, x) :=
      (ContinuousAt.inv₀ (f := fun p : Set.Icc (0 : ℝ) 1 × E => (p.1 : ℝ))
        (continuous_subtype_val.comp continuous_fst).continuousAt ht).smul
        (hf.continuousAt.comp ((continuous_subtype_val.comp continuous_fst).continuousAt.smul continuous_snd.continuousAt))
    exact hcont_pos.congr
      (Filter.eventuallyEq_of_mem (hUopen.mem_nhds ht) fun p hp => by
        unfold alexInf; exact (if_neg hp).symm)

private lemma part_inf (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E ≃ₜ E) (hfix : ∀ x : E, ‖x‖ ≤ 1 → f x = x) :
    Continuous (alexInf f) ∧ Continuous (alexInf f.symm) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x : E),
      alexInf f.symm (t, alexInf f (t, x)) = x ∧ alexInf f (t, alexInf f.symm (t, x)) = x) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x : E), ‖x‖ ≤ 1 → alexInf f (t, x) = x) ∧
    (∀ x : E, alexInf f (⟨0, by norm_num⟩, x) = x) ∧
    (∀ x : E, alexInf f (⟨1, by norm_num⟩, x) = f x) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x : E), alexInf (Homeomorph.refl E) (t, x) = x) := by
  have hfix_symm : ∀ x : E, ‖x‖ ≤ 1 → f.symm x = x := fun x hx =>
    f.injective (by rw [f.apply_symm_apply, hfix x hx])
  refine ⟨alexInf_cont f f.continuous hfix, alexInf_cont f.symm f.symm.continuous hfix_symm,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    by_cases ht : (t : ℝ) = 0
    · simp [alexInf, ht]
    · simp [alexInf, ht, smul_inv_smul₀ ht, inv_smul_smul₀ ht]
  · intro t x hx
    unfold alexInf
    split_ifs with ht
    · rfl
    · have hnorm : ‖(t : ℝ) • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        nlinarith [t.2.2, norm_nonneg x]
      rw [hfix _ hnorm, inv_smul_smul₀ ht]
  · intro x; simp [alexInf]
  · intro x; simp [alexInf]
  · intro t x
    unfold alexInf
    split_ifs with ht
    · rfl
    · exact inv_smul_smul₀ ht x

private lemma alexBall_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (p : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : E) 1) :
    alexBall f p ∈ Metric.closedBall (0 : E) 1 := by
  unfold alexBall
  split_ifs with h
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg p.1.2.1]
    set y : Metric.closedBall (0 : E) 1 := ⟨(p.1 : ℝ)⁻¹ • (p.2 : E), scale_mem_closedBall p.1 p.2 (le_of_lt h)⟩
    have hfn : ‖(f y : E)‖ ≤ 1 := by
      have := (f y).2; rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc (p.1 : ℝ) * ‖(f y : E)‖ ≤ (p.1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hfn p.1.2.1
      _ = (p.1 : ℝ) := mul_one _
      _ ≤ 1 := p.1.2.2
  · exact p.2.2

private lemma alexBall_cont {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1) (hf : Continuous f)
    (hfix : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (f x : E) = x) :
    Continuous (alexBall f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases ht : (t : ℝ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 4, by linarith, ?_⟩
    rintro ⟨s, y⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hst : |(s : ℝ) - (t : ℝ)| < ε / 4 := by
      have h1 := hdist.1
      rwa [Subtype.dist_eq, Real.dist_eq] at h1
    have hxy : ‖(y : E) - (x : E)‖ < ε / 4 := by
      have h2 := hdist.2
      rwa [Subtype.dist_eq, dist_eq_norm] at h2
    have hs_lt : (s : ℝ) < ε / 4 := by
      have := abs_lt.mp hst; linarith [ht]
    rw [dist_eq_norm]
    have htx : alexBall f (t, x) = (x : E) := by
      unfold alexBall
      exact dif_neg (by rw [ht]; exact not_lt.mpr (norm_nonneg _))
    rw [htx]
    unfold alexBall
    split_ifs with h
    · set z : Metric.closedBall (0 : E) 1 := ⟨(s : ℝ)⁻¹ • (y : E), scale_mem_closedBall s y (le_of_lt h)⟩
      have hfn : ‖(f z : E)‖ ≤ 1 := by
        have := (f z).2; rwa [Metric.mem_closedBall, dist_zero_right] at this
      have h1 : ‖(s : ℝ) • (f z : E)‖ ≤ (s : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg s.2.1]
        nlinarith [s.2.1]
      have h2 : ‖(x : E)‖ ≤ ‖(y : E) - (x : E)‖ + ‖(y : E)‖ := by
        calc ‖(x : E)‖ = ‖(y : E) - ((y : E) - (x : E))‖ := by congr 1; abel
          _ ≤ ‖(y : E)‖ + ‖(y : E) - (x : E)‖ := norm_sub_le _ _
          _ = ‖(y : E) - (x : E)‖ + ‖(y : E)‖ := add_comm _ _
      calc ‖(s : ℝ) • (f z : E) - (x : E)‖
          ≤ ‖(s : ℝ) • (f z : E)‖ + ‖(x : E)‖ := norm_sub_le _ _
        _ ≤ (s : ℝ) + (‖(y : E) - (x : E)‖ + ‖(y : E)‖) := add_le_add h1 h2
        _ < (s : ℝ) + (ε / 4 + (s : ℝ)) := by linarith
        _ = 2 * (s : ℝ) + ε / 4 := by ring
        _ < ε := by linarith
    · exact lt_trans hxy (by linarith)
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    let V : Set (Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : E) 1) := {p | 0 < (p.1 : ℝ)}
    have hVopen : IsOpen V := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    have hagree : ∀ (q : V) (hneq : ‖(q.1.2 : E)‖ = (q.1.1 : ℝ)),
        (q.1.1 : ℝ) • (f ⟨(q.1.1 : ℝ)⁻¹ • (q.1.2 : E), scale_mem_closedBall q.1.1 q.1.2 (le_of_eq hneq)⟩ : E) = (q.1.2 : E) := by
      intro q hneq
      have hpos : 0 < (q.1.1 : ℝ) := q.2
      have hnorm1 : ‖(q.1.1 : ℝ)⁻¹ • (q.1.2 : E)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr q.1.1.2.1), hneq,
          inv_mul_cancel₀ (ne_of_gt hpos)]
      rw [hfix _ hnorm1, smul_inv_smul₀ (ne_of_gt hpos)]
    let extF : V → E := fun q =>
      if h : ‖(q.1.2 : E)‖ ≤ (q.1.1 : ℝ) then
        (q.1.1 : ℝ) • (f ⟨(q.1.1 : ℝ)⁻¹ • (q.1.2 : E), scale_mem_closedBall q.1.1 q.1.2 h⟩ : E)
      else (q.1.2 : E)
    have hext_eq : ∀ q : V, alexBall f q.1 = extF q := fun q => by
      unfold alexBall extF
      by_cases h1 : ‖(q.1.2 : E)‖ < (q.1.1 : ℝ)
      · rw [dif_pos h1, dif_pos (le_of_lt h1)]
      · rw [dif_neg h1]
        by_cases h2 : ‖(q.1.2 : E)‖ ≤ (q.1.1 : ℝ)
        · rw [dif_pos h2]
          exact (hagree q (le_antisymm h2 (not_lt.mp h1))).symm
        · rw [dif_neg h2]
    let A : Set V := {q | ‖(q.1.2 : E)‖ ≤ (q.1.1 : ℝ)}
    let B : Set V := {q | (q.1.1 : ℝ) ≤ ‖(q.1.2 : E)‖}
    have hAclosed : IsClosed A :=
      isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hBclosed : IsClosed B :=
      isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm
    have hcover : A ∪ B = Set.univ := by ext q; simp [A, B, le_total]
    have hAcont : Continuous (fun q : A => (q.1.1.1 : ℝ) • (f ⟨(q.1.1.1 : ℝ)⁻¹ • (q.1.1.2 : E),
        scale_mem_closedBall q.1.1.1 q.1.1.2 q.2⟩ : E)) := by
      refine (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).smul ?_
      refine continuous_subtype_val.comp (hf.comp (Continuous.subtype_mk ?_ _))
      refine Continuous.smul ?_ (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
      refine Continuous.inv₀ (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))) ?_
      intro q; exact ne_of_gt q.1.2
    have hext_cont : Continuous extF := by
      rw [← continuousOn_univ, ← hcover]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hAclosed hBclosed
      · refine ((continuousOn_iff_continuous_domRestrict (f := extF) (s := A)).mpr
          (hAcont.congr fun q => by
            dsimp only [Set.domRestrict_apply, extF]
            split_ifs with h'
            · rfl
            · exact (h' q.2).elim)).congr fun q hq => by
          have hq' : ‖(q.1.2 : E)‖ ≤ (q.1.1 : ℝ) := hq
          unfold extF
          split_ifs with h'
          · rfl
      · refine (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr fun q hq => ?_
        unfold extF
        split_ifs with hle
        · exact hagree q (le_antisymm hle hq)
        · rfl
    have hVcontOn : ContinuousOn (alexBall f) V :=
      continuousOn_iff_continuous_domRestrict.mpr (hext_cont.congr fun q => (hext_eq q).symm)
    exact hVcontOn.continuousAt (hVopen.mem_nhds ht_pos)

private lemma part_ball (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)
    (hfix : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (f x : E) = x) :
    (∀ p, alexBall f p ∈ Metric.closedBall (0 : E) 1) ∧
    Continuous (alexBall f) ∧ Continuous (alexBall f.symm) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1),
      ∃ hx : alexBall f (t, x) ∈ Metric.closedBall (0 : E) 1,
        alexBall f.symm (t, ⟨alexBall f (t, x), hx⟩) = x) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1), ‖(x : E)‖ = 1 → alexBall f (t, x) = x) ∧
    (∀ x : Metric.closedBall (0 : E) 1, alexBall f (⟨0, by norm_num⟩, x) = x) ∧
    (∀ x : Metric.closedBall (0 : E) 1, alexBall f (⟨1, by norm_num⟩, x) = f x) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1), alexBall (Homeomorph.refl _) (t, x) = x) := by
  have hfix_symm : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (f.symm x : E) = x := fun x hx => by
    have hx' : f x = x := Subtype.ext (hfix x hx)
    have : f.symm (f x) = f.symm x := congrArg f.symm hx'
    rw [f.symm_apply_apply] at this
    exact congrArg Subtype.val this.symm
  have hmem_inv : ∀ (g : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1),
      (∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (g x : E) = x) →
      ∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1) (hlt : ‖(x : E)‖ < (t : ℝ)),
        ‖(g ⟨(t : ℝ)⁻¹ • (x : E), scale_mem_closedBall t x (le_of_lt hlt)⟩ : E)‖ < 1 := by
    intro g hg t x hlt
    set y : Metric.closedBall (0 : E) 1 := ⟨(t : ℝ)⁻¹ • (x : E), scale_mem_closedBall t x (le_of_lt hlt)⟩
    have hle : ‖(g y : E)‖ ≤ 1 := by
      have := (g y).2; rwa [Metric.mem_closedBall, dist_zero_right] at this
    refine lt_of_le_of_ne hle ?_
    intro heq1
    have hfix_g : g (g y) = g y := Subtype.ext (hg (g y) heq1)
    have hyeq : g y = y := g.injective hfix_g
    have hyn : ‖(y : E)‖ = 1 := by rw [← hyeq]; exact heq1
    have hpos : 0 < (t : ℝ) := lt_of_le_of_lt (norm_nonneg _) hlt
    change ‖(t : ℝ)⁻¹ • (x : E)‖ = 1 at hyn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr t.2.1)] at hyn
    have : ‖(x : E)‖ = (t : ℝ) := by
      calc ‖(x : E)‖ = (t : ℝ) * ((t : ℝ)⁻¹ * ‖(x : E)‖) := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
        _ = (t : ℝ) * 1 := by rw [hyn]
        _ = (t : ℝ) := mul_one _
    linarith
  refine ⟨alexBall_mem f, alexBall_cont f f.continuous hfix,
    alexBall_cont f.symm f.symm.continuous hfix_symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    let z : E := alexBall f (t, x)
    have hz : z ∈ Metric.closedBall (0 : E) 1 := alexBall_mem f (t, x)
    refine ⟨hz, ?_⟩
    by_cases h : ‖(x : E)‖ < (t : ℝ)
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_lt (norm_nonneg _) h
      have hval : z = (t : ℝ) • (f ⟨(t : ℝ)⁻¹ • (x : E), scale_mem_closedBall t x (le_of_lt h)⟩ : E) := dif_pos h
      have hlt2 : ‖z‖ < (t : ℝ) := by
        rw [hval, norm_smul, Real.norm_of_nonneg t.2.1]
        have := hmem_inv f hfix t x h
        nlinarith
      change alexBall f.symm (t, ⟨z, hz⟩) = (x : E)
      conv_lhs => unfold alexBall
      dsimp only
      rw [dif_pos hlt2]
      have hsub : (⟨(t : ℝ)⁻¹ • z, scale_mem_closedBall t ⟨z, hz⟩ (le_of_lt hlt2)⟩ : Metric.closedBall (0 : E) 1) =
          f ⟨(t : ℝ)⁻¹ • (x : E), scale_mem_closedBall t x (le_of_lt h)⟩ := by
        apply Subtype.ext
        change (t : ℝ)⁻¹ • z = _
        rw [hval, inv_smul_smul₀ (ne_of_gt ht_pos)]
      rw [hsub, f.symm_apply_apply]
      change (t : ℝ) • ((t : ℝ)⁻¹ • (x : E)) = (x : E)
      exact smul_inv_smul₀ (ne_of_gt ht_pos) _
    · have hval : z = (x : E) := dif_neg h
      change alexBall f.symm (t, ⟨z, hz⟩) = (x : E)
      conv_lhs => unfold alexBall
      dsimp only
      rw [dif_neg (show ¬ ‖z‖ < (t : ℝ) by rwa [hval]), hval]
  · intro t x hx
    unfold alexBall
    by_cases h : ‖(x : E)‖ < (t : ℝ)
    · linarith [t.2.2]
    · exact dif_neg h
  · intro x
    unfold alexBall
    exact dif_neg (not_lt.mpr (norm_nonneg _))
  · intro x
    unfold alexBall
    by_cases h : ‖(x : E)‖ < (1 : ℝ)
    · rw [dif_pos h]
      simp
    · rw [dif_neg h]
      have hx_le : ‖(x : E)‖ ≤ 1 := by
        have := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact (hfix x (le_antisymm hx_le (not_lt.mp h))).symm
  · intro t x
    unfold alexBall
    split_ifs with h
    · exact smul_inv_smul₀ (ne_of_gt (lt_of_le_of_lt (norm_nonneg _) h)) _
    · rfl

end OMA.P_mo_152068

theorem OMA.solution : type_of% @OMA.S_mo_152068.main :=
  fun E _ _ =>
    ⟨OMA.P_mo_152068.part_inf E,
     OMA.P_mo_152068.part_ball E⟩
