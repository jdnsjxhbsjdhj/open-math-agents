import OMAStatements.S_mo_32438
import Mathlib

open OMA.S_mo_32438 unitInterval

private noncomputable def shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (x : E) : E :=
  (max 0 (‖x‖ - s) / max ‖x‖ s) • x

private lemma norm_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 ≤ s) (x : E) :
    ‖shrink s x‖ = max 0 (‖x‖ - s) := by
  unfold shrink
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_max_left _ _) (le_trans (norm_nonneg x) (le_max_left _ _)))]
  by_cases h0 : ‖x‖ ≤ s
  · have hm : max 0 (‖x‖ - s) = 0 := max_eq_left (by linarith)
    simp [hm]
  · push Not at h0
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt hs h0
    have hm1 : max 0 (‖x‖ - s) = ‖x‖ - s := max_eq_right (by linarith)
    have hm2 : max ‖x‖ s = ‖x‖ := max_eq_left (le_of_lt h0)
    rw [hm1, hm2]
    field_simp [ne_of_gt hpos]

private lemma shrink_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    shrink 0 x = x := by
  unfold shrink
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp [ne_of_gt hpos]

private lemma shrink_eq_zero_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {x : E} (h : ‖x‖ ≤ s) : shrink s x = 0 := by
  unfold shrink
  have hm : max 0 (‖x‖ - s) = 0 := max_eq_left (by linarith)
  simp [hm]

private lemma continuous_shrink_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun q : {s : ℝ // 0 ≤ s} × E => shrink q.1.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨s, hs⟩, x⟩
  by_cases hpos : 0 < max ‖x‖ s
  · have hnum : Continuous (fun q : {s : ℝ // 0 ≤ s} × E => max 0 (‖q.2‖ - q.1.1)) :=
      continuous_const.max ((continuous_norm.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))
    have hden : Continuous (fun q : {s : ℝ // 0 ≤ s} × E => max ‖q.2‖ q.1.1) :=
      (continuous_norm.comp continuous_snd).max (continuous_subtype_val.comp continuous_fst)
    exact (hnum.continuousAt.div hden.continuousAt (ne_of_gt hpos)).smul continuous_snd.continuousAt
  · have hboth : ‖x‖ = 0 ∧ s = 0 := by
      have hle : max ‖x‖ s ≤ 0 := le_of_not_gt hpos
      exact ⟨le_antisymm (le_trans (le_max_left _ _) hle) (norm_nonneg x),
             le_antisymm (le_trans (le_max_right _ _) hle) hs⟩
    have hx0 : x = 0 := norm_eq_zero.mp hboth.1
    subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun q hq => ?_⟩
    dsimp only
    rw [show shrink s (0 : E) = 0 by simp [shrink], dist_zero_right, norm_shrink q.1.2]
    have hdx : ‖q.2‖ < ε := by
      have h2 := lt_of_le_of_lt (le_max_right _ _) hq
      simpa [Prod.dist_eq, dist_zero_right] using h2
    exact max_lt hε (by linarith [q.1.2])

theorem OMA.solution : type_of% @OMA.S_mo_32438.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ r S S' hr
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [rNbhd, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨s, hs | hs, hd⟩
        · exact Or.inl ⟨s, hs, hd⟩
        · exact Or.inr ⟨s, hs, hd⟩
      · rintro (⟨s, hs, hd⟩ | ⟨s, hs, hd⟩)
        · exact ⟨s, Or.inl hs, hd⟩
        · exact ⟨s, Or.inr hs, hd⟩
    · intro x hx
      exact ⟨x, hx, by simpa using hr⟩
    · have heq : rNbhd r S = ⋃ s ∈ S, Metric.ball s r := by
        ext x; simp [rNbhd, Metric.mem_ball]
      rw [heq]
      exact isOpen_biUnion fun s _ => Metric.isOpen_ball
  · intro X _ S S' hS hS' hSn hS'n hdisj
    have hcont : ContinuousOn (fun p : X × X => dist p.1 p.2) (S ×ˢ S') :=
      continuous_dist.continuousOn
    obtain ⟨p0, hp0, hmin⟩ := (hS.prod hS').exists_isMinOn (hSn.prod hS'n) hcont
    have hd_pos : 0 < dist p0.1 p0.2 := by
      refine dist_pos.mpr fun heq => ?_
      exact Set.disjoint_left.mp hdisj hp0.1 (heq ▸ hp0.2)
    refine ⟨dist p0.1 p0.2 / 2, by linarith, fun r hr hlt => ?_⟩
    rw [Set.disjoint_left]
    rintro x ⟨s, hs, hxs⟩ ⟨s', hs', hxs'⟩
    have hle : dist p0.1 p0.2 ≤ dist s s' := isMinOn_iff.mp hmin (s, s') ⟨hs, hs'⟩
    have htri : dist s s' ≤ dist s x + dist x s' := dist_triangle s x s'
    rw [dist_comm s x] at htri
    linarith
  · intro E₁ E₂ _ _ _ _ r hr
    have hset : rNbhd r (coordUnion E₁ E₂) = {p : E₁ × E₂ | ‖p.1‖ < r ∨ ‖p.2‖ < r} := by
      ext ⟨x, y⟩
      simp only [rNbhd, coordUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a, b⟩, ha | hb, hd⟩
        · subst ha
          left
          have h1 : dist x 0 ≤ dist (x, y) (0, b) := le_max_left _ _
          rw [dist_zero_right] at h1
          exact lt_of_le_of_lt h1 hd
        · subst hb
          right
          have h2 : dist y 0 ≤ dist (x, y) (a, 0) := le_max_right _ _
          rw [dist_zero_right] at h2
          exact lt_of_le_of_lt h2 hd
      · rintro (hx | hy)
        · refine ⟨(0, y), Or.inl rfl, ?_⟩
          have hd : dist (x, y) (0, y) = max (dist x 0) (dist y y) := rfl
          rw [hd, dist_zero_right, dist_self]
          exact max_lt hx hr
        · refine ⟨(x, 0), Or.inr rfl, ?_⟩
          have hd : dist (x, y) (x, 0) = max (dist x x) (dist y 0) := rfl
          rw [hd, dist_self, dist_zero_right]
          exact max_lt hr hy
    refine ⟨hset, ?_⟩
    let sOf : unitInterval × rNbhd r (coordUnion E₁ E₂) → {s : ℝ // 0 ≤ s} :=
      fun ⟨t, p⟩ => ⟨(t : ℝ) * min ‖p.1.1‖ ‖p.1.2‖,
        mul_nonneg t.2.1 (le_min (norm_nonneg _) (norm_nonneg _))⟩
    have hsOf_cont : Continuous sOf :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_norm.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).min
           (continuous_norm.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))
        _
    let Hraw : unitInterval × rNbhd r (coordUnion E₁ E₂) → E₁ × E₂ :=
      fun q => (shrink (sOf q).1 q.2.1.1, shrink (sOf q).1 q.2.1.2)
    have hHraw_mem : ∀ q, Hraw q ∈ rNbhd r (coordUnion E₁ E₂) := by
      rintro ⟨t, ⟨⟨x, y⟩, hxy⟩⟩
      have hxym : ‖x‖ < r ∨ ‖y‖ < r := (Set.ext_iff.mp hset (x, y)).mp hxy
      refine (Set.ext_iff.mp hset _).mpr ?_
      have hs0 : 0 ≤ (sOf (t, ⟨(x, y), hxy⟩)).1 := (sOf (t, ⟨(x, y), hxy⟩)).2
      have hle_t : (sOf (t, ⟨(x, y), hxy⟩)).1 ≤ min ‖x‖ ‖y‖ := by
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hm0 : 0 ≤ min ‖x‖ ‖y‖ := le_min (norm_nonneg _) (norm_nonneg _)
        dsimp only [sOf]; nlinarith
      rcases hxym with hx | hy
      · left
        change ‖shrink (sOf (t, ⟨(x, y), _⟩)).1 x‖ < r
        rw [norm_shrink hs0]
        exact max_lt hr (by linarith)
      · right
        change ‖shrink (sOf (t, ⟨(x, y), _⟩)).1 y‖ < r
        rw [norm_shrink hs0]
        exact max_lt hr (by linarith)
    let H : unitInterval → rNbhd r (coordUnion E₁ E₂) → rNbhd r (coordUnion E₁ E₂) :=
      fun t p => ⟨Hraw (t, p), hHraw_mem (t, p)⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · refine Continuous.subtype_mk ?_ _
      have hc1 : Continuous (fun q : unitInterval × rNbhd r (coordUnion E₁ E₂) =>
          shrink (sOf q).1 q.2.1.1) :=
        continuous_shrink_nonneg.comp
          (hsOf_cont.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
      have hc2 : Continuous (fun q : unitInterval × rNbhd r (coordUnion E₁ E₂) =>
          shrink (sOf q).1 q.2.1.2) :=
        continuous_shrink_nonneg.comp
          (hsOf_cont.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
      exact hc1.prodMk hc2
    · intro ⟨⟨x, y⟩, hxy⟩
      apply Subtype.ext
      change (shrink (0 * min ‖x‖ ‖y‖) x, shrink (0 * min ‖x‖ ‖y‖) y) = (x, y)
      simp [shrink_zero]
    · intro ⟨⟨x, y⟩, hxy⟩
      change shrink (1 * min ‖x‖ ‖y‖) x = 0 ∨ shrink (1 * min ‖x‖ ‖y‖) y = 0
      rw [one_mul]
      rcases le_total ‖x‖ ‖y‖ with h | h
      · left; exact shrink_eq_zero_of_le (by rw [min_eq_left h])
      · right; exact shrink_eq_zero_of_le (by rw [min_eq_right h])
    · intro t ⟨⟨x, y⟩, hxy⟩ hcu
      apply Subtype.ext
      have hm0 : min ‖x‖ ‖y‖ = 0 := by
        rcases hcu with h1 | h2
        · dsimp only at h1; rw [h1, norm_zero, min_eq_left (norm_nonneg y)]
        · dsimp only at h2; rw [h2, norm_zero, min_eq_right (norm_nonneg x)]
      change (shrink ((t : ℝ) * min ‖x‖ ‖y‖) x, shrink ((t : ℝ) * min ‖x‖ ‖y‖) y) = (x, y)
      simp [hm0, shrink_zero]
  · intro k _ W _ _ _ V₁ V₂ hsup
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hsup, finrank_top] at h
    omega
