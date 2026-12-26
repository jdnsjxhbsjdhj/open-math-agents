import OMAStatements.S_arxiv_2112_04281

namespace OMA.P_arxiv_2112_04281

open OMA.S_arxiv_2112_04281 Filter Topology Set

lemma exists_wilson : ∃ f g, IsWilson f g := by
  refine ⟨fun _ z => z, fun r z => (r - 2) ^ 2 + (z ^ 2 - 1) ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro r _ z _
    rfl
  · intro r _ z _
    simp only [neg_sq]
  · intro r _ z _
    positivity
  · intro r _ z _
    constructor
    · intro h
      have h1 : (r - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 2), sq_nonneg (z ^ 2 - 1)]
      have h2 : (z ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 2), sq_nonneg (z ^ 2 - 1)]
      have h3 : r - 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      have h4 : z ^ 2 - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      refine ⟨by linarith, ?_⟩
      have h5 : (z - 1) * (z + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h | h
      · left; linarith
      · right; linarith
    · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
  · exact one_ne_zero

/-- Growth of a function whose derivative is bounded below. -/
lemma grow {z d : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, HasDerivWithinAt z (d t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, m ≤ d t) : m * (b - a) ≤ z b - z a := by
  have hD : ∀ t ∈ Ioo a b, HasDerivAt z (d t) t := fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (fun t ht => (h t ht).continuousWithinAt) ?_ ?_ a (left_mem_Icc.2 hab) b
    (right_mem_Icc.2 hab) hab
  · rw [interior_Icc]
    exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hD t ht).deriv]
    exact hd t (Ioo_subset_Icc_self ht)

section orbits
variable {f g : ℝ → ℝ → ℝ} (hw : IsWilson f g) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 3)
include hw

lemma cont_g : Continuous (g r) := hw.smooth_g.continuous.comp (Continuous.prodMk_right r)

lemma cont_f : Continuous (f r) := hw.smooth_f.continuous.comp (Continuous.prodMk_right r)

lemma lip : ∃ K, LipschitzOnWith K (g r) (Icc (-2) 2) := by
  have h1 : ContDiff ℝ 1 (g r) := hw.smooth_g.comp (contDiff_prodMk_right r)
  exact (h1.locallyLipschitz.locallyLipschitzOn (s := Icc (-2 : ℝ) 2)).exists_lipschitzOnWith_of_compact isCompact_Icc

omit hw in
lemma right_deriv {z : ℝ → ℝ} {d a b t : ℝ} (h : HasDerivWithinAt z d (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt z d (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Uniqueness for the height. -/
lemma uniq {z w : ℝ → ℝ} {T : ℝ} (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (g r (z t)) (Icc 0 T) t ∧ z t ∈ Icc (-2 : ℝ) 2)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (g r (w t)) (Icc 0 T) t ∧ w t ∈ Icc (-2 : ℝ) 2) (h0 : z 0 = w 0) :
    ∀ t ∈ Icc 0 T, z t = w t := by
  obtain ⟨K, hK⟩ := lip hw (r := r)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => g r) (s := fun _ => Icc (-2 : ℝ) 2) (fun _ _ => hK)
    (fun t ht => (hz t ht).1.continuousWithinAt) (fun t ht => right_deriv (hz t (Ico_subset_Icc_self ht)).1 ht)
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).2) (fun t ht => (hv t ht).1.continuousWithinAt)
    (fun t ht => right_deriv (hv t (Ico_subset_Icc_self ht)).1 ht) (fun t ht => (hv t (Ico_subset_Icc_self ht)).2) h0

omit hw in
lemma orb_mono {th z : ℝ → ℝ} {S S' : Set ℝ} (h : IsOrbit f g r th z S) (hs : S' ⊆ S) : IsOrbit f g r th z S' :=
  fun t ht => ⟨(h t (hs ht)).1.mono hs, (h t (hs ht)).2.1.mono hs, (h t (hs ht)).2.2⟩

include hr

/-- The time reversal of the height function, reflected, solves the same equation. -/
lemma reflect {th z : ℝ → ℝ} {T : ℝ} (h : IsOrbit f g r th z (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => -z (T - s)) (g r (-z (T - t))) (Icc 0 T) t ∧ -z (T - t) ∈ Icc (-2 : ℝ) 2 := by
  intro t ht
  have hm : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := h (T - t) (hm ht)
  have h2 : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t := ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
  have h3 := (h1.2.1.scomp t h2 hm).neg
  refine ⟨?_, ⟨by linarith [h1.2.2.2], by linarith [h1.2.2.1]⟩⟩
  rw [hw.even_g r hr _ h1.2.2]
  refine h3.congr_deriv ?_
  simp

/-- An orbit which reaches an equilibrium height at time T was always there. -/
lemma back {th z : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (h : IsOrbit f g r th z (Icc 0 T)) (hc : g r c = 0) (hz : z T = c) :
    ∀ t ∈ Icc 0 T, z t = c := by
  have hcm : c ∈ Icc (-2 : ℝ) 2 := hz ▸ (h T (right_mem_Icc.2 hT)).2.2
  have hcn : -c ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hcm.2], by linarith [hcm.1]⟩
  have h1 := uniq hw (r := r) (reflect hw hr h) (w := fun _ => -c) (fun t _ => ⟨by
    rw [hw.even_g r hr c hcm, hc]
    exact hasDerivWithinAt_const _ _ _, hcn⟩) (by simp only [sub_zero, hz])
  intro t ht
  have h2 := h1 (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [sub_sub_cancel] at h2
  linarith

lemma forward {th z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : IsOrbit f g r th z (Icc 0 T)) (hc : g r (z 0) = 0) :
    ∀ t ∈ Icc 0 T, z t = z 0 := by
  refine uniq hw (r := r) (fun t ht => (h t ht).2) (w := fun _ => z 0) (fun t _ => ⟨?_, (h 0 (left_mem_Icc.2 hT)).2.2⟩) rfl
  rw [hc]
  exact hasDerivWithinAt_const _ _ _

lemma height_mono {th z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : IsOrbit f g r th z (Icc a b)) : z a ≤ z b := by
  have h1 := grow (m := 0) hab (fun t ht => (h t ht).2.1) (fun t ht => hw.nonneg_g r hr _ (h t ht).2.2)
  linarith

/-- A lower bound for g on a compact set of heights without equilibria. -/
lemma lower {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hne : ∀ z ∈ Icc a b, g r z ≠ 0) :
    ∃ m > 0, ∀ z ∈ Icc a b, m ≤ g r z := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (cont_g hw (r := r)).continuousOn
  exact ⟨g r c, lt_of_le_of_ne (hw.nonneg_g r hr c ⟨ha.trans hc.1, hc.2.trans hb⟩) (Ne.symm (hne c hc)), fun z hz => hm hz⟩

lemma exit_time (h2 : r ≠ 2) : ∃ T₀ : ℝ, ∀ th z T, 0 ≤ T → IsOrbit f g r th z (Icc 0 T) → T ≤ T₀ := by
  obtain ⟨m, hm, hg⟩ := lower hw hr (a := -2) (b := 2) le_rfl (by norm_num) le_rfl
    (fun z hz h => h2 ((hw.zero_g r hr z hz).1 h).1)
  refine ⟨4 / m, fun th z T hT h => ?_⟩
  have h1 := grow (m := m) hT (fun t ht => (h t ht).2.1) (fun t ht => hg _ (h t ht).2.2)
  have h3 := (h T (right_mem_Icc.2 hT)).2.2.2
  have h4 := (h 0 (left_mem_Icc.2 hT)).2.2.1
  rw [le_div_iff₀ hm]
  linarith

lemma no_cross (h2 : r = 2) {th z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : IsOrbit f g r th z (Icc 0 T)) (h0 : z 0 < -1) : z T < -1 := by
  by_contra hcon
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (h t ht).2.1.continuousWithinAt
  obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc hT hc ⟨h0.le, not_lt.1 hcon⟩
  have h3 := back hw hr hs.1 (orb_mono h (Icc_subset_Icc_right hs.2))
    ((hw.zero_g r hr (-1) ⟨by norm_num, by norm_num⟩).2 ⟨h2, Or.inr rfl⟩) hzs 0 (left_mem_Icc.2 hs.1)
  linarith

lemma mirror {th z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : IsOrbit f g r th z (Icc 0 T)) (h0 : z 0 = -2) (h1 : z T = 2) :
    r ≠ 2 ∧ th T = th 0 := by
  constructor
  · intro h2
    have := no_cross hw hr h2 hT h (by rw [h0]; norm_num)
    rw [h1] at this
    norm_num at this
  have hs := uniq hw (r := r) (fun t ht => (h t ht).2) (reflect hw hr h) (by simp only [sub_zero, h0, h1])
  have hm : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => th s - th (T - s)) 0 (Icc 0 T) t := by
    intro t ht
    have h3 := h (T - t) (hm ht)
    have h4 : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t := ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
    have h5 := (h t ht).1.sub (h3.1.scomp t h4 hm)
    refine h5.congr_deriv ?_
    rw [hs t ht, hw.odd_f r hr _ h3.2.2]
    simp
  have h6 := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => right_deriv (hd t (Ico_subset_Icc_self ht)) ht) T (right_mem_Icc.2 hT)
  simp only [sub_self, sub_zero] at h6
  linarith

omit hw hr in
/-- A function whose derivative tends to a positive number tends to infinity. -/
lemma tend_top {x d : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (d t) (Ici 0) t)
    (hd : Tendsto d atTop (𝓝 c)) : Tendsto x atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.eventually (lt_mem_nhds (half_lt_self hc)))
  set A := max T 0
  have h1 : ∀ t, A ≤ t → x A + c / 2 * (t - A) ≤ x t := by
    intro t ht
    have hsub : Icc A t ⊆ Ici 0 := fun s hs => (le_max_right T 0).trans hs.1
    have h2 := grow (m := c / 2) ht (fun s hs => (h s (hsub hs)).mono hsub) (fun s hs => (hT s ((le_max_left T 0).trans hs.1)).le)
    linarith
  refine tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨A, h1⟩) ?_
  refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity) ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_id

lemma trapped (h2 : r = 2) {th z : ℝ → ℝ} (h : IsOrbit f g r th z (Ici 0)) (h0 : z 0 < -1) :
    (∀ t, 0 ≤ t → z t < -1) ∧ Tendsto z atTop (𝓝 (-1)) ∧ Tendsto (fun t => |th t|) atTop atTop := by
  have a1 : ∀ t, 0 ≤ t → z t < -1 := fun t ht => no_cross hw hr h2 ht (orb_mono h Icc_subset_Ici_self) h0
  have a0 : ∀ s t, 0 ≤ s → s ≤ t → z s ≤ z t := fun s t hs hst =>
    height_mono hw hr hst (orb_mono h fun x hx => hs.trans hx.1)
  have hz0 := (h 0 (mem_Ici.2 le_rfl)).2.2
  have a2 : Tendsto z atTop (𝓝 (-1)) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have hex : ∃ t, 0 ≤ t ∧ c < z t := by
        by_contra hcon
        push Not at hcon
        have hc0 : z 0 ≤ c := hcon 0 le_rfl
        obtain ⟨m, hm, hg⟩ := lower hw hr (a := z 0) (b := c) hz0.1 hc0 (by linarith) (fun x hx hx0 => by
          rcases ((hw.zero_g r hr x ⟨hz0.1.trans hx.1, by linarith [hx.2]⟩).1 hx0).2 with h' | h' <;> linarith [hx.2])
        have hT : 0 ≤ 4 / m := by positivity
        have h3 := grow (m := m) hT (fun t ht => ((orb_mono h Icc_subset_Ici_self) t ht).2.1)
          (fun t ht => hg _ ⟨a0 0 t le_rfl ht.1, hcon t ht.1⟩)
        rw [sub_zero, mul_div_cancel₀ _ hm.ne'] at h3
        linarith [a1 _ hT, hz0.1]
      obtain ⟨t, ht, hct⟩ := hex
      exact eventually_atTop.2 ⟨t, fun s hs => hct.trans_le (a0 t s ht hs)⟩
    · exact eventually_atTop.2 ⟨0, fun t ht => (a1 t ht).trans hc⟩
  refine ⟨a1, a2, ?_⟩
  have a3 : Tendsto (fun t => f r (z t)) atTop (𝓝 (f r (-1))) := ((cont_f hw (r := r)).tendsto _).comp a2
  have hne : f r (-1) ≠ 0 := by
    rw [hw.odd_f r hr 1 ⟨by norm_num, by norm_num⟩, h2]
    exact neg_ne_zero.2 hw.circle_f
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h4 := tend_top (x := fun t => -th t) (neg_pos.2 hneg) (fun t ht => (h t ht).1.neg) a3.neg
    exact tendsto_atTop_mono (fun t => neg_le_abs (th t)) h4
  · exact tendsto_atTop_mono (fun t => le_abs_self (th t)) (tend_top hpos (fun t ht => (h t ht).1) a3)

lemma periodic {th z : ℝ → ℝ} (h : IsOrbit f g r th z (Ici 0)) :
    (∃ T > 0, z T = z 0 ∧ ∃ n : ℤ, th T = th 0 + 2 * Real.pi * n) ↔ r = 2 ∧ (z 0 = 1 ∨ z 0 = -1) := by
  have hz0 := (h 0 (mem_Ici.2 le_rfl)).2.2
  constructor
  · rintro ⟨T, hT, hzT, -⟩
    refine (hw.zero_g r hr _ hz0).1 ?_
    have hc : ∀ t ∈ Icc 0 T, z t = z 0 := by
      intro t ht
      have h1 := height_mono hw hr ht.1 (orb_mono h Icc_subset_Ici_self)
      have h2 := height_mono hw hr ht.2 (orb_mono h fun x hx => ht.1.trans hx.1)
      linarith
    have h1 : HasDerivWithinAt z (g r (z 0)) (Icc 0 T) 0 := ((orb_mono h Icc_subset_Ici_self) 0 (left_mem_Icc.2 hT.le)).2.1
    have h2 : HasDerivWithinAt z 0 (Icc 0 T) 0 := (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (z 0)).congr hc rfl
    exact (uniqueDiffOn_Icc hT 0 (left_mem_Icc.2 hT.le)).eq_deriv _ h1 h2
  · intro hh
    have hg0 := (hw.zero_g r hr _ hz0).2 hh
    have hc : ∀ t, 0 ≤ t → z t = z 0 := fun t ht =>
      forward hw hr ht (orb_mono h Icc_subset_Ici_self) hg0 t (right_mem_Icc.2 ht)
    have hne : f r (z 0) ≠ 0 := by
      rcases hh.2 with h' | h'
      · rw [h', hh.1]
        exact hw.circle_f
      · rw [h', hw.odd_f r hr 1 ⟨by norm_num, by norm_num⟩, hh.1]
        exact neg_ne_zero.2 hw.circle_f
    have hth : ∀ t, 0 ≤ t → th t = th 0 + f r (z 0) * t := by
      intro t ht
      have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => th s - f r (z 0) * s) 0 (Icc 0 t) s := by
        intro s hs
        have h3 := ((orb_mono h Icc_subset_Ici_self) s hs).1
        rw [hc s hs.1] at h3
        have h4 := h3.sub (((hasDerivAt_id s).const_mul (f r (z 0))).hasDerivWithinAt (s := Icc 0 t))
        refine h4.congr_deriv ?_
        simp
      have h6 := constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousWithinAt)
        (fun s hs => right_deriv (hd s (Ico_subset_Icc_self hs)) hs) t (right_mem_Icc.2 ht)
      simp only [mul_zero, sub_zero] at h6
      linarith
    have hpi := Real.pi_pos
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hT : 0 < 2 * Real.pi / -f r (z 0) := div_pos (by positivity) (neg_pos.2 hneg)
      refine ⟨_, hT, hc _ hT.le, -1, ?_⟩
      rw [hth _ hT.le]
      push_cast
      field_simp
    · have hT : 0 < 2 * Real.pi / f r (z 0) := by positivity
      refine ⟨_, hT, hc _ hT.le, 1, ?_⟩
      rw [hth _ hT.le]
      push_cast
      field_simp

end orbits

end OMA.P_arxiv_2112_04281

open OMA.S_arxiv_2112_04281 OMA.P_arxiv_2112_04281 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04281.main := by
  refine ⟨exists_wilson, fun f g hw r hr => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun th z T hT h h0 h1 => mirror hw hr hT h h0 h1
  · exact exit_time hw hr
  · exact fun h2 th z h h0 => trapped hw hr h2 h h0
  · exact fun th z h => periodic hw hr h
