import OMAStatements.S_mo_226133

open OMA.S_mo_226133 Topology Set Filter
open scoped unitInterval
namespace OMA_Helpers

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} {a : ℝ}

structure Move (r : X → ℝ) (a : ℝ) where
  H : I × X → X
  cont : Continuous H
  start : ∀ x, H (0,x) = x
  fixed : ∀ x, r x ≤ a → ∀ t, H (t,x) = x
  step : ∀ x, H (1,x) = x ∨ r (H (1,x)) < r x

def Move.refl (r : X → ℝ) (a : ℝ) : Move r a :=
  ⟨Prod.snd,continuous_snd,fun _ => rfl,fun _ _ _ => rfl,fun _ => .inl rfl⟩

lemma Move.le (M : Move r a) (x : X) : r (M.H (1,x)) ≤ r x := by
  rcases M.step x with h|h
  · rw [h]
  · exact h.le

def Move.comp {b : ℝ} (M : Move r a) (N : Move r b) (h : a ≤ b) : Move r a where
  H p := M.H (p.1,N.H p)
  cont := M.cont.comp (continuous_fst.prodMk N.cont)
  start x := by rw [N.start,M.start]
  fixed x hx t := by rw [N.fixed x (hx.trans h),M.fixed x hx]
  step x := by
    rcases N.step x with e|e
    · rw [e]; exact M.step x
    · exact .inr ((M.le _).trans_lt e)

lemma strictCompact (hr : Continuous r) (s : Set X) (hk : IsCompact s)
    (hm : ∀ x ∈ s, ∃ M : Move r a, r (M.H (1,x)) < r x) :
    ∃ M : Move r a, ∀ x ∈ s, r (M.H (1,x)) < r x := by
  classical
  let U (M : Move r a) := {x | r (M.H (1,x)) < r x}
  have ho (M : Move r a) : IsOpen (U M) :=
    isOpen_lt (hr.comp (M.cont.comp (continuous_const.prodMk continuous_id))) hr
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho (fun x hx =>
    mem_iUnion.mpr (hm x hx))
  have aux (l : Finset (Move r a)) : ∃ M : Move r a, ∀ N ∈ l, U N ⊆ U M := by
    induction l using Finset.induction_on with
    | empty => exact ⟨Move.refl _ _,by simp⟩
    | @insert N l _ ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨M.comp N le_rfl,?_⟩
      intro P hp x hx
      change r (M.H (1,N.H (1,x))) < r x
      rcases N.step x with h|h
      · rw [h]
        rcases Finset.mem_insert.mp hp with rfl|hp
        · change r (P.H (1,x)) < r x at hx
          exact (lt_irrefl _ ((congrArg r h) ▸ hx)).elim
        · exact hM P hp hx
      · exact (M.le _).trans_lt h
  obtain ⟨M,hM⟩ := aux t
  refine ⟨M,fun x hx => ?_⟩
  obtain ⟨N,hN⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hn,hx'⟩ := mem_iUnion.mp hN
  exact hM N hn hx'

lemma band (hr : Continuous r) {d b s : ℝ} (hdb : d < b)
    (hk : IsCompact {x | r x ≤ s})
    (hm : ∀ x, d < r x → ∃ M : Move r d, r (M.H (1,x)) < r x) :
    ∃ M : Move r d, ∀ x, r x ≤ s → r (M.H (1,x)) < b := by
  let K := {x | r x ≤ s} ∩ {x | b ≤ r x}
  have hK : IsCompact K := hk.inter_right (isClosed_le continuous_const hr)
  rcases K.eq_empty_or_nonempty with h|h
  · refine ⟨Move.refl _ _,fun x hx => lt_of_not_ge fun hn => ?_⟩
    exact (Set.notMem_empty x) (h ▸ (show x ∈ K from ⟨hx,hn⟩) : x ∈ (∅ : Set X))
  obtain ⟨M,hM⟩ := strictCompact hr K hK (fun x hx => hm x (hdb.trans_le hx.2))
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn h
    (hr.sub (hr.comp (M.cont.comp (continuous_const.prodMk continuous_id)))).continuousOn
  let e := r z - r (M.H (1,z))
  have he : 0 < e := sub_pos.mpr (hM z hz)
  have aux (n : ℕ) : ∃ N : Move r d, ∀ x, r x ≤ s →
      r (N.H (1,x)) < b ∨ r (N.H (1,x)) ≤ s - n * e := by
    induction n with
    | zero => exact ⟨Move.refl _ _, fun x hx => .inr (by simpa [Move.refl])⟩
    | succ n ih =>
      obtain ⟨N,hN⟩ := ih
      refine ⟨M.comp N le_rfl,fun x hx => ?_⟩
      change r (M.H (1,N.H (1,x))) < b ∨ r (M.H (1,N.H (1,x))) ≤ _
      by_cases hl : r (N.H (1,x)) < b
      · exact .inl ((M.le _).trans_lt hl)
      have hd : e ≤ r (N.H (1,x)) - r (M.H (1,N.H (1,x))) :=
        hmin (show N.H (1,x) ∈ K from ⟨(N.le x).trans hx,le_of_not_gt hl⟩)
      right
      push_cast
      linarith [(hN x hx).resolve_left hl]
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-b)/e)
  obtain ⟨N,hN⟩ := aux n
  exact ⟨N,fun x hx => (hN x hx).elim id (fun hh => by linarith [(div_lt_iff₀ he).mp hn])⟩

lemma movement {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h1 : ∀ x, ‖f x‖ ≤ 1) (hl : LocallyTrivialOffZero f) (x : X) (hx : 0 < ‖f x‖) :
    ∃ M : Move (fun x => ‖f x‖) 0, ‖f (M.H (1,x))‖ < ‖f x‖ := by
  classical
  obtain ⟨U, hU, hxU, F, _, e, he⟩ := hl (f x) (h1 x) (norm_pos_iff.mp hx)
  obtain ⟨d', hd', hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hxU)
  obtain ⟨d, hd, hd1, hb⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Metric.closedBall (f x) d ⊆ U :=
    ⟨min d' 1, lt_min hd' one_pos, min_le_right _ _,
      (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hb'⟩
  let l (z : ℂ) : ℝ := max 0 (d - ‖z - f x‖)
  have lc : Continuous l := by unfold l; fun_prop
  have l0 (z : ℂ) : 0 ≤ l z := le_max_left _ _
  have l1 (z : ℂ) : l z ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg (z - f x)])
  let φ (p : I × X) : ℂ := ((1 - p.1.1 * l (f p.2) : ℝ) : ℂ) * f p.2
  have φc : Continuous φ := by unfold φ; fun_prop
  have tl (p : I × X) : 0 ≤ p.1.1 * l (f p.2) ∧ p.1.1 * l (f p.2) ≤ l (f p.2) :=
    ⟨mul_nonneg p.1.2.1 (l0 _), mul_le_of_le_one_left (l0 _) p.1.2.2⟩
  have φn (p : I × X) : ‖φ p‖ = (1 - p.1.1 * l (f p.2)) * ‖f p.2‖ := by
    unfold φ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    linarith [tl p, l1 (f p.2)]
  have φ1 (p : I × X) : ‖φ p‖ ≤ 1 := by
    rw [φn]
    exact mul_le_one₀ (by linarith [(tl p).1]) (norm_nonneg _) (h1 _)
  have φU (p : I × X) (hp : f p.2 ∈ U) : φ p ∈ U := by
    by_cases h : l (f p.2) = 0
    · simpa [φ, h] using hp
    · apply hb
      have hl : l (f p.2) = d - ‖f p.2 - f x‖ := by
        rcases max_choice 0 (d - ‖f p.2 - f x‖) with h' | h'
        · exact (h h').elim
        · exact h'
      have hdiff : φ p - f p.2 = -(((p.1.1 * l (f p.2) : ℝ) : ℂ) * f p.2) := by
        simp only [φ]; push_cast; ring
      have hn : ‖φ p - f p.2‖ ≤ l (f p.2) := by
        rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tl p).1]
        exact (mul_le_of_le_one_right (tl p).1 (h1 _)).trans (tl p).2
      rw [Metric.mem_closedBall, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (φ p) (f p.2) (f x)
      linarith
  let H (p : I × X) : X := if h : f p.2 ∈ U then
    (e.symm (⟨φ p, φU p h, φ1 p⟩, (e ⟨p.2, h⟩).2)).1 else p.2
  have fH (p : I × X) (h : f p.2 ∈ U) : f (H p) = φ p := by
    simp only [H, dif_pos h]
    rw [← he, e.apply_symm_apply]
  have fix (p : I × X) (hp : φ p = f p.2) : H p = p.2 := by
    by_cases h : f p.2 ∈ U
    · simp only [H, dif_pos h]
      have : ((⟨φ p, φU p h, φ1 p⟩, (e ⟨p.2, h⟩).2) : {z : ℂ // z ∈ U ∧ ‖z‖ ≤ 1} × F)
          = e ⟨p.2, h⟩ := by
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [he]; exact hp
      rw [this, e.symm_apply_apply]
    · simp only [H, dif_neg h]
  have hstep (y : X) (hy : l (f y) ≠ 0) (hy0 : f y ≠ 0) : ‖f (H (1,y))‖ < ‖f y‖ := by
    have hyU : f y ∈ U := by
      apply hb
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hc
      exact hy (max_eq_left (by linarith))
    rw [fH (1,y) hyU, φn]
    have h3 := lt_of_le_of_ne (l0 (f y)) (Ne.symm hy)
    have h4 := norm_pos_iff.mpr hy0
    have : (((1 : I) : ℝ)) = 1 := rfl
    simp only [this]
    nlinarith
  refine ⟨⟨H, ?_, fun y => fix _ (by simp [φ]), ?_, ?_⟩, hstep x ?_ (norm_pos_iff.mp hx)⟩
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases h : f p.2 ∈ U
    · have ho : IsOpen {q : I × X | f q.2 ∈ U} := hU.preimage (hf.comp continuous_snd)
      refine ContinuousOn.continuousAt (s := {q : I × X | f q.2 ∈ U}) ?_ (ho.mem_nhds h)
      rw [continuousOn_iff_continuous_restrict]
      have hg : Continuous (fun q : {q : I × X | f q.2 ∈ U} =>
          (e.symm (⟨φ q.1, φU q.1 q.2, φ1 q.1⟩, (e ⟨q.1.2, q.2⟩).2)).1) := by
        refine continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.prodMk ?_ ?_))
        · exact (φc.comp continuous_subtype_val).subtype_mk _
        · exact continuous_snd.comp (e.continuous.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      refine hg.congr fun q => ?_
      have hq : f q.1.2 ∈ U := q.2
      change _ = H q.1
      simp only [H, dif_pos hq]
    · have ho : IsOpen {q : I × X | f q.2 ∈ (Metric.closedBall (f x) d)ᶜ} :=
        Metric.isClosed_closedBall.isOpen_compl.preimage (hf.comp continuous_snd)
      apply continuousAt_snd.congr
      filter_upwards [ho.mem_nhds (fun hc => h (hb hc))] with q hq
      refine (fix q ?_).symm
      have hq' : ¬ ‖f q.2 - f x‖ ≤ d := by
        intro hh; exact hq (by rwa [Metric.mem_closedBall, dist_eq_norm])
      have : l (f q.2) = 0 := max_eq_left (by linarith)
      simp [φ, this]
  · intro y hy t
    have : f y = 0 := norm_le_zero_iff.mp hy
    exact fix _ (by simp [φ, this])
  · intro y
    by_cases h : l (f y) = 0
    · exact .inl (fix _ (by simp [φ, h]))
    by_cases h' : f y = 0
    · exact .inl (fix _ (by simp [φ, h']))
    exact .inr (hstep y h h')
  · have : l (f x) = d := by simp [l, hd.le]
    rw [this]; exact hd.ne'

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_226133.main := by
  intro X _ f hf h1 hl ⟨V, hV, hAV, K, hK, K0, K1, KA⟩
  have hr : Continuous (fun x => ‖f x‖) := hf.continuous.norm
  obtain ⟨b, hb, hbV⟩ : ∃ b : ℝ, 0 < b ∧ ∀ x, ‖f x‖ < b → x ∈ V := by
    have hc : IsClosed (f '' Vᶜ) := hf.isClosedMap _ hV.isClosed_compl
    have h0 : (0:ℂ) ∈ (f '' Vᶜ)ᶜ := by
      rintro ⟨x, hx, hx0⟩
      exact hx (hAV hx0)
    obtain ⟨b, hb, hs⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds h0)
    refine ⟨b, hb, fun x hx => ?_⟩
    by_contra hn
    exact hs (show f x ∈ Metric.ball 0 b by simpa using hx) ⟨x, hn, rfl⟩
  have hk : IsCompact {x | ‖f x‖ ≤ 1} := by
    have := hf.isCompact_preimage (isCompact_closedBall (0:ℂ) 1)
    convert this using 1
    ext x; simp
  obtain ⟨M, hM⟩ := band hr hb hk (movement hf.continuous h1 hl)
  have hMV (x : X) : M.H (1,x) ∈ V := hbV _ (hM x (h1 x))
  have hA (x : X) (hx : x ∈ f ⁻¹' {0}) (t : I) : M.H (t,x) = x :=
    M.fixed x (by simp [show f x = 0 from hx]) t
  have c1 : Continuous (fun x => M.H (1,x)) := M.cont.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous (fun p : I × X => K (p.1, M.H (1,p.2))) :=
    hK.comp_continuous (continuous_fst.prodMk (c1.comp continuous_snd))
      (fun p => ⟨mem_univ _, hMV _⟩)
  let m : C(X,X) := ⟨_, c1⟩
  let r : C(X,X) := ⟨fun x => K (1, M.H (1,x)), c2.comp (continuous_const.prodMk continuous_id)⟩
  let h₁ : ContinuousMap.HomotopyRel (ContinuousMap.id X) m (f ⁻¹' {0}) :=
    { toFun := M.H
      continuous_toFun := M.cont
      map_zero_left := M.start
      map_one_left := fun _ => rfl
      prop' := fun t x hx => hA x hx t }
  let h₂ : ContinuousMap.HomotopyRel m r (f ⁻¹' {0}) :=
    { toFun := fun p => K (p.1, M.H (1,p.2))
      continuous_toFun := c2
      map_zero_left := fun x => K0 _ (hMV x)
      map_one_left := fun _ => rfl
      prop' := fun t x hx => by
        change K (t, M.H (1,x)) = M.H (1,x)
        rw [hA x hx, KA t x hx] }
  exact ⟨r, fun x => K1 _ (hMV x), ⟨h₁.trans h₂⟩⟩
