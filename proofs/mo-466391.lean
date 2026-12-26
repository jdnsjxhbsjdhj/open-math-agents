import OMAStatements.S_mo_466391

open OMA.S_mo_466391

namespace OMA.P466391

variable {N : ℕ}

theorem cover_of_genus {X : Set (E N)} (hX : IsSym X) {k : ℕ} (hg : GenusLE X k) :
    ∃ C : Fin k → Set (E N), (∀ i, IsOpen (C i)) ∧ (∀ i, ∀ x ∈ X, x ∈ C i → -x ∉ C i) ∧
      ∀ x ∈ X, ∃ i, x ∈ C i ∨ -x ∈ C i := by
  obtain ⟨h, hc, hodd, hnz⟩ := hg
  have hci : ∀ i : Fin k, ContinuousOn (fun x => h x i) X := fun i =>
    (continuous_apply i).comp_continuousOn hc
  have hex : ∀ i : Fin k, ∃ u : Set (E N), IsOpen u ∧ (fun x => h x i) ⁻¹' (Set.Ioi 0) ∩ X = u ∩ X :=
    fun i => continuousOn_iff'.1 (hci i) _ isOpen_Ioi
  choose C hCo hC using hex
  have hneg : ∀ i, ∀ x ∈ X, h (-x) i = -(h x i) := by
    intro i x hx
    rw [hodd x hx]
    rfl
  have key : ∀ i, ∀ x ∈ X, x ∈ C i ↔ 0 < h x i := by
    intro i x hx
    constructor
    · intro hxC
      have h1 : x ∈ C i ∩ X := ⟨hxC, hx⟩
      rw [← hC i] at h1
      exact h1.1
    · intro hpos
      have h1 : x ∈ (fun x => h x i) ⁻¹' (Set.Ioi 0) ∩ X := ⟨hpos, hx⟩
      rw [hC i] at h1
      exact h1.1
  refine ⟨C, hCo, ?_, ?_⟩
  · intro i x hx hxC hnC
    have h1 := (key i x hx).1 hxC
    have h2 := (key i (-x) (hX.2 x hx)).1 hnC
    rw [hneg i x hx] at h2
    linarith
  · intro x hx
    have hex : ∃ i, h x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hnz x hx (funext hcon)
    obtain ⟨i, hi⟩ := hex
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨i, Or.inr ((key i (-x) (hX.2 x hx)).2 ?_)⟩
      rw [hneg i x hx]
      linarith
    · exact ⟨i, Or.inl ((key i x hx).2 hgt)⟩

/-- The distance to the complement. -/
noncomputable def gd (C : Set (E N)) (x : E N) : ℝ := Metric.infDist x Cᶜ

theorem gd_cont (C : Set (E N)) : Continuous (gd C) := Metric.continuous_infDist_pt _

theorem gd_pos {C : Set (E N)} (hC : IsOpen C) {x y : E N} (hx : x ∈ C) (hy : y ∉ C) : 0 < gd C x :=
  (hC.isClosed_compl.notMem_iff_infDist_pos ⟨y, hy⟩).1 (fun hc => hc hx)

theorem gd_zero {C : Set (E N)} {x : E N} (hx : x ∉ C) : gd C x = 0 :=
  Metric.infDist_zero_of_mem (Set.mem_compl hx)

theorem genus_of_cover {X : Set (E N)} {k : ℕ} (C : Fin k → Set (E N)) (hCo : ∀ i, IsOpen (C i))
    (hdis : ∀ i, ∀ x ∈ X, x ∈ C i → -x ∉ C i) (hcov : ∀ x ∈ X, ∃ i, x ∈ C i ∨ -x ∈ C i)
    (hsym : ∀ x ∈ X, -x ∈ X) : GenusLE X k := by
  refine ⟨fun x i => gd (C i) x - gd (C i) (-x), ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    refine continuous_pi fun i => ?_
    exact (gd_cont (C i)).sub ((gd_cont (C i)).comp continuous_neg)
  · intro x hx
    funext i
    show gd (C i) (-x) - gd (C i) (- -x) = -(gd (C i) x - gd (C i) (-x))
    rw [neg_neg]
    ring
  · intro x hx hcon
    obtain ⟨i, hi⟩ := hcov x hx
    have h0 : gd (C i) x - gd (C i) (-x) = 0 := congrFun hcon i
    rcases hi with hi | hi
    · have h1 := gd_pos (hCo i) hi (hdis i x hx hi)
      have h2 := gd_zero (hdis i x hx hi)
      linarith
    · have h3 : x ∉ C i := by
        have h4 := hdis i (-x) (hsym x hx) hi
        rwa [neg_neg] at h4
      have h1 := gd_pos (hCo i) hi h3
      have h2 := gd_zero h3
      linarith

theorem genus_mono_map {M : ℕ} {X : Set (E N)} {Y : Set (E M)} (η : E N → E M) (hη : ContinuousOn η X)
    (hodd : ∀ x ∈ X, η (-x) = -η x) (hmap : Set.MapsTo η X Y) {k : ℕ} (hg : GenusLE Y k) :
    GenusLE X k := by
  obtain ⟨h, hc, ho, hnz⟩ := hg
  refine ⟨fun x => h (η x), hc.comp hη hmap, fun x hx => ?_, fun x hx => hnz _ (hmap hx)⟩
  show h (η (-x)) = -h (η x)
  rw [hodd x hx, ho _ (hmap hx)]

theorem genus_mono {X : Set (E N)} {k l : ℕ} (hkl : k ≤ l) (hg : GenusLE X k) : GenusLE X l := by
  obtain ⟨h, hc, hodd, hnz⟩ := hg
  refine ⟨fun x j => if hj : (j : ℕ) < k then h x ⟨j, hj⟩ else 0, ?_, ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) < k
    · simp only [dif_pos hj]
      exact (continuous_apply _).comp_continuousOn hc
    · simp only [dif_neg hj]
      exact continuousOn_const
  · intro x hx
    funext j
    by_cases hj : (j : ℕ) < k
    · simp [hj, hodd x hx]
    · simp [hj]
  · intro x hx h0
    apply hnz x hx
    funext i
    have hi : ((⟨i, lt_of_lt_of_le i.2 hkl⟩ : Fin l) : ℕ) < k := i.2
    have h1 := congrFun h0 ⟨i, lt_of_lt_of_le i.2 hkl⟩
    simp only [dif_pos hi] at h1
    exact h1

theorem genus_union {X U V : Set (E N)} (hX : IsSym X) (hU : IsOpen U) (hV : IsOpen V)
    (hUs : ∀ x ∈ U, -x ∈ U) (hVs : ∀ x ∈ V, -x ∈ V) (hcov : X ⊆ U ∪ V) {a b : ℕ}
    (ha : GenusLE (X ∩ U) a) (hb : GenusLE (X ∩ V) b) : GenusLE X (a + b) := by
  have hXU : IsSym (X ∩ U) := ⟨fun h => hX.1 h.1, fun x hx => ⟨hX.2 x hx.1, hUs x hx.2⟩⟩
  have hXV : IsSym (X ∩ V) := ⟨fun h => hX.1 h.1, fun x hx => ⟨hX.2 x hx.1, hVs x hx.2⟩⟩
  obtain ⟨A, hAo, hAd, hAc⟩ := cover_of_genus hXU ha
  obtain ⟨B, hBo, hBd, hBc⟩ := cover_of_genus hXV hb
  refine genus_of_cover (fun i : Fin (a + b) =>
    Fin.addCases (motive := fun _ => Set (E N)) (fun i => A i ∩ U) (fun j => B j ∩ V) i) ?_ ?_ ?_ hX.2
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      exact (hAo i).inter hU
    · simp only [Fin.addCases_right]
      exact (hBo j).inter hV
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      intro x hx hxA hnA
      exact hAd i x ⟨hx, hxA.2⟩ hxA.1 hnA.1
    · simp only [Fin.addCases_right]
      intro x hx hxB hnB
      exact hBd j x ⟨hx, hxB.2⟩ hxB.1 hnB.1
  · intro x hx
    rcases hcov hx with hxU | hxV
    · obtain ⟨i, hi⟩ := hAc x ⟨hx, hxU⟩
      refine ⟨Fin.castAdd b i, ?_⟩
      simp only [Fin.addCases_left]
      rcases hi with hi | hi
      · exact Or.inl ⟨hi, hxU⟩
      · exact Or.inr ⟨hi, hUs x hxU⟩
    · obtain ⟨j, hj⟩ := hBc x ⟨hx, hxV⟩
      refine ⟨Fin.natAdd a j, ?_⟩
      simp only [Fin.addCases_right]
      rcases hj with hj | hj
      · exact Or.inl ⟨hj, hxV⟩
      · exact Or.inr ⟨hj, hVs x hxV⟩

/-- The first nonzero entry of a list, or 0. -/
noncomputable def fnz : List ℝ → ℝ
  | [] => 0
  | a :: l => if a = 0 then fnz l else a

theorem fnz_neg (l : List ℝ) : fnz (l.map (fun a => -a)) = -fnz l := by
  induction l with
  | nil => simp [fnz]
  | cons a l ih =>
    simp only [List.map_cons, fnz, neg_eq_zero]
    split_ifs
    · exact ih
    · rfl

theorem fnz_eq_zero (l : List ℝ) (h : fnz l = 0) : ∀ a ∈ l, a = 0 := by
  induction l with
  | nil =>
    intro a ha
    simp at ha
  | cons b l ih =>
    intro a ha
    simp only [fnz] at h
    split_ifs at h with hb
    · rcases List.mem_cons.1 ha with hab | ha'
      · rw [hab]
        exact hb
      · exact ih h a ha'
    · exact absurd h hb

theorem genus_finite {X : Set (E N)} (hX : IsSym X) (hfin : X.Finite) : GenusLE X 1 := by
  refine ⟨fun x _ => fnz (List.ofFn fun i => x i), hfin.continuousOn _, ?_, ?_⟩
  · intro x hx
    funext j
    show fnz (List.ofFn fun i => (-x) i) = -fnz (List.ofFn fun i => x i)
    have e : (fun i => (-x) i) = (fun a : ℝ => -a) ∘ (fun i => x i) := by
      funext i
      simp
    rw [e, ← List.map_ofFn, fnz_neg]
  · intro x hx hcon
    have h0 : fnz (List.ofFn fun i => x i) = 0 := congrFun hcon 0
    have h1 := fnz_eq_zero _ h0
    apply hX.1
    have hx0 : x = 0 := by
      ext i
      simpa using h1 (x i) ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
    rwa [hx0] at hx

theorem genus_connected {X : Set (E N)} (hX : IsSym X) (hconn : IsConnected X) : ¬ GenusLE X 1 := by
  rintro ⟨h, hc, hodd, hnz⟩
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  have hf : ContinuousOn (fun x => h x 0) X := (continuous_apply 0).comp_continuousOn hc
  have hne : ∀ x ∈ X, h x 0 ≠ 0 := by
    intro x hx h0
    apply hnz x hx
    funext j
    rw [Subsingleton.elim j 0]
    exact h0
  have hneg : h (-x0) 0 = -(h x0 0) := by
    rw [hodd x0 hx0]
    rfl
  have hmem : (0 : ℝ) ∈ (fun x => h x 0) '' X := by
    rcases lt_or_gt_of_ne (hne x0 hx0) with hlt | hgt
    · refine hconn.isPreconnected.intermediate_value hx0 (hX.2 x0 hx0) hf ⟨hlt.le, ?_⟩
      show 0 ≤ h (-x0) 0
      rw [hneg]
      linarith
    · refine hconn.isPreconnected.intermediate_value (hX.2 x0 hx0) hx0 hf ⟨?_, hgt.le⟩
      show h (-x0) 0 ≤ 0
      rw [hneg]
      linarith
  obtain ⟨x, hx, hx0'⟩ := hmem
  exact hne x hx hx0'

theorem sphere_facts (N : ℕ) (hN : 2 ≤ N) : IsSym (Metric.sphere (0 : E N) 1) ∧
    GenusLE (Metric.sphere (0 : E N) 1) N ∧ ¬ GenusLE (Metric.sphere (0 : E N) 1) 1 := by
  have hsym : IsSym (Metric.sphere (0 : E N) 1) := by
    refine ⟨fun h => ?_, fun x hx => ?_⟩
    · simp at h
    · simpa using hx
  refine ⟨hsym, ⟨fun x i => x i, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩, ?_⟩
  · exact (continuous_pi fun i => PiLp.continuous_apply 2 _ i).continuousOn
  · funext i
    simp
  · have hx0 : x = 0 := by
      ext i
      simpa using congrFun h0 i
    rw [hx0] at hx
    exact hsym.1 hx
  · apply genus_connected hsym
    apply isConnected_sphere _ _ zero_le_one
    have h1 : ((1 : ℕ) : Cardinal) < Module.rank ℝ (E N) := by
      apply Module.lt_rank_of_lt_finrank
      rw [finrank_euclideanSpace_fin]
      omega
    simpa using h1

end OMA.P466391

open OMA.P466391 in
theorem OMA.solution : type_of% @OMA.S_mo_466391.main := by
  refine ⟨fun N X hX k => ⟨cover_of_genus hX, fun ⟨C, h1, h2, h3⟩ => genus_of_cover C h1 h2 h3 hX.2⟩,
    fun N M X Y η h1 h2 h3 k hk => genus_mono_map η h1 h2 h3 hk,
    fun N X k l hkl h => genus_mono hkl h,
    fun N X U V hX hU hV hUs hVs hcov a b ha hb => genus_union hX hU hV hUs hVs hcov ha hb,
    fun N X hX hfin => genus_finite hX hfin,
    fun N X hX hc => genus_connected hX hc,
    sphere_facts⟩
