import OMAStatements.S_mo_475079

open OMA.S_mo_475079

theorem compl_sc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Finite ι] (W : ι → Submodule ℝ E)
    (hW : ∀ i, Module.finrank ℝ (W i) + 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace {x : E // ∀ i, x ∉ W i} := by
  set U : Set E := {x | ∀ i, x ∉ W i} with hU
  change SimplyConnectedSpace U
  have hUo : IsOpen U := by
    have : U = ⋂ i, ((W i : Set E))ᶜ := by ext; simp [hU]
    rw [this]
    exact isOpen_iInter_of_finite fun i => (W i).closed_of_finiteDimensional.isOpen_compl
  have generic : ∀ (N : Type) [Finite N] (a b : N → E), (∀ j, segment ℝ (a j) (b j) ⊆ U) →
      ∃ p : E, ∀ j, ∀ t ∈ segment ℝ (a j) (b j), segment ℝ p t ⊆ U := by
    intro N _ a b hab
    let V : ι × N → Submodule ℝ E := fun q => W q.1 ⊔ Submodule.span ℝ {a q.2, b q.2}
    have hV : ∀ q, V q ≠ ⊤ := by
      intro q h
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (W q.1)
        (Submodule.span ℝ {a q.2, b q.2})
      have h2 : Module.finrank ℝ (Submodule.span ℝ ({a q.2, b q.2} : Set E)) ≤ 2 := by
        classical
        have := finrank_span_finset_le_card (R := ℝ) ({a q.2, b q.2} : Finset E)
        rw [Finset.coe_pair] at this
        exact this.trans Finset.card_le_two
      have h3 : Module.finrank ℝ (V q) = Module.finrank ℝ E := by rw [h, finrank_top]
      have := hW q.1
      simp only [V] at h3
      omega
    have : ∃ p : E, ∀ q, p ∉ V q := by
      classical
      by_contra hc
      push Not at hc
      have hcov : (⋃ q, (V q : Set E)) = Set.univ := by
        refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 (hc p)
      obtain ⟨q, hq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
      exact hV q hq
    obtain ⟨p, hp⟩ := this
    refine ⟨p, fun j t ht z hz i hzi => ?_⟩
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
    have htV : t ∈ Submodule.span ℝ ({a j, b j} : Set E) := by
      obtain ⟨c, d, _, _, _, rfl⟩ := ht
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      rw [hu0, hv1, zero_smul, one_smul, zero_add] at hzi
      exact hab j ht i hzi
    · apply hp (i, j)
      have : p = u⁻¹ • ((u • p + v • t) - v • t) := by
        rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hu0, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (Submodule.mem_sup_left hzi)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ htV)))
  have hseg : ∀ z ∈ U, segment ℝ z z ⊆ U := by
    intro z hz
    rw [segment_same]
    simpa using hz
  have hne : U.Nonempty := by
    obtain ⟨p, hp⟩ := generic PEmpty (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
    -- a point avoiding all subspaces
    have : ∃ p : E, ∀ i, p ∉ W i := by
      classical
      by_contra hc
      push Not at hc
      have hcov : (⋃ i, (W i : Set E)) = Set.univ := by
        refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 (hc p)
      obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
      have h3 : Module.finrank ℝ (W i) = Module.finrank ℝ E := by rw [hi, finrank_top]
      have := hW i
      omega
    exact this
  have hpc : IsPathConnected U := by
    obtain ⟨x0, hx0⟩ := hne
    refine ⟨x0, hx0, fun {y} hy => ?_⟩
    let a : Bool → E := fun c => bif c then x0 else y
    obtain ⟨p, hp⟩ := generic Bool a a (fun c => hseg _ (by cases c <;> assumption))
    have h1 : segment ℝ p x0 ⊆ U := hp true x0 (left_mem_segment _ _ _)
    have h2 : segment ℝ p y ⊆ U := hp false y (left_mem_segment _ _ _)
    exact (JoinedIn.of_segment_subset h1).symm.trans (JoinedIn.of_segment_subset h2)
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hpc
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨this, fun x γ => ?_⟩
  let g : ℝ → E := fun t => (γ.extend t : E)
  have hgc : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  have hgU : ∀ t, g t ∈ U := fun t => (γ.extend t).2
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image hgc).exists_thickening_subset_open hUo
    (show g '' Set.Icc 0 1 ⊆ U by rintro _ ⟨t, _, rfl⟩; exact hgU t)
  have hball : ∀ t ∈ Set.Icc (0:ℝ) 1, Metric.ball (g t) δ ⊆ U := by
    intro t ht z hz
    exact hsub (Metric.mem_thickening_iff.2 ⟨g t, ⟨t, ht, rfl⟩, hz⟩)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) 1) hgc.continuousOn) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  set M : ℕ := N + 1 with hM
  have hM0 : (0:ℝ) < M := by positivity
  have hMη : 1 / (M:ℝ) < η := by simpa [hM] using hN
  let v : ℕ → E := fun j => g (j / M)
  let L : ℝ → E := fun t => v 0 + ∑ j ∈ Finset.range M,
    max 0 (min 1 ((M:ℝ) * t - j)) • (v (j+1) - v j)
  have hLc : Continuous L := by
    refine continuous_const.add (continuous_finset_sum _ fun j _ => ?_)
    exact (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))).smul continuous_const
  have hL : ∀ m < M, ∀ t : ℝ, (m:ℝ) ≤ M * t → (M:ℝ) * t ≤ m + 1 →
      L t = v m + ((M:ℝ) * t - m) • (v (m+1) - v m) := by
    intro m hm t h1 h2
    have hsum : ∑ j ∈ Finset.range M, max 0 (min 1 ((M:ℝ) * t - j)) • (v (j+1) - v j)
        = ∑ j ∈ Finset.range (m+1), max 0 (min 1 ((M:ℝ) * t - j)) • (v (j+1) - v j) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hm) fun j _ hj => ?_
      have hj' : m + 1 ≤ j := by simpa using hj
      have : (m:ℝ) + 1 ≤ j := by exact_mod_cast hj'
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), zero_smul]
    have hlow : ∑ j ∈ Finset.range m, max 0 (min 1 ((M:ℝ) * t - j)) • (v (j+1) - v j)
        = v m - v 0 := by
      rw [← Finset.sum_range_sub v m]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (j:ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
    simp only [L]
    rw [hsum, Finset.sum_range_succ, hlow, min_eq_right (by linarith),
      max_eq_right (by linarith)]
    abel
  have hsegm : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ m < M, (m:ℝ) ≤ M * t ∧ (M:ℝ) * t ≤ m + 1 := by
    intro t ht
    have h0 : 0 ≤ (M:ℝ) * t := mul_nonneg hM0.le ht.1
    refine ⟨min ⌊(M:ℝ) * t⌋₊ N, by omega, ?_, ?_⟩
    · exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le h0)
    · rcases le_total ⌊(M:ℝ) * t⌋₊ N with h | h
      · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · rw [min_eq_right h]
        have : (M:ℝ) * t ≤ M := by nlinarith [ht.2]
        simpa [hM] using this
  have hnode : ∀ m ≤ M, ((m:ℝ) / M) ∈ Set.Icc (0:ℝ) 1 := by
    intro m hm
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hM0]
    exact_mod_cast hm
  have hclose : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ m : ℕ,
      (m:ℝ) ≤ M * t → (M:ℝ) * t ≤ m + 1 → s = m / M ∨ s = (m+1) / M →
      dist (g s) (g t) < δ := by
    intro s hs t ht m h1 h2 h
    refine huc s hs t ht (lt_of_le_of_lt ?_ hMη)
    have e1 : (m:ℝ) / M ≤ t := by rw [div_le_iff₀ hM0]; linarith
    have e2 : t ≤ (m+1) / M := by rw [le_div_iff₀ hM0]; linarith
    have e3 : ((m:ℝ)+1) / M = m / M + 1 / M := by ring
    rw [Real.dist_eq, abs_le]
    rcases h with rfl | rfl <;> constructor <;> linarith
  have hLmem : ∀ m < M, ∀ t : ℝ, (m:ℝ) ≤ M * t → (M:ℝ) * t ≤ m + 1 →
      L t ∈ segment ℝ (v m) (v (m+1)) := by
    intro m hm t h1 h2
    rw [segment_eq_image']
    exact ⟨(M:ℝ) * t - m, ⟨by linarith, by linarith⟩, (hL m hm t h1 h2).symm⟩
  have hcast : ∀ m : ℕ, v (m+1) = g (((m:ℝ)+1) / M) := by
    intro m; simp [v]
  have hvseg : ∀ m < M, segment ℝ (v m) (v (m+1)) ⊆ U := by
    intro m hm
    have hmI := hnode m hm.le
    have ht1 : (m:ℝ) ≤ M * ((m:ℝ)/M) := by rw [mul_div_cancel₀ _ hM0.ne']
    have ht2 : (M:ℝ) * ((m:ℝ)/M) ≤ m + 1 := by rw [mul_div_cancel₀ _ hM0.ne']; linarith
    have hs : (((m:ℝ)+1) / M) ∈ Set.Icc (0:ℝ) 1 := by
      have := hnode (m+1) hm
      simpa using this
    have hd := hclose _ hs _ hmI m ht1 ht2 (Or.inr rfl)
    refine Set.Subset.trans ?_ (hball _ hmI)
    refine (convex_ball _ _).segment_subset (Metric.mem_ball_self hδ) ?_
    rw [hcast]
    exact hd
  have hstraight : ∀ t ∈ Set.Icc (0:ℝ) 1, segment ℝ (g t) (L t) ⊆ U := by
    intro t ht
    obtain ⟨m, hm, h1, h2⟩ := hsegm t ht
    refine Set.Subset.trans ?_ (hball t ht)
    refine (convex_ball _ _).segment_subset (Metric.mem_ball_self hδ) ?_
    refine (convex_ball (g t) δ).segment_subset ?_ ?_ (hLmem m hm t h1 h2)
    · exact hclose _ (hnode m hm.le) t ht m h1 h2 (Or.inl rfl)
    · rw [hcast]
      have hs : (((m:ℝ)+1) / M) ∈ Set.Icc (0:ℝ) 1 := by
        have := hnode (m+1) hm
        simpa using this
      exact hclose _ hs t ht m h1 h2 (Or.inr rfl)
  have hg0 : g 0 = (x:E) := by simp [g]
  have hg1 : g 1 = (x:E) := by simp [g]
  have hv0 : v 0 = (x:E) := by simp [v, hg0]
  have hvM : v M = (x:E) := by simp [v, div_self hM0.ne', hg1]
  have hL0 : L 0 = (x:E) := by
    have := hL 0 (by omega) 0 (by simp) (by simp)
    simpa [hv0] using this
  have hL1 : L 1 = (x:E) := by
    have := hL N (by omega) 1 (by simp [hM]) (by simp [hM])
    rw [this, ← hvM]
    simp [hM]
  have hLU : ∀ t ∈ Set.Icc (0:ℝ) 1, L t ∈ U := fun t ht =>
    hstraight t ht (right_mem_segment _ _ _)
  let lam : Path x x :=
    { toFun := fun t => ⟨L t, hLU t t.2⟩
      continuous_toFun := (hLc.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hL0)
      target' := Subtype.ext (by simpa using hL1) }
  have hγg : ∀ t : unitInterval, (γ t : E) = g t := by
    intro t; simp [g, Path.extend_extends']
  have H1 : γ.Homotopic lam := by
    have hmem : ∀ q : unitInterval × unitInterval,
        (1 - (q.1:ℝ)) • g q.2 + (q.1:ℝ) • L q.2 ∈ U := by
      intro q
      exact hstraight _ q.2.2 ⟨1 - (q.1:ℝ), q.1, sub_nonneg.2 q.1.2.2, q.1.2.1, by ring, rfl⟩
    refine ⟨{ toFun := fun q => ⟨_, hmem q⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hgc.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
        (hLc.comp (continuous_subtype_val.comp continuous_snd)))
    · intro t
      apply Subtype.ext
      simp [hγg]
    · intro t
      apply Subtype.ext
      simp [lam]
    · intro s t ht
      apply Subtype.ext
      rcases ht with rfl | ht
      · simp [hg0, hL0, ← add_smul]
      · rw [Set.mem_singleton_iff] at ht
        subst ht
        simp [hg1, hL1, ← add_smul]
  have H2 : lam.Homotopic (Path.refl x) := by
    obtain ⟨p, hp⟩ := generic (Fin M) (fun m => v m) (fun m => v (m+1))
      (fun m => hvseg m m.2)
    let S : Set E := ⋃ t ∈ Set.Icc (0:ℝ) 1, segment ℝ p (L t)
    have hSU : S ⊆ U := by
      refine Set.iUnion₂_subset fun t ht => ?_
      obtain ⟨m, hm, h1, h2⟩ := hsegm t ht
      exact hp ⟨m, hm⟩ _ (hLmem m hm t h1 h2)
    have hLS : ∀ t ∈ Set.Icc (0:ℝ) 1, L t ∈ S := fun t ht =>
      Set.mem_biUnion ht (right_mem_segment _ _ _)
    have h0I : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hstar : StarConvex ℝ p S := by
      refine starConvex_iff_segment_subset.2 fun y hy => ?_
      obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.1 hy
      refine Set.Subset.trans ?_ (Set.subset_biUnion_of_mem (u := fun t => segment ℝ p (L t)) ht)
      exact (convex_segment p (L t)).segment_subset (left_mem_segment _ _ _) hy
    have hSne : S.Nonempty := ⟨_, hLS 0 h0I⟩
    have : ContractibleSpace S := hstar.contractibleSpace hSne
    have hxS : (x:E) ∈ S := hL0 ▸ hLS 0 h0I
    let xs : S := ⟨x, hxS⟩
    let lamS : Path xs xs :=
      { toFun := fun t => ⟨L t, hLS t t.2⟩
        continuous_toFun := (hLc.comp continuous_subtype_val).subtype_mk _
        source' := Subtype.ext (by simpa using hL0)
        target' := Subtype.ext (by simpa using hL1) }
    have h := SimplyConnectedSpace.paths_homotopic lamS (Path.refl xs)
    let incl : C(S, U) := ⟨Set.inclusion hSU, continuous_inclusion hSU⟩
    have := h.map incl
    exact this
  exact H1.trans H2

theorem OMA.solution : type_of% @OMA.S_mo_475079.main := by
  have A : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ι : Type) [Finite ι]
      (W : ι → Submodule ℝ E), (∀ i, Module.finrank ℝ (W i) + 3 ≤ Module.finrank ℝ E) →
      SimplyConnectedSpace {x : E // ∀ i, x ∉ W i} := fun E _ _ _ ι _ W h => compl_sc W h
  refine ⟨A, fun r k hk => ?_⟩
  let J := {p : Fin r × Fin r // p.1 < p.2}
  let φ : J → (Fin r → Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := fun p =>
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin k → ℝ) p.1.1 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin k → ℝ) p.1.2
  have hsurj : ∀ p : J, Function.Surjective (φ p) := by
    intro p y
    refine ⟨Function.update 0 p.1.1 y, ?_⟩
    have hne : p.1.2 ≠ p.1.1 := ne_of_gt p.2
    simp [φ, Function.update_of_ne hne]
  have hdim : ∀ p : J, Module.finrank ℝ (LinearMap.ker (φ p)) + 3 ≤
      Module.finrank ℝ (Fin r → Fin k → ℝ) := by
    intro p
    have h1 := LinearMap.finrank_range_add_finrank_ker (φ p)
    rw [LinearMap.range_eq_top.2 (hsurj p), finrank_top, Module.finrank_fin_fun] at h1
    omega
  have key := A (Fin r → Fin k → ℝ) J (fun p => LinearMap.ker (φ p)) hdim
  have hiff : ∀ x : Fin r → Fin k → ℝ, (∀ p : J, x ∉ LinearMap.ker (φ p)) ↔ Function.Injective x := by
    intro x
    constructor
    · intro h a b hab
      rcases lt_trichotomy a b with hl | he | hl
      · exact absurd (show x ∈ LinearMap.ker (φ ⟨(a, b), hl⟩) by simp [φ, hab]) (h _)
      · exact he
      · exact absurd (show x ∈ LinearMap.ker (φ ⟨(b, a), hl⟩) by simp [φ, hab]) (h _)
    · intro h p hp
      have : x p.1.1 = x p.1.2 := by
        have := LinearMap.mem_ker.1 hp
        simpa [φ, sub_eq_zero] using this
      exact (ne_of_lt p.2) (h this)
  let e := Homeomorph.subtype (Homeomorph.refl (Fin r → Fin k → ℝ)) hiff
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace
