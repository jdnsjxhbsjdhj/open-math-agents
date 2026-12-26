import OMAStatements.S_mo_506974

open OMA.S_mo_506974

private lemma part1
    (V : ℤ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (Sq1 : ∀ k, V k →ₗ[ZMod 2] V (k + 1))
    (Sq2 : ∀ k, V k →ₗ[ZMod 2] V (k + 2))
    (heven : ∀ k : ℤ, ¬ Even k → Subsingleton (V k))
    (hadem : ∀ k (x : V k), Sq2 (k + 2) (Sq2 k x) =
      cast (by congr 1; ring) (Sq1 (k + 1 + 2) (Sq2 (k + 1) (Sq1 k x))))
    (k : ℤ) (x : V k) : Sq2 (k + 2) (Sq2 k x) = 0 := by
  have hsq1_zero : Sq1 k x = 0 := by
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rcases hk with ⟨m, rfl⟩
        rintro ⟨n, hn⟩
        omega
      have : Subsingleton (V (k + 1)) := heven (k + 1) hk1
      exact Subsingleton.elim _ _
    · have : Subsingleton (V k) := heven k hk
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, map_zero]
  rw [hadem k x, hsq1_zero, map_zero, map_zero]
  have hcast0 : ∀ (a b : ℤ) (h : a = b),
      cast (congrArg V h) (0 : V a) = (0 : V b) := by
    rintro a _ rfl
    rfl
  exact hcast0 _ _ (by ring)

private lemma exists_sub_compl {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {P Q : Submodule K W} (hPQ : P ≤ Q) :
    ∃ R : Submodule K W, R ≤ Q ∧ P ⊔ R = Q ∧ Disjoint P R := by
  let P' : Submodule K Q := P.comap Q.subtype
  obtain ⟨R', hR'⟩ := Submodule.exists_isCompl P'
  refine ⟨R'.map Q.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · apply le_antisymm
    · exact sup_le hPQ (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    · intro x hx
      have hmem : (⟨x, hx⟩ : Q) ∈ P' ⊔ R' := by
        rw [hR'.sup_eq_top]
        trivial
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨p, hp, r, hr, hpr⟩
      rw [Submodule.mem_sup]
      refine ⟨p.1, hp, r.1, ⟨r, hr, rfl⟩, ?_⟩
      exact congrArg Subtype.val hpr
  · rw [Submodule.disjoint_def]
    intro x hxP hxR
    rcases hxR with ⟨r, hr, rfl⟩
    have hrP : r ∈ P' := hxP
    have hr0 : r ∈ P' ⊓ R' := ⟨hrP, hr⟩
    rw [hR'.inf_eq_bot, Submodule.mem_bot] at hr0
    exact congrArg Subtype.val hr0

private lemma sum_eq_zero_of_disjoint {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {N : ℕ} {grad : ℕ → Submodule K W}
    (hdisj : ∀ k, Disjoint (grad k) (⨆ (j : ℕ) (_ : j ≠ k), grad j))
    (w : Fin N → W) (hw : ∀ m : Fin N, w m ∈ grad m.1)
    (hsum : ∑ m : Fin N, w m = 0) :
    ∀ m : Fin N, w m = 0 := by
  intro m
  have hrest : ∑ j ∈ Finset.univ.erase m, w j ∈ ⨆ (j : ℕ) (_ : j ≠ m.1), grad j := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hne : j.1 ≠ m.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    exact Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem hne (hw j))
  have hadd : w m + ∑ j ∈ Finset.univ.erase m, w j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    exact hsum
  have hneg : w m = -(∑ j ∈ Finset.univ.erase m, w j) := eq_neg_of_add_eq_zero_left hadd
  have hmem2 : w m ∈ ⨆ (j : ℕ) (_ : j ≠ m.1), grad j := by
    rw [hneg]
    exact Submodule.neg_mem _ hrest
  exact (Submodule.disjoint_def.mp (hdisj m.1)) (w m) (hw m) hmem2

private lemma exists_family_compl {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (P Q : ℕ → Submodule K W) (hPQ : ∀ k, P k ≤ Q k) :
    ∃ R : ℕ → Submodule K W,
      (∀ k, R k ≤ Q k) ∧ (∀ k, P k ⊔ R k = Q k) ∧ (∀ k, Disjoint (P k) (R k)) := by
  choose R h1 h2 h3 using fun k => exists_sub_compl (hPQ k)
  exact ⟨R, h1, h2, h3⟩

private lemma part2
    (K W : Type) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (N : ℕ) (grad : ℕ → Submodule K W) (D : W →ₗ[K] W)
    (hG : IsBoundedGrading N grad)
    (hD : IsDegOneSquareZero grad D) :
    ∃ (ιA ιC : Type) (_ : Fintype ιA) (_ : Fintype ιC)
      (degA : ιA → ℕ) (degC : ιC → ℕ)
      (a : ιA → W) (c : ιC → W),
      (∀ i, a i ∈ grad (degA i)) ∧
      (∀ j, c j ∈ grad (degC j)) ∧
      (∀ i, D (D (a i)) = 0) ∧
      (∀ j, D (c j) = 0) ∧
      Nonempty (Module.Basis ((ιA ⊕ ιA) ⊕ ιC) K W) ∧
      LinearIndependent K (Sum.elim (Sum.elim a (fun i => D (a i))) c) ∧
      Submodule.span K (Set.range (Sum.elim (Sum.elim a (fun i => D (a i))) c)) = ⊤ := by
  classical
  let B : ℕ → Submodule K W := fun k =>
    match k with
    | 0 => ⊥
    | m + 1 => (grad m).map D
  let Z : ℕ → Submodule K W := fun k => grad k ⊓ LinearMap.ker D
  have hBZ : ∀ k, B k ≤ Z k := by
    intro k
    cases k with
    | zero => exact bot_le
    | succ m =>
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hD.maps_deg m x hx, hD.sq_zero x⟩
  have hZG : ∀ k, Z k ≤ grad k := fun _ => inf_le_left
  obtain ⟨A, hA_le, hA_sup, hA_disj⟩ := exists_family_compl Z grad hZG
  obtain ⟨C, hC_le, hC_sup, hC_disj⟩ := exists_family_compl B Z hBZ
  have hD_inj_A : ∀ k x, x ∈ A k → D x = 0 → x = 0 := by
    intro k x hxA hDx
    have hxZ : x ∈ Z k := ⟨hA_le k hxA, hDx⟩
    exact (Submodule.disjoint_def.mp (hA_disj k)) x hxZ hxA
  have hB_eq_mapA : ∀ m, B (m + 1) = (A m).map D := by
    intro m
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v ∈ Z m ⊔ A m := by
        rw [hA_sup m]
        exact hv
      rw [Submodule.mem_sup] at hv'
      rcases hv' with ⟨z, hz, a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      rw [map_add, hz.2, zero_add]
    · exact Submodule.map_mono (hA_le m)
  have hA_top_bot : ∀ k, k + 1 ≥ N → A k = ⊥ := by
    intro k hk
    have hgrad_le : grad k ≤ Z k := by
      intro x hx
      refine ⟨hx, ?_⟩
      have hDx : D x ∈ grad (k + 1) := hD.maps_deg k x hx
      rw [hG.vanish (k + 1) hk, Submodule.mem_bot] at hDx
      exact hDx
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.disjoint_def.mp (hA_disj k)) x (hgrad_le (hA_le k hx)) hx
  let dA : Fin N → ℕ := fun k => Module.finrank K (A k.1)
  let dC : Fin N → ℕ := fun k => Module.finrank K (C k.1)
  let bA : ∀ k : Fin N, Module.Basis (Fin (dA k)) K (A k.1) :=
    fun k => Module.finBasis K (A k.1)
  let bC : ∀ k : Fin N, Module.Basis (Fin (dC k)) K (C k.1) :=
    fun k => Module.finBasis K (C k.1)
  let ιA := Σ k : Fin N, Fin (dA k)
  let ιC := Σ k : Fin N, Fin (dC k)
  let a : ιA → W := fun i => (bA i.1 i.2 : W)
  let c : ιC → W := fun j => (bC j.1 j.2 : W)
  let v : (ιA ⊕ ιA) ⊕ ιC → W := Sum.elim (Sum.elim a (fun i => D (a i))) c
  have ha_memA : ∀ i : ιA, a i ∈ A i.1.1 := fun i => (bA i.1 i.2).2
  have hc_memC : ∀ j : ιC, c j ∈ C j.1.1 := fun j => (bC j.1 j.2).2
  have hlt_of_iA : ∀ i : ιA, i.1.1 + 1 < N := by
    intro i
    by_contra hge
    have hge' : i.1.1 + 1 ≥ N := Nat.le_of_not_lt hge
    have hbot : A i.1.1 = ⊥ := hA_top_bot i.1.1 hge'
    have hdim : dA i.1 = 0 := by
      change Module.finrank K (A i.1.1) = 0
      rw [hbot]
      exact finrank_bot K W
    exact Fin.elim0 (hdim ▸ i.2)
  have hspan_v : Submodule.span K (Set.range v) = ⊤ := by
    set S := Submodule.span K (Set.range v)
    have hA_sub : ∀ k : Fin N, A k.1 ≤ S := by
      intro k x hx
      have hrepr : ∑ r : Fin (dA k), ((bA k).repr ⟨x, hx⟩ r) • bA k r = ⟨x, hx⟩ :=
        (bA k).sum_repr ⟨x, hx⟩
      have hval : x = ∑ r : Fin (dA k), ((bA k).repr ⟨x, hx⟩ r) • a ⟨k, r⟩ := by
        have hc := congrArg Subtype.val hrepr.symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, a] using hc
      rw [hval]
      refine Submodule.sum_mem S fun r _ => Submodule.smul_mem S _ ?_
      exact Submodule.subset_span ⟨Sum.inl (Sum.inl ⟨k, r⟩), rfl⟩
    have hC_sub : ∀ k : Fin N, C k.1 ≤ S := by
      intro k x hx
      have hrepr : ∑ r : Fin (dC k), ((bC k).repr ⟨x, hx⟩ r) • bC k r = ⟨x, hx⟩ :=
        (bC k).sum_repr ⟨x, hx⟩
      have hval : x = ∑ r : Fin (dC k), ((bC k).repr ⟨x, hx⟩ r) • c ⟨k, r⟩ := by
        have hc := congrArg Subtype.val hrepr.symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, c] using hc
      rw [hval]
      refine Submodule.sum_mem S fun r _ => Submodule.smul_mem S _ ?_
      exact Submodule.subset_span ⟨Sum.inr ⟨k, r⟩, rfl⟩
    have hB_sub : ∀ k : Fin N, B k.1 ≤ S := by
      intro k
      cases hk : k.1 with
      | zero => exact bot_le
      | succ m =>
        rw [hB_eq_mapA m]
        rintro _ ⟨x, hx, rfl⟩
        have hm : m < N := by omega
        let km : Fin N := ⟨m, hm⟩
        have hrepr : ∑ r : Fin (dA km), ((bA km).repr ⟨x, hx⟩ r) • bA km r = ⟨x, hx⟩ :=
          (bA km).sum_repr ⟨x, hx⟩
        have hval : x = ∑ r : Fin (dA km), ((bA km).repr ⟨x, hx⟩ r) • a ⟨km, r⟩ := by
          have hc := congrArg Subtype.val hrepr.symm
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, a] using hc
        rw [hval, map_sum]
        refine Submodule.sum_mem S fun r _ => ?_
        rw [map_smul]
        refine Submodule.smul_mem S _ ?_
        exact Submodule.subset_span ⟨Sum.inl (Sum.inr ⟨km, r⟩), rfl⟩
    rw [eq_top_iff, ← hG.span_top, iSup_le_iff]
    intro k
    by_cases hk : k < N
    · let kf : Fin N := ⟨k, hk⟩
      rw [← hA_sup k, ← hC_sup k]
      exact sup_le (sup_le (hB_sub kf) (hC_sub kf)) (hA_sub kf)
    · rw [hG.vanish k (Nat.le_of_not_lt hk)]
      exact bot_le
  have hli_v : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let termA : Fin N → W := fun m =>
      ∑ r : Fin (dA m), g (Sum.inl (Sum.inl ⟨m, r⟩)) • a ⟨m, r⟩
    let termC : Fin N → W := fun m =>
      ∑ r : Fin (dC m), g (Sum.inr ⟨m, r⟩) • c ⟨m, r⟩
    let fB : Fin N → W := fun k =>
      ∑ r : Fin (dA k), g (Sum.inl (Sum.inr ⟨k, r⟩)) • D (a ⟨k, r⟩)
    let termB : Fin N → W := fun m =>
      if h : 0 < m.1 then fB ⟨m.1 - 1, by omega⟩ else 0
    have htermA_mem : ∀ m, termA m ∈ A m.1 := fun m =>
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (ha_memA ⟨m, r⟩)
    have htermC_mem : ∀ m, termC m ∈ C m.1 := fun m =>
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hc_memC ⟨m, r⟩)
    have htermB_mem : ∀ m, termB m ∈ B m.1 := by
      intro m
      simp only [termB]
      split_ifs with h
      · have hB_eq : B m.1 = (grad (m.1 - 1)).map D := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
          rw [hk]
          simp [B]
        rw [hB_eq]
        refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
        exact ⟨a ⟨⟨m.1 - 1, by omega⟩, r⟩, hA_le _ (ha_memA ⟨⟨m.1 - 1, by omega⟩, r⟩), rfl⟩
      · exact Submodule.zero_mem _
    have hsumA : ∑ m : Fin N, termA m = ∑ i : ιA, g (Sum.inl (Sum.inl i)) • a i := by
      simpa [termA] using (Fintype.sum_sigma (fun i : ιA => g (Sum.inl (Sum.inl i)) • a i)).symm
    have hsumC : ∑ m : Fin N, termC m = ∑ j : ιC, g (Sum.inr j) • c j := by
      simpa [termC] using (Fintype.sum_sigma (fun j : ιC => g (Sum.inr j) • c j)).symm
    have hsumB : ∑ m : Fin N, termB m = ∑ i : ιA, g (Sum.inl (Sum.inr i)) • D (a i) := by
      rw [Fintype.sum_sigma]
      change ∑ m : Fin N, termB m = ∑ k : Fin N, fB k
      cases N with
      | zero => simp
      | succ M =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hzero0 : termB 0 = 0 := by simp [termB]
        have hlast0 : fB (Fin.last M) = 0 := by
          have hbot : A M = ⊥ := hA_top_bot M (le_refl (M + 1))
          have hdim : dA (Fin.last M) = 0 := by
            change Module.finrank K (A M) = 0
            rw [hbot]; exact finrank_bot K W
          simp only [fB]
          apply Finset.sum_eq_zero
          intro r _
          exact Fin.elim0 (hdim ▸ r)
        rw [hzero0, zero_add, hlast0, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [termB, Fin.val_succ, Nat.succ_pos, ↓reduceDIte]
        exact congrArg fB (Fin.ext (by simp))
    have htotal : ∑ m : Fin N, (termB m + termC m + termA m) = 0 := by
      simp only [Finset.sum_add_distrib, hsumA, hsumB, hsumC]
      have hsplit :
          (∑ x : (ιA ⊕ ιA) ⊕ ιC, g x • v x) =
            (∑ i : ιA, g (Sum.inl (Sum.inl i)) • a i) +
            (∑ i : ιA, g (Sum.inl (Sum.inr i)) • D (a i)) +
            (∑ j : ιC, g (Sum.inr j) • c j) := by
        simp [v, Fintype.sum_sum_type]
      rw [← hg, hsplit]
      abel
    have hdeg_zero : ∀ m : Fin N, termB m + termC m + termA m = 0 := by
      apply sum_eq_zero_of_disjoint hG.disjoint_rest _ _ htotal
      intro m
      exact Submodule.add_mem _
        (Submodule.add_mem _ (hZG m.1 (hBZ m.1 (htermB_mem m))) (hZG m.1 (hC_le m.1 (htermC_mem m))))
        (hA_le m.1 (htermA_mem m))
    have hparts_zero : ∀ m : Fin N, termB m = 0 ∧ termC m = 0 ∧ termA m = 0 := by
      intro m
      have hm := hdeg_zero m
      have hBC : termB m + termC m ∈ Z m.1 :=
        Submodule.add_mem _ (hBZ m.1 (htermB_mem m)) (hC_le m.1 (htermC_mem m))
      have hA0 : termA m = 0 := by
        have hneg : termA m = -(termB m + termC m) := eq_neg_of_add_eq_zero_right hm
        have hmemZ : termA m ∈ Z m.1 := by
          rw [hneg]; exact Submodule.neg_mem _ hBC
        exact (Submodule.disjoint_def.mp (hA_disj m.1)) _ hmemZ (htermA_mem m)
      rw [hA0, add_zero] at hm
      have hC0 : termC m = 0 := by
        have hneg : termC m = -(termB m) := eq_neg_of_add_eq_zero_right hm
        have hmemB : termC m ∈ B m.1 := by
          rw [hneg]; exact Submodule.neg_mem _ (htermB_mem m)
        exact (Submodule.disjoint_def.mp (hC_disj m.1)) _ hmemB (htermC_mem m)
      rw [hC0, add_zero] at hm
      exact ⟨hm, hC0, hA0⟩
    intro x
    rcases x with (i | i) | j
    · have hA0 : termA i.1 = 0 := (hparts_zero i.1).2.2
      have hsub : ∑ r : Fin (dA i.1),
          g (Sum.inl (Sum.inl ⟨i.1, r⟩)) • bA i.1 r = 0 := by
        apply Subtype.ext
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
          termA, a] using hA0
      exact (Fintype.linearIndependent_iff.mp (bA i.1).linearIndependent)
        (fun r => g (Sum.inl (Sum.inl ⟨i.1, r⟩))) hsub i.2
    · have hlt : i.1.1 + 1 < N := hlt_of_iA i
      let m : Fin N := ⟨i.1.1 + 1, hlt⟩
      have hB0 : termB m = 0 := (hparts_zero m).1
      have hB0' : fB i.1 = 0 := by
        have hpos : 0 < m.1 := Nat.succ_pos i.1.1
        have hEq : termB m = fB ⟨m.1 - 1, by omega⟩ := dif_pos hpos
        rw [hEq] at hB0
        have hm_eq : (⟨m.1 - 1, by omega⟩ : Fin N) = i.1 := Fin.ext (by simp [m])
        rwa [hm_eq] at hB0
      have hDsum : D (∑ r : Fin (dA i.1),
          g (Sum.inl (Sum.inr ⟨i.1, r⟩)) • a ⟨i.1, r⟩) = 0 := by
        rw [map_sum]
        simpa only [map_smul] using hB0'
      have hsum_memA : (∑ r : Fin (dA i.1),
          g (Sum.inl (Sum.inr ⟨i.1, r⟩)) • a ⟨i.1, r⟩) ∈ A i.1.1 :=
        Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (ha_memA ⟨i.1, r⟩)
      have hsum0 : ∑ r : Fin (dA i.1),
          g (Sum.inl (Sum.inr ⟨i.1, r⟩)) • a ⟨i.1, r⟩ = 0 :=
        hD_inj_A i.1.1 _ hsum_memA hDsum
      have hsub : ∑ r : Fin (dA i.1),
          g (Sum.inl (Sum.inr ⟨i.1, r⟩)) • bA i.1 r = 0 := by
        apply Subtype.ext
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
          a] using hsum0
      exact (Fintype.linearIndependent_iff.mp (bA i.1).linearIndependent)
        (fun r => g (Sum.inl (Sum.inr ⟨i.1, r⟩))) hsub i.2
    · have hC0 : termC j.1 = 0 := (hparts_zero j.1).2.1
      have hsub : ∑ r : Fin (dC j.1),
          g (Sum.inr ⟨j.1, r⟩) • bC j.1 r = 0 := by
        apply Subtype.ext
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
          termC, c] using hC0
      exact (Fintype.linearIndependent_iff.mp (bC j.1).linearIndependent)
        (fun r => g (Sum.inr ⟨j.1, r⟩)) hsub j.2
  refine ⟨ιA, ιC, inferInstance, inferInstance,
    (fun i => i.1.1), (fun j => j.1.1), a, c, ?_, ?_, ?_, ?_, ?_, hli_v, hspan_v⟩
  · intro i
    exact hA_le i.1.1 (ha_memA i)
  · intro j
    exact hZG j.1.1 (hC_le j.1.1 (hc_memC j))
  · intro i
    exact hD.sq_zero (a i)
  · intro j
    exact (hC_le j.1.1 (hc_memC j)).2
  · exact ⟨Module.Basis.mk hli_v (le_of_eq hspan_v.symm)⟩

private lemma part3 :
    (∀ d : ℤ, 2 ≤ d → ∀ k : ℤ, ¬ connCover (shiftSupp (-d) suppX) k) ∧
    (∀ d : ℤ, 0 ≤ d → Even d →
      (∀ k : ℤ, connCover (shiftSupp (-d - 2) suppY) k ↔ (d = 0 ∧ k = 1))) ∧
    (∀ (ιA ιC : Type) (degA : ιA → ℤ) (degC : ιC → ℤ) (k : ℤ),
      nuXASupp degA degC k → -1 ≤ k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd k ⟨hk0, hX⟩
    rcases hX with h0 | h1 <;> omega
  · intro d hd heven k
    constructor
    · rintro ⟨hk0, hY⟩
      rcases heven with ⟨m, rfl⟩
      rcases hY with h0 | h3 <;> omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, Or.inr (by omega)⟩
  · intro ιA ιC degA degC k hk
    rcases hk with ⟨i, hk0, _⟩ | ⟨j, hk0, _⟩ | ⟨j, _, hH⟩
    · omega
    · omega
    · change k - (-1) = 0 at hH
      omega

theorem OMA.solution : type_of% @OMA.S_mo_506974.main :=
  ⟨part1, part2, part3⟩
