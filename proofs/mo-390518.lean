import OMAStatements.S_mo_390518
import Mathlib

open OMA.S_mo_390518

private lemma addCircle_coe_eq_coe_iff (a b : ℝ) :
    ((a : ℝ) : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, a - b = n := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    linarith

private lemma two_nsmul_eq_zero_iff (a : ℝ) :
    (2 : ℕ) • ((a : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, 2 * a = n := by
  have h : (2 : ℕ) • ((a : ℝ) : AddCircle (1 : ℝ)) = ((2 * a : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h, ← QuotientAddGroup.mk_zero, addCircle_coe_eq_coe_iff]
  simp only [sub_zero]

private lemma const_of_cont_int_range {d : unitInterval → ℝ} (hd : Continuous d)
    (hint : ∀ t : unitInterval, ∃ n : ℤ, d t = n) (t₁ t₂ : unitInterval) :
    d t₁ = d t₂ := by
  let U : Set unitInterval := d ⁻¹' Metric.ball (d t₁) (1 / 2)
  let V : Set unitInterval := d ⁻¹' (Metric.closedBall (d t₁) (1 / 2))ᶜ
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hd
  have hV_open : IsOpen V := Metric.isClosed_closedBall.isOpen_compl.preimage hd
  have hcov : Set.univ ⊆ U ∪ V := by
    intro t _
    rcases hint t₁ with ⟨n₁, hn₁⟩
    rcases hint t with ⟨n, hn⟩
    by_cases heq : n = n₁
    · left; change dist (d t) (d t₁) < 1 / 2; rw [hn, hn₁, heq, dist_self]; norm_num
    · right; change ¬ (dist (d t) (d t₁) ≤ 1 / 2)
      rw [hn, hn₁, Real.dist_eq]
      have hge : (1 : ℤ) ≤ |n - n₁| := Int.one_le_abs (sub_ne_zero.mpr heq)
      have hge' : (1 : ℝ) ≤ |((n : ℝ) - (n₁ : ℝ))| := by
        have : ((1 : ℤ) : ℝ) ≤ ((|n - n₁| : ℤ) : ℝ) := by exact_mod_cast hge
        simpa [Int.cast_abs, Int.cast_sub] using this
      linarith
  have hdisj : ¬ (Set.univ ∩ (U ∩ V)).Nonempty := by
    rintro ⟨t, _, h1, h2⟩
    exact h2 (Metric.ball_subset_closedBall h1)
  have ht1U : (Set.univ ∩ U).Nonempty :=
    ⟨t₁, trivial, by change dist (d t₁) (d t₁) < 1 / 2; rw [dist_self]; norm_num⟩
  have hsub : Set.univ ⊆ U := by
    by_contra hnot
    have ht2V : (Set.univ ∩ V).Nonempty := by
      rcases Set.not_subset.mp hnot with ⟨t, ht, htU⟩
      exact ⟨t, ht, (hcov ht).resolve_left htU⟩
    exact hdisj (isPreconnected_univ U V hU_open hV_open hcov ht1U ht2V)
  have ht2U : dist (d t₂) (d t₁) < 1 / 2 := hsub (Set.mem_univ t₂)
  rcases hint t₁ with ⟨n₁, hn₁⟩
  rcases hint t₂ with ⟨n₂, hn₂⟩
  rw [hn₁, hn₂, Real.dist_eq] at ht2U
  have hlt : ((|n₂ - n₁| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_sub, Int.cast_one]; linarith
  have hlt' : |n₂ - n₁| < 1 := by exact_mod_cast hlt
  have heq : n₂ = n₁ := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt')
  rw [hn₁, hn₂, heq]

private lemma pathComponent_strictFiber_contractible :
    let f : C(PUnit.{1}, AddCircle (1 : ℝ)) := ContinuousMap.const PUnit 0
    let g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun y => (2 : ℕ) • y, continuous_nsmul 2⟩
    ContractibleSpace (pathComponent (⟨f, rfl⟩ : StrictFiber f g)) := by
  intro f g
  let x0 : StrictFiber f g := ⟨f, rfl⟩
  have hsub : Subsingleton (pathComponent x0) := by
    refine ⟨fun a b => ?_⟩
    have huniq : ∀ z : pathComponent x0, z.1 = x0 := by
      rintro ⟨z, hz⟩
      have hjoin : Joined x0 z := hz
      rcases hjoin with ⟨γ⟩
      let c : C(unitInterval, AddCircle (1 : ℝ)) :=
        ⟨fun t => (γ t).1 PUnit.unit,
          (continuous_eval.comp (continuous_id.prodMk continuous_const)).comp
            (continuous_subtype_val.comp γ.continuous)⟩
      have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
        AddCircle.isCoveringMap_coe (1 : ℝ)
      let L : C(unitInterval, ℝ) :=
        hcov.liftPath c 0 (by
          change (γ 0).1 PUnit.unit = ((0 : ℝ) : AddCircle (1 : ℝ))
          rw [γ.source]; rfl)
      have hL_lifts : ∀ t : unitInterval, ((L t : ℝ) : AddCircle (1 : ℝ)) = c t := fun t =>
        congrFun (hcov.liftPath_lifts c 0 _) t
      have hL_int : ∀ t : unitInterval, ∃ n : ℤ, 2 * L t = n := by
        intro t
        apply (two_nsmul_eq_zero_iff (L t)).mp
        rw [hL_lifts t]
        have ht := congrArg (fun k : C(PUnit.{1}, AddCircle (1 : ℝ)) => k PUnit.unit) (γ t).2
        simpa [c, g, f] using ht
      have hL_zero : L 0 = 0 := hcov.liftPath_zero c 0 _
      have hd_eq : 2 * L 1 = 2 * L 0 :=
        const_of_cont_int_range (continuous_const.mul L.continuous) hL_int 1 0
      have hL1 : L 1 = 0 := by linarith
      apply Subtype.ext
      apply ContinuousMap.ext
      rintro ⟨⟩
      have h1 := hL_lifts 1
      rw [hL1, QuotientAddGroup.mk_zero] at h1
      change z.1 PUnit.unit = 0
      have hγ1 : (γ 1).1 PUnit.unit = z.1 PUnit.unit := by rw [γ.target]
      rw [← hγ1]
      exact h1.symm
    exact Subtype.ext ((huniq a).trans (huniq b).symm)
  letI : Unique (pathComponent x0) := ⟨⟨⟨x0, Joined.refl x0⟩⟩, fun a => hsub.elim a _⟩
  infer_instance

private lemma pathComponent_homotopyFiber_contractible :
    let f : C(PUnit.{1}, AddCircle (1 : ℝ)) := ContinuousMap.const PUnit 0
    let g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun y => (2 : ℕ) • y, continuous_nsmul 2⟩
    ContractibleSpace (pathComponent (homotopyFiberBase f g)) := by
  intro f g
  let x0 : HomotopyFiber f g := homotopyFiberBase f g
  let hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let H : C(unitInterval × HomotopyFiber f g, AddCircle (1 : ℝ)) :=
    ⟨fun tp => tp.2.1.2 (unitInterval.symm tp.1) PUnit.unit, by
      have h1 : Continuous (fun tp : unitInterval × HomotopyFiber f g =>
          (tp.2.1.2, unitInterval.symm tp.1)) :=
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (unitInterval.continuous_symm.comp continuous_fst)
      have h2 : Continuous (fun tp : unitInterval × HomotopyFiber f g =>
          tp.2.1.2 (unitInterval.symm tp.1)) :=
        continuous_eval.comp h1
      exact (continuous_eval.comp (continuous_id.prodMk continuous_const)).comp h2⟩
  have H0 : ∀ p : HomotopyFiber f g, H (0, p) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    intro p
    change p.1.2 (unitInterval.symm 0) PUnit.unit = 0
    rw [unitInterval.symm_zero, p.2.2]
    show (2 : ℕ) • (0 : AddCircle (1 : ℝ)) = 0
    simp
  let A : C(unitInterval × HomotopyFiber f g, ℝ) :=
    hcov.liftHomotopy H (ContinuousMap.const _ 0) H0
  have hA_lifts : ∀ t p, ((A (t, p) : ℝ) : AddCircle (1 : ℝ)) =
      p.1.2 (unitInterval.symm t) PUnit.unit := fun t p =>
    congrFun (hcov.liftHomotopy_lifts H (ContinuousMap.const _ 0) H0) (t, p)
  have hA_zero : ∀ p, A (0, p) = 0 := fun p =>
    hcov.liftHomotopy_zero H (ContinuousMap.const _ 0) H0 p
  have hA_match : ∀ p : HomotopyFiber f g, p ∈ pathComponent x0 →
      ((A (1, p) / 2 : ℝ) : AddCircle (1 : ℝ)) = p.1.1 PUnit.unit := by
    intro p hp
    rcases hp with ⟨γ⟩
    let cY : C(unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun u => (γ u).1.1 PUnit.unit,
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).comp
          (continuous_fst.comp (continuous_subtype_val.comp γ.continuous))⟩
    let LY : C(unitInterval, ℝ) :=
      hcov.liftPath cY 0 (by
        change (γ 0).1.1 PUnit.unit = ((0 : ℝ) : AddCircle (1 : ℝ))
        rw [γ.source]; rfl)
    have hLY_lifts : ∀ u, ((LY u : ℝ) : AddCircle (1 : ℝ)) = (γ u).1.1 PUnit.unit := fun u =>
      congrFun (hcov.liftPath_lifts cY 0 _) u
    have hLY_zero : LY 0 = 0 := hcov.liftPath_zero cY 0 _
    let d : unitInterval → ℝ := fun u => A (1, γ u) - 2 * LY u
    have hd_cont : Continuous d :=
      (A.continuous.comp (continuous_const.prodMk γ.continuous)).sub
        (continuous_const.mul LY.continuous)
    have hd_int : ∀ u : unitInterval, ∃ n : ℤ, d u = n := by
      intro u
      apply (addCircle_coe_eq_coe_iff (A (1, γ u)) (2 * LY u)).mp
      rw [hA_lifts 1 (γ u), unitInterval.symm_one, (γ u).2.1]
      have h2 : ((2 * LY u : ℝ) : AddCircle (1 : ℝ)) = (2 : ℕ) • ((LY u : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [h2, hLY_lifts u]
      rfl
    have hd_eq : d 1 = d 0 := const_of_cont_int_range hd_cont hd_int 1 0
    have hA_x0 : A (1, x0) = 0 := by
      have hconst := hcov.liftPath_const (x := (0 : AddCircle (1 : ℝ))) (e := (0 : ℝ)) rfl
      have h1 : (fun t : unitInterval => A (t, x0)) =
          hcov.liftPath (ContinuousMap.const unitInterval (0 : AddCircle (1 : ℝ))) 0 rfl := by
        apply (hcov.eq_liftPath_iff (γ := ContinuousMap.const unitInterval (0 : AddCircle (1 : ℝ)))
          (e := 0) (γ_0 := rfl)).mpr
        refine ⟨A.continuous.comp (continuous_id.prodMk continuous_const), ?_, hA_zero x0⟩
        funext t
        change ((A (t, x0) : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [hA_lifts t x0]
        show (2 : ℕ) • (0 : AddCircle (1 : ℝ)) = 0
        simp
      have := congrFun (h1.trans (congrArg DFunLike.coe hconst)) 1
      exact this
    have hd0 : d 0 = 0 := by
      simp only [d, γ.source, hA_x0, hLY_zero, mul_zero, sub_self]
    have hA1 : A (1, p) = 2 * LY 1 := by
      have := hd_eq.trans hd0
      simp only [d, γ.target] at this
      linarith
    rw [hA1, show 2 * LY 1 / 2 = LY 1 by ring, hLY_lifts 1, γ.target]
  let Φraw : unitInterval × HomotopyFiber f g → HomotopyFiber f g := fun up =>
    let u := (unitInterval.symm up.1 : ℝ)
    let p := up.2
    ⟨(ContinuousMap.const PUnit ((u * (A (1, p) / 2) : ℝ) : AddCircle (1 : ℝ)),
      ⟨fun t => ContinuousMap.const PUnit ((u * A (unitInterval.symm t, p) : ℝ) : AddCircle (1 : ℝ)),
        ContinuousMap.continuous_of_continuous_uncurry _ <|
          QuotientAddGroup.continuous_mk.comp <|
            continuous_const.mul (A.continuous.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_const))⟩),
      by
        apply ContinuousMap.ext; rintro ⟨⟩
        change ((u * A (unitInterval.symm 0, p) : ℝ) : AddCircle (1 : ℝ)) =
          (2 : ℕ) • ((u * (A (1, p) / 2) : ℝ) : AddCircle (1 : ℝ))
        rw [unitInterval.symm_zero, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
        congr 1; ring,
      by
        apply ContinuousMap.ext; rintro ⟨⟩
        show ((u * A (unitInterval.symm 1, p) : ℝ) : AddCircle (1 : ℝ)) = (g.comp f) PUnit.unit
        rw [unitInterval.symm_one, hA_zero p, mul_zero, QuotientAddGroup.mk_zero]
        show (0 : AddCircle (1 : ℝ)) = (2 : ℕ) • (0 : AddCircle (1 : ℝ))
        simp⟩
  have hΦ_cont : Continuous Φraw := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hc : Continuous (fun q : (unitInterval × HomotopyFiber f g) × PUnit.{1} =>
          (unitInterval.symm q.1.1 : ℝ) * (A (1, q.1.2) / 2)) :=
        (continuous_subtype_val.comp (unitInterval.continuous_symm.comp
          (continuous_fst.comp continuous_fst))).mul
          ((A.continuous.comp (continuous_const.prodMk
            (continuous_snd.comp continuous_fst))).div_const 2)
      exact QuotientAddGroup.continuous_mk.comp hc
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hc : Continuous (fun q : ((unitInterval × HomotopyFiber f g) × unitInterval) × PUnit.{1} =>
          (unitInterval.symm q.1.1.1 : ℝ) * A (unitInterval.symm q.1.2, q.1.1.2)) :=
        (continuous_subtype_val.comp (unitInterval.continuous_symm.comp
          (continuous_fst.comp (continuous_fst.comp continuous_fst)))).mul
          (A.continuous.comp ((unitInterval.continuous_symm.comp
            (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.comp (continuous_fst.comp continuous_fst))))
      exact QuotientAddGroup.continuous_mk.comp hc
  have hΦ_zero : ∀ p : HomotopyFiber f g, p ∈ pathComponent x0 → Φraw (0, p) = p := by
    intro p hp
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousMap.ext; rintro ⟨⟩
      change (((unitInterval.symm 0 : ℝ) * (A (1, p) / 2) : ℝ) : AddCircle (1 : ℝ)) = p.1.1 PUnit.unit
      rw [unitInterval.symm_zero, Set.Icc.coe_one, one_mul]
      exact hA_match p hp
    · apply ContinuousMap.ext; intro t; apply ContinuousMap.ext; rintro ⟨⟩
      change (((unitInterval.symm 0 : ℝ) * A (unitInterval.symm t, p) : ℝ) : AddCircle (1 : ℝ)) =
        p.1.2 t PUnit.unit
      rw [unitInterval.symm_zero, Set.Icc.coe_one, one_mul, hA_lifts (unitInterval.symm t) p,
        unitInterval.symm_symm]
  have hΦ_one : ∀ p : HomotopyFiber f g, Φraw (1, p) = x0 := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousMap.ext; rintro ⟨⟩
      change (((unitInterval.symm 1 : ℝ) * (A (1, p) / 2) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [unitInterval.symm_one, Set.Icc.coe_zero, zero_mul, QuotientAddGroup.mk_zero]
    · apply ContinuousMap.ext; intro t; apply ContinuousMap.ext; rintro ⟨⟩
      have hL : (((Φraw (1, p)).1.2 t) PUnit.unit) =
          (((unitInterval.symm 1 : ℝ) * A (unitInterval.symm t, p) : ℝ) : AddCircle (1 : ℝ)) := rfl
      rw [hL, unitInterval.symm_one, Set.Icc.coe_zero, zero_mul, QuotientAddGroup.mk_zero]
      show (0 : AddCircle (1 : ℝ)) = (2 : ℕ) • (0 : AddCircle (1 : ℝ))
      simp
  have hΦ_mem : ∀ u : unitInterval, ∀ p : HomotopyFiber f g,
      Φraw (u, p) ∈ pathComponent x0 := by
    intro u p
    change Joined x0 (Φraw (u, p))
    refine Joined.symm ⟨⟨⟨fun s => Φraw (⟨(u : ℝ) + (s : ℝ) * (1 - (u : ℝ)), by
        constructor
        · have := mul_nonneg s.2.1 (sub_nonneg.mpr u.2.2)
          linarith [u.2.1]
        · have : (s : ℝ) * (1 - (u : ℝ)) ≤ 1 * (1 - (u : ℝ)) :=
            mul_le_mul_of_nonneg_right s.2.2 (sub_nonneg.mpr u.2.2)
          linarith⟩, p), ?_⟩, ?_, ?_⟩⟩
    · refine hΦ_cont.comp ?_
      exact (Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _).prodMk
        continuous_const
    · have h0 : (⟨(u : ℝ) + ((0 : unitInterval) : ℝ) * (1 - (u : ℝ)), by
          constructor <;> simp [u.2.1, u.2.2]⟩ : unitInterval) = u := by
        apply Subtype.ext; simp
      change Φraw (⟨(u : ℝ) + ((0 : unitInterval) : ℝ) * (1 - (u : ℝ)), _⟩, p) = Φraw (u, p)
      rw [h0]
    · have h1 : (⟨(u : ℝ) + ((1 : unitInterval) : ℝ) * (1 - (u : ℝ)), by
          constructor <;> simp⟩ : unitInterval) = 1 := by
        apply Subtype.ext; simp
      change Φraw (⟨(u : ℝ) + ((1 : unitInterval) : ℝ) * (1 - (u : ℝ)), _⟩, p) = x0
      rw [h1, hΦ_one p]
  let hx0 : pathComponent x0 := ⟨x0, Joined.refl x0⟩
  have hH : ContinuousMap.Homotopy (ContinuousMap.id (pathComponent x0))
      (ContinuousMap.const (pathComponent x0) hx0) :=
    { toFun := fun up => ⟨Φraw (up.1, up.2.1), hΦ_mem up.1 up.2.1⟩
      continuous_toFun := (hΦ_cont.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun p => Subtype.ext (hΦ_zero p.1 p.2)
      map_one_left := fun p => Subtype.ext (hΦ_one p.1) }
  exact ⟨⟨ContinuousMap.const _ (), ContinuousMap.const _ hx0,
    ⟨hH.symm⟩, ⟨ContinuousMap.Homotopy.refl _⟩⟩⟩

private lemma not_isHomotopyEquiv_double :
    let f : C(PUnit.{1}, AddCircle (1 : ℝ)) := ContinuousMap.const PUnit 0
    let g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun y => (2 : ℕ) • y, continuous_nsmul 2⟩
    ¬ IsHomotopyEquiv (postcompOnComponent f g) := by
  intro f g ⟨ψ, _, ⟨H⟩⟩
  let hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hgf_eq : g.comp f = ContinuousMap.const PUnit (0 : AddCircle (1 : ℝ)) := by
    apply ContinuousMap.ext; rintro ⟨⟩
    show (2 : ℕ) • (0 : AddCircle (1 : ℝ)) = 0
    simp
  have hmem_gf : ∀ y : AddCircle (1 : ℝ), ContinuousMap.const PUnit y ∈ pathComponent (g.comp f) := by
    intro y
    change Joined (g.comp f) (ContinuousMap.const PUnit y)
    rw [hgf_eq]
    have hj : Joined (0 : AddCircle (1 : ℝ)) y := PathConnectedSpace.joined 0 y
    rcases hj with ⟨γ⟩
    exact ⟨⟨⟨fun t => ContinuousMap.const PUnit (γ t),
      ContinuousMap.continuous_of_continuous_uncurry _ (γ.continuous.comp continuous_fst)⟩,
      by simp [γ.source], by simp [γ.target]⟩⟩
  let constPt : C(AddCircle (1 : ℝ), pathComponent (g.comp f)) :=
    ⟨fun y => ⟨ContinuousMap.const PUnit y, hmem_gf y⟩,
      Continuous.subtype_mk
        (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst) hmem_gf⟩
  let k : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun y => (ψ (constPt y)).1 PUnit.unit,
      (continuous_eval.comp (continuous_id.prodMk continuous_const)).comp
        (continuous_subtype_val.comp (ψ.continuous.comp constPt.continuous))⟩
  let H' : C(unitInterval × unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun ts => (H (ts.1, constPt ((ts.2 : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit,
      (continuous_eval.comp (continuous_id.prodMk continuous_const)).comp
        (continuous_subtype_val.comp (H.continuous.comp
          (continuous_fst.prodMk (constPt.continuous.comp
            (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))))))⟩
  let cK : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun s => k ((s : ℝ) : AddCircle (1 : ℝ)),
      k.continuous.comp (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)⟩
  let K : C(unitInterval, ℝ) :=
    hcov.liftPath cK (Classical.choose (QuotientAddGroup.mk_surjective (cK 0)))
      (Classical.choose_spec (QuotientAddGroup.mk_surjective (cK 0))).symm
  have hK_lifts : ∀ s, ((K s : ℝ) : AddCircle (1 : ℝ)) = k ((s : ℝ) : AddCircle (1 : ℝ)) := fun s =>
    congrFun (hcov.liftPath_lifts cK _ _) s
  have hcK_eq : k ((1 : ℝ) : AddCircle (1 : ℝ)) = k ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    congr 1
    exact (addCircle_coe_eq_coe_iff 1 0).mpr ⟨1, by norm_num⟩
  rcases (addCircle_coe_eq_coe_iff (K 1) (K 0)).mp (by
    rw [hK_lifts 1, hK_lifts 0]; exact hcK_eq) with ⟨m, hm⟩
  let F0 : C(unitInterval, ℝ) := ⟨fun s => 2 * K s, continuous_const.mul K.continuous⟩
  have hH0 : ∀ s : unitInterval, H' (0, s) = ((F0 s : ℝ) : AddCircle (1 : ℝ)) := by
    intro s
    have h0 := H.map_zero_left (constPt ((s : ℝ) : AddCircle (1 : ℝ)))
    have h0' := congrArg (fun p => p.1 PUnit.unit) h0
    change (H (0, constPt ((s : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit =
      ((2 * K s : ℝ) : AddCircle (1 : ℝ))
    rw [show (H (0, constPt ((s : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit =
        ((postcompOnComponent f g).comp ψ (constPt ((s : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit
      from h0']
    change (2 : ℕ) • k ((s : ℝ) : AddCircle (1 : ℝ)) = ((2 * K s : ℝ) : AddCircle (1 : ℝ))
    rw [← hK_lifts s, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  let Ht : C(unitInterval × unitInterval, ℝ) := hcov.liftHomotopy H' F0 hH0
  have hHt_lifts : ∀ t s, ((Ht (t, s) : ℝ) : AddCircle (1 : ℝ)) = H' (t, s) := fun t s =>
    congrFun (hcov.liftHomotopy_lifts H' F0 hH0) (t, s)
  have hHt_zero : ∀ s, Ht (0, s) = 2 * K s := fun s =>
    hcov.liftHomotopy_zero H' F0 hH0 s
  let d : unitInterval → ℝ := fun t => Ht (t, 1) - Ht (t, 0)
  have hd_cont : Continuous d :=
    (Ht.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (Ht.continuous.comp (continuous_id.prodMk continuous_const))
  have hd_int : ∀ t : unitInterval, ∃ n : ℤ, d t = n := by
    intro t
    apply (addCircle_coe_eq_coe_iff (Ht (t, 1)) (Ht (t, 0))).mp
    rw [hHt_lifts t 1, hHt_lifts t 0]
    have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) :=
      (addCircle_coe_eq_coe_iff 1 0).mpr ⟨1, by norm_num⟩
    change (H (t, constPt ((1 : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit =
      (H (t, constPt ((0 : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit
    rw [h10]
  have hd_eq : d 0 = d 1 := const_of_cont_int_range hd_cont hd_int 0 1
  have hd0 : d 0 = 2 * (m : ℝ) := by
    simp only [d, hHt_zero]; linarith
  have h1_lifts : (fun s : unitInterval => Ht (1, s)) = fun s : unitInterval => (s : ℝ) + Ht (1, 0) := by
    refine hcov.eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_subtype_val.add continuous_const) ?_ 0 (by simp)
    funext s
    change ((Ht (1, s) : ℝ) : AddCircle (1 : ℝ)) = (((s : ℝ) + Ht (1, 0) : ℝ) : AddCircle (1 : ℝ))
    rw [hHt_lifts 1 s]
    have h1 := H.map_one_left (constPt ((s : ℝ) : AddCircle (1 : ℝ)))
    have h1' := congrArg (fun p => p.1 PUnit.unit) h1
    change (H (1, constPt ((s : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit =
      (((s : ℝ) + Ht (1, 0) : ℝ) : AddCircle (1 : ℝ))
    rw [show (H (1, constPt ((s : ℝ) : AddCircle (1 : ℝ)))).1 PUnit.unit =
        ((s : ℝ) : AddCircle (1 : ℝ)) from h1']
    have hHt10 : ((Ht (1, 0) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [hHt_lifts 1 0]
      exact congrArg (fun p => p.1 PUnit.unit) (H.map_one_left (constPt ((0 : ℝ) : AddCircle (1 : ℝ))))
    change ((s : ℝ) : AddCircle (1 : ℝ)) =
      ((s : ℝ) : AddCircle (1 : ℝ)) + ((Ht (1, 0) : ℝ) : AddCircle (1 : ℝ))
    rw [hHt10, add_zero]
  have hd1 : d 1 = 1 := by
    have h11 := congrFun h1_lifts 1
    simp only [d, h11, Set.Icc.coe_one]; ring
  have h2m : (2 * m : ℤ) = (1 : ℤ) := by
    have : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390518.main) := by
  intro h
  let f : C(PUnit.{1}, AddCircle (1 : ℝ)) := ContinuousMap.const PUnit 0
  let g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun y => (2 : ℕ) • y, continuous_nsmul 2⟩
  have hcov : IsCoveringMap g :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  exact not_isHomotopyEquiv_double (h PUnit.{1} (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) f g hcov
    pathComponent_strictFiber_contractible pathComponent_homotopyFiber_contractible)
