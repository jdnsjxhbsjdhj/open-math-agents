import OMAStatements.S_mo_433172

open OMA.S_mo_433172
open scoped Manifold ContDiff Topology

namespace P433172

universe u v w t

theorem circ_cont : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

section core

variable {ι : Type t} {B : Type u} [TopologicalSpace B] (Z : FiberBundleCore ι B Circle)

/-- The circle valued transition function. -/
noncomputable def tr (i j : ι) (b : B) : Circle := Z.coordChange i j b 1

variable {Z}

theorem cc_eq (hZ : IsPrincipal Z) {i j : ι} {b : B} (hi : b ∈ Z.baseSet i) (hj : b ∈ Z.baseSet j)
    (z : Circle) : Z.coordChange i j b z = tr Z i j b * z := by
  have := hZ i j b ⟨hi, hj⟩ 1 z
  rwa [one_mul] at this

theorem tr_comp (hZ : IsPrincipal Z) {i j k : ι} {b : B} (hi : b ∈ Z.baseSet i) (hj : b ∈ Z.baseSet j)
    (hk : b ∈ Z.baseSet k) : tr Z j k b * tr Z i j b = tr Z i k b := by
  have h := Z.coordChange_comp i j k b ⟨⟨hi, hj⟩, hk⟩ 1
  rw [cc_eq hZ hj hk] at h
  exact h

theorem tr_self {i : ι} {b : B} (hi : b ∈ Z.baseSet i) : tr Z i i b = 1 := Z.coordChange_self i b hi 1

theorem tr_cont (i j : ι) : ContinuousOn (tr Z i j) (Z.baseSet i ∩ Z.baseSet j) := by
  have hc : Continuous (fun b : B => (b, (1 : Circle))) := by fun_prop
  exact (Z.continuousOn_coordChange i j).comp hc.continuousOn (fun b hb => ⟨hb, trivial⟩)

theorem tr_contAt {i j : ι} {b : B} (hi : b ∈ Z.baseSet i) (hj : b ∈ Z.baseSet j) :
    ContinuousAt (tr Z i j) b :=
  (tr_cont i j).continuousAt (((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩)

/-- A lift of the transition function to the line, centred at x. -/
noncomputable def lift (Z : FiberBundleCore ι B Circle) (x : B) (i j : ι) (y : B) : ℝ :=
  Complex.arg ((tr Z i j y * (tr Z i j x)⁻¹ : Circle) : ℂ) + Complex.arg (tr Z i j x : ℂ)

theorem lift_exp (x : B) (i j : ι) (y : B) : Circle.exp (lift Z x i j y) = tr Z i j y := by
  rw [lift, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, inv_mul_cancel_right]

/-- Gluing: the bundle with new charts V x inside the old charts, twisted by lam. -/
noncomputable def newCore (hZ : IsPrincipal Z) (V : B → Set B) (s : B → ι) (lam : B → B → Circle)
    (ho : ∀ x, IsOpen (V x)) (hm : ∀ x, x ∈ V x) (hs : ∀ x, V x ⊆ Z.baseSet (s x))
    (hl : ∀ x, ContinuousOn (lam x) (V x)) : FiberBundleCore B B Circle where
  baseSet := V
  isOpen_baseSet := ho
  indexAt := id
  mem_baseSet_at := hm
  coordChange x y b z := tr Z (s x) (s y) b * lam y b * (lam x b)⁻¹ * z
  coordChange_self x b hb z := by
    rw [tr_self (hs x hb), one_mul, mul_inv_cancel, one_mul]
  continuousOn_coordChange x y := by
    have hf : ContinuousOn (Prod.fst : B × Circle → B) ((V x ∩ V y) ×ˢ Set.univ) := continuousOn_fst
    have hmaps : Set.MapsTo (Prod.fst : B × Circle → B) ((V x ∩ V y) ×ˢ Set.univ) (V x ∩ V y) :=
      fun p hp => hp.1
    have h1 : ContinuousOn (tr Z (s x) (s y)) (V x ∩ V y) :=
      (tr_cont (s x) (s y)).mono (Set.inter_subset_inter (hs x) (hs y))
    have h2 := (hl y).mono (Set.inter_subset_right (s := V x) (t := V y))
    have h3 := (hl x).mono (Set.inter_subset_left (s := V x) (t := V y))
    exact ((((h1.mul h2).mul h3.inv).comp hf hmaps)).mul continuousOn_snd
  coordChange_comp x y k b hb z := by
    have h := tr_comp hZ (hs x hb.1.1) (hs y hb.1.2) (hs k hb.2)
    rw [← h]
    have : tr Z (s y) (s k) b * lam k b * (lam y b)⁻¹ * (tr Z (s x) (s y) b * lam y b * (lam x b)⁻¹ * z)
        = tr Z (s y) (s k) b * tr Z (s x) (s y) b * lam k b * (lam x b)⁻¹ * z * ((lam y b)⁻¹ * lam y b) := by
      ac_rfl
    rw [this, inv_mul_cancel, mul_one]

theorem cont_of_charts {κ : Type*} {κ' : Type*} (W : FiberBundleCore κ B Circle)
    (W' : FiberBundleCore κ' B Circle) (φ : B → Circle → Circle)
    (H : ∀ b₀, ∃ (i : κ) (i' : κ') (m : B → Circle), b₀ ∈ W.baseSet i ∧ b₀ ∈ W'.baseSet i' ∧
      ContinuousAt m b₀ ∧ ∀ᶠ b in 𝓝 b₀, ∀ z : Circle,
        W'.coordChange (W'.indexAt b) i' b (φ b z) = m b * W.coordChange (W.indexAt b) i b z) :
    Continuous (fun p : W.TotalSpace => (⟨p.1, φ p.1 p.2⟩ : W'.TotalSpace)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, i', m, hi, hi', hmc, hm⟩ := H p.1
  have hproj : ContinuousAt (fun q : W.TotalSpace => q.1) p := W.continuous_proj.continuousAt
  rw [(W'.localTriv i').toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left]
  · have htriv : ContinuousAt (W.localTriv i) p :=
      (W.localTriv i).continuousAt ((W.mem_localTriv_source i p).2 hi)
    have hmc' : ContinuousAt (fun q : W.TotalSpace => m q.1) p :=
      ContinuousAt.comp (g := m) (f := fun q : W.TotalSpace => q.1) hmc hproj
    have hmain : ContinuousAt (fun q : W.TotalSpace => ((q.1, m q.1 * (W.localTriv i q).2) : B × Circle)) p :=
      hproj.prodMk (hmc'.mul (continuousAt_snd.comp htriv))
    refine hmain.congr ?_
    filter_upwards [hproj.eventually hm] with q hq
    exact Prod.ext rfl (hq q.2).symm
  · exact hproj.preimage_mem_nhds ((W'.isOpen_baseSet i').mem_nhds hi')

end core

section smooth

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {B : Type u} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [SigmaCompactSpace B]
  {ι : Type t} {Z : FiberBundleCore ι B Circle}

include I in
/-- After refining the cover, all transition functions lift to the real line. -/
theorem refine_cover (hZ : IsPrincipal Z) : ∃ (V : B → Set B) (s : B → ι) (θ : B → B → B → ℝ),
    (∀ x, IsOpen (V x)) ∧ (∀ x, x ∈ V x) ∧ (∀ x, V x ⊆ Z.baseSet (s x)) ∧
    (∀ x y, ContinuousOn (θ x y) (V x ∩ V y)) ∧
    ∀ x y, ∀ b ∈ V x ∩ V y, Circle.exp (θ x y b) = tr Z (s x) (s y) b := by
  classical
  obtain ⟨τ, hτ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := B)) Z.baseSet
    Z.isOpen_baseSet (fun x _ => Set.mem_iUnion.2 ⟨Z.indexAt x, Z.mem_baseSet_at x⟩)
  have hF : ∀ x, ∀ i ∈ τ.fintsupport x, x ∈ Z.baseSet i := fun x i hi =>
    hτ i ((τ.mem_fintsupport_iff x i).1 hi)
  have hne : ∀ x, ∃ i, i ∈ τ.fintsupport x := fun x => by
    obtain ⟨i, hi⟩ := τ.exists_pos_of_mem (Set.mem_univ x)
    exact ⟨i, (τ.mem_fintsupport_iff x i).2 (subset_closure hi.ne')⟩
  choose s hs using hne
  let W : B → Set B := fun x => {y | τ.fintsupport y ⊆ τ.fintsupport x ∧
    (∀ i ∈ τ.fintsupport x, y ∈ Z.baseSet i) ∧
    ∀ i ∈ τ.fintsupport x, ∀ j ∈ τ.fintsupport x,
      ((tr Z i j y * (tr Z i j x)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  have hW : ∀ x, W x ∈ 𝓝 x := by
    intro x
    have h2 : ∀ᶠ y in 𝓝 x, ∀ i ∈ τ.fintsupport x, y ∈ Z.baseSet i :=
      (Finset.eventually_all _).2 fun i hi => (Z.isOpen_baseSet i).mem_nhds (hF x i hi)
    have h3 : ∀ᶠ y in 𝓝 x, ∀ i ∈ τ.fintsupport x, ∀ j ∈ τ.fintsupport x,
        ((tr Z i j y * (tr Z i j x)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by
      refine (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun j hj => ?_
      have hc : ContinuousAt (fun y => ((tr Z i j y * (tr Z i j x)⁻¹ : Circle) : ℂ)) x :=
        ContinuousAt.comp (g := ((↑) : Circle → ℂ)) circ_cont.continuousAt
          ((tr_contAt (hF x i hi) (hF x j hj)).mul continuousAt_const)
      refine hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
      rw [mul_inv_cancel]
      simp
    filter_upwards [τ.eventually_fintsupport_subset x, h2, h3] with y a b c using ⟨a, b, c⟩
  have hVW : ∀ x, interior (W x) ⊆ W x := fun x => interior_subset
  have hlift : ∀ x, ∀ i ∈ τ.fintsupport x, ∀ j ∈ τ.fintsupport x,
      ContinuousOn (lift Z x i j) (interior (W x)) := by
    intro x i hi j hj y hy
    have hy' := hVW x hy
    refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun y => ((tr Z i j y * (tr Z i j x)⁻¹ : Circle) : ℂ)) y :=
      ContinuousAt.comp (g := ((↑) : Circle → ℂ)) circ_cont.continuousAt
        ((tr_contAt (hy'.2.1 i hi) (hy'.2.1 j hj)).mul continuousAt_const)
    exact (ContinuousAt.comp (g := Complex.arg)
      (f := fun y => ((tr Z i j y * (tr Z i j x)⁻¹ : Circle) : ℂ)) (x := y)
      (Complex.continuousAt_arg (hy'.2.2 i hi j hj)) hc).add continuousAt_const
  have hθ : ∀ x y, ∃ θ : B → ℝ, ContinuousOn θ (interior (W x) ∩ interior (W y)) ∧
      ∀ b ∈ interior (W x) ∩ interior (W y), Circle.exp (θ b) = tr Z (s x) (s y) b := by
    intro x y
    by_cases h : (interior (W x) ∩ interior (W y)).Nonempty
    · obtain ⟨z, hz⟩ := h
      have hkx := (hVW x hz.1).1 (hs z)
      have hky := (hVW y hz.2).1 (hs z)
      refine ⟨fun b => lift Z x (s x) (s z) b + lift Z y (s z) (s y) b,
        ((hlift x _ (hs x) _ hkx).mono Set.inter_subset_left).add
          ((hlift y _ hky _ (hs y)).mono Set.inter_subset_right), fun b hb => ?_⟩
      rw [Circle.exp_add, lift_exp, lift_exp, mul_comm]
      exact tr_comp hZ ((hVW x hb.1).2.1 _ (hs x)) ((hVW x hb.1).2.1 _ hkx) ((hVW y hb.2).2.1 _ (hs y))
    · exact ⟨fun _ => 0, continuousOn_const, fun b hb => absurd ⟨b, hb⟩ h⟩
  choose θ hθ1 hθ2 using hθ
  exact ⟨fun x => interior (W x), s, θ, fun x => isOpen_interior, fun x => mem_interior_iff_mem_nhds.2 (hW x),
    fun x y hy => (hVW x hy).2.1 _ (hs x), hθ1, hθ2⟩

/-- A continuous function with values in the periods of the exponential is locally constant. -/
theorem eventually_const {f : B → ℝ} {N : Set B} (hN : IsOpen N) (hf : ContinuousOn f N)
    (h1 : ∀ b ∈ N, Circle.exp (f b) = 1) {b₀ : B} (hb : b₀ ∈ N) : f =ᶠ[𝓝 b₀] fun _ => f b₀ := by
  have hc : ContinuousAt f b₀ := hf.continuousAt (hN.mem_nhds hb)
  have hpi := Real.two_pi_pos
  have h2 : ∀ᶠ b in 𝓝 b₀, dist (f b) (f b₀) < 2 * Real.pi := Metric.tendsto_nhds.1 hc _ hpi
  filter_upwards [h2, hN.mem_nhds hb] with b hd hbN
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h1 b hbN).trans (h1 b₀ hb).symm)
  rw [hm, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hpi] at hd
  have h3 : |(m : ℝ)| < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h4 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [hm, h4]
  simp

/-- The smoothing of a lifted cocycle. -/
theorem smoothing (hZ : IsPrincipal Z) {V : B → Set B} {s : B → ι} {θ : B → B → B → ℝ}
    (ho : ∀ x, IsOpen (V x)) (hm : ∀ x, x ∈ V x) (hs : ∀ x, V x ⊆ Z.baseSet (s x))
    (hc : ∀ x y, ContinuousOn (θ x y) (V x ∩ V y))
    (he : ∀ x y, ∀ b ∈ V x ∩ V y, Circle.exp (θ x y b) = tr Z (s x) (s y) b) :
    ∃ μ : B → B → ℝ, (∀ x, ContinuousOn (μ x) (V x)) ∧
      ∀ x y, ∀ b ∈ V x ∩ V y, ContMDiffAt I 𝓘(ℝ) ∞ (fun b => θ x y b + μ y b - μ x b) b := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := B)) V ho
    (fun x _ => Set.mem_iUnion.2 ⟨x, hm x⟩)
  refine ⟨fun x b => ∑ᶠ k, ρ k b • θ x k b, fun x b hb => ?_, fun x y b hb => ?_⟩
  · have h : ContMDiffAt I 𝓘(ℝ) ((0 : ℕ∞) : ℕ∞ω) (fun b => ∑ᶠ k, ρ k b • θ x k b) b := by
      refine ρ.contMDiffAt_finsum fun k hk => ?_
      have h0 : ContMDiffOn I 𝓘(ℝ) 0 (θ x k) (V x ∩ V k) := contMDiffOn_zero_iff.2 (hc x k)
      exact h0.contMDiffAt (((ho x).inter (ho k)).mem_nhds ⟨hb, hρ k hk⟩)
    exact h.continuousAt.continuousWithinAt
  · have key : (fun b => θ x y b + (∑ᶠ k, ρ k b • θ y k b) - ∑ᶠ k, ρ k b • θ x k b)
        = fun b => ∑ᶠ k, ρ k b • (θ x y b + θ y k b - θ x k b) := by
      funext c
      rw [← ρ.sum_finsupport_smul_eq_finsum c (fun k b => θ y k b),
        ← ρ.sum_finsupport_smul_eq_finsum c (fun k b => θ x k b),
        ← ρ.sum_finsupport_smul_eq_finsum c (fun k b => θ x y b + θ y k b - θ x k b)]
      simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      rw [ρ.sum_finsupport c (Set.mem_univ c), one_mul]
    rw [key]
    refine ρ.contMDiffAt_finsum (n := ⊤) fun k hk => ?_
    have hk' : b ∈ V k := hρ k hk
    have hN : IsOpen (V x ∩ V y ∩ V k) := ((ho x).inter (ho y)).inter (ho k)
    have hcont : ContinuousOn (fun b => θ x y b + θ y k b - θ x k b) (V x ∩ V y ∩ V k) :=
      (((hc x y).mono fun c h => h.1).add ((hc y k).mono fun c h => ⟨h.1.2, h.2⟩)).sub
        ((hc x k).mono fun c h => ⟨h.1.1, h.2⟩)
    refine contMDiffAt_const.congr_of_eventuallyEq (eventually_const hN hcont ?_ ⟨hb, hk'⟩)
    intro c h
    rw [Circle.exp_sub, Circle.exp_add, he x y c h.1, he y k c ⟨h.1.2, h.2⟩, he x k c ⟨h.1.1, h.2⟩,
      mul_comm (tr Z (s x) (s y) c), tr_comp hZ (hs x h.1.1) (hs y h.1.2) (hs k h.2), div_self']

end smooth

end P433172

open P433172

theorem OMA.solution : type_of% @OMA.S_mo_433172.main := by
  intro E _ _ _ H _ I B _ _ _ _ _ ι Z hZ
  obtain ⟨V, s, θ, ho, hm, hs, hc, he⟩ := refine_cover I hZ
  obtain ⟨μ, hμ, hsm⟩ := smoothing I hZ ho hm hs hc he
  let lam : B → B → Circle := fun x b => Circle.exp (μ x b)
  have hl : ∀ x, ContinuousOn (lam x) (V x) := fun x => Circle.exp.continuous.comp_continuousOn (hμ x)
  let Z' := newCore hZ V s lam ho hm hs hl
  have hcc : ∀ x y b z, Z'.coordChange x y b z = tr Z (s x) (s y) b * lam y b * (lam x b)⁻¹ * z :=
    fun _ _ _ _ => rfl
  have ha : ∀ b, b ∈ Z.baseSet (Z.indexAt b) := Z.mem_baseSet_at
  have hsb : ∀ b, b ∈ Z.baseSet (s b) := fun b => hs b (hm b)
  let φ : B → Circle → Circle := fun b z => lam b b * tr Z (Z.indexAt b) (s b) b * z
  let ψ : B → Circle → Circle := fun b z => tr Z (s b) (Z.indexAt b) b * (lam b b)⁻¹ * z
  have hinv : ∀ b, tr Z (s b) (Z.indexAt b) b * tr Z (Z.indexAt b) (s b) b = 1 := fun b => by
    rw [tr_comp hZ (ha b) (hsb b) (ha b), tr_self (ha b)]
  have hψφ : ∀ b z, ψ b (φ b z) = z := fun b z => by
    have : ψ b (φ b z) = (tr Z (s b) (Z.indexAt b) b * tr Z (Z.indexAt b) (s b) b)
        * ((lam b b)⁻¹ * lam b b) * z := by simp only [ψ, φ]; ac_rfl
    rw [this, hinv, inv_mul_cancel, one_mul, one_mul]
  have hφψ : ∀ b z, φ b (ψ b z) = z := fun b z => by
    have : φ b (ψ b z) = (tr Z (s b) (Z.indexAt b) b * tr Z (Z.indexAt b) (s b) b)
        * ((lam b b)⁻¹ * lam b b) * z := by simp only [ψ, φ]; ac_rfl
    rw [this, hinv, inv_mul_cancel, one_mul, one_mul]
  have hφc : Continuous (fun p : Z.TotalSpace => (⟨p.1, φ p.1 p.2⟩ : Z'.TotalSpace)) := by
    refine cont_of_charts Z Z' φ fun y => ⟨s y, y, lam y, hsb y, hm y,
      (hl y).continuousAt ((ho y).mem_nhds (hm y)), ?_⟩
    filter_upwards [(ho y).mem_nhds (hm y)] with b hb z
    have hby := hs y hb
    rw [cc_eq hZ (ha b) hby, ← tr_comp hZ (ha b) (hsb b) hby]
    change tr Z (s b) (s y) b * lam y b * (lam b b)⁻¹ * (lam b b * tr Z (Z.indexAt b) (s b) b * z) = _
    have : tr Z (s b) (s y) b * lam y b * (lam b b)⁻¹ * (lam b b * tr Z (Z.indexAt b) (s b) b * z)
        = lam y b * (tr Z (s b) (s y) b * tr Z (Z.indexAt b) (s b) b * z) * ((lam b b)⁻¹ * lam b b) := by
      ac_rfl
    rw [this, inv_mul_cancel, mul_one]
  have hψc : Continuous (fun p : Z'.TotalSpace => (⟨p.1, ψ p.1 p.2⟩ : Z.TotalSpace)) := by
    refine cont_of_charts Z' Z ψ fun y => ⟨y, s y, fun b => (lam y b)⁻¹, hm y, hsb y,
      ((hl y).continuousAt ((ho y).mem_nhds (hm y))).inv, ?_⟩
    filter_upwards [(ho y).mem_nhds (hm y)] with b hb z
    have hby := hs y hb
    rw [cc_eq hZ (ha b) hby]
    change _ = (lam y b)⁻¹ * (tr Z (s b) (s y) b * lam y b * (lam b b)⁻¹ * z)
    rw [← tr_comp hZ (hsb b) (ha b) hby]
    have : (lam y b)⁻¹ * (tr Z (Z.indexAt b) (s y) b * tr Z (s b) (Z.indexAt b) b * lam y b * (lam b b)⁻¹ * z)
        = tr Z (Z.indexAt b) (s y) b * (tr Z (s b) (Z.indexAt b) b * (lam b b)⁻¹ * z)
          * ((lam y b)⁻¹ * lam y b) := by ac_rfl
    rw [this, inv_mul_cancel, mul_one]
  refine ⟨B, Z', fun x y b _ z w => by simp only [hcc, mul_assoc], fun x y => ?_,
    { toFun := fun p => ⟨p.1, φ p.1 p.2⟩
      invFun := fun p => ⟨p.1, ψ p.1 p.2⟩
      left_inv := fun p => by
        rcases p with ⟨b, z⟩
        exact congrArg (Bundle.TotalSpace.mk b) (hψφ b z)
      right_inv := fun p => by
        rcases p with ⟨b, z⟩
        exact congrArg (Bundle.TotalSpace.mk b) (hφψ b z)
      continuous_toFun := hφc
      continuous_invFun := hψc }, fun p => rfl, fun w p => ?_⟩
  · have h1 : ContMDiffOn (I.prod (𝓡 1)) (𝓡 1) ∞
        (fun p : B × Circle => Circle.exp (θ x y p.1 + μ y p.1 - μ x p.1) * p.2) ((V x ∩ V y) ×ˢ Set.univ) := by
      intro p hp
      have h2 : ContMDiffAt (I.prod (𝓡 1)) 𝓘(ℝ) ∞ (fun p : B × Circle => θ x y p.1 + μ y p.1 - μ x p.1) p :=
        ContMDiffAt.comp (g := fun b => θ x y b + μ y b - μ x b) (f := (Prod.fst : B × Circle → B)) p
          (hsm x y p.1 hp.1) contMDiffAt_fst
      have h3 : ContMDiffAt (I.prod (𝓡 1)) (𝓡 1) ∞
          (fun p : B × Circle => Circle.exp (θ x y p.1 + μ y p.1 - μ x p.1)) p :=
        ContMDiffAt.comp (g := Circle.exp) p (contMDiff_circleExp _) h2
      exact (h3.mul contMDiffAt_snd).contMDiffWithinAt
    refine h1.congr fun p hp => ?_
    rw [hcc, Circle.exp_sub, Circle.exp_add, he x y p.1 hp.1, div_eq_mul_inv]
  · rcases p with ⟨b, z⟩
    have h : ∀ z : Circle, φ b (z * w) = φ b z * w := fun z => by simp only [φ, mul_assoc]
    exact congrArg (Bundle.TotalSpace.mk b) (h z)
