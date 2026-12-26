import OMAStatements.S_mo_306419

open MeasureTheory Filter Topology OMA.S_mo_306419

noncomputable section

namespace OMA.P306419

/-! ### The action -/

section action
variable {G : Type} [Group G] {d N : ℕ}

theorem trace_re (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (M.conjTranspose * M)).re = ∑ i, ∑ j, Complex.normSq (M j i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem two_cost (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (g : G) :
    2 * cost ρ g = ∑ i, ∑ j, Complex.normSq (((ρ g : Matrix (Fin N) (Fin N) ℂ) - 1) j i) := by
  rw [← trace_re]
  have h : (ρ g : Matrix (Fin N) (Fin N) ℂ).conjTranspose * (ρ g : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (ρ g).2
  have e : ((ρ g : Matrix (Fin N) (Fin N) ℂ) - 1).conjTranspose * ((ρ g : Matrix (Fin N) (Fin N) ℂ) - 1) =
      1 - (ρ g : Matrix (Fin N) (Fin N) ℂ).conjTranspose - (ρ g : Matrix (Fin N) (Fin N) ℂ) + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub, h, mul_one, one_mul, one_mul]
    abel
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re, Fintype.card_fin, Complex.natCast_re, cost]
  ring

theorem cost_nonneg (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (g : G) : 0 ≤ cost ρ g := by
  have h := two_cost ρ g
  have : 0 ≤ ∑ i, ∑ j, Complex.normSq (((ρ g : Matrix (Fin N) (Fin N) ℂ) - 1) j i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

theorem cost_pos (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (hρ : ρ ≠ 1) : ∃ g, 0 < cost ρ g := by
  by_contra h
  push Not at h
  apply hρ
  ext1 g
  have h0 : ∑ i, ∑ j, Complex.normSq (((ρ g : Matrix (Fin N) (Fin N) ℂ) - 1) j i) = 0 := by
    rw [← two_cost, le_antisymm (h g) (cost_nonneg ρ g), mul_zero]
  apply Subtype.ext
  ext i j
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _] at h0
  have h1 := h0 j (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _] at h1
  have h2 := Complex.normSq_eq_zero.1 (h1 i (Finset.mem_univ _))
  rw [Matrix.sub_apply, sub_eq_zero] at h2
  exact h2

theorem cost_conj (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (a g : G) : cost ρ (a * g * a⁻¹) = cost ρ g := by
  unfold cost
  have h : (ρ (a⁻¹) : Matrix (Fin N) (Fin N) ℂ) * (ρ a : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]

variable {A : Type} [CommRing A]

theorem hol_gauge (g : (Fin d → A) → G) (U : Link d A → G) (p : Plaq d A) :
    hol (gaugeMap g U) p = g p.1 * hol U p * (g p.1)⁻¹ := by
  simp only [hol, gaugeMap]
  rw [add_right_comm p.1 (Pi.single p.2.1.2 1) (Pi.single p.2.1.1 1)]
  group

theorem hol_translate (a : Fin d → A) (U : Link d A → G) (p : Plaq d A) :
    hol (shiftMap a U) p = hol U (p.1 + a, p.2) := by
  simp only [hol, shiftMap]
  rw [add_right_comm p.1 _ a, add_right_comm p.1 _ a]

theorem act_gauge [Fintype A] [DecidableEq A] (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (g : (Fin d → A) → G) (U : Link d A → G) :
    ∑ p : Plaq d A, cost ρ (hol (gaugeMap g U) p) = ∑ p : Plaq d A, cost ρ (hol U p) :=
  Finset.sum_congr rfl fun p _ => by rw [hol_gauge, cost_conj]

theorem act_translate [Fintype A] [DecidableEq A] (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (a : Fin d → A) (U : Link d A → G) :
    ∑ p : Plaq d A, cost ρ (hol (shiftMap a U) p) = ∑ p : Plaq d A, cost ρ (hol U p) := by
  simp_rw [hol_translate]
  exact Equiv.sum_comp ((Equiv.addRight a).prodCongr (Equiv.refl _)) fun p : Plaq d A => cost ρ (hol U p)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem cost_cont (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (hρ : Continuous ρ) : Continuous (cost ρ) := by
  unfold cost
  exact continuous_const.sub (Complex.continuous_re.comp (continuous_subtype_val.comp hρ).matrix_trace)

theorem hol_cont (p : Plaq d A) : Continuous fun U : Link d A → G => hol U p := by
  unfold hol
  fun_prop

theorem act_cont [Fintype A] [DecidableEq A] (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (hρ : Continuous ρ) (β : ℝ) :
    Continuous fun U : Link d A → G => -β * ∑ p : Plaq d A, cost ρ (hol U p) :=
  continuous_const.mul (continuous_finset_sum _ fun p _ => (cost_cont ρ hρ).comp (hol_cont p))

theorem periodic_cont (L : ℕ) : Continuous (periodic (G := G) (d := d) L) :=
  continuous_pi fun _ => continuous_apply _

theorem gauge_cont (g : (Fin d → A) → G) : Continuous (gaugeMap g) :=
  continuous_pi fun l => (continuous_const.mul (continuous_apply l)).mul continuous_const

theorem translate_cont (a : Fin d → A) : Continuous (shiftMap (G := G) a) :=
  continuous_pi fun _ => continuous_apply _

end action

/-! ### The measure on the torus -/

theorem tilted_map {X : Type*} [MeasurableSpace X] (m : Measure X) (f : X → ℝ) (hf : Measurable f)
    (T : X → X) (hT : MeasurePreserving T m m) (h : ∀ x, f (T x) = f x) : (m.tilted f).map T = m.tilted f := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, tilted_apply' _ _ (hT.measurable hs), tilted_apply' _ _ hs,
    ← hT.setLIntegral_comp_preimage hs (by fun_prop)]
  simp only [h]

section torus
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {d N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (hρ : Continuous ρ) (β : ℝ)

theorem right_inv : ν.IsMulRightInvariant := by
  refine ⟨fun b => ?_⟩
  have : IsProbabilityMeasure (ν.map (· * b)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const b).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem pres_gauge {A : Type} [CommRing A] [Fintype A] (g : (Fin d → A) → G) :
    MeasurePreserving (gaugeMap g) (Measure.pi fun _ : Link d A => ν) (Measure.pi fun _ : Link d A => ν) := by
  have := right_inv ν
  exact measurePreserving_pi _ _ fun l : Link d A =>
    (measurePreserving_mul_right ν (g (l.1 + Pi.single l.2 1))⁻¹).comp (measurePreserving_mul_left ν (g l.1))

theorem pres_translate {A : Type} [CommRing A] [Fintype A] (a : Fin d → A) :
    MeasurePreserving (shiftMap a) (Measure.pi fun _ : Link d A => ν) (Measure.pi fun _ : Link d A => ν) := by
  let e : Link d A ≃ Link d A := (Equiv.addRight a).prodCongr (Equiv.refl _)
  have h := measurePreserving_piCongrLeft (fun _ : Link d A => ν) e.symm
  have e1 : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link d A => G) e.symm) = shiftMap a := by
    funext U l
    obtain ⟨i, rfl⟩ := e.symm.surjective l
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    show U i = U (e (e.symm i))
    rw [Equiv.apply_symm_apply]
  rw [← e1]
  exact h

include hρ

theorem integ (L : ℕ) : Integrable (fun U : Link d (ZMod (L + 1)) → G =>
    Real.exp (-β * ∑ p : Plaq d (ZMod (L + 1)), cost ρ (hol U p))) (Measure.pi fun _ => ν) :=
  (Real.continuous_exp.comp (act_cont ρ hρ β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem torus_prob (L : ℕ) : IsProbabilityMeasure (torus (d := d) L ν ρ β) :=
  isProbabilityMeasure_tilted (integ ν ρ hρ β L)

theorem torus_gauge (L : ℕ) (g : (Fin d → ZMod (L + 1)) → G) : (torus L ν ρ β).map (gaugeMap g) = torus L ν ρ β :=
  tilted_map _ _ (act_cont ρ hρ β).measurable _ (pres_gauge ν g) fun U => by rw [act_gauge]

theorem torus_translate (L : ℕ) (a : Fin d → ZMod (L + 1)) : (torus L ν ρ β).map (shiftMap a) = torus L ν ρ β :=
  tilted_map _ _ (act_cont ρ hρ β).measurable _ (pres_translate ν a) fun U => by rw [act_translate]

/-! ### The limit -/

/-- The measure on the infinite lattice given by a torus. -/
def P (L : ℕ) : ProbabilityMeasure (Link d ℤ → G) :=
  ⟨(torus L ν ρ β).map (periodic L),
    have := torus_prob (d := d) ν ρ hρ β L
    Measure.isProbabilityMeasure_map (periodic_cont L).measurable.aemeasurable⟩

theorem limit_iff (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Link d ℤ → G)) :
    Limit ν ρ β φ (μ : Measure (Link d ℤ → G)) ↔ Tendsto (fun n => P (d := d) ν ρ hρ β (φ n)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  have e : ∀ (f : C(Link d ℤ → G, ℝ)) (n : ℕ), ∫ U, f U ∂(P (d := d) ν ρ hρ β (φ n) : Measure (Link d ℤ → G)) =
      ∫ U, f (periodic (φ n) U) ∂(torus (φ n) ν ρ β) := fun f n =>
    integral_map (periodic_cont _).measurable.aemeasurable f.continuous.aestronglyMeasurable
  constructor
  · intro h f
    have h1 := h f.toContinuousMap
    simp_rw [← e] at h1
    exact h1
  · intro h f
    have h1 := h (BoundedContinuousFunction.mkOfCompact f)
    simp_rw [← e]
    exact h1

theorem exists_limit : ∃ (μ : Measure (Link d ℤ → G)) (φ : ℕ → ℕ),
    IsProbabilityMeasure μ ∧ StrictMono φ ∧ Limit ν ρ β φ μ := by
  obtain ⟨μ, φ, h1, h2⟩ := CompactSpace.tendsto_subseq (P (d := d) ν ρ hρ β)
  exact ⟨μ, φ, μ.2, h1, (limit_iff ν ρ hρ β φ μ).2 h2⟩

theorem limit_inv (μ : Measure (Link d ℤ → G)) (φ : ℕ → ℕ) (hμ : IsProbabilityMeasure μ) (hφ : Tendsto φ atTop atTop)
    (h : Limit ν ρ β φ μ) (T : (Link d ℤ → G) → Link d ℤ → G) (hT : Continuous T)
    (H : ∀ I : Finset (Link d ℤ), ∀ᶠ L in atTop, ∃ S : (Link d (ZMod (L + 1)) → G) → Link d (ZMod (L + 1)) → G,
      Measurable S ∧ (torus L ν ρ β).map S = torus L ν ρ β ∧
      ∀ U, ∀ l ∈ I, T (periodic L U) l = periodic L (S U) l) : μ.map T = μ := by
  have h1 := (limit_iff ν ρ hρ β φ ⟨μ, hμ⟩).1 h
  have hI : ∀ I : Finset (Link d ℤ), (μ.map T).map I.restrict = μ.map I.restrict := by
    intro I
    have c1 : Continuous (I.restrict : (Link d ℤ → G) → _) := continuous_pi fun _ => continuous_apply _
    have t1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 c1
    have t2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 (c1.comp hT)
    have ev : ∀ᶠ n in atTop, (P (d := d) ν ρ hρ β (φ n)).map (c1.comp hT).measurable.aemeasurable =
        (P (d := d) ν ρ hρ β (φ n)).map c1.measurable.aemeasurable := by
      filter_upwards [hφ.eventually (H I)] with n hn
      obtain ⟨S, mS, hS, hU⟩ := hn
      apply Subtype.ext
      show ((torus (φ n) ν ρ β).map (periodic (φ n))).map (I.restrict ∘ T) =
        ((torus (φ n) ν ρ β).map (periodic (φ n))).map I.restrict
      have m1 := (periodic_cont (G := G) (d := d) (φ n)).measurable
      rw [Measure.map_map (c1.comp hT).measurable m1]
      conv_rhs => rw [← hS]
      rw [Measure.map_map m1 mS, Measure.map_map c1.measurable (m1.comp mS)]
      congr 1
      funext U l
      exact hU U l.1 l.2
    have := tendsto_nhds_unique (t2.congr' ev) t1
    have h3 := congrArg Subtype.val this
    rw [Measure.map_map c1.measurable hT.measurable]
    exact h3
  have : ∀ I : Finset (Link d ℤ), IsFiniteMeasure (μ.map I.restrict) := fun I => inferInstance
  exact IsProjectiveLimit.unique (P := fun I : Finset (Link d ℤ) => μ.map I.restrict) hI fun I => rfl

omit hρ in
theorem mod_inj (F : Finset (Fin d → ℤ)) : ∀ᶠ L : ℕ in atTop, ∀ x ∈ F, ∀ y ∈ F,
    (fun k => (x k : ZMod (L + 1))) = (fun k => (y k : ZMod (L + 1))) → x = y := by
  rw [Filter.eventually_all_finset]
  intro x _
  rw [Filter.eventually_all_finset]
  intro y _
  by_cases hxy : x = y
  · exact Eventually.of_forall fun _ _ => hxy
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hxy
    filter_upwards [eventually_ge_atTop (y k - x k).natAbs] with L hL h
    exfalso
    have h1 := congrFun h k
    have h2 : ((L + 1 : ℕ) : ℤ) ∣ y k - x k := (ZMod.intCast_eq_intCast_iff_dvd_sub (x k) (y k) (L + 1)).1 h1
    have h3 := Int.natAbs_dvd_natAbs.2 h2
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 (Ne.symm hk))) h3
    simp only [Int.natAbs_natCast] at h4
    omega

theorem limit_symm (μ : Measure (Link d ℤ → G)) (φ : ℕ → ℕ) (hμ : IsProbabilityMeasure μ) (hφ : Tendsto φ atTop atTop)
    (h : Limit ν ρ β φ μ) :
    (∀ a : Fin d → ℤ, μ.map (shiftMap a) = μ) ∧ ∀ g : (Fin d → ℤ) → G, μ.map (gaugeMap g) = μ := by
  classical
  constructor
  · intro a
    refine limit_inv ν ρ hρ β μ φ hμ hφ h _ (translate_cont a) fun I => Eventually.of_forall fun L => ?_
    refine ⟨shiftMap fun k => (a k : ZMod (L + 1)), (translate_cont _).measurable, torus_translate ν ρ hρ β L _, ?_⟩
    intro U l _
    simp only [shiftMap, periodic, Pi.add_apply, Int.cast_add]
    rfl
  · intro g
    refine limit_inv ν ρ hρ β μ φ hμ hφ h _ (gauge_cont g) fun I => ?_
    let F : Finset (Fin d → ℤ) := I.image (fun l => l.1) ∪ I.image (fun l => l.1 + Pi.single l.2 1)
    filter_upwards [mod_inj F] with L hL
    let g' : (Fin d → ZMod (L + 1)) → G := fun y =>
      if hy : ∃ x ∈ F, (fun k => (x k : ZMod (L + 1))) = y then g hy.choose else 1
    have hg : ∀ x ∈ F, g' (fun k => (x k : ZMod (L + 1))) = g x := by
      intro x hx
      have hy : ∃ z ∈ F, (fun k => (z k : ZMod (L + 1))) = fun k => (x k : ZMod (L + 1)) := ⟨x, hx, rfl⟩
      refine (dif_pos hy).trans ?_
      exact congrArg g (hL _ hy.choose_spec.1 _ hx hy.choose_spec.2)
    refine ⟨gaugeMap g', (gauge_cont _).measurable, torus_gauge ν ρ hρ β L _, ?_⟩
    intro U l hl
    have h1 := hg l.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun l : Link d ℤ => l.1) hl))
    have h2 := hg (l.1 + Pi.single l.2 1)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun l : Link d ℤ => l.1 + Pi.single l.2 1) hl))
    have h3 : (fun k => (((l.1 + Pi.single l.2 1 : Fin d → ℤ) k : ℤ) : ZMod (L + 1))) =
        (fun k => (l.1 k : ZMod (L + 1))) + Pi.single l.2 1 := by
      funext k
      rw [Pi.add_apply, Pi.add_apply, Int.cast_add]
      congr 1
      by_cases hk : k = l.2
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [h3] at h2
    simp only [gaugeMap, periodic]
    rw [h1, h2]

end torus

/-! ### The infinite lattice -/

section infinite
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- In a sequence of independent choices an event of positive probability occurs infinitely often. -/
theorem often {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m] (B : Set X)
    (hB : MeasurableSet B) (h0 : m B ≠ 0) :
    ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => m), ∃ᶠ n in atTop, w n ∈ B := by
  let s : ℕ → Set (ℕ → X) := fun n => {w | w n ∈ B}
  have hs : ∀ n, MeasurableSet (s n) := fun n => measurable_pi_apply n hB
  have hm : ∀ n, Measure.infinitePi (fun _ : ℕ => m) (s n) = m B := fun n =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => m) n).measure_preimage hB.nullMeasurableSet
  have hi : ProbabilityTheory.iIndepSet s (Measure.infinitePi fun _ : ℕ => m) := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hs]
    intro S
    have h1 := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => m) (X := fun _ x => x) (fun _ => measurable_id)
    exact h1.measure_inter_preimage_eq_mul S (sets := fun _ => B) fun _ _ => hB
  have h1 := ProbabilityTheory.measure_limsup_eq_one hs hi (by
    simp_rw [hm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero h0)
  have h2 : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => m), w ∈ limsup s atTop :=
    (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hs)).2 h1
  filter_upwards [h2] with w hw
  rwa [mem_limsup_iff_frequently_mem] at hw

theorem law {ι : Type*} (l : ℕ × Fin 4 → ι) (hl : Function.Injective l) :
    (Measure.infinitePi fun _ : ι => ν).map (fun U n k => U (l (n, k))) =
      Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin 4 => ν := by
  have h1 := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ x => x) (fun _ => measurable_id)
  have h2 := (h1.precomp hl).map_fun_eq_infinitePi_map (fun p => measurable_pi_apply (l p))
  have h3 : ∀ p : ℕ × Fin 4, (Measure.infinitePi fun _ : ι => ν).map (fun U => U (l p)) = ν := fun p =>
    Measure.infinitePi_map_eval (fun _ : ι => ν) (l p)
  simp_rw [h3] at h2
  have h4 := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 4) => ν)
  rw [← h2, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)] at h4
  simp_rw [Measure.infinitePi_eq_pi] at h4
  exact h4

variable {d N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (hρ : Continuous ρ) (hρ1 : ρ ≠ 1) {β : ℝ} (hβ : 0 < β)

/-- The corners of a row of plaquettes without common links. -/
def corner (hd : 2 ≤ d) (n : ℕ) : Fin d → ℤ := Pi.single ⟨0, by omega⟩ (2 * n : ℤ)

def pl (hd : 2 ≤ d) (n : ℕ) : Plaq d ℤ :=
  (corner hd n, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by show (0 : ℕ) < 1; exact one_pos⟩)

def lk (hd : 2 ≤ d) (q : ℕ × Fin 4) : Link d ℤ :=
  ![(corner hd q.1, ⟨0, by omega⟩), (corner hd q.1 + Pi.single ⟨0, by omega⟩ 1, ⟨1, by omega⟩),
    (corner hd q.1 + Pi.single ⟨1, by omega⟩ 1, ⟨0, by omega⟩), (corner hd q.1, ⟨1, by omega⟩)] q.2

theorem lk_inj (hd : 2 ≤ d) : Function.Injective (lk hd) := by
  rintro ⟨n, k⟩ ⟨m, j⟩ h
  have h0 := congrArg (fun l : Link d ℤ => l.1 ⟨0, by omega⟩) h
  have h1 := congrArg (fun l : Link d ℤ => l.1 ⟨1, by omega⟩) h
  have h2 := congrArg (fun l : Link d ℤ => (l.2 : ℕ)) h
  fin_cases k <;> fin_cases j <;> simp [lk, corner, Pi.single_apply] at h0 h1 h2 ⊢ <;> omega

theorem hol_pl (hd : 2 ≤ d) (U : Link d ℤ → G) (n : ℕ) :
    hol U (pl hd n) = U (lk hd (n, 0)) * U (lk hd (n, 1)) * (U (lk hd (n, 2)))⁻¹ * (U (lk hd (n, 3)))⁻¹ := rfl

theorem pl_inj (hd : 2 ≤ d) : Function.Injective (pl hd) := by
  intro n m h
  have h0 := congrArg (fun p : Plaq d ℤ => p.1 ⟨0, by omega⟩) h
  simp [pl, corner] at h0
  exact h0

include hρ hρ1 hβ in
theorem weight_zero (hd : 2 ≤ d) : ∀ᵐ U ∂(Measure.infinitePi fun _ : Link d ℤ => ν),
    Tendsto (fun F : Finset (Plaq d ℤ) => Real.exp (-β * ∑ p ∈ F, cost ρ (hol U p))) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := cost_pos ρ hρ1
  set δ := cost ρ g / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  let w : (Fin 4 → G) → ℝ := fun v => cost ρ (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)
  have hw : Continuous w := (cost_cont ρ hρ).comp (by fun_prop)
  have hB : IsOpen {v | δ < w v} := isOpen_lt continuous_const hw
  have hB0 : (Measure.pi fun _ : Fin 4 => ν) {v | δ < w v} ≠ 0 := by
    refine (hB.measure_pos _ ⟨![g, 1, 1, 1], ?_⟩).ne'
    show δ < cost ρ (g * 1 * (1 : G)⁻¹ * (1 : G)⁻¹)
    simp only [mul_one, inv_one]
    linarith
  have h1 := often (Measure.pi fun _ : Fin 4 => ν) _ hB.measurableSet hB0
  rw [← law ν (lk hd) (lk_inj hd)] at h1
  have h2 := ae_of_ae_map
    (measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k => measurable_pi_apply _).aemeasurable h1
  filter_upwards [h2] with U hU
  rw [Nat.frequently_atTop_iff_infinite] at hU
  have hsum : Tendsto (fun F : Finset (Plaq d ℤ) => ∑ p ∈ F, cost ρ (hol U p)) atTop atTop := by
    rw [tendsto_atTop]
    intro C
    obtain ⟨k, hk⟩ := exists_nat_ge (C / δ)
    obtain ⟨S, hS, hc⟩ := hU.exists_subset_card_eq k
    classical
    filter_upwards [eventually_ge_atTop (S.image (pl hd))] with F hF
    calc C ≤ k * δ := (div_le_iff₀ hδ0).1 hk
      _ = ∑ n ∈ S, δ := by rw [Finset.sum_const, hc, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, cost ρ (hol U (pl hd n)) := Finset.sum_le_sum fun n hn => by
          rw [hol_pl]; exact (hS hn).le
      _ = ∑ p ∈ S.image (pl hd), cost ρ (hol U p) := by
          rw [Finset.sum_image fun a _ b _ h => pl_inj hd h]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hF fun p _ _ => cost_nonneg ρ _
  exact Real.tendsto_exp_atBot.comp (hsum.const_mul_atTop_of_neg (by linarith))

end infinite

end OMA.P306419

open OMA.P306419 in
theorem OMA.solution : type_of% @OMA.S_mo_306419.main := by
  intro G _ _ _ _ _ _ _ _ ν _ _ d N ρ β hd hρ hρ1 hβ
  exact ⟨fun L => ⟨integral_exp_pos (integ ν ρ hρ β L), torus_prob ν ρ hρ β L⟩,
    weight_zero ν ρ hρ hρ1 hβ hd, exists_limit ν ρ hρ β, fun μ φ hμ hφ h => limit_symm ν ρ hρ β μ φ hμ hφ h⟩
