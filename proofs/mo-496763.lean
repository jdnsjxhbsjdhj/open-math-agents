import OMAStatements.S_mo_496763

open OMA.S_mo_496763

namespace OMA.P_mo_496763

open Set Filter Topology MeasureTheory

universe u

abbrev K : Type u := ULift.{u} (Set.Icc (0 : ℝ) 1)

abbrev V : Type u := C(K.{u}, ℝ)

abbrev E : Type u := TrivSqZeroExt ℝ V.{u}

lemma v_secondCountable : SecondCountableTopology V.{u} := by
  let h : K.{u} ≃ₜ Set.Icc (0 : ℝ) 1 := Homeomorph.ulift.{u, 0}
  haveI : SecondCountableTopology K.{u} := h.isInducing.secondCountableTopology
  haveI : LocallyCompactSpace K.{u} := h.isOpenEmbedding.locallyCompactSpace
  exact ContinuousMap.instSecondCountableTopology

def e_homeomorph_prod : E.{u} ≃ₜ ℝ × V.{u} :=
  { toFun := fun x => (x.fst, x.snd)
    invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
    left_inv := fun x => by
      apply TrivSqZeroExt.ext <;> simp
    right_inv := fun p => by
      ext <;> simp
    continuous_toFun := TrivSqZeroExt.continuous_fst.prodMk TrivSqZeroExt.continuous_snd
    continuous_invFun :=
      (TrivSqZeroExt.continuous_inl.comp continuous_fst).add
        (TrivSqZeroExt.continuous_inr.comp continuous_snd) }

lemma e_polish : PolishSpace E.{u} := by
  haveI : SecondCountableTopology V.{u} := v_secondCountable.{u}
  haveI : SecondCountableTopology E.{u} :=
    (e_homeomorph_prod.{u}).isInducing.secondCountableTopology
  exact inferInstance

lemma v_polish : PolishSpace V.{u} := by
  haveI : SecondCountableTopology V.{u} := v_secondCountable.{u}
  exact inferInstance

def powFun (k : ℕ) : V.{u} :=
  ⟨fun x => (x.down : ℝ) ^ k, (continuous_subtype_val.comp continuous_uliftDown).pow k⟩

lemma norm_powFun (k : ℕ) : ‖powFun.{u} k‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change |(x.down : ℝ) ^ k| ≤ 1
    rw [abs_of_nonneg (pow_nonneg x.down.2.1 k)]
    exact pow_le_one₀ x.down.2.1 x.down.2.2
  · have h1 : (⟨⟨1, by norm_num⟩⟩ : K.{u}) = ⟨⟨1, by norm_num⟩⟩ := rfl
    calc (1 : ℝ) = |(1 : ℝ) ^ k| := by simp
      _ = ‖powFun.{u} k ⟨⟨1, by norm_num⟩⟩‖ := rfl
      _ ≤ ‖powFun.{u} k‖ := ContinuousMap.norm_coe_le_norm _ _

lemma linearIndependent_powFun : LinearIndependent ℝ (powFun.{u}) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let p : Polynomial ℝ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
  have hp_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x = 0 := by
    intro x hx
    have hpt := congrArg (fun f : V.{u} => f ⟨⟨x, hx⟩⟩) hg
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hpt
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hpt
  have hp : p = 0 := by
    by_contra hne
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ p.roots.toFinset := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hp_zero x hx
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1))
      (p.roots.toFinset.finite_toSet.subset hsub)
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff i) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte] at hcoeff
  exact hcoeff

noncomputable abbrev powSpan : Submodule ℝ V.{u} := Submodule.span ℝ (Set.range powFun.{u})

noncomputable def powCompl : Submodule ℝ V.{u} := (Submodule.exists_isCompl powSpan.{u}).choose

lemma powIsCompl : IsCompl powSpan.{u} powCompl.{u} :=
  (Submodule.exists_isCompl powSpan.{u}).choose_spec

noncomputable def unboundedFun : V.{u} →ₗ[ℝ] ℝ :=
  let b := Module.Basis.span linearIndependent_powFun.{u}
  let f0 : powSpan.{u} →ₗ[ℝ] ℝ := b.constr ℝ (fun k => (k : ℝ))
  f0.comp (Submodule.linearProjOfIsCompl powSpan.{u} powCompl.{u} powIsCompl.{u})

lemma unboundedFun_powFun (k : ℕ) : unboundedFun.{u} (powFun.{u} k) = (k : ℝ) := by
  have hmem : powFun.{u} k ∈ powSpan.{u} := Submodule.subset_span ⟨k, rfl⟩
  have hproj :
      Submodule.linearProjOfIsCompl powSpan.{u} powCompl.{u} powIsCompl.{u} (powFun.{u} k) =
        ⟨powFun.{u} k, hmem⟩ :=
    Submodule.linearProjOfIsCompl_apply_left powIsCompl.{u} ⟨powFun.{u} k, hmem⟩
  change ((Module.Basis.span linearIndependent_powFun.{u}).constr ℝ (fun k => (k : ℝ)))
    (Submodule.linearProjOfIsCompl powSpan.{u} powCompl.{u} powIsCompl.{u} (powFun.{u} k)) =
      (k : ℝ)
  have hb : (⟨powFun.{u} k, hmem⟩ : powSpan.{u}) =
      Module.Basis.span linearIndependent_powFun.{u} k := by
    ext
    simp [Module.Basis.span_apply]
  exact (congrArg ((Module.Basis.span linearIndependent_powFun.{u}).constr ℝ (fun k => (k : ℝ)))
    (hproj.trans hb)).trans
    ((Module.Basis.span linearIndependent_powFun.{u}).constr_basis ℝ (fun k => (k : ℝ)) k)

noncomputable def deriv0 : E.{u} →ₗ[ℝ] E.{u} where
  toFun x := TrivSqZeroExt.inr ((unboundedFun.{u} x.snd) • powFun.{u} 0)
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp [add_smul]
  map_smul' c x := by
    apply TrivSqZeroExt.ext <;> simp [mul_smul]

lemma deriv0_leibniz (x y : E.{u}) :
    deriv0.{u} (x * y) = deriv0.{u} x * y + x * deriv0.{u} y := by
  apply TrivSqZeroExt.ext
  · simp [deriv0]
  · simp [deriv0, map_add, map_smul, add_smul, mul_smul, smul_add, add_comm]

noncomputable def counterData : GuntherData.{u} 1 where
  E := E.{u}
  instNormedRing := inferInstance
  instNormedSpace := inferInstance
  instComplete := inferInstance
  deriv := fun _ => deriv0.{u}
  deriv_leibniz := fun _ => deriv0_leibniz.{u}
  deriv_comm := fun i j x => by
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj; rfl
  B := fun x y => deriv0.{u} (x * y)
  B_add_left := fun x y z => by rw [add_mul, map_add]
  B_add_right := fun x y z => by rw [mul_add, map_add]
  B_smul_left := fun c x y => by
    rw [← map_smul]
    congr 1
    apply TrivSqZeroExt.ext
    · simp [mul_assoc]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_smul,
        op_smul_eq_smul, smul_eq_mul, mul_smul, smul_add]
      rw [smul_comm y.fst c x.snd]
  B_smul_right := fun c x y => by
    rw [← map_smul]
    congr 1
    apply TrivSqZeroExt.ext
    · simp [mul_left_comm]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_smul,
        op_smul_eq_smul, smul_eq_mul, mul_smul, smul_add]
      rw [smul_comm x.fst c y.snd]
  divForm := by
    refine ⟨fun _ x y => x * y, 1, ?_, ?_, ?_, ?_⟩
    · intro _ x y z; exact add_mul x y z
    · intro _ x y z; exact mul_add x y z
    · intro x; simp [Fin.sum_univ_one]
    · intro _ x; simpa [sq] using norm_mul_le x x

lemma norm_deriv0_sq (x : E.{u}) :
    ‖deriv0.{u} (x * x)‖ = 2 * |x.fst| * |unboundedFun.{u} x.snd| := by
  have hsnd : (x * x).snd = (2 * x.fst) • x.snd := by
    change x.fst • x.snd + MulOpposite.op x.fst • x.snd = (2 * x.fst) • x.snd
    rw [op_smul_eq_smul, two_mul, add_smul]
  simp only [deriv0, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.norm_inr, hsnd,
    map_smul, smul_eq_mul, norm_smul, norm_powFun, mul_one, Real.norm_eq_abs, abs_mul,
    Nat.abs_ofNat]

lemma pettis_ball {A : Set V.{u}} (hA : @MeasurableSet V.{u} (borel V.{u}) A)
    (hnm : ¬ IsMeagre A) :
    ∃ δ > 0, ∀ w ∈ Metric.ball (0 : V.{u}) δ, ∃ z₁ ∈ A, ∃ z₂ ∈ A, w = z₁ - z₂ := by
  letI : MeasurableSpace V.{u} := borel V.{u}
  haveI : BorelSpace V.{u} := ⟨rfl⟩
  obtain ⟨U, hUopen, hAU⟩ := hA.residualEq_isOpen
  have hUne : U.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    apply hnm
    change Aᶜ ∈ residual V.{u}
    filter_upwards [hAU] with x hx
    exact hx.to_iff.mp
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  let W : Set V.{u} := Metric.ball x δ ∩ Metric.ball (x + w) δ
  have hWopen : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hWne : W.Nonempty := by
    refine ⟨x + w, ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hw
    · simp [Metric.mem_ball, hδpos]
  have h1 : ∀ᶠ z in residual V.{u}, z ∈ A ↔ z ∈ U := by
    filter_upwards [hAU] with z hz
    exact hz.to_iff
  have hsub_tendsto : Tendsto (fun z : V.{u} => z - w) (residual V.{u}) (residual V.{u}) :=
    tendsto_residual_of_isOpenMap (Homeomorph.subRight w).continuous (Homeomorph.subRight w).isOpenMap
  have h2 : ∀ᶠ z in residual V.{u}, z - w ∈ A ↔ z - w ∈ U :=
    hsub_tendsto.eventually h1
  have hres : {z : V.{u} | (z ∈ A ↔ z ∈ U) ∧ (z - w ∈ A ↔ z - w ∈ U)} ∈ residual V.{u} :=
    h1.and h2
  haveI : PolishSpace V.{u} := v_polish.{u}
  have hdense : Dense {z : V.{u} | (z ∈ A ↔ z ∈ U) ∧ (z - w ∈ A ↔ z - w ∈ U)} :=
    dense_of_mem_residual hres
  obtain ⟨z, hzW, hzR⟩ := hdense.inter_open_nonempty W hWopen hWne
  have hz1 : z ∈ A := hzR.1.mpr (hball hzW.1)
  have hzw_ball : z - w ∈ Metric.ball x δ := by
    have : dist (z - w) x = dist z (x + w) := by
      simp [dist_eq_norm, sub_sub, add_comm]
    rw [Metric.mem_ball, this]
    exact hzW.2
  have hz2 : z - w ∈ A := hzR.2.mpr (hball hzw_ball)
  exact ⟨z, hz1, z - w, hz2, by abel⟩

lemma no_renorm (Φ : E.{u} → E.{u}) (hΦ_cont : Continuous Φ) (hΦ_bij : Function.Bijective Φ)
    (C : ℝ) (hC : ∀ u : E.{u}, ‖deriv0.{u} (Φ u * Φ u)‖ ≤ C * ‖u‖ ^ 2) : False := by
  letI : PolishSpace E.{u} := e_polish.{u}
  letI : PolishSpace V.{u} := v_polish.{u}
  letI : MeasurableSpace V.{u} := borel V.{u}
  haveI : BorelSpace V.{u} := ⟨rfl⟩
  let S : Set E.{u} := {u | (Φ u).fst = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (TrivSqZeroExt.continuous_fst.comp hΦ_cont) continuous_const
  let Sk : ℕ → Set E.{u} := fun k => S ∩ Metric.closedBall 0 k
  have hSk_closed : ∀ k, IsClosed (Sk k) := fun k => hS_closed.inter Metric.isClosed_closedBall
  let g : E.{u} → V.{u} := fun u => (Φ u).snd
  have hg_cont : Continuous g := TrivSqZeroExt.continuous_snd.comp hΦ_cont
  have hg_inj : Set.InjOn g S := by
    intro u₁ hu₁ u₂ hu₂ hEq
    apply hΦ_bij.1
    apply TrivSqZeroExt.ext
    · exact hu₁.trans hu₂.symm
    · exact hEq
  let A : ℕ → Set V.{u} := fun k => g '' Sk k
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    (hSk_closed k).measurableSet_image_of_continuousOn_injOn
      hg_cont.continuousOn (hg_inj.mono Set.inter_subset_left)
  have hA_cover : (⋃ k : ℕ, A k) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨u, hu⟩ := hΦ_bij.2 (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr v)
    refine ⟨⌈‖u‖⌉₊, u, ⟨?_, ?_⟩, ?_⟩
    · change (Φ u).fst = 1
      rw [hu, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Nat.le_ceil ‖u‖
    · change (Φ u).snd = v
      rw [hu, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  have hex : ∃ k : ℕ, ¬ IsMeagre (A k) := by
    by_contra hall
    push_neg at hall
    have hmeag : IsMeagre (⋃ k : ℕ, A k) := isMeagre_iUnion hall
    rw [hA_cover] at hmeag
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeag
  obtain ⟨k, hnm⟩ := hex
  obtain ⟨δ, hδpos, hdiff⟩ := pettis_ball.{u} (hA_meas k) hnm
  let C0 : ℝ := max C 0
  have hC0_nonneg : 0 ≤ C0 := le_max_right C 0
  have hbound_A : ∀ v ∈ A k, |unboundedFun.{u} v| ≤ C0 * (k : ℝ) ^ 2 / 2 := by
    rintro v ⟨u, ⟨huS, huB⟩, rfl⟩
    have h1 := hC u
    rw [norm_deriv0_sq, huS, abs_one, mul_one] at h1
    have hu_norm : ‖u‖ ≤ (k : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using huB
    have hsq : ‖u‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
      nlinarith [norm_nonneg u]
    have h2 : C * ‖u‖ ^ 2 ≤ C0 * (k : ℝ) ^ 2 :=
      calc C * ‖u‖ ^ 2 ≤ C0 * ‖u‖ ^ 2 := by gcongr; exact le_max_left C 0
        _ ≤ C0 * (k : ℝ) ^ 2 := by gcongr
    linarith
  let K : ℝ := C0 * (k : ℝ) ^ 2
  let m : ℕ := ⌈K / (δ / 2)⌉₊ + 1
  let w : V.{u} := (δ / 2) • powFun.{u} m
  have hw_ball : w ∈ Metric.ball (0 : V.{u}) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [w, norm_smul, norm_powFun, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  obtain ⟨z₁, hz₁, z₂, hz₂, hweq⟩ := hdiff w hw_ball
  have hfw_le : |unboundedFun.{u} w| ≤ K := by
    rw [hweq, map_sub]
    calc |unboundedFun.{u} z₁ - unboundedFun.{u} z₂|
        ≤ |unboundedFun.{u} z₁| + |unboundedFun.{u} z₂| := abs_sub _ _
      _ ≤ K / 2 + K / 2 := add_le_add (hbound_A z₁ hz₁) (hbound_A z₂ hz₂)
      _ = K := by ring
  have hfw_eq : |unboundedFun.{u} w| = (δ / 2) * (m : ℝ) := by
    simp only [w, map_smul, unboundedFun_powFun, smul_eq_mul, abs_mul,
      abs_of_pos (by linarith : 0 < δ / 2), Nat.abs_cast]
  have hm_gt : K / (δ / 2) < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (K / (δ / 2))]
  have hgt : K < (δ / 2) * (m : ℝ) :=
    (div_lt_iff₀' (by linarith : 0 < δ / 2)).mp hm_gt
  linarith

end OMA.P_mo_496763

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496763.main) := by
  intro hmain
  obtain ⟨Φ, hΦ_cont, hΦ_bij, C, hC⟩ := hmain 1 OMA.P_mo_496763.counterData
  exact OMA.P_mo_496763.no_renorm Φ hΦ_cont hΦ_bij C hC
