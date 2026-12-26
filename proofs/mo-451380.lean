import OMAStatements.S_mo_451380

open OMA.S_mo_451380 Matrix
open scoped InnerProductSpace Matrix Topology

lemma cd_det {d : ℕ} {U : Set (Fin d → ℝ)} (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i j, ContDiffOn ℝ 1 (fun y => M y i j) U) :
    ContDiffOn ℝ 1 (fun y => (M y).det) U := by
  have e : (fun y => (M y).det)
      = fun y => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply']
  rw [e]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h _ _)

theorem OMA.solution : type_of% @OMA.S_mo_451380.main := by
  intro d n X U hU hX hnorm hdet
  have hXd : ∀ x ∈ U, DifferentiableAt ℝ X x := fun x hx =>
    (hX.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  -- regularity of the flux
  have hpd : ∀ i : Fin d, ContDiffOn ℝ 1 (fun y => pd i X y) U := by
    intro i
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ X) U := hX.fderiv_of_isOpen hU (by norm_num)
    exact h1.clm_apply contDiffOn_const
  have hg : ∀ i j, ContDiffOn ℝ 1 (fun y => g X y i j) U := fun i j =>
    (hpd i).inner ℝ (hpd j)
  have hgd : ContDiffOn ℝ 1 (fun y => (g X y).det) U := cd_det _ hg
  have hsq : ContDiffOn ℝ 1 (fun y => Real.sqrt (g X y).det) U :=
    hgd.sqrt fun y hy => (hdet y hy).ne'
  have hinv : ∀ i j, ContDiffOn ℝ 1 (fun y => (g X y)⁻¹ i j) U := by
    intro i j
    have e : (fun y => (g X y)⁻¹ i j)
        = fun y => ((g X y).det)⁻¹ * ((g X y).updateRow j (Pi.single i 1)).det := by
      funext y
      rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
        smul_eq_mul]
    rw [e]
    refine (hgd.inv fun y hy => (hdet y hy).ne').mul (cd_det _ fun a b => ?_)
    by_cases ha : a = j
    · have : (fun y => (g X y).updateRow j (Pi.single i 1) a b)
          = fun _ => (Pi.single i 1 : Fin d → ℝ) b := by
        funext y; rw [ha, Matrix.updateRow_self]
      rw [this]; exact contDiffOn_const
    · have : (fun y => (g X y).updateRow j (Pi.single i 1) a b) = fun y => g X y a b := by
        funext y; rw [Matrix.updateRow_ne ha]
      rw [this]; exact hg a b
  set F : Fin d → (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun i y => Real.sqrt (g X y).det • ∑ j, (g X y)⁻¹ i j • pd j X y with hF
  have hFd : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (F i) x := by
    intro i x hx
    have : ContDiffOn ℝ 1 (F i) U :=
      hsq.smul (ContDiffOn.sum fun j _ => (hinv i j).smul (hpd j))
    exact (this.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hH : ∀ x, meanCurv X x = (Real.sqrt (g X x).det)⁻¹ • ∑ i, pd i (F i) x := fun _ => rfl
  -- position is orthogonal to tangent vectors
  have horth : ∀ x ∈ U, ∀ i, ⟪X x, pd i X x⟫_ℝ = 0 := by
    intro x hx i
    have h1 : (fun y => ⟪X y, X y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [real_inner_self_eq_norm_sq, hnorm y hy, one_pow]
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_const] at h2
    have h3 := DFunLike.congr_fun h2 (Pi.single i 1)
    rw [fderiv_inner_apply ℝ (hXd x hx) (hXd x hx)] at h3
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply] at h3
    rw [real_inner_comm (X x)] at h3
    unfold pd
    linarith
  have part1 : ∀ x ∈ U, ⟪X x, meanCurv X x⟫_ℝ = -(d : ℝ) := by
    intro x hx
    have hs : 0 < Real.sqrt (g X x).det := Real.sqrt_pos.2 (hdet x hx)
    have hXF : ∀ y ∈ U, ∀ i, ⟪X y, F i y⟫_ℝ = 0 := by
      intro y hy i
      simp only [hF, inner_smul_right, inner_sum, horth y hy, mul_zero, Finset.sum_const_zero]
    have hdiff : ∀ i, ⟪pd i X x, F i x⟫_ℝ + ⟪X x, pd i (F i) x⟫_ℝ = 0 := by
      intro i
      have h1 : (fun y => ⟪X y, F i y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hx] with y hy using hXF y hy i
      have h2 := h1.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_const] at h2
      have h3 := DFunLike.congr_fun h2 (Pi.single i 1)
      rw [fderiv_inner_apply ℝ (hXd x hx) (hFd i x hx)] at h3
      simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply] at h3
      unfold pd
      linarith
    have htr : ∑ i, ⟪pd i X x, F i x⟫_ℝ = Real.sqrt (g X x).det * d := by
      have h1 : ∀ i, ⟪pd i X x, F i x⟫_ℝ
          = Real.sqrt (g X x).det * ((g X x)⁻¹ * g X x) i i := by
        intro i
        simp only [hF, inner_smul_right, inner_sum]
        rw [Matrix.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have : g X x j i = ⟪pd i X x, pd j X x⟫_ℝ := by
          show ⟪pd j X x, pd i X x⟫_ℝ = _
          exact real_inner_comm _ _
        rw [this]
      simp only [h1]
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet x hx).ne'), ← Finset.mul_sum]
      simp
    have hsum := Finset.sum_eq_zero (s := Finset.univ) fun i _ => hdiff i
    rw [Finset.sum_add_distrib, htr] at hsum
    rw [hH, inner_smul_right, inner_sum]
    have : ∑ i, ⟪X x, pd i (F i) x⟫_ℝ = -(Real.sqrt (g X x).det * d) := by linarith
    rw [this]
    field_simp
  have part2 : ∀ x ∈ U, ∀ r : ℝ, 0 < r →
      meanCurv (cone X) (Sum.elim (fun _ => r) x) = r⁻¹ • (meanCurv X x + (d : ℝ) • X x) := by
    intro x hx r hr
    set rad : (Unit ⊕ Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl ()) with hrad
    set ang : (Unit ⊕ Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inr i)) with hang
    have rad_l : rad (Pi.single (Sum.inl ()) 1) = 1 := by simp [hrad]
    have rad_r : ∀ i, rad (Pi.single (Sum.inr i) 1) = 0 := fun i => by simp [hrad]
    have ang_l : ang (Pi.single (Sum.inl ()) 1) = 0 := by
      funext i; simp [hang]
    have ang_r : ∀ i, ang (Pi.single (Sum.inr i) 1) = Pi.single i 1 := by
      intro i; funext j
      simp [hang, Pi.single_apply]
    set V : Set (Unit ⊕ Fin d → ℝ) := {z | 0 < rad z ∧ ang z ∈ U} with hV
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const rad.continuous).inter (hU.preimage ang.continuous)
    set z0 : Unit ⊕ Fin d → ℝ := Sum.elim (fun _ => r) x with hz0
    have hz0r : rad z0 = r := rfl
    have hz0a : ang z0 = x := rfl
    have hz0V : z0 ∈ V := ⟨by rw [hz0r]; exact hr, by rw [hz0a]; exact hx⟩
    have hcone : ∀ z, cone X z = rad z • X (ang z) := fun _ => rfl
    have hXa : ∀ z ∈ V, HasFDerivAt (fun w => X (ang w)) ((fderiv ℝ X (ang z)).comp ang) z :=
      fun z hz => (hXd _ hz.2).hasFDerivAt.comp z ang.hasFDerivAt
    have hcd : ∀ z ∈ V, ∀ v, fderiv ℝ (cone X) z v
        = rad z • fderiv ℝ X (ang z) (ang v) + rad v • X (ang z) := by
      intro z hz v
      have h : HasFDerivAt (cone X) _ z := rad.hasFDerivAt.smul (hXa z hz)
      rw [h.fderiv]
      simp
      rfl
    have pl : ∀ z ∈ V, pd (Sum.inl ()) (cone X) z = X (ang z) := by
      intro z hz
      simp only [pd, hcd z hz, rad_l, ang_l, map_zero, smul_zero, zero_add, one_smul]
    have pr : ∀ z ∈ V, ∀ i, pd (Sum.inr i) (cone X) z = rad z • pd i X (ang z) := by
      intro z hz i
      simp only [pd, hcd z hz, rad_r, ang_r, zero_smul, add_zero]
    have hmet : ∀ z ∈ V, g (cone X) z
        = Matrix.fromBlocks 1 0 0 ((rad z ^ 2) • g X (ang z)) := by
      intro z hz
      ext a b
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · show ⟪pd (Sum.inl ()) (cone X) z, pd (Sum.inl ()) (cone X) z⟫_ℝ = _
        rw [pl z hz, real_inner_self_eq_norm_sq, hnorm _ hz.2]
        simp
      · show ⟪pd (Sum.inl ()) (cone X) z, pd (Sum.inr j) (cone X) z⟫_ℝ = _
        rw [pl z hz, pr z hz, inner_smul_right, horth _ hz.2]
        simp
      · show ⟪pd (Sum.inr i) (cone X) z, pd (Sum.inl ()) (cone X) z⟫_ℝ = _
        rw [pl z hz, pr z hz, inner_smul_left, real_inner_comm, horth _ hz.2]
        simp
      · show ⟪pd (Sum.inr i) (cone X) z, pd (Sum.inr j) (cone X) z⟫_ℝ = _
        rw [pr z hz, pr z hz, inner_smul_left, inner_smul_right]
        simp [g, pow_two, mul_assoc]
    have hsqrt : ∀ z ∈ V, Real.sqrt (g (cone X) z).det
        = rad z ^ d * Real.sqrt (g X (ang z)).det := by
      intro z hz
      rw [hmet z hz, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
        Fintype.card_fin, ← pow_mul, mul_comm 2 d, pow_mul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (pow_nonneg hz.1.le _)]
    have hinvm : ∀ z ∈ V, (g (cone X) z)⁻¹
        = Matrix.fromBlocks 1 0 0 ((rad z ^ 2)⁻¹ • (g X (ang z))⁻¹) := by
      intro z hz
      apply Matrix.inv_eq_right_inv
      have hr2 : rad z ^ 2 ≠ 0 := pow_ne_zero _ hz.1.ne'
      have h1 : g X (ang z) * (g X (ang z))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet _ hz.2).ne')
      rw [hmet z hz, Matrix.fromBlocks_multiply]
      simp [h1, smul_smul, hr2]
    set Fc : Unit ⊕ Fin d → (Unit ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun a y => Real.sqrt (g (cone X) y).det • ∑ b, (g (cone X) y)⁻¹ a b • pd b (cone X) y
      with hFc
    have fl : ∀ z ∈ V, Fc (Sum.inl ()) z
        = (rad z ^ d * Real.sqrt (g X (ang z)).det) • X (ang z) := by
      intro z hz
      simp only [hFc, hsqrt z hz, hinvm z hz, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
        Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Matrix.one_apply_eq,
        one_smul, pl z hz]
    have fr : ∀ z ∈ V, ∀ i, Fc (Sum.inr i) z = (rad z ^ d * (rad z)⁻¹) • F i (ang z) := by
      intro z hz i
      have hr0 : rad z ≠ 0 := hz.1.ne'
      simp only [hFc, hF, hsqrt z hz, hinvm z hz, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
        Matrix.smul_apply, pr z hz, Finset.smul_sum, smul_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      field_simp
    have hρ : HasFDerivAt (fun y => rad y) rad z0 := rad.hasFDerivAt
    have hsqd : DifferentiableAt ℝ (fun y => Real.sqrt (g X y).det) x :=
      (hsq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have dl : pd (Sum.inl ()) (Fc (Sum.inl ())) z0
        = ((d : ℝ) * r ^ (d - 1) * Real.sqrt (g X x).det) • X x := by
      have he : Fc (Sum.inl ()) =ᶠ[𝓝 z0]
          fun z => (rad z ^ d) • (Real.sqrt (g X (ang z)).det • X (ang z)) := by
        filter_upwards [hVo.mem_nhds hz0V] with z hz
        rw [fl z hz, smul_smul]
      have hW : DifferentiableAt ℝ (fun y => Real.sqrt (g X y).det • X y) (ang z0) := by
        rw [hz0a]; exact hsqd.smul (hXd x hx)
      have h2 := (hρ.pow d).smul (hW.hasFDerivAt.comp z0 ang.hasFDerivAt)
      unfold pd
      rw [he.fderiv_eq]
      erw [h2.fderiv]
      simp [ang_l, rad_l, hz0r, hz0a, smul_smul]
    have dr : ∀ i, pd (Sum.inr i) (Fc (Sum.inr i)) z0 = (r ^ d * r⁻¹) • pd i (F i) x := by
      intro i
      have he : Fc (Sum.inr i) =ᶠ[𝓝 z0]
          fun z => (rad z ^ d * (rad z)⁻¹) • F i (ang z) := by
        filter_upwards [hVo.mem_nhds hz0V] with z hz using fr z hz i
      have hW : DifferentiableAt ℝ (F i) (ang z0) := by rw [hz0a]; exact hFd i x hx
      have hc : HasFDerivAt (fun y => rad y ^ d * (rad y)⁻¹) _ z0 :=
        (hρ.pow d).mul ((hasDerivAt_inv (show rad z0 ≠ 0 by rw [hz0r]; exact hr.ne')).comp_hasFDerivAt
          z0 hρ)
      have h2 := hc.smul (hW.hasFDerivAt.comp z0 ang.hasFDerivAt)
      unfold pd
      rw [he.fderiv_eq]
      erw [h2.fderiv]
      simp [ang_r, rad_r, hz0r, hz0a]
    have hH' : meanCurv (cone X) z0 = (Real.sqrt (g (cone X) z0).det)⁻¹ •
        ∑ a, pd a (Fc a) z0 := rfl
    have hs : 0 < Real.sqrt (g X x).det := Real.sqrt_pos.2 (hdet x hx)
    rw [hH', hsqrt z0 hz0V, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, dr, dl, hz0r, hz0a,
      hH, ← Finset.smul_sum]
    have hr0 : r ≠ 0 := hr.ne'
    have hpow : (d : ℝ) * r ^ (d - 1) = (d : ℝ) * (r ^ d * r⁻¹) := by
      rcases d with - | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ, mul_inv_cancel_right₀ hr0]
    rw [hpow]
    simp only [smul_add, smul_smul]
    rw [add_comm]
    congr 1
    · congr 1
      field_simp
    · congr 1
      field_simp
  refine ⟨part1, part2, ?_, ?_⟩
  · intro h x hx
    have h1 := h x hx 1 one_pos
    rw [part2 x hx 1 one_pos, inv_one, one_smul] at h1
    exact ⟨-(d : ℝ), by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1⟩
  · intro h x hx r hr
    obtain ⟨μ, hμ⟩ := h x hx
    have h1 := part1 x hx
    rw [hμ, inner_smul_right, real_inner_self_eq_norm_sq, hnorm x hx, one_pow, mul_one] at h1
    rw [part2 x hx r hr, hμ, h1, neg_smul, neg_add_cancel, smul_zero]
