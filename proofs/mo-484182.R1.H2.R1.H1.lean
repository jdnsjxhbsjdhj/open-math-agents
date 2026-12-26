import OMAReductions.R_mo_484182_R1_H2_R1

-- Step mo-484182.R1.H2.R1.H1: hypothesis H1 of reduction mo-484182.R1.H2.R1
-- Credit: @justinehler

section
open Set MvPolynomial OMA.S_mo_484182

private abbrev V := Fin 4 → ℝ

private def mkRP (x : NZVec) : RP3 := Quotient.mk rpSetoid x

private theorem mkRP_cont : Continuous mkRP := continuous_quot_mk

private theorem mkRP_surjective : Function.Surjective mkRP := Quotient.mk_surjective

private theorem mkRP_sound {x y : NZVec} (h : rpSetoid.r x y) : mkRP x = mkRP y :=
  Quotient.sound h

private theorem mkRP_exact {x y : NZVec} (h : mkRP x = mkRP y) : rpSetoid.r x y :=
  Quotient.exact h

private def liftRP {α : Type*} (f : NZVec → α) (hf : ∀ x y, rpSetoid.r x y → f x = f y) :
    RP3 → α :=
  Quotient.lift f hf

private theorem liftRP_mk {α : Type*} (f : NZVec → α)
    (hf : ∀ x y, rpSetoid.r x y → f x = f y) (x : NZVec) :
    liftRP f hf (mkRP x) = f x := rfl

private theorem continuous_liftRP {α : Type*} [TopologicalSpace α] {f : NZVec → α}
    {hf : ∀ x y, rpSetoid.r x y → f x = f y} (hc : Continuous f) :
    Continuous (liftRP f hf) :=
  hc.quotient_lift hf

private theorem sum_eq_of_isHomogeneous {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) {m : σ →₀ ℕ} (hm : m ∈ P.support) :
    ∑ i : σ, m i = d := by
  have h1 := hP (mem_support_iff.1 hm)
  simpa [Finsupp.degree, Finsupp.weight_eq_sum, Pi.one_apply] using h1

private def proj (e : V ≃ₗ[ℝ] V) (x : NZVec) : RP3 :=
  mkRP ⟨e x.1, e.map_ne_zero_iff.2 x.2⟩

private theorem proj_cont (e : V ≃ₗ[ℝ] V) : Continuous (proj e) :=
  mkRP_cont.comp
    ((e.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)

private theorem proj_scale (e : V ≃ₗ[ℝ] V) (x : NZVec) {c : ℝ} (hc : c ≠ 0) :
    proj e x = proj e ⟨c • x.1, smul_ne_zero hc x.2⟩ :=
  mkRP_sound ⟨c, hc, fun i => by simp⟩

private theorem mk_scale (x : NZVec) {c : ℝ} (hc : c ≠ 0) :
    mkRP x = mkRP ⟨c • x.1, smul_ne_zero hc x.2⟩ :=
  mkRP_sound ⟨c, hc, fun i => by simp⟩

private theorem eval_smul_homog {σ : Type*} [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous d) (c : ℝ) (x : σ → ℝ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : σ, m i = d := sum_eq_of_isHomogeneous hP hm
  calc
    coeff m P * ∏ i : σ, (c * x i) ^ m i
        = coeff m P * ((∏ i : σ, c ^ m i) * ∏ i : σ, x i ^ m i) := by
          simp [mul_pow, Finset.prod_mul_distrib]
    _ = coeff m P * (c ^ (∑ i : σ, m i) * ∏ i : σ, x i ^ m i) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = c ^ d * (coeff m P * ∏ i : σ, x i ^ m i) := by rw [hdeg]; ring

private theorem eval_zero_of_homog {σ : Type*} [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous d) (hd : 0 < d) : eval (0 : σ → ℝ) P = 0 := by
  have h := eval_smul_homog hP 0 (0 : σ → ℝ)
  simpa [zero_pow hd.ne'] using h

private theorem mem_realZeroSet_iff {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous d) (x : NZVec) :
    mkRP x ∈ realZeroSet P ↔ eval x.1 P = 0 := by
  constructor
  · intro h
    exact h x rfl
  · intro hx y hy
    obtain ⟨c, _, hxy⟩ := mkRP_exact hy.symm
    have hyx : y.1 = c • x.1 := funext fun i => hxy i
    rw [hyx, eval_smul_homog hP, hx, mul_zero]

private theorem isCompact_realZeroSet {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous d) : IsCompact (realZeroSet P) := by
  let S3 : Set V := {x : V | ∑ i : Fin 4, x i ^ 2 = 1}
  have hS3 : IsCompact S3 := by
    have hs := isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, one_pow] at hs
    have himg : (EuclideanSpace.equiv (Fin 4) ℝ) ''
        {x : EuclideanSpace ℝ (Fin 4) | ∑ i : Fin 4, x i ^ 2 = 1} = S3 := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hv
        exact ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm v, hv,
          (EuclideanSpace.equiv (Fin 4) ℝ).apply_symm_apply v⟩
    rw [← himg]
    exact hs.image (EuclideanSpace.equiv (Fin 4) ℝ).continuous
  have hPcont : Continuous (fun x : V => eval x P) := P.continuous_eval
  let Z : Set V := S3 ∩ {x : V | eval x P = 0}
  have hZ : IsCompact Z := hS3.inter_right (isClosed_eq hPcont continuous_const)
  let Z' : Set NZVec := {x : NZVec | x.1 ∈ Z}
  have hZ'img : Subtype.val '' Z' = Z := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hv
      have hne : v ≠ 0 := by
        intro h0
        have := hv.1
        simp [S3, h0] at this
      exact ⟨⟨v, hne⟩, hv, rfl⟩
  have hZ' : IsCompact Z' := by
    have hind : Topology.IsInducing (Subtype.val : NZVec → V) := Topology.IsInducing.subtypeVal
    rw [hind.isCompact_iff, hZ'img]
    exact hZ
  have hqimg : mkRP '' Z' = realZeroSet P := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_realZeroSet_iff hP x).2 hx.2
    · intro hq
      obtain ⟨y, rfl⟩ := mkRP_surjective q
      have hy0 : eval y.1 P = 0 := (mem_realZeroSet_iff hP y).1 hq
      have hpos : 0 < ∑ i : Fin 4, y.1 i ^ 2 := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => y.2 ?_
        ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y.1 j)).1
          h0.symm i (Finset.mem_univ i)
        exact sq_eq_zero_iff.1 hi
      let c : ℝ := (Real.sqrt (∑ i : Fin 4, y.1 i ^ 2))⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      let x : NZVec := ⟨c • y.1, smul_ne_zero hc y.2⟩
      refine ⟨x, ⟨?_, ?_⟩, (mk_scale y hc).symm⟩
      · change ∑ i : Fin 4, (c * y.1 i) ^ 2 = 1
        calc
          ∑ i : Fin 4, (c * y.1 i) ^ 2 = c ^ 2 * ∑ i : Fin 4, y.1 i ^ 2 := by
            simp [mul_pow, Finset.mul_sum]
          _ = 1 := by
            dsimp [c]
            rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      · change eval (c • y.1) P = 0
        rw [eval_smul_homog hP, hy0, mul_zero]
  rw [← hqimg]
  exact hZ'.image mkRP_cont

private noncomputable def substLin (e : V ≃ₗ[ℝ] V) (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 4) ℝ :=
  aeval (fun i : Fin 4 => ∑ j : Fin 4, C (e (Pi.single j 1) i) * X j) P

private theorem eval_substLin (e : V ≃ₗ[ℝ] V) (P : MvPolynomial (Fin 4) ℝ) (x : V) :
    eval x (substLin e P) = eval (e x) P := by
  have hmap : ∀ i : Fin 4, eval x (∑ j : Fin 4, C (e (Pi.single j 1) i) * X j) = e x i := by
    intro i
    have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, mul_comm]
  have hhom : (eval x).comp
      (aeval (fun i : Fin 4 => ∑ j : Fin 4, C (e (Pi.single j 1) i) * X j)).toRingHom =
      eval (e x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [hmap i]
  exact DFunLike.congr_fun hhom P

private theorem isHomogeneous_substLin (e : V ≃ₗ[ℝ] V) {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous d) : (substLin e P).IsHomogeneous d := by
  let f : Fin 4 → MvPolynomial (Fin 4) ℝ := fun i =>
    ∑ j : Fin 4, C (e (Pi.single j 1) i) * X j
  have hf : ∀ i, (f i).IsHomogeneous 1 := fun i => by
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (isHomogeneous_C (Fin 4) (e (Pi.single j 1) i)).mul (isHomogeneous_X ℝ j)
  rw [substLin, P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ i : Fin 4, m i = d := sum_eq_of_isHomogeneous hP hm
  rw [monomial_eq, map_mul, aeval_C, map_finsuppProd]
  have hprod : (m.prod fun i k => f i ^ k).IsHomogeneous d := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have h1 : (∏ i : Fin 4, f i ^ m i).IsHomogeneous (∑ i : Fin 4, m i) := by
      have := IsHomogeneous.prod (s := Finset.univ) (φ := fun i : Fin 4 => f i ^ m i)
        (n := fun i : Fin 4 => m i) (fun i _ => by simpa using (hf i).pow (m i))
      exact this
    rwa [hdeg] at h1
  simpa using (isHomogeneous_C (Fin 4) (coeff m P)).mul hprod

private noncomputable def realZeroSetHomeo (e : V ≃ₗ[ℝ] V) {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous d) : realZeroSet (substLin e P) ≃ₜ realZeroSet P where
  toFun := fun q => ⟨liftRP (proj e) (fun x y hxy => by
    obtain ⟨c, hc, h⟩ := hxy
    exact mkRP_sound ⟨c, hc, fun i => by
      have hy : y.1 = c • x.1 := funext fun j => h j
      simp [hy, map_smul]⟩) q.1, by
    obtain ⟨x, hx⟩ := mkRP_surjective q.1
    have hxq : eval x.1 (substLin e P) = 0 := by
      have := q.2
      rw [← hx] at this
      exact (mem_realZeroSet_iff (isHomogeneous_substLin e hP) x).1 this
    rw [← hx]
    change proj e x ∈ realZeroSet P
    rw [proj, mem_realZeroSet_iff hP]
    simpa [eval_substLin] using hxq⟩
  invFun := fun q => ⟨liftRP (proj e.symm) (fun x y hxy => by
    obtain ⟨c, hc, h⟩ := hxy
    exact mkRP_sound ⟨c, hc, fun i => by
      have hy : y.1 = c • x.1 := funext fun j => h j
      simp [hy, map_smul]⟩) q.1, by
    obtain ⟨x, hx⟩ := mkRP_surjective q.1
    have hxq : eval x.1 P = 0 := by
      have := q.2
      rw [← hx] at this
      exact (mem_realZeroSet_iff hP x).1 this
    rw [← hx]
    change proj e.symm x ∈ realZeroSet (substLin e P)
    rw [proj, mem_realZeroSet_iff (isHomogeneous_substLin e hP)]
    simpa [eval_substLin] using hxq⟩
  left_inv := fun q => by
    apply Subtype.ext
    dsimp only
    obtain ⟨x, hx⟩ := mkRP_surjective q.1
    rw [← hx, liftRP_mk, proj, liftRP_mk, proj]
    exact congrArg mkRP (Subtype.ext (e.symm_apply_apply x.1))
  right_inv := fun q => by
    apply Subtype.ext
    dsimp only
    obtain ⟨x, hx⟩ := mkRP_surjective q.1
    rw [← hx, liftRP_mk, proj, liftRP_mk, proj]
    exact congrArg mkRP (Subtype.ext (e.apply_symm_apply x.1))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_liftRP (proj_cont e)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_liftRP (proj_cont e.symm)).comp continuous_subtype_val

private theorem eval_euler {P : MvPolynomial (Fin 4) ℝ} {n : ℕ} (h : P.IsHomogeneous n)
    (x : V) : (∑ i : Fin 4, x i * eval x (pderiv i P)) = (n : ℝ) * eval x P := by
  simpa using congrArg (eval x) h.sum_X_mul_pderiv

private theorem eval_map_ofReal (Q : MvPolynomial (Fin 4) ℝ) (x : V) :
    eval (fun j : Fin 4 => (x j : ℂ)) (map (algebraMap ℝ ℂ) Q) = ((eval x Q : ℝ) : ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp]

private theorem real_smooth_of_smooth {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : IsSmoothHomogSurface d P) (x : V) (hx : x ≠ 0) :
    ∃ i : Fin 4, eval x (pderiv i P) ≠ 0 := by
  by_contra h
  push Not at h
  apply hP.2.2 (fun i => (x i : ℂ))
  · intro hz
    apply hx
    ext i
    exact Complex.ofReal_eq_zero.1 (congrFun hz i)
  · intro i
    rw [pderiv_map, eval_map_ofReal, h i, Complex.ofReal_zero]

private theorem hasDerivAt_eval_line (P : MvPolynomial (Fin 4) ℝ) (x w : V) :
    HasDerivAt (fun t : ℝ => eval (x + t • w) P) (∑ i : Fin 4, w i * eval x (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    have h := hp.add hq
    have hf : (fun t : ℝ => eval (x + t • w) (p + q)) =
        (fun t : ℝ => eval (x + t • w) p) + (fun t : ℝ => eval (x + t • w) q) := by
      ext t; exact map_add (eval (x + t • w)) p q
    have hd : (∑ i : Fin 4, w i * eval x (pderiv i (p + q))) =
        (∑ i : Fin 4, w i * eval x (pderiv i p)) + (∑ i : Fin 4, w i * eval x (pderiv i q)) := by
      simp [map_add, mul_add, Finset.sum_add_distrib]
    rw [hf, hd]
    exact h
  | mul_X p j hp =>
    have hxj : HasDerivAt (fun t : ℝ => (x + t • w) j) (w j) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (x j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (w j))
      have hf : (fun t : ℝ => (x + t • w) j) = (fun _ : ℝ => x j) + (fun t : ℝ => t * w j) := by
        ext t; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hf]
      have hd : (0 : ℝ) + 1 * w j = w j := by ring
      rw [hd] at h1
      exact h1
    have hmul := hp.mul hxj
    have hf : (fun t : ℝ => eval (x + t • w) (p * X j)) =
        (fun t : ℝ => eval (x + t • w) p) * (fun t : ℝ => (x + t • w) j) := by
      ext t; simp [Pi.mul_apply, map_mul, eval_X]
    have hd : (∑ i : Fin 4, w i * eval x (pderiv i (p * X j))) =
        (∑ i : Fin 4, w i * eval x (pderiv i p)) * (x + (0 : ℝ) • w) j +
          eval (x + (0 : ℝ) • w) p * w j := by
      simp only [zero_smul, add_zero, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul,
        eval_X, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      simp [mul_comm]
    rw [hf, hd]
    exact hmul

private theorem deriv_substLin (e : V ≃ₗ[ℝ] V) (P : MvPolynomial (Fin 4) ℝ) (x w : V) :
    ∑ i : Fin 4, w i * eval x (pderiv i (substLin e P)) =
    ∑ i : Fin 4, (e w) i * eval (e x) (pderiv i P) := by
  have h1 := hasDerivAt_eval_line (substLin e P) x w
  have h2 := hasDerivAt_eval_line P (e x) (e w)
  have heq : (fun t : ℝ => eval (x + t • w) (substLin e P)) =
      (fun t : ℝ => eval (e x + t • e w) P) := by
    ext t
    rw [eval_substLin, map_add, map_smul]
  rw [heq] at h1
  exact h1.unique h2

private theorem real_smooth_substLin (e : V ≃ₗ[ℝ] V) {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : IsSmoothHomogSurface d P) (x : V) (hx : x ≠ 0) :
    ∃ i : Fin 4, eval x (pderiv i (substLin e P)) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨j, hj⟩ := real_smooth_of_smooth hP (e x) (e.map_ne_zero_iff.2 hx)
  have h0 := deriv_substLin e P x (e.symm (Pi.single j 1))
  simp only [h, mul_zero, Finset.sum_const_zero, e.apply_symm_apply] at h0
  have hsum : ∑ i : Fin 4, (Pi.single j (1 : ℝ) : V) i * eval (e x) (pderiv i P) =
      eval (e x) (pderiv j P) := by
    simp [Pi.single_apply]
  rw [hsum] at h0
  exact hj h0.symm

private theorem exists_normalizing_equiv {P : MvPolynomial (Fin 4) ℝ}
    (hP : IsSmoothHomogSurface 3 P) (v₀ : V) (hv₀ : v₀ ≠ 0) (hPv₀ : eval v₀ P = 0) :
    ∃ e : V ≃ₗ[ℝ] V,
      e (Pi.single 0 1) = v₀ ∧
      eval (Pi.single 0 1) (substLin e P) = 0 ∧
      (∀ j : Fin 4, eval (Pi.single 0 1) (pderiv j (substLin e P)) = if j = 1 then 1 else 0) := by
  let g : V := fun i => eval v₀ (pderiv i P)
  let φ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i : Fin 4, v i * g i
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
  have hφv₀ : φ v₀ = 0 := by
    change ∑ i : Fin 4, v₀ i * eval v₀ (pderiv i P) = 0
    rw [eval_euler hP.1 v₀, hPv₀, mul_zero]
  obtain ⟨i₀, hi₀⟩ := real_smooth_of_smooth hP v₀ hv₀
  have hgi₀ : g i₀ ≠ 0 := hi₀
  let e₁ : V := (g i₀)⁻¹ • Pi.single i₀ (1 : ℝ)
  have hφe₁ : φ e₁ = 1 := by
    change ∑ i : Fin 4, ((g i₀)⁻¹ * (Pi.single i₀ (1 : ℝ) : V) i) * g i = 1
    simp [Pi.single_apply, inv_mul_cancel₀ hgi₀]
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • e₁, ?_⟩
    rw [map_smul, hφe₁, smul_eq_mul, mul_one]
  let K : Submodule ℝ V := LinearMap.ker φ
  have hKdim : Module.finrank ℝ K = 3 := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr
    change Module.finrank ℝ (LinearMap.ker φ) = 3
    omega
  let kv₀ : K := ⟨v₀, hφv₀⟩
  have hkv₀ : kv₀ ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
  let S : Submodule ℝ K := Submodule.span ℝ {kv₀}
  have hSdim : Module.finrank ℝ S = 1 := finrank_span_singleton hkv₀
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hTdim : Module.finrank ℝ T = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hST
    rw [hSdim, hKdim] at hadd
    omega
  have : Module.Free ℝ T := Module.Free.of_divisionRing ℝ T
  obtain ⟨bT⟩ : Nonempty (Module.Basis (Fin 2) ℝ T) := ⟨Module.finBasisOfFinrankEq ℝ T hTdim⟩
  let vecs : Fin 4 → V := ![v₀, e₁, (bT 0 : K).1, (bT 1 : K).1]
  have hφvecs : ∀ j : Fin 4, φ (vecs j) = if j = 1 then 1 else 0 := by
    intro j
    fin_cases j
    · simpa [vecs] using hφv₀
    · simpa [vecs] using hφe₁
    · simp [vecs, K]
    · simp [vecs, K]
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hφc : φ (∑ j : Fin 4, c j • vecs j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hφc
    have hc1 : c 1 = 0 := by
      simp only [map_smul, hφvecs, smul_eq_mul, Fin.sum_univ_four] at hφc
      simpa using hφc
    have hsumK : c 0 • kv₀ + (c 2 • (bT 0 : K) + c 3 • (bT 1 : K)) = 0 := by
      apply Subtype.ext
      have h4 : c 0 • v₀ + c 1 • e₁ + c 2 • (bT 0 : K).1 + c 3 • (bT 1 : K).1 = 0 := by
        simpa [Fin.sum_univ_four, vecs] using hc
      rw [hc1, zero_smul, add_zero] at h4
      simpa [add_assoc] using h4
    have hmemS : c 0 • kv₀ ∈ S := Submodule.smul_mem S _ (Submodule.subset_span rfl)
    have hmemT : c 2 • (bT 0 : K) + c 3 • (bT 1 : K) ∈ T :=
      Submodule.add_mem T (Submodule.smul_mem T _ (bT 0).2) (Submodule.smul_mem T _ (bT 1).2)
    have hS0 : c 0 • kv₀ = 0 := by
      have hneg : c 0 • kv₀ = -(c 2 • (bT 0 : K) + c 3 • (bT 1 : K)) := eq_neg_of_add_eq_zero_left hsumK
      have hmemST : c 0 • kv₀ ∈ S ⊓ T := ⟨hmemS, hneg ▸ Submodule.neg_mem T hmemT⟩
      rw [hST.inf_eq_bot] at hmemST
      exact hmemST
    have hc0 : c 0 = 0 := (smul_eq_zero.1 hS0).resolve_right hkv₀
    have hT0 : c 2 • bT 0 + c 3 • bT 1 = 0 := by
      apply Subtype.ext
      rw [hc0, zero_smul, zero_add] at hsumK
      exact hsumK
    have hrepr := congrArg (fun x => bT.repr x) hT0
    have hc2 : c 2 = 0 := by
      have := congrArg (fun f => f 0) hrepr
      simpa [map_add, map_smul, bT.repr_self] using this
    have hc3 : c 3 = 0 := by
      have := congrArg (fun f => f 1) hrepr
      simpa [map_add, map_smul, bT.repr_self] using this
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 4) ℝ V, ∀ j : Fin 4, b j = vecs j :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, Module.finrank_fin_fun]),
      fun j => by simp⟩
  let e : V ≃ₗ[ℝ] V := b.equivFun.symm
  have he_single : ∀ j : Fin 4, e (Pi.single j 1) = vecs j := by
    intro j
    have h1 : b.equivFun (b j) = Pi.single j 1 := by
      ext k
      simp [Pi.single_apply, eq_comm]
    calc
      e (Pi.single j 1) = b.equivFun.symm (b.equivFun (b j)) := by rw [h1]
      _ = b j := b.equivFun.symm_apply_apply (b j)
      _ = vecs j := hb j
  refine ⟨e, ?_, ?_, ?_⟩
  · simpa [vecs] using he_single 0
  · rw [eval_substLin, he_single 0]
    simpa [vecs] using hPv₀
  · intro j
    have hder := deriv_substLin e P (Pi.single 0 1) (Pi.single j 1)
    have hlhs : ∑ i : Fin 4, (Pi.single j (1 : ℝ) : V) i *
        eval (Pi.single 0 1) (pderiv i (substLin e P)) =
        eval (Pi.single 0 1) (pderiv j (substLin e P)) := by
      simp [Pi.single_apply]
    rw [hlhs, he_single 0, he_single j] at hder
    simpa [vecs, φ, g] using hder.trans (hφvecs j)

private theorem finSuccEquiv_monomial_decomp (m : Fin 4 →₀ ℕ) (a : ℝ) :
    finSuccEquiv ℝ 3 (monomial m a) =
      Polynomial.C (C a * ∏ j : Fin 3, X j ^ m j.succ) * Polynomial.X ^ m 0 := by
  have hC : finSuccEquiv ℝ 3 (C a) = Polynomial.C (C a) := by
    simp [finSuccEquiv_apply]
  rw [monomial_eq, map_mul, hC, Finsupp.prod_of_support_subset m
    (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_succ, map_mul,
    map_pow, finSuccEquiv_X_zero, map_prod]
  have hsucc : ∏ j : Fin 3, finSuccEquiv ℝ 3 (X j.succ ^ m j.succ) =
      Polynomial.C (∏ j : Fin 3, X j ^ m j.succ) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, finSuccEquiv_X_succ, map_pow]
  rw [hsucc, map_mul]
  ring

private theorem finSuccEquiv_coeff_homog {d : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous d) (k : ℕ) :
    ((finSuccEquiv ℝ 3 P).coeff k).IsHomogeneous (d - k) ∧
    (d < k → (finSuccEquiv ℝ 3 P).coeff k = 0) := by
  rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  constructor
  · refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    rw [finSuccEquiv_monomial_decomp, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hkm
    · subst hkm
      have hdeg : ∑ i : Fin 4, m i = d := sum_eq_of_isHomogeneous hP hm
      have htail : ∑ j : Fin 3, m j.succ = d - m 0 := by
        rw [Fin.sum_univ_succ] at hdeg
        omega
      have hprod : (∏ j : Fin 3, (X j : MvPolynomial (Fin 3) ℝ) ^ m j.succ).IsHomogeneous
          (∑ j : Fin 3, m j.succ) :=
        IsHomogeneous.prod _ _ _ fun j _ => by simpa using (isHomogeneous_X ℝ j).pow (m j.succ)
      rw [htail] at hprod
      simpa using (isHomogeneous_C (Fin 3) (coeff m P)).mul hprod
    · exact isHomogeneous_zero _ _ _
  · intro hdk
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [finSuccEquiv_monomial_decomp, Polynomial.coeff_C_mul_X_pow]
    have hdeg : ∑ i : Fin 4, m i = d := sum_eq_of_isHomogeneous hP hm
    have hm0 : m 0 ≤ d := by
      rw [Fin.sum_univ_succ] at hdeg
      omega
    have hne : k ≠ m 0 := by omega
    simp [hne]

private theorem eval_linear3 {L : MvPolynomial (Fin 3) ℝ} (hL : L.IsHomogeneous 1)
    (y : Fin 3 → ℝ) : eval y L = ∑ j : Fin 3, y j * eval (Pi.single j 1) L := by
  have heul : ∑ j : Fin 3, y j * eval y (pderiv j L) = eval y L := by
    simpa using congrArg (eval y) hL.sum_X_mul_pderiv
  have hconst : ∀ j : Fin 3, ∀ z : Fin 3 → ℝ, eval z (pderiv j L) = (pderiv j L).coeff 0 := by
    intro j z
    have h0 : (pderiv j L).IsHomogeneous 0 := hL.pderiv
    have htd : (pderiv j L).totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (Fin 3)).2 h0
    conv_lhs => rw [totalDegree_eq_zero_iff_eq_C.1 htd]
    rw [eval_C]
  rw [← heul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : eval (Pi.single j 1) L = (pderiv j L).coeff 0 := by
    have he := congrArg (eval (Pi.single j 1)) hL.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, hconst] at he
    simpa [Pi.single_apply] using he.symm
  rw [hconst j y, hj]

private theorem cubic_normal_form {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.IsHomogeneous 3)
    (h0 : eval (Pi.single 0 1) P = 0)
    (hgrad : ∀ j : Fin 4, eval (Pi.single 0 1) (pderiv j P) = if j = 1 then 1 else 0) :
    ∃ Q C : MvPolynomial (Fin 3) ℝ,
      Q.IsHomogeneous 2 ∧ C.IsHomogeneous 3 ∧
      ∀ (t : ℝ) (y : Fin 3 → ℝ),
        eval (Fin.cons t y) P = y 0 * t ^ 2 + eval y Q * t + eval y C := by
  let p := finSuccEquiv ℝ 3 P
  let C3 := p.coeff 0
  let Q3 := p.coeff 1
  let L3 := p.coeff 2
  let A3 := p.coeff 3
  have hC3 : C3.IsHomogeneous 3 := (finSuccEquiv_coeff_homog hP 0).1
  have hQ3 : Q3.IsHomogeneous 2 := (finSuccEquiv_coeff_homog hP 1).1
  have hL3 : L3.IsHomogeneous 1 := (finSuccEquiv_coeff_homog hP 2).1
  have hA3 : A3.IsHomogeneous 0 := (finSuccEquiv_coeff_homog hP 3).1
  have hp_eq : p = Polynomial.C C3 + Polynomial.C Q3 * Polynomial.X +
      Polynomial.C L3 * Polynomial.X ^ 2 + Polynomial.C A3 * Polynomial.X ^ 3 := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    match k with
    | 0 => simp [C3]
    | 1 => simp [Q3]
    | 2 => simp [L3]
    | 3 => simp [A3]
    | k + 4 =>
      have hk := (finSuccEquiv_coeff_homog hP (k + 4)).2 (by omega)
      simp [p, hk]
  have heval : ∀ (t : ℝ) (y : Fin 3 → ℝ),
      eval (Fin.cons t y) P =
        eval y A3 * t ^ 3 + eval y L3 * t ^ 2 + eval y Q3 * t + eval y C3 := by
    intro t y
    rw [eval_eq_eval_mv_eval']
    change (p.map (eval y)).eval t = _
    rw [hp_eq]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  have hA3_zero : ∀ y : Fin 3 → ℝ, eval y A3 = 0 := by
    have htd : A3.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (Fin 3)).2 hA3
    have hA0 : eval (0 : Fin 3 → ℝ) A3 = 0 := by
      have h1 := heval 1 0
      have hcons : (Fin.cons (1 : ℝ) (0 : Fin 3 → ℝ) : V) = Pi.single 0 1 := by
        ext i; cases i using Fin.cases <;> simp
      rw [hcons, h0, eval_zero_of_homog hL3 (by omega), eval_zero_of_homog hQ3 (by omega),
        eval_zero_of_homog hC3 (by omega)] at h1
      linarith
    intro y
    rw [totalDegree_eq_zero_iff_eq_C.1 htd, eval_C] at hA0 ⊢
    exact hA0
  have hL3_val : ∀ j : Fin 3, eval (Pi.single j 1) L3 = if j = 0 then 1 else 0 := by
    intro j
    have hd1 := hasDerivAt_eval_line P (Pi.single 0 1) (Pi.single j.succ 1)
    have hsum : ∑ i : Fin 4, (Pi.single j.succ (1 : ℝ) : V) i *
        eval (Pi.single 0 1) (pderiv i P) = if j = 0 then 1 else 0 := by
      fin_cases j <;> simp [Pi.single_apply, hgrad]
    rw [hsum] at hd1
    have hfun : (fun s : ℝ => eval (Pi.single 0 1 + s • Pi.single j.succ 1) P) =
        (fun s : ℝ => eval (Pi.single j 1) L3 * s + eval (Pi.single j 1) Q3 * s ^ 2 +
          eval (Pi.single j 1) C3 * s ^ 3) := by
      ext s
      have hvec : (Pi.single 0 (1 : ℝ) + s • Pi.single j.succ (1 : ℝ) : V) =
          Fin.cons 1 (s • Pi.single j 1) := by
        ext i
        cases i using Fin.cases with
        | zero => simp
        | succ k => simp [Pi.single_apply]
      rw [hvec, heval, hA3_zero, eval_smul_homog hL3, eval_smul_homog hQ3, eval_smul_homog hC3]
      ring
    rw [hfun] at hd1
    have hd2 : HasDerivAt (fun s : ℝ => eval (Pi.single j 1) L3 * s +
        eval (Pi.single j 1) Q3 * s ^ 2 + eval (Pi.single j 1) C3 * s ^ 3)
        (eval (Pi.single j 1) L3) 0 := by
      have ha : HasDerivAt (fun s : ℝ => eval (Pi.single j 1) L3 * s)
          (eval (Pi.single j 1) L3) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (eval (Pi.single j 1) L3)
      have hb : HasDerivAt (fun s : ℝ => eval (Pi.single j 1) Q3 * s ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (eval (Pi.single j 1) Q3))
      have hc : HasDerivAt (fun s : ℝ => eval (Pi.single j 1) C3 * s ^ 3) 0 0 := by
        simpa using ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (eval (Pi.single j 1) C3))
      have h := (ha.add hb).add hc
      rw [add_zero, add_zero] at h
      exact h
    exact (hd2.unique hd1)
  refine ⟨Q3, C3, hQ3, hC3, fun t y => ?_⟩
  rw [heval, hA3_zero, zero_mul, zero_add, eval_linear3 hL3]
  have hLy : ∑ j : Fin 3, y j * eval (Pi.single j 1) L3 = y 0 := by
    simp [hL3_val]
  rw [hLy]

private noncomputable def linePoly (R : MvPolynomial (Fin 3) ℝ) (p w : Fin 3 → ℝ) : Polynomial ℝ :=
  aeval (fun i : Fin 3 => Polynomial.C (p i) + Polynomial.C (w i) * Polynomial.X) R

private theorem eval_linePoly (R : MvPolynomial (Fin 3) ℝ) (p w : Fin 3 → ℝ) (t : ℝ) :
    (linePoly R p w).eval t = eval (fun i => p i + t * w i) R := by
  have h : (Polynomial.evalRingHom t).comp
      (aeval (fun i : Fin 3 => Polynomial.C (p i) + Polynomial.C (w i) * Polynomial.X)).toRingHom =
      eval (fun i => p i + t * w i) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp; ring
  exact DFunLike.congr_fun h R

private theorem linePoly_natDegree_le_and_coeff {d : ℕ} {R : MvPolynomial (Fin 3) ℝ}
    (hR : R.IsHomogeneous d) (p w : Fin 3 → ℝ) :
    (linePoly R p w).natDegree ≤ d ∧ (linePoly R p w).coeff d = eval w R := by
  let f : Fin 3 → Polynomial ℝ := fun i => Polynomial.C (p i) + Polynomial.C (w i) * Polynomial.X
  have hf_deg : ∀ i, (f i).natDegree ≤ 1 := fun i => by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hf_coeff1 : ∀ i, (f i).coeff 1 = w i := fun i => by
    simp [f, Polynomial.coeff_C]
  have hpow_deg : ∀ (i : Fin 3) (k : ℕ), (f i ^ k).natDegree ≤ k := fun i k =>
    le_trans (Polynomial.natDegree_pow_le) (by simpa using Nat.mul_le_mul_left k (hf_deg i))
  have hpow_coeff : ∀ (i : Fin 3) (k : ℕ), (f i ^ k).coeff k = w i ^ k := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (k, 1)]
      · rw [ih, hf_coeff1, pow_succ]
      · intro x hx hxk
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases h2 : 1 < x.2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf_deg i) h2), mul_zero]
        · have h1 : k < x.1 := by
            rcases x with ⟨a, b⟩
            dsimp at hx hxk h2
            by_contra hle
            exact hxk (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg i k) h1),
            zero_mul]
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)).elim
  have hprod_deg : ∀ (s : Finset (Fin 3)) (m : Fin 3 → ℕ),
      (∏ i ∈ s, f i ^ m i).natDegree ≤ ∑ i ∈ s, m i := by
    intro s m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (hpow_deg a (m a)) ih)
  have hprod_coeff : ∀ (s : Finset (Fin 3)) (m : Fin 3 → ℕ),
      (∏ i ∈ s, f i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, w i ^ m i := by
    intro s m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (m a, ∑ i ∈ s, m i)]
      · rw [hpow_coeff, ih]
      · intro x hx hxk
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases h1 : m a < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg a (m a)) h1),
            zero_mul]
        · have h2 : ∑ i ∈ s, m i < x.2 := by
            rcases x with ⟨u, v⟩
            dsimp at hx hxk h1
            by_contra hle
            exact hxk (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hprod_deg s m) h2),
            mul_zero]
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)).elim
  have hmon : ∀ m ∈ R.support,
      (aeval f (monomial m (coeff m R))).natDegree ≤ d ∧
      (aeval f (monomial m (coeff m R))).coeff d = coeff m R * ∏ i : Fin 3, w i ^ m i := by
    intro m hm
    have hdeg : ∑ i : Fin 3, m i = d := sum_eq_of_isHomogeneous hR hm
    simp only [monomial_eq, map_mul, aeval_C, map_finsuppProd, map_pow, aeval_X]
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    constructor
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg ▸ hprod_deg Finset.univ m)
    · rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, ← hdeg, hprod_coeff Finset.univ m]
  constructor
  · rw [linePoly, R.as_sum, map_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (hmon m hm).1
  · conv_lhs => rw [linePoly, R.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [eval_eq']
    exact Finset.sum_congr rfl fun m hm => (hmon m hm).2

private theorem quartic_four_sign_changes_absurd (g : Polynomial ℝ)
    (hdeg : g.natDegree ≤ 4) (hc4 : 0 ≤ g.coeff 4)
    {τm τ₀ τp : ℝ} (h1 : τm < 0) (h2 : 0 < τ₀) (h3 : τ₀ < 1) (h4 : 1 < τp)
    (hgm : g.eval τm < 0) (hg0 : 0 < g.eval 0) (hg₀ : g.eval τ₀ < 0)
    (hg1 : 0 < g.eval 1) (hgp : g.eval τp < 0) : False := by
  have hcont : Continuous fun t => g.eval t := g.continuous
  obtain ⟨r₁, ⟨hr₁a, hr₁b⟩, hgr₁⟩ :=
    intermediate_value_Icc h1.le hcont.continuousOn ⟨hgm.le, hg0.le⟩
  obtain ⟨r₂, ⟨hr₂a, hr₂b⟩, hgr₂⟩ :=
    intermediate_value_Icc' h2.le hcont.continuousOn ⟨hg₀.le, hg0.le⟩
  obtain ⟨r₃, ⟨hr₃a, hr₃b⟩, hgr₃⟩ :=
    intermediate_value_Icc h3.le hcont.continuousOn ⟨hg₀.le, hg1.le⟩
  obtain ⟨r₄, ⟨hr₄a, hr₄b⟩, hgr₄⟩ :=
    intermediate_value_Icc' h4.le hcont.continuousOn ⟨hgp.le, hg1.le⟩
  have hr₁_lt : r₁ < 0 := lt_of_le_of_ne hr₁b (fun h => by rw [h] at hgr₁; linarith)
  have hr₂_gt : 0 < r₂ := lt_of_le_of_ne hr₂a (fun h => by rw [← h] at hgr₂; linarith)
  have hr₂_lt : r₂ < τ₀ := lt_of_le_of_ne hr₂b (fun h => by rw [h] at hgr₂; linarith)
  have hr₃_gt : τ₀ < r₃ := lt_of_le_of_ne hr₃a (fun h => by rw [← h] at hgr₃; linarith)
  have hr₃_lt : r₃ < 1 := lt_of_le_of_ne hr₃b (fun h => by rw [h] at hgr₃; linarith)
  have hr₄_gt : 1 < r₄ := lt_of_le_of_ne hr₄a (fun h => by rw [← h] at hgr₄; linarith)
  have hr₄_lt : r₄ < τp := lt_of_le_of_ne hr₄b (fun h => by rw [h] at hgr₄; linarith)
  obtain ⟨g₁, hg_eq1⟩ := Polynomial.dvd_iff_isRoot.2 hgr₁
  have hg₁_r₂ : g₁.IsRoot r₂ := by
    have := congrArg (Polynomial.eval r₂) hg_eq1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hgr₂] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by linarith)
  obtain ⟨g₂, hg_eq2⟩ := Polynomial.dvd_iff_isRoot.2 hg₁_r₂
  have hg₂_r₃ : g₂.IsRoot r₃ := by
    have := congrArg (Polynomial.eval r₃) (hg_eq1.trans (by rw [hg_eq2]))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hgr₃] at this
    have hne1 : r₃ - r₁ ≠ 0 := by linarith
    have hne2 : r₃ - r₂ ≠ 0 := by linarith
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hne1)).resolve_left hne2
  obtain ⟨g₃, hg_eq3⟩ := Polynomial.dvd_iff_isRoot.2 hg₂_r₃
  have hg₃_r₄ : g₃.IsRoot r₄ := by
    have := congrArg (Polynomial.eval r₄) (hg_eq1.trans (by rw [hg_eq2, hg_eq3]))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hgr₄] at this
    have hne1 : r₄ - r₁ ≠ 0 := by linarith
    have hne2 : r₄ - r₂ ≠ 0 := by linarith
    have hne3 : r₄ - r₃ ≠ 0 := by linarith
    exact (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hne1)).resolve_left
      hne2)).resolve_left hne3
  obtain ⟨q, hg_eq4⟩ := Polynomial.dvd_iff_isRoot.2 hg₃_r₄
  let L : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
    (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄)
  have hg_fac : g = L * q := by
    rw [hg_eq1, hg_eq2, hg_eq3, hg_eq4]
    dsimp [L]
    ring
  have hL_monic : L.Monic :=
    (((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
      (Polynomial.monic_X_sub_C r₃)).mul (Polynomial.monic_X_sub_C r₄)
  have hL_deg : L.natDegree = 4 := by
    dsimp [L]
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂) |>.mul
        (Polynomial.monic_X_sub_C r₃)).ne_zero (Polynomial.monic_X_sub_C r₄).ne_zero,
      Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).ne_zero
        (Polynomial.monic_X_sub_C r₃).ne_zero,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r₁).ne_zero
        (Polynomial.monic_X_sub_C r₂).ne_zero]
    simp
  have hg_ne : g ≠ 0 := fun h0 => by simp [h0] at hg0
  have hq_ne : q ≠ 0 := fun h0 => hg_ne (by simp [hg_fac, h0])
  have hq_deg : q.natDegree = 0 := by
    have := Polynomial.natDegree_mul hL_monic.ne_zero hq_ne
    rw [← hg_fac, hL_deg] at this
    omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 hq_deg
  have hc_ne : c ≠ 0 := fun h0 => hq_ne (by simp [h0])
  have hc_eq : g.coeff 4 = c := by
    rw [hg_fac, Polynomial.coeff_mul_C, ← hL_deg, hL_monic.coeff_natDegree, one_mul]
  have hc_pos : 0 < c := lt_of_le_of_ne (hc_eq ▸ hc4) hc_ne.symm
  have hpos : 0 < g.eval τp := by
    rw [hg_fac]
    dsimp [L]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have d1 : 0 < τp - r₁ := by linarith
    have d2 : 0 < τp - r₂ := by linarith
    have d3 : 0 < τp - r₃ := by linarith
    have d4 : 0 < τp - r₄ := by linarith
    positivity
  linarith

private def Hplane : Set RP3 :=
  {q : RP3 | ∀ x : NZVec, mkRP x = q → x.1 1 = 0}

private theorem mem_Hplane_iff (x : NZVec) :
    mkRP x ∈ Hplane ↔ x.1 1 = 0 := by
  constructor
  · intro h; exact h x rfl
  · intro hx y hy
    obtain ⟨c, _, hxy⟩ := mkRP_exact hy.symm
    rw [hxy 1, hx, mul_zero]

private theorem connectedComponents_mk_eq_of_path {X : Type*} [TopologicalSpace X]
    {a b : X} {s : Set ℝ} (hs : IsPreconnected s) (f : s → X) (hf : Continuous f)
    (t₀ t₁ : s) (h0 : f t₀ = a) (h1 : f t₁ = b) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hpre : IsPreconnected (range f) := isPreconnected_range hf
  have hsub : range f ⊆ connectedComponent a :=
    hpre.subset_connectedComponent ⟨t₀, h0⟩
  have hb : b ∈ connectedComponent a := hsub ⟨t₁, h1⟩
  exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hb)

private theorem tangent_plane_le_two {P : MvPolynomial (Fin 4) ℝ}
    {Q C : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous 3) (hQ : Q.IsHomogeneous 2) (hC : C.IsHomogeneous 3)
    (hform : ∀ (t : ℝ) (y : Fin 3 → ℝ),
      eval (Fin.cons t y) P = y 0 * t ^ 2 + eval y Q * t + eval y C) :
    ∃ p₀ p₁ : realZeroSet P, ∀ q : realZeroSet P, q.1 ∈ Hplane →
      ConnectedComponents.mk q = ConnectedComponents.mk p₀ ∨
      ConnectedComponents.mk q = ConnectedComponents.mk p₁ := by
  have hp0_ne : (![1, 0, 0, 0] : V) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hp0_mem : mkRP ⟨![1, 0, 0, 0], hp0_ne⟩ ∈ realZeroSet P := by
    rw [mem_realZeroSet_iff hP]
    dsimp only
    have hcons : (![1, 0, 0, 0] : V) = Fin.cons 1 (0 : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> rfl
    rw [hcons, hform, eval_zero_of_homog hQ (by omega), eval_zero_of_homog hC (by omega)]
    simp
  let p₀ : realZeroSet P := ⟨mkRP ⟨![1, 0, 0, 0], hp0_ne⟩, hp0_mem⟩
  have zero_q_conn : ∀ (x₀ u₀ v₀ : ℝ) (hne : (![x₀, 0, u₀, v₀] : V) ≠ 0)
      (hmem : mkRP ⟨![x₀, 0, u₀, v₀], hne⟩ ∈ realZeroSet P)
      (hQ0 : eval ![0, u₀, v₀] Q = 0),
      ConnectedComponents.mk (⟨mkRP ⟨![x₀, 0, u₀, v₀], hne⟩, hmem⟩ :
        realZeroSet P) = ConnectedComponents.mk p₀ := by
    intro x₀ u₀ v₀ hne hmem hQ0
    by_cases huv : u₀ = 0 ∧ v₀ = 0
    · rcases huv with ⟨rfl, rfl⟩
      have hx0 : x₀ ≠ 0 := fun h => hne (by ext i; fin_cases i <;> simp [h])
      apply congrArg ConnectedComponents.mk
      apply Subtype.ext
      exact mkRP_sound ⟨x₀⁻¹, inv_ne_zero hx0, fun i => by
        fin_cases i <;> simp [inv_mul_cancel₀ hx0]⟩
    · have hC0 : eval ![0, u₀, v₀] C = 0 := by
        have hv := (mem_realZeroSet_iff hP _).1 hmem
        dsimp only at hv
        have hcons : (![x₀, 0, u₀, v₀] : V) = Fin.cons x₀ ![0, u₀, v₀] := by
          ext i; fin_cases i <;> simp
        rw [hcons, hform, hQ0] at hv
        simpa using hv
      let γ : ℝ → V := fun s => ![(1 - s) * x₀ + s, 0, (1 - s) * u₀, (1 - s) * v₀]
      have hγ_ne : ∀ s : Icc (0 : ℝ) 1, γ s.1 ≠ 0 := by
        intro s h0
        by_cases hs1 : s.1 = 1
        · have := congrFun h0 0
          simp [γ, hs1] at this
        · have h1s : 1 - s.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
          have hu : u₀ = 0 := (mul_eq_zero.1 (by simpa [γ] using congrFun h0 2)).resolve_left h1s
          have hv : v₀ = 0 := (mul_eq_zero.1 (by simpa [γ] using congrFun h0 3)).resolve_left h1s
          exact huv ⟨hu, hv⟩
      have hγ_mem : ∀ s : Icc (0 : ℝ) 1,
          mkRP ⟨γ s.1, hγ_ne s⟩ ∈ realZeroSet P := by
        intro s
        rw [mem_realZeroSet_iff hP]
        dsimp only
        have hcons : γ s.1 = Fin.cons ((1 - s.1) * x₀ + s.1) ((1 - s.1) • ![0, u₀, v₀]) := by
          ext i; fin_cases i <;> simp [γ]
        rw [hcons, hform, eval_smul_homog hQ, eval_smul_homog hC, hQ0, hC0]
        simp
      let f : Icc (0 : ℝ) 1 → realZeroSet P := fun s =>
        ⟨mkRP ⟨γ s.1, hγ_ne s⟩, hγ_mem s⟩
      have hf : Continuous f := by
        refine Continuous.subtype_mk ?_ _
        refine mkRP_cont.comp (Continuous.subtype_mk ?_ _)
        refine continuous_pi fun i => ?_
        fin_cases i <;> dsimp [γ] <;> fun_prop
      exact connectedComponents_mk_eq_of_path isPreconnected_Icc f hf
        ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
        (Subtype.ext (congrArg mkRP (Subtype.ext (by ext i; fin_cases i <;> simp [γ]))))
        (Subtype.ext (congrArg mkRP (Subtype.ext (by ext i; fin_cases i <;> simp [γ]))))
  by_cases hroot : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ eval ![0, u, v] Q = 0
  · obtain ⟨u₁, v₁, huv₁, hQ₁⟩ := hroot
    refine ⟨p₀, p₀, fun q hqH => Or.inl ?_⟩
    obtain ⟨x, hx⟩ := mkRP_surjective q.1
    have hx1 : x.1 1 = 0 := (mem_Hplane_iff x).1 (hx ▸ hqH)
    let x₀ := x.1 0
    let u₀ := x.1 2
    let v₀ := x.1 3
    have hxvec : x.1 = ![x₀, 0, u₀, v₀] := by
      ext i; fin_cases i <;> simp [x₀, u₀, v₀, hx1]
    have hne : (![x₀, 0, u₀, v₀] : V) ≠ 0 := hxvec ▸ x.2
    have hqeq : q = ⟨mkRP ⟨![x₀, 0, u₀, v₀], hne⟩, by
      have : mkRP ⟨![x₀, 0, u₀, v₀], hne⟩ = q.1 := by
        rw [← hx]; exact congrArg mkRP (Subtype.ext hxvec.symm)
      rw [this]; exact q.2⟩ := by
      apply Subtype.ext
      change q.1 = mkRP ⟨![x₀, 0, u₀, v₀], hne⟩
      rw [← hx]; exact congrArg mkRP (Subtype.ext hxvec)
    rw [hqeq]
    by_cases hQ0 : eval ![0, u₀, v₀] Q = 0
    · exact zero_q_conn x₀ u₀ v₀ hne _ hQ0
    · have hqeval : x₀ * eval ![0, u₀, v₀] Q + eval ![0, u₀, v₀] C = 0 := by
        have hv : eval ![x₀, 0, u₀, v₀] P = 0 := by
          have := q.2
          rw [← hx, mem_realZeroSet_iff hP, hxvec] at this
          exact this
        have hcons : (![x₀, 0, u₀, v₀] : V) = Fin.cons x₀ ![0, u₀, v₀] := by
          ext i; fin_cases i <;> simp
        rw [hcons, hform] at hv
        simpa [mul_comm] using hv
      let pvec : Fin 3 → ℝ := ![0, u₀, v₀]
      let wvec : Fin 3 → ℝ := ![0, u₁ - u₀, v₁ - v₀]
      let aPoly : Polynomial ℝ := linePoly Q pvec wvec
      let bPoly : Polynomial ℝ := linePoly C pvec wvec
      have ha_eval : ∀ s : ℝ, aPoly.eval s = eval ![0, (1 - s) * u₀ + s * u₁, (1 - s) * v₀ + s * v₁] Q := by
        intro s
        rw [eval_linePoly]
        have hvec : (fun i : Fin 3 => pvec i + s * wvec i) =
            ![0, (1 - s) * u₀ + s * u₁, (1 - s) * v₀ + s * v₁] := by
          ext i; fin_cases i <;> simp [pvec, wvec] <;> ring
        rw [hvec]
      have hb_eval : ∀ s : ℝ, bPoly.eval s = eval ![0, (1 - s) * u₀ + s * u₁, (1 - s) * v₀ + s * v₁] C := by
        intro s
        rw [eval_linePoly]
        have hvec : (fun i : Fin 3 => pvec i + s * wvec i) =
            ![0, (1 - s) * u₀ + s * u₁, (1 - s) * v₀ + s * v₁] := by
          ext i; fin_cases i <;> simp [pvec, wvec] <;> ring
        rw [hvec]
      have ha0 : aPoly.eval 0 ≠ 0 := by simpa [ha_eval] using hQ0
      have ha1 : aPoly.eval 1 = 0 := by simpa [ha_eval] using hQ₁
      have ha_ne : aPoly ≠ 0 := fun h => ha0 (by simp [h])
      have hα_ne : ∀ s : ℝ, ((1 - s) * u₀ + s * u₁ ≠ 0 ∨ (1 - s) * v₀ + s * v₁ ≠ 0) := by
        intro s
        by_contra h0
        push Not at h0
        rcases h0 with ⟨hu, hv⟩
        by_cases hs1 : s = 1
        · subst hs1
          simp at hu hv
          exact huv₁.elim (fun h => h hu) (fun h => h hv)
        · have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
          have hvec : (![0, u₀, v₀] : Fin 3 → ℝ) = (-(s / (1 - s))) • ![0, u₁, v₁] := by
            ext i
            fin_cases i
            · simp
            · simp; field_simp; linarith
            · simp; field_simp; linarith
          apply hQ0
          rw [hvec, eval_smul_homog hQ, hQ₁, mul_zero]
      let Rset : Finset ℝ := aPoly.roots.toFinset.filter (fun r => 0 < r ∧ r ≤ 1)
      have hRset : Rset.Nonempty := by
        refine ⟨1, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ?_, zero_lt_one, le_refl 1⟩⟩
        exact (Polynomial.mem_roots ha_ne).2 ha1
      let s₁ : ℝ := Rset.min' hRset
      have hs₁_mem : s₁ ∈ Rset := Finset.min'_mem Rset hRset
      have hs₁_pos : 0 < s₁ := (Finset.mem_filter.1 hs₁_mem).2.1
      have hs₁_le1 : s₁ ≤ 1 := (Finset.mem_filter.1 hs₁_mem).2.2
      have ha_s₁ : aPoly.eval s₁ = 0 :=
        (Polynomial.mem_roots ha_ne).1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hs₁_mem).1)
      have ha_nz : ∀ s ∈ Ico 0 s₁, aPoly.eval s ≠ 0 := by
        intro s hs h0
        by_cases hs0 : s = 0
        · exact ha0 (hs0 ▸ h0)
        · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have hmem : s ∈ Rset := Finset.mem_filter.2
            ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_roots ha_ne).2 h0), hspos,
              le_trans hs.2.le hs₁_le1⟩
          have hle := Finset.min'_le Rset s hmem
          linarith [hs.2]
      have hAB : ∃ A B : Polynomial ℝ,
          (∀ s : ℝ, A.eval s * bPoly.eval s = B.eval s * aPoly.eval s) ∧
          (∀ s ∈ Ico 0 s₁, A.eval s ≠ 0) ∧
          (A.eval s₁ ≠ 0 ∨ B.eval s₁ ≠ 0) := by
        by_cases hb0 : bPoly = 0
        · refine ⟨1, 0, fun s => by simp [hb0], fun _ _ => by simp, Or.inl (by simp)⟩
        · let k := aPoly.rootMultiplicity s₁
          let j := bPoly.rootMultiplicity s₁
          let m := min k j
          have hdvdA : (Polynomial.X - Polynomial.C s₁) ^ m ∣ aPoly :=
            dvd_trans (pow_dvd_pow _ (min_le_left k j)) (Polynomial.pow_rootMultiplicity_dvd aPoly s₁)
          have hdvdB : (Polynomial.X - Polynomial.C s₁) ^ m ∣ bPoly :=
            dvd_trans (pow_dvd_pow _ (min_le_right k j)) (Polynomial.pow_rootMultiplicity_dvd bPoly s₁)
          obtain ⟨A, hA⟩ := hdvdA
          obtain ⟨B, hB⟩ := hdvdB
          refine ⟨A, B, ?_, ?_, ?_⟩
          · intro s
            have := congrArg (Polynomial.eval s) (show A * bPoly = B * aPoly by
              rw [hA, hB]; ring)
            simpa using this
          · intro s hs hAs
            apply ha_nz s hs
            rw [hA, Polynomial.eval_mul, hAs, mul_zero]
          · by_cases hkj : k ≤ j
            · left
              intro hAs₁
              have hd1 : Polynomial.X - Polynomial.C s₁ ∣ A := Polynomial.dvd_iff_isRoot.2 hAs₁
              have hmk : m = k := min_eq_left hkj
              have hdvd : (Polynomial.X - Polynomial.C s₁) ^ (k + 1) ∣ aPoly := by
                obtain ⟨A', rfl⟩ := hd1
                refine ⟨A', ?_⟩
                rw [hA, hmk, pow_succ]
                ring
              exact (Polynomial.pow_rootMultiplicity_not_dvd ha_ne s₁) hdvd
            · right
              intro hBs₁
              have hd1 : Polynomial.X - Polynomial.C s₁ ∣ B := Polynomial.dvd_iff_isRoot.2 hBs₁
              have hmj : m = j := min_eq_right (le_of_not_ge hkj)
              have hdvd : (Polynomial.X - Polynomial.C s₁) ^ (j + 1) ∣ bPoly := by
                obtain ⟨B', rfl⟩ := hd1
                refine ⟨B', ?_⟩
                rw [hB, hmj, pow_succ]
                ring
              exact (Polynomial.pow_rootMultiplicity_not_dvd hb0 s₁) hdvd
      obtain ⟨A, B, hAB_eq, hA_nz, hAB_s₁⟩ := hAB
      let α₁ : ℝ → ℝ := fun s => (1 - s) * u₀ + s * u₁
      let α₂ : ℝ → ℝ := fun s => (1 - s) * v₀ + s * v₁
      let γ : ℝ → V := fun s => ![-B.eval s, 0, A.eval s * α₁ s, A.eval s * α₂ s]
      have hγ_ne : ∀ s : Icc 0 s₁, γ s.1 ≠ 0 := by
        intro s h0
        have hB0 : B.eval s.1 = 0 := by
          have := congrFun h0 0; simp [γ] at this; exact this
        have hAα₁ : A.eval s.1 * α₁ s.1 = 0 := by simpa [γ] using congrFun h0 2
        have hAα₂ : A.eval s.1 * α₂ s.1 = 0 := by simpa [γ] using congrFun h0 3
        have hA0 : A.eval s.1 = 0 := by
          rcases hα_ne s.1 with hα | hα
          · exact (mul_eq_zero.1 hAα₁).resolve_right hα
          · exact (mul_eq_zero.1 hAα₂).resolve_right hα
        by_cases hs : s.1 = s₁
        · rw [hs] at hA0 hB0
          exact hAB_s₁.elim (fun h => h hA0) (fun h => h hB0)
        · exact hA_nz s.1 ⟨s.2.1, lt_of_le_of_ne s.2.2 hs⟩ hA0
      have hγ_mem : ∀ s : Icc 0 s₁,
          mkRP ⟨γ s.1, hγ_ne s⟩ ∈ realZeroSet P := by
        intro s
        rw [mem_realZeroSet_iff hP]
        dsimp only
        have hcons : γ s.1 = Fin.cons (-B.eval s.1) (A.eval s.1 • ![0, α₁ s.1, α₂ s.1]) := by
          ext i; fin_cases i <;> simp [γ]
        rw [hcons, hform, eval_smul_homog hQ, eval_smul_homog hC, ← ha_eval, ← hb_eval]
        have hmul := hAB_eq s.1
        have : A.eval s.1 ^ 2 * aPoly.eval s.1 * (-B.eval s.1) +
            A.eval s.1 ^ 3 * bPoly.eval s.1 =
            A.eval s.1 ^ 2 * (A.eval s.1 * bPoly.eval s.1 - B.eval s.1 * aPoly.eval s.1) := by
          ring
        simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_mul, zero_add]
        rw [this, hmul, sub_self, mul_zero]
      let f : Icc 0 s₁ → realZeroSet P := fun s =>
        ⟨mkRP ⟨γ s.1, hγ_ne s⟩, hγ_mem s⟩
      have hf : Continuous f := by
        refine Continuous.subtype_mk ?_ _
        refine mkRP_cont.comp (Continuous.subtype_mk ?_ _)
        refine continuous_pi fun i => ?_
        fin_cases i <;> dsimp [γ, α₁, α₂] <;> fun_prop
      have h0_eq : f ⟨0, left_mem_Icc.2 hs₁_pos.le⟩ =
          ⟨mkRP ⟨![x₀, 0, u₀, v₀], hne⟩, by
            have : mkRP ⟨![x₀, 0, u₀, v₀], hne⟩ = q.1 := by
              rw [← hx]; exact congrArg mkRP (Subtype.ext hxvec.symm)
            rw [this]; exact q.2⟩ := by
        apply Subtype.ext
        have hA0 : A.eval 0 ≠ 0 := hA_nz 0 ⟨le_refl 0, hs₁_pos⟩
        have hB0 : -B.eval 0 = A.eval 0 * x₀ := by
          have h1 := hAB_eq 0
          rw [ha_eval, hb_eval] at h1
          have h2 : A.eval 0 * eval ![0, u₀, v₀] C = B.eval 0 * eval ![0, u₀, v₀] Q := by
            simpa using h1
          have h3 : (B.eval 0 + A.eval 0 * x₀) * eval ![0, u₀, v₀] Q = 0 := by
            linear_combination -h2 + A.eval 0 * hqeval
          have h4 := (mul_eq_zero.1 h3).resolve_right hQ0
          linarith
        exact mkRP_sound ⟨(A.eval 0)⁻¹, inv_ne_zero hA0, fun i => by
          fin_cases i
          · simp [γ, hB0, inv_mul_cancel_left₀ hA0]
          · simp [γ]
          · simp [γ, α₁, inv_mul_cancel_left₀ hA0]
          · simp [γ, α₂, inv_mul_cancel_left₀ hA0]⟩
      have hconn_s₁ : ConnectedComponents.mk
          (⟨mkRP ⟨![x₀, 0, u₀, v₀], hne⟩, _⟩ : realZeroSet P) =
          ConnectedComponents.mk (f ⟨s₁, right_mem_Icc.2 hs₁_pos.le⟩) :=
        connectedComponents_mk_eq_of_path isPreconnected_Icc f hf
          ⟨0, left_mem_Icc.2 hs₁_pos.le⟩ ⟨s₁, right_mem_Icc.2 hs₁_pos.le⟩ h0_eq rfl
      rw [hconn_s₁]
      apply zero_q_conn (-B.eval s₁) (A.eval s₁ * α₁ s₁) (A.eval s₁ * α₂ s₁)
        (hγ_ne ⟨s₁, right_mem_Icc.2 hs₁_pos.le⟩) (hγ_mem ⟨s₁, right_mem_Icc.2 hs₁_pos.le⟩)
      have hvec : (![0, A.eval s₁ * α₁ s₁, A.eval s₁ * α₂ s₁] : Fin 3 → ℝ) =
          A.eval s₁ • ![0, α₁ s₁, α₂ s₁] := by
        ext i; fin_cases i <;> simp
      rw [hvec, eval_smul_homog hQ, ← ha_eval, ha_s₁, mul_zero]
  · push Not at hroot
    have hQdef : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → eval ![0, u, v] Q ≠ 0 := hroot
    let φ : EuclideanSpace ℝ (Fin 2) → V := fun w =>
      ![-eval ![0, w 0, w 1] C, 0, eval ![0, w 0, w 1] Q * w 0, eval ![0, w 0, w 1] Q * w 1]
    have hφ_ne : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ w.1 ≠ 0 := by
      intro w h0
      have hnorm : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 := by
        rcases w with ⟨wv, hw⟩
        rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, one_pow] at hw
        simpa [Fin.sum_univ_two] using hw
      have hwne : w.1 0 ≠ 0 ∨ w.1 1 ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨h0', h1'⟩
        simp [h0', h1'] at hnorm
      have hQne : eval ![0, w.1 0, w.1 1] Q ≠ 0 := hQdef (w.1 0) (w.1 1) hwne
      have h2 : eval ![0, w.1 0, w.1 1] Q * w.1 0 = 0 := by simpa [φ] using congrFun h0 2
      have h3 : eval ![0, w.1 0, w.1 1] Q * w.1 1 = 0 := by simpa [φ] using congrFun h0 3
      exact hwne.elim (fun h => h ((mul_eq_zero.1 h2).resolve_left hQne))
        (fun h => h ((mul_eq_zero.1 h3).resolve_left hQne))
    have hφ_mem : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        mkRP ⟨φ w.1, hφ_ne w⟩ ∈ realZeroSet P := by
      intro w
      rw [mem_realZeroSet_iff hP]
      dsimp only
      have hcons : φ w.1 = Fin.cons (-eval ![0, w.1 0, w.1 1] C)
          (eval ![0, w.1 0, w.1 1] Q • ![0, w.1 0, w.1 1]) := by
        ext i; fin_cases i <;> simp [φ]
      rw [hcons, hform, eval_smul_homog hQ, eval_smul_homog hC]
      simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_mul, zero_add]
      ring
    let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → realZeroSet P := fun w =>
      ⟨mkRP ⟨φ w.1, hφ_ne w⟩, hφ_mem w⟩
    have hψ_cont : Continuous ψ := by
      refine Continuous.subtype_mk ?_ _
      refine mkRP_cont.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      have hpair : Continuous (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          (![0, w.1 0, w.1 1] : Fin 3 → ℝ)) := by
        refine continuous_pi fun j => ?_
        fin_cases j
        · exact continuous_const
        · exact ((EuclideanSpace.proj (0 : Fin 2)).continuous).comp continuous_subtype_val
        · exact ((EuclideanSpace.proj (1 : Fin 2)).continuous).comp continuous_subtype_val
      fin_cases i
      · exact (C.continuous_eval.comp hpair).neg
      · exact continuous_const
      · exact (Q.continuous_eval.comp hpair).mul
          (((EuclideanSpace.proj (0 : Fin 2)).continuous).comp continuous_subtype_val)
      · exact (Q.continuous_eval.comp hpair).mul
          (((EuclideanSpace.proj (1 : Fin 2)).continuous).comp continuous_subtype_val)
    let w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], by
        rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, one_pow]
        simp [Fin.sum_univ_two]⟩
    have hS1_pre : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1
    have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Subtype.preconnectedSpace hS1_pre
    have hrange_pre : IsPreconnected (range ψ) := isPreconnected_range hψ_cont
    refine ⟨p₀, ψ w₀, fun q hqH => ?_⟩
    obtain ⟨x, hx⟩ := mkRP_surjective q.1
    have hx1 : x.1 1 = 0 := (mem_Hplane_iff x).1 (hx ▸ hqH)
    by_cases huv : x.1 2 = 0 ∧ x.1 3 = 0
    · left
      have hx0 : x.1 0 ≠ 0 := fun h0 => x.2 (by
        ext i; fin_cases i
        · exact h0
        · exact hx1
        · exact huv.1
        · exact huv.2)
      apply congrArg ConnectedComponents.mk
      apply Subtype.ext
      change q.1 = mkRP ⟨![1, 0, 0, 0], hp0_ne⟩
      rw [← hx]
      exact mkRP_sound ⟨(x.1 0)⁻¹, inv_ne_zero hx0, fun i => by
        fin_cases i
        · simp [inv_mul_cancel₀ hx0]
        · simp [hx1]
        · simp [huv.1]
        · simp [huv.2]⟩
    · right
      have hpos : 0 < x.1 2 ^ 2 + x.1 3 ^ 2 := by
        refine lt_of_le_of_ne (by positivity) fun h0 => huv ?_
        have h2 : x.1 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
        have h3 : x.1 3 ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
        exact ⟨sq_eq_zero_iff.1 h2, sq_eq_zero_iff.1 h3⟩
      let r := Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.2 hpos
      let u := x.1 2 / r
      let v := x.1 3 / r
      let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, v], by
          rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, one_pow]
          simp only [Set.mem_ofPred_eq, Fin.sum_univ_two]
          change u ^ 2 + v ^ 2 = 1
          dsimp [u, v, r]
          rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']⟩
      have hq_in_range : q = ψ w := by
        apply Subtype.ext
        change q.1 = mkRP ⟨φ w.1, hφ_ne w⟩
        rw [← hx]
        have hxP : eval x.1 P = 0 := (mem_realZeroSet_iff hP x).1 (hx.symm ▸ q.2)
        have hcons : x.1 = Fin.cons (x.1 0) ![0, x.1 2, x.1 3] := by
          ext i; fin_cases i <;> simp [hx1]
        rw [hcons, hform] at hxP
        have hscale : (![0, x.1 2, x.1 3] : Fin 3 → ℝ) = r • ![0, u, v] := by
          ext i; fin_cases i <;> simp [u, v, mul_div_cancel₀ _ hr.ne']
        rw [hscale, eval_smul_homog hQ, eval_smul_homog hC] at hxP
        simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_mul,
          zero_add] at hxP
        have hrel : -eval ![0, u, v] C = eval ![0, u, v] Q * (x.1 0 / r) := by
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          have hmul : r ^ 2 * (eval ![0, u, v] Q * x.1 0 + r * eval ![0, u, v] C) = 0 := by
            linear_combination hxP
          have h0 := (mul_eq_zero.1 hmul).resolve_left hr2
          field_simp [hr.ne']
          linarith
        have hQne : eval ![0, u, v] Q ≠ 0 := by
          apply hQdef u v
          by_contra h0
          push Not at h0
          exact huv ⟨(div_eq_zero_iff.1 h0.1).resolve_right hr.ne',
            (div_eq_zero_iff.1 h0.2).resolve_right hr.ne'⟩
        let c : ℝ := eval ![0, u, v] Q / r
        have hc : c ≠ 0 := div_ne_zero hQne hr.ne'
        refine mkRP_sound ⟨c, hc, fun i => ?_⟩
        fin_cases i
        · simp [φ, w, c, hrel]; ring
        · simp [φ, hx1]
        · simp [φ, w, c, u]; ring
        · simp [φ, w, c, v]; ring
      have hsub : range ψ ⊆ connectedComponent (ψ w₀) :=
        hrange_pre.subset_connectedComponent ⟨w₀, rfl⟩
      have hqmem : q ∈ connectedComponent (ψ w₀) := hsub ⟨w, hq_in_range.symm⟩
      exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hqmem).symm

private theorem affine_le_one {P : MvPolynomial (Fin 4) ℝ}
    {Q C : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous 3) (hQ : Q.IsHomogeneous 2) (hC : C.IsHomogeneous 3)
    (hsmooth : ∀ x : V, x ≠ 0 → ∃ i : Fin 4, eval x (pderiv i P) ≠ 0)
    (hform : ∀ (t : ℝ) (y : Fin 3 → ℝ),
      eval (Fin.cons t y) P = y 0 * t ^ 2 + eval y Q * t + eval y C) :
    ∀ c₁ c₂ : ConnectedComponents (realZeroSet P),
      (∀ q : realZeroSet P, ConnectedComponents.mk q = c₁ → q.1 ∉ Hplane) →
      (∀ q : realZeroSet P, ConnectedComponents.mk q = c₂ → q.1 ∉ Hplane) →
      c₁ = c₂ := by
  let f : ℝ × ℝ → ℝ := fun w => (1 / 4) * eval ![1, w.1, w.2] Q ^ 2 - eval ![1, w.1, w.2] C
  have hf_cont : Continuous f := by
    have hpair : Continuous (fun w : ℝ × ℝ => (![1, w.1, w.2] : Fin 3 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> fun_prop
    dsimp [f]
    exact (continuous_const.mul ((Q.continuous_eval.comp hpair).pow 2)).sub
      (C.continuous_eval.comp hpair)
  let Φvec : ℝ × (ℝ × ℝ) → V := fun p =>
    ![p.1 - (1 / 2) * eval ![1, p.2.1, p.2.2] Q, 1, p.2.1, p.2.2]
  have hΦvec_ne : ∀ p : ℝ × (ℝ × ℝ), Φvec p ≠ 0 := fun p h0 =>
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [Φvec] using congrFun h0 1)
  let Φ : ℝ × (ℝ × ℝ) → RP3 := fun p => mkRP ⟨Φvec p, hΦvec_ne p⟩
  have hΦ_cont : Continuous Φ := by
    refine mkRP_cont.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    have hpair : Continuous (fun p : ℝ × (ℝ × ℝ) => (![1, p.2.1, p.2.2] : Fin 3 → ℝ)) := by
      refine continuous_pi fun j => ?_
      fin_cases j <;> fun_prop
    fin_cases i
    · exact continuous_fst.sub (continuous_const.mul (Q.continuous_eval.comp hpair))
    · exact continuous_const
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hΦ_notH : ∀ p, Φ p ∉ Hplane := fun p hH =>
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [Φvec] using (mem_Hplane_iff ⟨Φvec p, hΦvec_ne p⟩).1 hH)
  have hΦ_zero : ∀ p, Φ p ∈ realZeroSet P ↔ p.1 ^ 2 = f p.2 := by
    intro p
    rw [mem_realZeroSet_iff hP]
    dsimp only
    have hcons : Φvec p = Fin.cons (p.1 - (1 / 2) * eval ![1, p.2.1, p.2.2] Q)
        ![1, p.2.1, p.2.2] := by
      ext i; fin_cases i <;> simp [Φvec]
    rw [hcons, hform]
    dsimp [f]
    constructor <;> intro h <;> linarith
  let U : Set RP3 := Hplaneᶜ
  let rawInv : NZVec → ℝ × (ℝ × ℝ) := fun x =>
    (x.1 0 / x.1 1 + (1 / 2) * eval ![1, x.1 2 / x.1 1, x.1 3 / x.1 1] Q,
     (x.1 2 / x.1 1, x.1 3 / x.1 1))
  have hrawInv_eq : ∀ x y : NZVec, rpSetoid.r x y → rawInv x = rawInv y := by
    rintro x y ⟨c, hc, hxy⟩
    have h0 : y.1 0 / y.1 1 = x.1 0 / x.1 1 := by
      rw [hxy 0, hxy 1, mul_div_mul_left _ _ hc]
    have h2 : y.1 2 / y.1 1 = x.1 2 / x.1 1 := by
      rw [hxy 2, hxy 1, mul_div_mul_left _ _ hc]
    have h3 : y.1 3 / y.1 1 = x.1 3 / x.1 1 := by
      rw [hxy 3, hxy 1, mul_div_mul_left _ _ hc]
    simp [rawInv, h0, h2, h3]
  let Φinv : RP3 → ℝ × (ℝ × ℝ) := liftRP rawInv hrawInv_eq
  have hΦinv_Φ : ∀ p, Φinv (Φ p) = p := by
    intro ⟨s, u, v⟩
    change rawInv ⟨Φvec (s, u, v), hΦvec_ne (s, u, v)⟩ = (s, u, v)
    simp [rawInv, Φvec]
  have hΦ_Φinv : ∀ q ∈ U, Φ (Φinv q) = q := by
    intro q hqU
    obtain ⟨x, rfl⟩ := mkRP_surjective q
    have hx1 : x.1 1 ≠ 0 := fun h0 => hqU ((mem_Hplane_iff x).2 h0)
    refine mkRP_sound ⟨x.1 1, hx1, fun i => ?_⟩
    fin_cases i
    · simp [Φinv, liftRP_mk, rawInv, Φvec, mul_div_cancel₀ _ hx1]
    · simp [Φvec]
    · simp [Φinv, liftRP_mk, rawInv, Φvec, mul_div_cancel₀ _ hx1]
    · simp [Φinv, liftRP_mk, rawInv, Φvec, mul_div_cancel₀ _ hx1]
  have hΦinv_contOn : ContinuousOn Φinv U := by
    rw [continuousOn_iff]
    intro q hqU W hW hqW
    refine ⟨Φ '' W, ?_, ?_, ?_⟩
    · change IsOpen (mkRP ⁻¹' (Φ '' W))
      have hpre : mkRP ⁻¹' (Φ '' W) =
          {x : NZVec | x.1 1 ≠ 0} ∩ (rawInv ⁻¹' W) := by
        ext x
        constructor
        · rintro ⟨p, hpW, hpq⟩
          have h1 : x.1 1 ≠ 0 := fun h0 => hΦ_notH p (by rw [hpq]; exact (mem_Hplane_iff x).2 h0)
          refine ⟨h1, ?_⟩
          have : rawInv x = p := by
            calc
              rawInv x = Φinv (mkRP x) := rfl
              _ = Φinv (Φ p) := by rw [hpq]
              _ = p := hΦinv_Φ p
          simpa [this] using hpW
        · rintro ⟨hx1, hxW⟩
          refine ⟨rawInv x, hxW, ?_⟩
          exact hΦ_Φinv (mkRP x) (fun hH => hx1 ((mem_Hplane_iff x).1 hH))
      rw [hpre]
      have hU_open : IsOpen {x : NZVec | x.1 1 ≠ 0} :=
        isOpen_ne.preimage ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val)
      have hraw_contOn : ContinuousOn rawInv {x : NZVec | x.1 1 ≠ 0} := by
        have h0 : ContinuousOn (fun x : NZVec => x.1 0 / x.1 1) {x : NZVec | x.1 1 ≠ 0} :=
          ((continuous_apply (0 : Fin 4)).comp continuous_subtype_val).continuousOn.div
            ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val).continuousOn (fun _ hx => hx)
        have h2 : ContinuousOn (fun x : NZVec => x.1 2 / x.1 1) {x : NZVec | x.1 1 ≠ 0} :=
          ((continuous_apply (2 : Fin 4)).comp continuous_subtype_val).continuousOn.div
            ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val).continuousOn (fun _ hx => hx)
        have h3 : ContinuousOn (fun x : NZVec => x.1 3 / x.1 1) {x : NZVec | x.1 1 ≠ 0} :=
          ((continuous_apply (3 : Fin 4)).comp continuous_subtype_val).continuousOn.div
            ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val).continuousOn (fun _ hx => hx)
        have hvec : ContinuousOn (fun x : NZVec => (![1, x.1 2 / x.1 1, x.1 3 / x.1 1] : Fin 3 → ℝ))
            {x : NZVec | x.1 1 ≠ 0} := by
          rw [continuousOn_pi]
          intro i
          fin_cases i
          · exact continuousOn_const
          · exact h2
          · exact h3
        exact (h0.add (continuousOn_const.mul (Q.continuous_eval.comp_continuousOn hvec))).prodMk
          (h2.prodMk h3)
      exact hraw_contOn.isOpen_inter_preimage hU_open hW
    · exact ⟨Φinv q, hqW, hΦ_Φinv q hqU⟩
    · rintro r ⟨⟨p, hpW, rfl⟩, _⟩
      simpa [hΦinv_Φ] using hpW
  let Y : Set (ℝ × (ℝ × ℝ)) := {p | p.1 ^ 2 = f p.2}
  let Splus : Set (ℝ × ℝ) := {w | 0 ≤ f w}
  have : CompactSpace (realZeroSet P) := isCompact_iff_compactSpace.1 (isCompact_realZeroSet hP)
  have comp_props : ∀ (c : ConnectedComponents (realZeroSet P))
      (hdisj : ∀ q : realZeroSet P, ConnectedComponents.mk q = c → q.1 ∉ Hplane),
      ∃ D : Set (ℝ × ℝ),
        IsCompact D ∧ D ⊆ Splus ∧
        (∀ w ∈ D, ∀ s : ℝ, s ^ 2 = f w →
          ∃ hmem : Φ (s, w) ∈ realZeroSet P, ConnectedComponents.mk ⟨Φ (s, w), hmem⟩ = c) ∧
        (∀ D' : Set (ℝ × ℝ), IsPreconnected D' → D' ⊆ Splus → (D ∩ D').Nonempty → D' ⊆ D) ∧
        (∃ a ∈ D, 0 < f a) := by
    intro c hdisj
    obtain ⟨q₀, rfl⟩ := ConnectedComponents.surjective_coe c
    let K : Set (realZeroSet P) := connectedComponent q₀
    have hK_conn : IsConnected K := isConnected_connectedComponent
    have hK_compact : IsCompact K := isClosed_connectedComponent.isCompact
    have hK_subU : Subtype.val '' K ⊆ U := by
      rintro _ ⟨q, hq, rfl⟩
      exact hdisj q (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hq).symm)
    let M : Set (ℝ × (ℝ × ℝ)) := Φinv '' (Subtype.val '' K)
    have hM_subY : M ⊆ Y := by
      rintro p ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hU : q.1 ∈ U := hK_subU ⟨q, hq, rfl⟩
      exact (hΦ_zero _).1 (by rw [hΦ_Φinv q.1 hU]; exact q.2)
    have hM_conn : IsConnected M :=
      (hK_conn.image Subtype.val continuous_subtype_val.continuousOn).image Φinv
        (hΦinv_contOn.mono hK_subU)
    have hM_compact : IsCompact M :=
      (hK_compact.image continuous_subtype_val).image_of_continuousOn
        (hΦinv_contOn.mono hK_subU)
    have hM_max : ∀ M' : Set (ℝ × (ℝ × ℝ)), IsPreconnected M' → M' ⊆ Y → (M ∩ M').Nonempty →
        M' ⊆ M := by
      intro M' hM'pre hM'Y ⟨p, hpM, hpM'⟩
      let liftΦ : M' → realZeroSet P := fun x => ⟨Φ x.1, (hΦ_zero x.1).2 (hM'Y x.2)⟩
      have hlift_cont : Continuous liftΦ :=
        Continuous.subtype_mk (hΦ_cont.comp continuous_subtype_val) _
      have : PreconnectedSpace M' := Subtype.preconnectedSpace hM'pre
      have himg_pre : IsPreconnected (range liftΦ) := isPreconnected_range hlift_cont
      rcases hpM with ⟨_, ⟨q, hqK, rfl⟩, hpq⟩
      have hq_in : q ∈ range liftΦ := by
        refine ⟨⟨p, hpM'⟩, Subtype.ext ?_⟩
        change Φ p = q.1
        rw [← hpq, hΦ_Φinv q.1 (hK_subU ⟨q, hqK, rfl⟩)]
      have hsubK : range liftΦ ⊆ K := by
        have := himg_pre.subset_connectedComponent hq_in
        rwa [← connectedComponent_eq hqK] at this
      intro x hxM'
      have hxK : liftΦ ⟨x, hxM'⟩ ∈ K := hsubK ⟨⟨x, hxM'⟩, rfl⟩
      refine ⟨Φ x, ⟨liftΦ ⟨x, hxM'⟩, hxK, rfl⟩, hΦinv_Φ x⟩
    let D : Set (ℝ × ℝ) := Prod.snd '' M
    have hD_compact : IsCompact D := hM_compact.image continuous_snd
    have hD_nonempty : D.Nonempty := hM_conn.nonempty.image Prod.snd
    have hD_subS : D ⊆ Splus := by
      rintro w ⟨p, hpM, rfl⟩
      have hpY : p.1 ^ 2 = f p.2 := hM_subY hpM
      change 0 ≤ f p.2
      rw [← hpY]
      exact sq_nonneg p.1
    have hzero : ∃ w₀ ∈ D, f w₀ = 0 := by
      by_contra hpos
      push Not at hpos
      have hfpos : ∀ w ∈ D, 0 < f w := fun w hw =>
        lt_of_le_of_ne (hD_subS hw) (hpos w hw).symm
      have hM_ns : ∀ p ∈ M, p.1 ≠ 0 := by
        intro p hpM hp0
        have hpY : p.1 ^ 2 = f p.2 := hM_subY hpM
        have := hfpos p.2 ⟨p, hpM, rfl⟩
        rw [← hpY, hp0] at this
        norm_num at this
      have hsign : (∀ p ∈ M, 0 < p.1) ∨ (∀ p ∈ M, p.1 < 0) := by
        rcases hM_conn.nonempty with ⟨p₀, hp₀M⟩
        have hfst_pre : IsPreconnected (Prod.fst '' M) :=
          hM_conn.isPreconnected.image Prod.fst continuous_fst.continuousOn
        rcases lt_or_gt_of_ne (hM_ns p₀ hp₀M) with hlt | hgt
        · right
          intro p hpM
          by_contra hge
          push Not at hge
          have h0in : (0 : ℝ) ∈ Prod.fst '' M := by
            have := hfst_pre.Icc_subset ⟨p₀, hp₀M, rfl⟩ ⟨p, hpM, rfl⟩
            exact this ⟨hlt.le, hge⟩
          rcases h0in with ⟨q, hqM, hq0⟩
          exact hM_ns q hqM hq0
        · left
          intro p hpM
          by_contra hle
          push Not at hle
          have h0in : (0 : ℝ) ∈ Prod.fst '' M := by
            have := hfst_pre.Icc_subset ⟨p, hpM, rfl⟩ ⟨p₀, hp₀M, rfl⟩
            exact this ⟨hle, hgt.le⟩
          rcases h0in with ⟨q, hqM, hq0⟩
          exact hM_ns q hqM hq0
      have hD_open : IsOpen D := by
        rw [Metric.isOpen_iff]
        intro w hwD
        have hfw : 0 < f w := hfpos w hwD
        have hopen_pos : IsOpen {z : ℝ × ℝ | 0 < f z} := isOpen_lt continuous_const hf_cont
        obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hopen_pos w hfw
        refine ⟨r, hrpos, ?_⟩
        rcases hwD with ⟨p, hpM, rfl⟩
        have hpY : p.1 ^ 2 = f p.2 := hM_subY hpM
        let sgn : ℝ := if 0 < p.1 then 1 else -1
        have hp1_eq : p.1 = sgn * Real.sqrt (f p.2) := by
          rcases hsign with hposM | hnegM
          · have hp_pos : 0 < p.1 := hposM p hpM
            simp only [sgn, hp_pos, if_true, one_mul, ← hpY, Real.sqrt_sq hp_pos.le]
          · have hp_neg : p.1 < 0 := hnegM p hpM
            have hnot : ¬ 0 < p.1 := not_lt.2 hp_neg.le
            simp only [sgn, hnot, if_false, neg_one_mul, ← hpY]
            rw [← neg_sq, Real.sqrt_sq (neg_nonneg.2 hp_neg.le)]
            ring
        let lift : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun z => (sgn * Real.sqrt (f z), z)
        have hlift_cont : Continuous lift :=
          (continuous_const.mul (Real.continuous_sqrt.comp hf_cont)).prodMk continuous_id
        have hball_pre : IsPreconnected (Metric.ball p.2 r) :=
          (convex_ball p.2 r).isPreconnected
        have himg_pre : IsPreconnected (lift '' Metric.ball p.2 r) :=
          hball_pre.image lift hlift_cont.continuousOn
        have himg_Y : lift '' Metric.ball p.2 r ⊆ Y := by
          rintro _ ⟨z, hz, rfl⟩
          have hfz : 0 < f z := hrball hz
          change (sgn * Real.sqrt (f z)) ^ 2 = f z
          have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt hfz.le]
        have hp_in : p ∈ lift '' Metric.ball p.2 r := by
          refine ⟨p.2, Metric.mem_ball_self hrpos, ?_⟩
          exact Prod.ext hp1_eq.symm rfl
        have hsubM : lift '' Metric.ball p.2 r ⊆ M :=
          hM_max _ himg_pre himg_Y ⟨p, hpM, hp_in⟩
        intro z hz
        exact ⟨lift z, hsubM ⟨z, hz, rfl⟩, rfl⟩
      have hD_univ : D = Set.univ :=
        IsClopen.eq_univ ⟨hD_compact.isClosed, hD_open⟩ hD_nonempty
      have huniv_comp : IsCompact (Set.univ : Set (ℝ × ℝ)) := hD_univ ▸ hD_compact
      obtain ⟨R, hR⟩ := huniv_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
      have hdist := hR (Set.mem_univ (|R| + 1, 0))
      rw [Metric.mem_closedBall, Prod.dist_eq] at hdist
      have h1 : |R| + 1 ≤ dist (|R| + 1, (0 : ℝ)) (0 : ℝ × ℝ) := by
        rw [Prod.dist_eq]
        refine le_max_of_le_left ?_
        simp only [Prod.fst_zero, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < |R| + 1)]
        exact le_refl _
      rw [Prod.dist_eq] at h1
      linarith [le_abs_self R]
    obtain ⟨w₀, hw₀D, hfw₀⟩ := hzero
    have hw₀M : (0, w₀) ∈ M := by
      rcases hw₀D with ⟨⟨s, w⟩, hswM, rfl⟩
      have hs2 : s ^ 2 = 0 := by rw [hM_subY hswM, hfw₀]
      have hs0 : s = 0 := sq_eq_zero_iff.1 hs2
      simpa [hs0] using hswM
    have hM_symm : ∀ s w, (s, w) ∈ M → (-s, w) ∈ M := by
      let refl : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (-p.1, p.2)
      have hrefl_cont : Continuous refl := continuous_fst.neg.prodMk continuous_snd
      have hrefl_Y : refl '' M ⊆ Y := by
        rintro _ ⟨p, hpM, rfl⟩
        change (-p.1) ^ 2 = f p.2
        have hpY : p.1 ^ 2 = f p.2 := hM_subY hpM
        simpa using hpY
      have hsub : refl '' M ⊆ M := hM_max _ (hM_conn.isPreconnected.image refl
        hrefl_cont.continuousOn) hrefl_Y ⟨(0, w₀), hw₀M, ⟨(0, w₀), hw₀M, by simp [refl]⟩⟩
      intro s w hsw
      exact hsub ⟨(s, w), hsw, rfl⟩
    have hD_lift : ∀ w ∈ D, ∀ s : ℝ, s ^ 2 = f w → (s, w) ∈ M := by
      intro w hwD s hs2
      rcases hwD with ⟨⟨s', w'⟩, hsw'M, rfl⟩
      have hs'2 : s' ^ 2 = f w' := hM_subY hsw'M
      have hsq : s ^ 2 = s' ^ 2 := hs2.trans hs'2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with rfl | rfl
      · exact hsw'M
      · exact hM_symm s' w' hsw'M
    have hD_max : ∀ D' : Set (ℝ × ℝ), IsPreconnected D' → D' ⊆ Splus → (D ∩ D').Nonempty →
        D' ⊆ D := by
      intro D' hD'pre hD'S ⟨w₁, hw₁D, hw₁D'⟩
      let φp : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun w => (Real.sqrt (f w), w)
      let φm : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun w => (-Real.sqrt (f w), w)
      have hφp_cont : Continuous φp := (Real.continuous_sqrt.comp hf_cont).prodMk continuous_id
      have hφm_cont : Continuous φm := (Real.continuous_sqrt.comp hf_cont).neg.prodMk continuous_id
      have hφp_Y : φp '' D' ⊆ Y := by
        rintro _ ⟨w, hw, rfl⟩
        change Real.sqrt (f w) ^ 2 = f w
        exact Real.sq_sqrt (hD'S hw)
      have hsub_p : φp '' D' ⊆ M :=
        hM_max _ (hD'pre.image φp hφp_cont.continuousOn) hφp_Y
          ⟨φp w₁, hD_lift w₁ hw₁D _ (Real.sq_sqrt (hD'S hw₁D')), ⟨w₁, hw₁D', rfl⟩⟩
      intro w hwD'
      exact ⟨φp w, hsub_p ⟨w, hwD', rfl⟩, rfl⟩
    have hD_pos : ∃ a ∈ D, 0 < f a := by
      let t₀ : ℝ := -(1 / 2) * eval ![1, w₀.1, w₀.2] Q
      let x₀ : V := ![t₀, 1, w₀.1, w₀.2]
      have hx₀_ne : x₀ ≠ 0 := fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x₀] using congrFun h0 1)
      have hx₀_zero : eval x₀ P = 0 := by
        have hcons : x₀ = Fin.cons t₀ ![1, w₀.1, w₀.2] := by ext i; fin_cases i <;> simp [x₀]
        rw [hcons, hform]
        dsimp [t₀]
        have : f w₀ = 0 := hfw₀
        dsimp [f] at this
        linarith
      have hp0 : eval x₀ (pderiv 0 P) = 0 := by
        have hd1 := hasDerivAt_eval_line P x₀ (Pi.single 0 1)
        have hsum : ∑ i : Fin 4, (Pi.single 0 (1 : ℝ) : V) i * eval x₀ (pderiv i P) =
            eval x₀ (pderiv 0 P) := by simp [Pi.single_apply]
        rw [hsum] at hd1
        have hfun : (fun s : ℝ => eval (x₀ + s • Pi.single 0 1) P) = (fun s : ℝ => s ^ 2) := by
          ext s
          have hcons : x₀ + s • Pi.single 0 (1 : ℝ) = Fin.cons (t₀ + s) ![1, w₀.1, w₀.2] := by
            ext i; fin_cases i <;> simp [x₀]
          rw [hcons, hform]
          dsimp [t₀]
          have : f w₀ = 0 := hfw₀
          dsimp [f] at this
          linarith
        rw [hfun] at hd1
        have hd2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        exact hd1.unique hd2
      have hgu : HasDerivAt (fun s : ℝ => f (w₀.1 + s, w₀.2)) (-eval x₀ (pderiv 2 P)) 0 := by
        have hd1 := hasDerivAt_eval_line P x₀ (Pi.single 2 1)
        have hsum : ∑ i : Fin 4, (Pi.single 2 (1 : ℝ) : V) i * eval x₀ (pderiv i P) =
            eval x₀ (pderiv 2 P) := by simp [Pi.single_apply]
        rw [hsum] at hd1
        let r : ℝ → ℝ := fun s => t₀ + (1 / 2) * eval ![1, w₀.1 + s, w₀.2] Q
        have hr0 : r 0 = 0 := by simp [r, t₀]
        have hr_diff : DifferentiableAt ℝ r 0 := by
          have hpoly : r = fun s => t₀ + (1 / 2) * (linePoly Q ![1, w₀.1, w₀.2] ![0, 1, 0]).eval s := by
            ext s
            dsimp [r]
            rw [eval_linePoly]
            have hvec : (fun i : Fin 3 => (![1, w₀.1, w₀.2] : Fin 3 → ℝ) i +
                s * (![0, 1, 0] : Fin 3 → ℝ) i) = ![1, w₀.1 + s, w₀.2] := by
              ext i; fin_cases i <;> simp
            rw [hvec]
          rw [hpoly]
          exact (differentiableAt_const _).add
            ((differentiableAt_const _).mul (Polynomial.differentiableAt _))
        have hr2 : HasDerivAt (fun s => r s ^ 2) 0 0 := by
          have h := (hr_diff.hasDerivAt).pow 2
          have hd : (2 : ℕ) * r 0 ^ (2 - 1) * deriv r 0 = 0 := by simp [hr0]
          rw [hd] at h
          exact h
        have hfun : (fun s : ℝ => f (w₀.1 + s, w₀.2)) =
            (fun s : ℝ => r s ^ 2 - eval (x₀ + s • Pi.single 2 1) P) := by
          ext s
          have hcons : x₀ + s • Pi.single 2 (1 : ℝ) = Fin.cons t₀ ![1, w₀.1 + s, w₀.2] := by
            ext i; fin_cases i <;> simp [x₀]
          rw [hcons, hform]
          dsimp [r, f]
          ring
        rw [hfun]
        have hsub := hr2.sub hd1
        rw [zero_sub] at hsub
        exact hsub
      have hgv : HasDerivAt (fun s : ℝ => f (w₀.1, w₀.2 + s)) (-eval x₀ (pderiv 3 P)) 0 := by
        have hd1 := hasDerivAt_eval_line P x₀ (Pi.single 3 1)
        have hsum : ∑ i : Fin 4, (Pi.single 3 (1 : ℝ) : V) i * eval x₀ (pderiv i P) =
            eval x₀ (pderiv 3 P) := by simp [Pi.single_apply]
        rw [hsum] at hd1
        let r : ℝ → ℝ := fun s => t₀ + (1 / 2) * eval ![1, w₀.1, w₀.2 + s] Q
        have hr0 : r 0 = 0 := by simp [r, t₀]
        have hr_diff : DifferentiableAt ℝ r 0 := by
          have hpoly : r = fun s => t₀ + (1 / 2) * (linePoly Q ![1, w₀.1, w₀.2] ![0, 0, 1]).eval s := by
            ext s
            dsimp [r]
            rw [eval_linePoly]
            have hvec : (fun i : Fin 3 => (![1, w₀.1, w₀.2] : Fin 3 → ℝ) i +
                s * (![0, 0, 1] : Fin 3 → ℝ) i) = ![1, w₀.1, w₀.2 + s] := by
              ext i; fin_cases i <;> simp
            rw [hvec]
          rw [hpoly]
          exact (differentiableAt_const _).add
            ((differentiableAt_const _).mul (Polynomial.differentiableAt _))
        have hr2 : HasDerivAt (fun s => r s ^ 2) 0 0 := by
          have h := (hr_diff.hasDerivAt).pow 2
          have hd : (2 : ℕ) * r 0 ^ (2 - 1) * deriv r 0 = 0 := by simp [hr0]
          rw [hd] at h
          exact h
        have hfun : (fun s : ℝ => f (w₀.1, w₀.2 + s)) =
            (fun s : ℝ => r s ^ 2 - eval (x₀ + s • Pi.single 3 1) P) := by
          ext s
          have hcons : x₀ + s • Pi.single 3 (1 : ℝ) = Fin.cons t₀ ![1, w₀.1, w₀.2 + s] := by
            ext i; fin_cases i <;> simp [x₀]
          rw [hcons, hform]
          dsimp [r, f]
          ring
        rw [hfun]
        have hsub := hr2.sub hd1
        rw [zero_sub] at hsub
        exact hsub
      have h23 : eval x₀ (pderiv 2 P) ≠ 0 ∨ eval x₀ (pderiv 3 P) ≠ 0 := by
        by_contra h0
        push Not at h0
        rcases h0 with ⟨hp2, hp3⟩
        have heul := eval_euler hP x₀
        rw [hx₀_zero, mul_zero, Fin.sum_univ_four] at heul
        simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, hp0, hp2, hp3, mul_zero, add_zero,
          zero_add, one_mul] at heul
        obtain ⟨i, hi⟩ := hsmooth x₀ hx₀_ne
        fin_cases i
        · exact hi hp0
        · exact hi heul
        · exact hi hp2
        · exact hi hp3
      have pos_of_deriv : ∀ (γ : ℝ → ℝ × ℝ) (hγ_cont : Continuous γ) (hγ0 : γ 0 = w₀)
          (d : ℝ) (hd : d ≠ 0) (hder : HasDerivAt (fun s => f (γ s)) d 0),
          ∃ a ∈ D, 0 < f a := by
        intro γ hγ_cont hγ0 d hd hder
        let σ : ℝ := if 0 < d then 1 else -1
        have hσd : 0 < σ * d := by
          dsimp [σ]
          split_ifs with h
          · simpa using h
          · have hlt : d < 0 := lt_of_le_of_ne (not_lt.1 h) hd
            linarith
        have hcomp : HasDerivAt (fun s => f (γ (σ * s))) (σ * d) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => σ * s) σ (0 : ℝ) := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
          have hder0 : HasDerivAt (fun s => f (γ s)) d (σ * (0 : ℝ)) := by
            simpa only [mul_zero] using hder
          have h2 := hder0.comp (0 : ℝ) h1
          have hmul : d * σ = σ * d := mul_comm d σ
          rw [hmul] at h2
          exact h2
        have htend := hasDerivAt_iff_tendsto_slope_zero.1 hcomp
        have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ,
            0 < s⁻¹ • (f (γ (σ * (0 + s))) - f (γ (σ * 0))) :=
          htend.eventually (Ioi_mem_nhds hσd)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδpos, hδ⟩ := hev
        have hδ2 : 0 < δ / 2 := half_pos hδpos
        have hpos_seg : ∀ s ∈ Ioc 0 (δ / 2), 0 < f (γ (σ * s)) := by
          intro s hs
          have hdist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            linarith [hs.2]
          have hne : s ∈ ({0}ᶜ : Set ℝ) := hs.1.ne'
          have hslope := hδ hdist hne
          simp only [zero_add, mul_zero, hγ0, hfw₀, sub_zero, smul_eq_mul] at hslope
          have hmul := mul_pos hs.1 hslope
          rwa [mul_inv_cancel_left₀ hs.1.ne'] at hmul
        let seg : Set (ℝ × ℝ) := (fun s => γ (σ * s)) '' Icc 0 (δ / 2)
        have hseg_pre : IsPreconnected seg :=
          isPreconnected_Icc.image _ (hγ_cont.comp (continuous_const.mul continuous_id)).continuousOn
        have hseg_S : seg ⊆ Splus := by
          rintro _ ⟨s, hs, rfl⟩
          by_cases hs0 : s = 0
          · subst hs0; simp [Splus, hγ0, hfw₀]
          · exact (hpos_seg s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩).le
        have hseg_inter : (D ∩ seg).Nonempty :=
          ⟨w₀, hw₀D, ⟨0, left_mem_Icc.2 hδ2.le, by simp [hγ0]⟩⟩
        have hseg_D : seg ⊆ D := hD_max seg hseg_pre hseg_S hseg_inter
        exact ⟨γ (σ * (δ / 2)), hseg_D ⟨δ / 2, right_mem_Icc.2 hδ2.le, rfl⟩,
          hpos_seg (δ / 2) ⟨hδ2, le_refl _⟩⟩
      rcases h23 with hp2 | hp3
      · exact pos_of_deriv (fun s => (w₀.1 + s, w₀.2)) (by fun_prop) (by simp)
          (-eval x₀ (pderiv 2 P)) (neg_ne_zero.2 hp2) hgu
      · exact pos_of_deriv (fun s => (w₀.1, w₀.2 + s)) (by fun_prop) (by simp)
          (-eval x₀ (pderiv 3 P)) (neg_ne_zero.2 hp3) hgv
    refine ⟨D, hD_compact, hD_subS, ?_, hD_max, hD_pos⟩
    intro w hwD s hs2
    have hswM : (s, w) ∈ M := hD_lift w hwD s hs2
    have hmem : Φ (s, w) ∈ realZeroSet P := (hΦ_zero (s, w)).2 hs2
    refine ⟨hmem, ?_⟩
    rcases hswM with ⟨_, ⟨q, hqK, rfl⟩, hqeq⟩
    have hq_eq : (⟨Φ (s, w), hmem⟩ : realZeroSet P) = q := by
      apply Subtype.ext
      change Φ (s, w) = q.1
      rw [← hqeq, hΦ_Φinv q.1 (hK_subU ⟨q, hqK, rfl⟩)]
    rw [hq_eq]
    exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hqK).symm
  intro c₁ c₂ hd₁ hd₂
  by_contra hne
  obtain ⟨D₁, hD₁comp, hD₁subS, hD₁lift, hD₁max, a₁, ha₁D, hfa₁⟩ := comp_props c₁ hd₁
  obtain ⟨D₂, hD₂comp, _, hD₂lift, hD₂max, a₂, ha₂D, hfa₂⟩ := comp_props c₂ hd₂
  have hD_disj : Disjoint D₁ D₂ := by
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hfw : 0 ≤ f w := hD₁subS hw₁
    exact hne (by
      obtain ⟨h1, hc1⟩ := hD₁lift w hw₁ (Real.sqrt (f w)) (Real.sq_sqrt hfw)
      obtain ⟨h2, hc2⟩ := hD₂lift w hw₂ (Real.sqrt (f w)) (Real.sq_sqrt hfw)
      exact hc1.symm.trans hc2)
  have ha_ne : a₁ ≠ a₂ := fun h => Set.disjoint_left.1 hD_disj ha₁D (h ▸ ha₂D)
  let Δ : ℝ × ℝ := (a₂.1 - a₁.1, a₂.2 - a₁.2)
  have hΔ_ne : Δ.1 ≠ 0 ∨ Δ.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply ha_ne
    ext <;> dsimp [Δ] at h0 <;> linarith
  let ray : ℝ → ℝ × ℝ := fun τ => (a₁.1 + τ * Δ.1, a₁.2 + τ * Δ.2)
  have hray_cont : Continuous ray := by dsimp [ray]; fun_prop
  have hray0 : ray 0 = a₁ := by simp [ray]
  have hray1 : ray 1 = a₂ := by ext <;> simp [ray, Δ]
  let p3 : Fin 3 → ℝ := ![1, a₁.1, a₁.2]
  let w3 : Fin 3 → ℝ := ![0, Δ.1, Δ.2]
  let qPoly : Polynomial ℝ := linePoly Q p3 w3
  let cPoly : Polynomial ℝ := linePoly C p3 w3
  let g : Polynomial ℝ := Polynomial.C (1 / 4) * qPoly ^ 2 - cPoly
  have hg_eval : ∀ τ : ℝ, g.eval τ = f (ray τ) := by
    intro τ
    dsimp [g, qPoly, cPoly, f, ray]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      eval_linePoly]
    have hvec : (fun i : Fin 3 => p3 i + τ * w3 i) = ![1, a₁.1 + τ * Δ.1, a₁.2 + τ * Δ.2] := by
      ext i; fin_cases i <;> simp [p3, w3]
    rw [hvec]
  have hq_deg : qPoly.natDegree ≤ 2 := (linePoly_natDegree_le_and_coeff hQ p3 w3).1
  have hc_deg : cPoly.natDegree ≤ 3 := (linePoly_natDegree_le_and_coeff hC p3 w3).1
  have hq2_deg : (qPoly ^ 2).natDegree ≤ 4 :=
    le_trans Polynomial.natDegree_pow_le (by omega)
  have hg_deg : g.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) hq2_deg
  have hq2_c4 : (qPoly ^ 2).coeff 4 = qPoly.coeff 2 ^ 2 := by
    rw [pow_two, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (2, 2)]
    · rw [pow_two]
    · intro x hx h22
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : 2 < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg h1), zero_mul]
      · have h2 : 2 < x.2 := by
          rcases x with ⟨u, v⟩; dsimp at hx h22 h1
          by_contra hle
          exact h22 (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg h2), mul_zero]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)).elim
  have hg_c4 : 0 ≤ g.coeff 4 := by
    dsimp [g]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hq2_c4,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : cPoly.natDegree < 4), sub_zero]
    positivity
  have hτ₀ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ g.eval τ₀ < 0 := by
    by_contra hall
    push Not at hall
    have hseg_S : ray '' Icc 0 1 ⊆ Splus := by
      rintro _ ⟨τ, hτ, rfl⟩
      by_cases h0 : τ = 0
      · subst h0; simp [Splus, hray0, hfa₁.le]
      · by_cases h1 : τ = 1
        · subst h1; simp [Splus, hray1, hfa₂.le]
        · have := hall τ (lt_of_le_of_ne hτ.1 (Ne.symm h0)) (lt_of_le_of_ne hτ.2 h1)
          rwa [hg_eval] at this
    have hseg_D₁ : ray '' Icc 0 1 ⊆ D₁ :=
      hD₁max _ (isPreconnected_Icc.image ray hray_cont.continuousOn) hseg_S
        ⟨a₁, ha₁D, ⟨0, left_mem_Icc.2 zero_le_one, hray0⟩⟩
    have ha₂_in : a₂ ∈ D₁ := hseg_D₁ ⟨1, right_mem_Icc.2 zero_le_one, hray1⟩
    exact Set.disjoint_left.1 hD_disj ha₂_in ha₂D
  have hτm : ∃ τm : ℝ, τm < 0 ∧ g.eval τm < 0 := by
    by_contra hall
    push Not at hall
    have hray_S : ray '' Iic 0 ⊆ Splus := by
      rintro _ ⟨τ, hτ, rfl⟩
      by_cases h0 : τ = 0
      · subst h0; simp [Splus, hray0, hfa₁.le]
      · have := hall τ (lt_of_le_of_ne hτ h0)
        rwa [hg_eval] at this
    have hray_D₁ : ray '' Iic 0 ⊆ D₁ :=
      hD₁max _ (isPreconnected_Iic.image ray hray_cont.continuousOn) hray_S
        ⟨a₁, ha₁D, ⟨0, Set.mem_Iic.2 (le_refl 0), hray0⟩⟩
    obtain ⟨R, hR⟩ := hD₁comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
    rcases hΔ_ne with hΔ1 | hΔ2
    · let τ : ℝ := -((|R| + |a₁.1| + 1) / |Δ.1|)
      have hτ_neg : τ ≤ 0 := neg_nonpos.2 (div_nonneg (by positivity) (abs_nonneg _))
      have hmem := hR (hray_D₁ ⟨τ, hτ_neg, rfl⟩)
      rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
      have hle : |a₁.1 + τ * Δ.1| ≤ R := by
        have h1 := le_trans (le_max_left _ _) hmem
        simpa [ray, Real.dist_eq] using h1
      have habs : |τ * Δ.1| = |R| + |a₁.1| + 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (abs_nonneg _)),
          div_mul_cancel₀ _ (abs_ne_zero.2 hΔ1)]
      have htri : |τ * Δ.1| - |a₁.1| ≤ |a₁.1 + τ * Δ.1| := by
        have := abs_sub_abs_le_abs_sub (τ * Δ.1) (-a₁.1)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith [le_abs_self R]
    · let τ : ℝ := -((|R| + |a₁.2| + 1) / |Δ.2|)
      have hτ_neg : τ ≤ 0 := neg_nonpos.2 (div_nonneg (by positivity) (abs_nonneg _))
      have hmem := hR (hray_D₁ ⟨τ, hτ_neg, rfl⟩)
      rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
      have hle : |a₁.2 + τ * Δ.2| ≤ R := by
        have h1 := le_trans (le_max_right _ _) hmem
        simpa [ray, Real.dist_eq] using h1
      have habs : |τ * Δ.2| = |R| + |a₁.2| + 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (abs_nonneg _)),
          div_mul_cancel₀ _ (abs_ne_zero.2 hΔ2)]
      have htri : |τ * Δ.2| - |a₁.2| ≤ |a₁.2 + τ * Δ.2| := by
        have := abs_sub_abs_le_abs_sub (τ * Δ.2) (-a₁.2)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith [le_abs_self R]
  have hτp : ∃ τp : ℝ, 1 < τp ∧ g.eval τp < 0 := by
    by_contra hall
    push Not at hall
    have hray_S : ray '' Ici 1 ⊆ Splus := by
      rintro _ ⟨τ, hτ, rfl⟩
      by_cases h1 : τ = 1
      · subst h1; simp [Splus, hray1, hfa₂.le]
      · have := hall τ (lt_of_le_of_ne hτ (Ne.symm h1))
        rwa [hg_eval] at this
    have hray_D₂ : ray '' Ici 1 ⊆ D₂ :=
      hD₂max _ (isPreconnected_Ici.image ray hray_cont.continuousOn) hray_S
        ⟨a₂, ha₂D, ⟨1, Set.mem_Ici.2 (le_refl 1), hray1⟩⟩
    obtain ⟨R, hR⟩ := hD₂comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
    rcases hΔ_ne with hΔ1 | hΔ2
    · let τ : ℝ := 1 + (|R| + |a₁.1| + 1) / |Δ.1|
      have hτ_ge : 1 ≤ τ := by dsimp [τ]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ |R| + |a₁.1| + 1) (abs_nonneg Δ.1)]
      have hmem := hR (hray_D₂ ⟨τ, hτ_ge, rfl⟩)
      rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
      have hle : |a₁.1 + τ * Δ.1| ≤ R := by
        have h1 := le_trans (le_max_left _ _) hmem
        simpa [ray, Real.dist_eq] using h1
      have hτ_pos : 0 < τ := by linarith
      have habs : |R| + |a₁.1| + 1 ≤ |τ * Δ.1| := by
        rw [abs_mul, abs_of_pos hτ_pos]
        dsimp [τ]
        rw [add_mul, div_mul_cancel₀ _ (abs_ne_zero.2 hΔ1)]
        linarith [abs_nonneg Δ.1]
      have htri : |τ * Δ.1| - |a₁.1| ≤ |a₁.1 + τ * Δ.1| := by
        have := abs_sub_abs_le_abs_sub (τ * Δ.1) (-a₁.1)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith [le_abs_self R]
    · let τ : ℝ := 1 + (|R| + |a₁.2| + 1) / |Δ.2|
      have hτ_ge : 1 ≤ τ := by dsimp [τ]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ |R| + |a₁.2| + 1) (abs_nonneg Δ.2)]
      have hmem := hR (hray_D₂ ⟨τ, hτ_ge, rfl⟩)
      rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
      have hle : |a₁.2 + τ * Δ.2| ≤ R := by
        have h1 := le_trans (le_max_right _ _) hmem
        simpa [ray, Real.dist_eq] using h1
      have hτ_pos : 0 < τ := by linarith
      have habs : |R| + |a₁.2| + 1 ≤ |τ * Δ.2| := by
        rw [abs_mul, abs_of_pos hτ_pos]
        dsimp [τ]
        rw [add_mul, div_mul_cancel₀ _ (abs_ne_zero.2 hΔ2)]
        linarith [abs_nonneg Δ.2]
      have htri : |τ * Δ.2| - |a₁.2| ≤ |a₁.2 + τ * Δ.2| := by
        have := abs_sub_abs_le_abs_sub (τ * Δ.2) (-a₁.2)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith [le_abs_self R]
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, hg₀⟩ := hτ₀
  obtain ⟨τm, hτm_neg, hgm⟩ := hτm
  obtain ⟨τp, hτp_gt, hgp⟩ := hτp
  exact quartic_four_sign_changes_absurd g hg_deg hg_c4 hτm_neg hτ₀_pos hτ₀_lt hτp_gt
    hgm (by rw [hg_eval, hray0]; exact hfa₁) hg₀ (by rw [hg_eval, hray1]; exact hfa₂) hgp

private noncomputable def connectedComponentsEquivOfHomeo {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (h : α ≃ₜ β) :
    ConnectedComponents α ≃ ConnectedComponents β where
  toFun := Quotient.lift (ConnectedComponents.mk ∘ h) (fun x y hxy => by
    change connectedComponent x = connectedComponent y at hxy
    have hpre : IsPreconnected (h '' connectedComponent x) :=
      isConnected_connectedComponent.isPreconnected.image h h.continuous.continuousOn
    have hsub : h '' connectedComponent x ⊆ connectedComponent (h x) :=
      hpre.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
    have hy : h y ∈ connectedComponent (h x) := hsub ⟨y, hxy ▸ mem_connectedComponent, rfl⟩
    exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy))
  invFun := Quotient.lift (ConnectedComponents.mk ∘ h.symm) (fun x y hxy => by
    change connectedComponent x = connectedComponent y at hxy
    have hpre : IsPreconnected (h.symm '' connectedComponent x) :=
      isConnected_connectedComponent.isPreconnected.image h.symm h.symm.continuous.continuousOn
    have hsub : h.symm '' connectedComponent x ⊆ connectedComponent (h.symm x) :=
      hpre.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
    have hy : h.symm y ∈ connectedComponent (h.symm x) := hsub ⟨y, hxy ▸ mem_connectedComponent, rfl⟩
    exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy))
  left_inv := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (h.symm_apply_apply x)
  right_inv := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (h.apply_symm_apply x)

theorem OMA.solution : OMA.R_mo_484182_R1_H2_R1.H1 := by
  intro P hP
  by_cases hempty : (realZeroSet P).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hempty
    obtain ⟨v₀, hv₀q⟩ := mkRP_surjective q₀
    have hPv₀ : eval v₀.1 P = 0 := (mem_realZeroSet_iff hP.1 v₀).1 (hv₀q.symm ▸ hq₀)
    obtain ⟨e, _, hP'0, hP'grad⟩ := exists_normalizing_equiv hP v₀.1 v₀.2 hPv₀
    let P' := substLin e P
    have hP'_hom : P'.IsHomogeneous 3 := isHomogeneous_substLin e hP.1
    have hP'_smooth : ∀ x : V, x ≠ 0 → ∃ i : Fin 4, eval x (pderiv i P') ≠ 0 :=
      real_smooth_substLin e hP
    obtain ⟨Q, C, hQ, hC, hform⟩ := cubic_normal_form hP'_hom hP'0 hP'grad
    obtain ⟨p₀, p₁, hH_bound⟩ := tangent_plane_le_two hP'_hom hQ hC hform
    have hA_bound := affine_le_one hP'_hom hQ hC hP'_smooth hform
    have h3 : ∃ c₀ c₁ c₂ : ConnectedComponents (realZeroSet P'),
        ∀ c : ConnectedComponents (realZeroSet P'), c = c₀ ∨ c = c₁ ∨ c = c₂ := by
      by_cases hdisj : ∃ c₂ : ConnectedComponents (realZeroSet P'),
          ∀ q : realZeroSet P', ConnectedComponents.mk q = c₂ → q.1 ∉ Hplane
      · obtain ⟨c₂, hc₂⟩ := hdisj
        refine ⟨ConnectedComponents.mk p₀, ConnectedComponents.mk p₁, c₂, fun c => ?_⟩
        by_cases hhit : ∃ q : realZeroSet P', ConnectedComponents.mk q = c ∧ q.1 ∈ Hplane
        · obtain ⟨q, rfl, hqH⟩ := hhit
          rcases hH_bound q hqH with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · push Not at hhit
          exact Or.inr (Or.inr (hA_bound c c₂ hhit hc₂))
      · push Not at hdisj
        refine ⟨ConnectedComponents.mk p₀, ConnectedComponents.mk p₁, ConnectedComponents.mk p₀,
          fun c => ?_⟩
        obtain ⟨q, hqc, hqH⟩ := hdisj c
        rw [← hqc]
        rcases hH_bound q hqH with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
    obtain ⟨c₀, c₁, c₂, hcover⟩ := h3
    let f3 : Fin 3 → ConnectedComponents (realZeroSet P') := ![c₀, c₁, c₂]
    have hf3_surj : Function.Surjective f3 := fun c => by
      rcases hcover c with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hfin' : Finite (ConnectedComponents (realZeroSet P')) := Finite.of_surjective f3 hf3_surj
    have hcard' : Nat.card (ConnectedComponents (realZeroSet P')) ≤ 3 := by
      have := Nat.card_le_card_of_surjective f3 hf3_surj
      simpa using this
    let eqv := connectedComponentsEquivOfHomeo (realZeroSetHomeo e hP.1)
    have hfin : Finite (ConnectedComponents (realZeroSet P)) := Finite.of_equiv _ eqv
    have hcard : Nat.card (ConnectedComponents (realZeroSet P)) ≤ 3 := by
      rw [← Nat.card_congr eqv]
      exact hcard'
    refine ⟨hfin, ?_⟩
    have hz : (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤ 3 := by exact_mod_cast hcard
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    have : IsEmpty (realZeroSet P) := Set.isEmpty_coe_sort.2 hempty
    have : IsEmpty (ConnectedComponents (realZeroSet P)) :=
      ConnectedComponents.isEmpty_iff_isEmpty.2 inferInstance
    refine ⟨inferInstance, ?_⟩
    simp

end
