import OMAStatements.S_mo_477210

open OMA.S_mo_477210 TensorProduct

namespace OMA.P_mo_477210

section
variable {A : Type} [CommRing A] {K0 K1 K2 : Type} [AddCommGroup K0] [AddCommGroup K1]
  [AddCommGroup K2] [Module A K0] [Module A K1] [Module A K2]
  (M : Type) [AddCommGroup M] [Module A M]

/-- The map from M ⊗ ker e to ker (M ⊗ e). -/
def phi (e : K1 →ₗ[A] K2) : M ⊗[A] LinearMap.ker e →ₗ[A] LinearMap.ker (e.lTensor M) :=
  LinearMap.codRestrict _ ((LinearMap.ker e).subtype.lTensor M) (fun w => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : e ∘ₗ (LinearMap.ker e).subtype = 0 := by ext z; exact z.2
    rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply])

theorem bc_mk (d : K0 →ₗ[A] K1) (e : K1 →ₗ[A] K2) (w : M ⊗[A] LinearMap.ker e) :
    bc M d e ((Submodule.mkQ _).lTensor M w) = Submodule.Quotient.mk (phi M e w) := by
  induction w with
  | zero => simp
  | tmul m z => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Submodule.Quotient.mk_add]

theorem phi_surj (e : K1 →ₗ[A] K2)
    (h : Function.Injective ((LinearMap.range e).subtype.lTensor M)) :
    Function.Surjective (phi M e) := by
  rintro ⟨w, hw⟩
  have he : e = (LinearMap.range e).subtype ∘ₗ e.rangeRestrict := by ext; rfl
  have h1 : e.rangeRestrict.lTensor M w = 0 := by
    apply h
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← he]
    exact hw
  have hex : Function.Exact (LinearMap.ker e).subtype e.rangeRestrict := by
    intro z
    constructor
    · intro hz
      exact ⟨⟨z, congrArg Subtype.val hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.2
  obtain ⟨v, hv⟩ := (lTensor_exact M hex e.surjective_rangeRestrict w).1 h1
  exact ⟨v, Subtype.ext hv⟩

theorem surj (d : K0 →ₗ[A] K1) (e : K1 →ₗ[A] K2)
    (h : Function.Injective ((LinearMap.range e).subtype.lTensor M)) :
    Function.Surjective (bc M d e) := by
  intro w
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨v, rfl⟩ := phi_surj M e h w
  exact ⟨_, bc_mk M d e v⟩

theorem inj (d : K0 →ₗ[A] K1) (e : K1 →ₗ[A] K2) (hde : e ∘ₗ d = 0)
    (h : Function.Injective ((LinearMap.ker e).subtype.lTensor M)) :
    Function.Injective (bc M d e) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective M
    (Submodule.mkQ_surjective ((LinearMap.range d).comap (LinearMap.ker e).subtype)) w
  rw [bc_mk, Submodule.Quotient.mk_eq_zero] at hw
  obtain ⟨u, hu⟩ := hw
  let d' : K0 →ₗ[A] LinearMap.ker e := d.codRestrict _ (fun z => LinearMap.congr_fun hde z)
  have h1 : v = d'.lTensor M u := by
    apply h
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact hu.symm
  rw [h1, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have h2 : (Submodule.mkQ ((LinearMap.range d).comap (LinearMap.ker e).subtype)) ∘ₗ d' = 0 := by
    ext z
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
  rw [h2, LinearMap.lTensor_zero, LinearMap.zero_apply]

theorem target_sub (d : K0 →ₗ[A] K1) (e : K1 →ₗ[A] K2)
    (h : Function.Injective ((LinearMap.range e).subtype.lTensor M)) (h0 : ∀ v, phi M e v = 0) :
    Subsingleton (H (d.lTensor M) (e.lTensor M)) := by
  have h1 : ∀ a : H (d.lTensor M) (e.lTensor M), a = 0 := by
    intro a
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := phi_surj M e h a
    rw [h0 v]
    rfl
  exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩

theorem range_inj (e : K1 →ₗ[A] K2) (h : Module.Flat A (K2 ⧸ LinearMap.range e)) :
    Function.Injective ((LinearMap.range e).subtype.lTensor M) :=
  LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range e).mkQ
    (Submodule.mkQ_surjective _) _ (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_mkQ _) M

theorem ker_inj (e : K1 →ₗ[A] K2) (h : Module.Flat A (LinearMap.range e)) :
    Function.Injective ((LinearMap.ker e).subtype.lTensor M) :=
  LinearMap.lTensor_injective_of_exact_of_flat e.rangeRestrict e.surjective_rangeRestrict _
    (Submodule.injective_subtype _) (by
      intro z
      constructor
      · intro hz
        exact ⟨⟨z, congrArg Subtype.val hz⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        exact Subtype.ext z.2) M
end

section
variable (k : Type) [Field k]

theorem x_ne : x k ≠ 0 := by
  unfold x
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  exact MvPolynomial.X_ne_zero 0

theorem y_ne : y k ≠ 0 := by
  unfold y
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  exact MvPolynomial.X_ne_zero 1

theorem U1_eq (i : ℕ) :
    (y k)⁻¹ * (x k / y k) ^ i = (x k)⁻¹ * (y k / x k) ^ (-(i : ℤ) - 1) := by
  have hx := x_ne k
  have hy := y_ne k
  rw [zpow_sub₀ (div_ne_zero hy hx), zpow_neg, zpow_natCast, zpow_one, div_pow, div_pow]
  field_simp

theorem le0 : U0 k ≤ U01 k := by
  unfold U0
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨(i : ℤ), by simp⟩

theorem le1 : U1 k ≤ U01 k := by
  unfold U1
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨-(i : ℤ) - 1, (U1_eq k i).symm⟩

theorem sup : U01 k ≤ U0 k ⊔ U1 k := by
  unfold U01
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i 0 with hi | hi
  · refine Submodule.mem_sup_right (Submodule.subset_span ⟨(-i - 1).toNat, ?_⟩)
    change (y k)⁻¹ * (x k / y k) ^ (-i - 1).toNat = (x k)⁻¹ * (y k / x k) ^ i
    rw [U1_eq]
    congr 2
    omega
  · refine Submodule.mem_sup_left (Submodule.subset_span ⟨i.toNat, ?_⟩)
    change (x k)⁻¹ * (y k / x k) ^ i.toNat = (x k)⁻¹ * (y k / x k) ^ i
    rw [← zpow_natCast]
    congr 2
    omega

theorem den0 (f : Rat k) (hf : f ∈ U0 k) :
    ∃ (n : ℕ) (p : Plane k), f * x k ^ n = algebraMap (Plane k) (Rat k) p := by
  have hx := x_ne k
  unfold U0 at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    refine ⟨i + 1, MvPolynomial.X 1 ^ i, ?_⟩
    rw [map_pow]
    change (x k)⁻¹ * (y k / x k) ^ i * x k ^ (i + 1) = y k ^ i
    rw [div_pow, pow_succ]
    field_simp
  | zero => exact ⟨0, 0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨n, p, hp⟩ := hf
    obtain ⟨m, q, hq⟩ := hg
    refine ⟨n + m, p * MvPolynomial.X 0 ^ m + q * MvPolynomial.X 0 ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    change (f + g) * x k ^ (n + m) = f * x k ^ n * x k ^ m + g * x k ^ m * x k ^ n
    ring
  | smul a f _ hf =>
    obtain ⟨n, p, hp⟩ := hf
    exact ⟨n, a * p, by rw [map_mul, ← hp, Algebra.smul_def, mul_assoc]⟩

theorem den1 (f : Rat k) (hf : f ∈ U1 k) :
    ∃ (n : ℕ) (p : Plane k), f * y k ^ n = algebraMap (Plane k) (Rat k) p := by
  have hx := y_ne k
  unfold U1 at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    refine ⟨i + 1, MvPolynomial.X 0 ^ i, ?_⟩
    rw [map_pow]
    change (y k)⁻¹ * (x k / y k) ^ i * y k ^ (i + 1) = x k ^ i
    rw [div_pow, pow_succ]
    field_simp
  | zero => exact ⟨0, 0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨n, p, hp⟩ := hf
    obtain ⟨m, q, hq⟩ := hg
    refine ⟨n + m, p * MvPolynomial.X 1 ^ m + q * MvPolynomial.X 1 ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    change (f + g) * y k ^ (n + m) = f * y k ^ n * y k ^ m + g * y k ^ m * y k ^ n
    ring
  | smul a f _ hf =>
    obtain ⟨n, p, hp⟩ := hf
    exact ⟨n, a * p, by rw [map_mul, ← hp, Algebra.smul_def, mul_assoc]⟩

theorem not_dvd : ¬ (MvPolynomial.X 0 : Plane k) ∣ MvPolynomial.X 1 := by
  rw [MvPolynomial.X_dvd_X]
  simp

theorem glue (f : Rat k) (h0 : f ∈ U0 k) (h1 : f ∈ U1 k) :
    f ∈ (algebraMap (Plane k) (Rat k)).range := by
  obtain ⟨n, p, hp⟩ := den0 k f h0
  obtain ⟨m, q, hq⟩ := den1 k f h1
  have hinj := IsFractionRing.injective (Plane k) (Rat k)
  have h2 : p * MvPolynomial.X 1 ^ m = q * MvPolynomial.X 0 ^ n := by
    apply hinj
    rw [map_mul, map_mul, ← hp, ← hq, map_pow, map_pow]
    change f * x k ^ n * y k ^ m = f * y k ^ m * x k ^ n
    ring
  have hpr : Prime (MvPolynomial.X 0 : Plane k) := MvPolynomial.X_prime
  have h3 : (MvPolynomial.X 0 : Plane k) ^ n ∣ p := by
    refine hpr.pow_dvd_of_dvd_mul_right n (b := MvPolynomial.X 1 ^ m) ?_ ⟨q, by rw [h2]; ring⟩
    exact fun h => not_dvd k (hpr.dvd_of_dvd_pow h)
  obtain ⟨r, rfl⟩ := h3
  refine ⟨r, ?_⟩
  have hx := pow_ne_zero n (x_ne k)
  apply mul_right_cancel₀ hx
  rw [hp, map_mul, map_pow]
  change _ = x k ^ n * _
  ring

theorem xinv : (x k)⁻¹ ∈ U0 k := Submodule.subset_span ⟨0, by simp⟩
theorem yinv : (y k)⁻¹ ∈ U1 k := Submodule.subset_span ⟨0, by simp⟩

theorem one0 : (1 : Rat k) ∈ U0 k := by
  have := (U0 k).smul_mem (MvPolynomial.X 0) (xinv k)
  rw [Algebra.smul_def] at this
  change x k * (x k)⁻¹ ∈ _ at this
  rwa [mul_inv_cancel₀ (x_ne k)] at this
theorem one1 : (1 : Rat k) ∈ U1 k := by
  have := (U1 k).smul_mem (MvPolynomial.X 1) (yinv k)
  rw [Algebra.smul_def] at this
  change y k * (y k)⁻¹ ∈ _ at this
  rwa [mul_inv_cancel₀ (y_ne k)] at this

theorem mem0 (r : Plane k) : algebraMap (Plane k) (Rat k) r ∈ U0 k := by
  have := (U0 k).smul_mem r (one0 k)
  rwa [Algebra.smul_def, mul_one] at this
theorem mem1 (r : Plane k) : algebraMap (Plane k) (Rat k) r ∈ U1 k := by
  have := (U1 k).smul_mem r (one1 k)
  rwa [Algebra.smul_def, mul_one] at this

theorem origin_zero (a : Plane k) (ha : a ∈ Ideal.span {(MvPolynomial.X 0 : Plane k), MvPolynomial.X 1})
    (w : Origin k) : a • w = 0 := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  change Ideal.Quotient.mk _ (a * w) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ ha)

/-- Evaluation at the origin. -/
theorem origin_nontrivial : Nontrivial (Origin k) := by
  apply Ideal.Quotient.nontrivial_iff.2
  intro h
  have h1 : (1 : Plane k) ∈ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 2)) := by
    have hle : Ideal.span {(MvPolynomial.X 0 : Plane k), MvPolynomial.X 1} ≤
        RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 2)) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp
    exact hle (h ▸ Submodule.mem_top)
  simp at h1
end

end OMA.P_mo_477210

open OMA.P_mo_477210

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_477210.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ K0 K1 K2 _ _ _ _ _ _ d e hde hK M _ _
    constructor
    · refine inj M d e hde (ker_inj M e ?_)
      infer_instance
    · refine surj M d e (range_inj M e ?_)
      infer_instance
  · intro A _ K0 K1 K2 _ _ _ _ _ _ d e hde hQ M _ _
    exact ⟨surj M d e (range_inj M e hQ), fun hI =>
      ⟨inj M d e hde (ker_inj M e hI), surj M d e (range_inj M e hQ)⟩⟩
  · intro k _
    refine ⟨le0 k, le1 k, ?_⟩
    intro e he
    have hval : ∀ z : U0 k × U1 k, ((e z : U01 k) : Rat k) = z.1 - z.2 := by
      intro z
      rw [he]
      change ((Submodule.inclusion (le0 k) z.1 + -(Submodule.inclusion (le1 k) z.2) : U01 k) : Rat k) = _
      rw [Submodule.coe_add, Submodule.coe_neg, sub_eq_add_neg]
      rfl
    have hker : ∀ z : U0 k × U1 k, z ∈ LinearMap.ker e ↔ (z.1 : Rat k) = z.2 := by
      intro z
      rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero, hval, sub_eq_zero]
    have hsurj : Function.Surjective e := by
      rintro ⟨w, hw⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (sup k hw)
      refine ⟨(⟨a, ha⟩, ⟨-b, (U1 k).neg_mem hb⟩), Subtype.ext ?_⟩
      rw [hval]
      simp
    have hglob : ∀ f : Rat k, (∃ z ∈ LinearMap.ker e, (z.1 : Rat k) = f) ↔
          f ∈ (algebraMap (Plane k) (Rat k)).range := by
      intro f
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact glue k _ z.1.2 (((hker z).1 hz) ▸ z.2.2)
      · rintro ⟨r, rfl⟩
        exact ⟨(⟨_, mem0 k r⟩, ⟨_, mem1 k r⟩), (hker _).2 rfl, rfl⟩
    -- the constant section
    let s : LinearMap.ker e := ⟨(⟨1, one0 k⟩, ⟨1, one1 k⟩), (hker _).2 rfl⟩
    have hgen : ∀ z : LinearMap.ker e, ∃ r : Plane k, z = r • s := by
      intro z
      obtain ⟨r, hr⟩ := (hglob z.1.1).1 ⟨z.1, z.2, rfl⟩
      refine ⟨r, ?_⟩
      have h2 := (hker _).1 z.2
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change (z.1.1 : Rat k) = r • (1 : Rat k)
        rw [Algebra.smul_def, mul_one, hr]
      · apply Subtype.ext
        change (z.1.2 : Rat k) = r • (1 : Rat k)
        rw [Algebra.smul_def, mul_one, hr, h2]
    have hsub : Subsingleton (H ((0 : PUnit →ₗ[Plane k] _).lTensor (Origin k)) (e.lTensor (Origin k))) := by
      refine target_sub (Origin k) _ e (range_inj _ e (by
        have : LinearMap.range e = ⊤ := LinearMap.range_eq_top.2 hsurj
        rw [this]; infer_instance)) fun v => ?_
      have hz : phi (Origin k) e v = 0 := by
        apply Subtype.ext
        change (LinearMap.ker e).subtype.lTensor (Origin k) v = 0
        induction v with
        | zero => simp
        | add a b ha hb => rw [map_add, ha, hb, add_zero]
        | tmul m z =>
          obtain ⟨r, rfl⟩ := hgen z
          rw [LinearMap.lTensor_tmul, map_smul, tmul_smul]
          have hs : (LinearMap.ker e).subtype s =
              (MvPolynomial.X 0 : Plane k) • ((⟨_, xinv k⟩, 0) : U0 k × U1 k) +
              (MvPolynomial.X 1 : Plane k) • ((0, ⟨_, yinv k⟩) : U0 k × U1 k) := by
            apply Prod.ext
            · apply Subtype.ext
              change (1 : Rat k) = (((MvPolynomial.X 0 : Plane k) • (x k)⁻¹ + (MvPolynomial.X 1 : Plane k) • 0 : Rat k))
              rw [smul_zero, add_zero, Algebra.smul_def]
              exact (mul_inv_cancel₀ (x_ne k)).symm
            · apply Subtype.ext
              change (1 : Rat k) = (((MvPolynomial.X 0 : Plane k) • 0 + (MvPolynomial.X 1 : Plane k) • (y k)⁻¹ : Rat k))
              rw [smul_zero, zero_add, Algebra.smul_def]
              exact (mul_inv_cancel₀ (y_ne k)).symm
          rw [hs, tmul_add, tmul_smul, tmul_smul, smul_tmul', smul_tmul',
            origin_zero k _ (Ideal.subset_span (by simp)), origin_zero k _ (Ideal.subset_span (by simp))]
          simp
      exact hz
    have hnon : Nontrivial (Origin k ⊗[Plane k] H (0 : PUnit →ₗ[Plane k] _) e) := by
      haveI := origin_nontrivial k
      -- the coefficient of the constant section
      let c : LinearMap.ker e →ₗ[Plane k] Rat k :=
        (U0 k).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ (LinearMap.ker e).subtype
      let ι : Plane k →ₗ[Plane k] Rat k := Algebra.linearMap _ _
      have hι : Function.Injective ι := IsFractionRing.injective (Plane k) (Rat k)
      have hc : ∀ z, c z ∈ LinearMap.range ι := fun z => (hglob _).1 ⟨z.1, z.2, rfl⟩
      let c' : LinearMap.ker e →ₗ[Plane k] Plane k :=
        (LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ c.codRestrict _ hc
      have hc's : c' s = 1 := by
        change (LinearEquiv.ofInjective ι hι).symm _ = 1
        rw [LinearEquiv.symm_apply_eq]
        apply Subtype.ext
        change (1 : Rat k) = algebraMap (Plane k) (Rat k) 1
        rw [map_one]
      let q : H (0 : PUnit →ₗ[Plane k] _) e →ₗ[Plane k] Plane k := Submodule.liftQ _ c' (by
        rintro z ⟨u, hu⟩
        have hz : z = 0 := Subtype.ext hu.symm
        rw [hz]; exact Submodule.zero_mem _)
      let t : Origin k ⊗[Plane k] H (0 : PUnit →ₗ[Plane k] _) e →ₗ[Plane k] Origin k :=
        (TensorProduct.rid _ _).toLinearMap ∘ₗ q.lTensor (Origin k)
      have ht : t ((1 : Origin k) ⊗ₜ Submodule.Quotient.mk s) = 1 := by
        change (TensorProduct.rid _ _) ((1 : Origin k) ⊗ₜ c' s) = 1
        rw [hc's, TensorProduct.rid_tmul, one_smul]
      refine ⟨⟨(1 : Origin k) ⊗ₜ Submodule.Quotient.mk s, 0, fun h => ?_⟩⟩
      rw [h, map_zero] at ht
      exact zero_ne_one ht
    refine ⟨hsurj, hglob, hnon, hsub, fun hin => ?_⟩
    obtain ⟨a, b, hab⟩ := hnon
    exact hab (hin (Subsingleton.elim _ _))
