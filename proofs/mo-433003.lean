import OMAStatements.S_mo_433003

namespace OMA.P_mo_433003
open OMA.S_mo_433003
open TensorProduct LieModule.Cohomology

/-! ### Full faithfulness -/
section full
variable {K : Type} [Field K] {n : ℕ} {M N : Type} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- The coordinate in M of the basis vector with index a. -/
noncomputable def co (a : Fin n) : M ⊗[K] (Fin n → K) →ₗ[K] M :=
  (TensorProduct.rid K M).toLinearMap ∘ₗ LinearMap.lTensor M (LinearMap.proj a)

theorem co_tmul (a : Fin n) (m : M) (v : Fin n → K) : co a (m ⊗ₜ[K] v) = v a • m := by
  simp [co]

/-- The basis vector with index a. -/
def bv (a : Fin n) : Fin n → K := Pi.single a 1

theorem co_bv (a : Fin n) (m : M) : co a (m ⊗ₜ[K] (bv a : Fin n → K)) = m := by
  rw [co_tmul, bv, Pi.single_eq_same, one_smul]

variable [Module (H K) M] [IsScalarTower K (H K) M] [Module (H K) N] [IsScalarTower K (H K) N]

/-- The matrix unit. -/
def mu {a b : Fin n} (h : a ≠ b) : sl K n := LieAlgebra.SpecialLinear.single a b h 1

theorem mu_mulVec {a b : Fin n} (h : a ≠ b) (v : Fin n → K) :
    (mu h : sl K n).1.mulVec v = v b • (bv a : Fin n → K) := by
  change (Matrix.single a b (1 : K)).mulVec v = _
  funext i
  rw [Matrix.single_mulVec]
  by_cases hi : i = a
  · subst hi; simp [bv]
  · simp [bv, hi]

theorem act_mu {a b : Fin n} (h : a ≠ b) (p : H K) (w : M ⊗[K] (Fin n → K)) :
    act K n M (p ⊗ₜ mu h) w = ((p • co b w) ⊗ₜ[K] (bv a : Fin n → K) : M ⊗[K] (Fin n → K)) := by
  induction w using TensorProduct.induction_on with
  | zero =>
    refine (map_zero (act K n M (p ⊗ₜ mu h))).trans ?_
    rw [map_zero, smul_zero, zero_tmul]; rfl
  | add w₁ w₂ h₁ h₂ =>
    refine (map_add (act K n M (p ⊗ₜ mu h)) _ _).trans ?_
    refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
    rw [map_add, smul_add, add_tmul]; rfl
  | tmul m v =>
    change ((p • m) ⊗ₜ[K] ((mu h : sl K n).1.mulVec v) : M ⊗[K] (Fin n → K)) = _
    rw [mu_mulVec, co_tmul, tmul_smul, smul_comm p (v b) m, smul_tmul']

theorem act_bv {a b : Fin n} (h : a ≠ b) (p : H K) (m : M) :
    act K n M (p ⊗ₜ mu h) (m ⊗ₜ[K] (bv b : Fin n → K) : M ⊗[K] (Fin n → K)) =
      ((p • m) ⊗ₜ[K] (bv a : Fin n → K) : M ⊗[K] (Fin n → K)) := by
  rw [act_mu, co_bv]

theorem exists_ne' (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, a ≠ b := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨b, hb⟩ := exists_ne a
  exact ⟨b, hb.symm⟩

theorem bij (hn : 2 ≤ n) : Function.Bijective (swMap K n M N) := by
  let o : Fin n := ⟨0, by omega⟩
  constructor
  · intro f g h
    apply LinearMap.ext
    intro m
    have h1 : (f m) ⊗ₜ[K] (bv o : Fin n → K) = (g m) ⊗ₜ[K] (bv o : Fin n → K) :=
      congrArg (fun t => t (m ⊗ₜ[K] (bv o : Fin n → K) : M ⊗[K] (Fin n → K))) h
    have h2 := congrArg (co o) h1
    rwa [co_bv, co_bv] at h2
  · intro φ
    let ψ : M ⊗[K] (Fin n → K) →ₗ[K] N ⊗[K] (Fin n → K) := φ.toLinearMap
    have hψ : ∀ (x : Loop K n) (w : M ⊗[K] (Fin n → K)), ψ (act K n M x w) = act K n N x (ψ w) :=
      fun x w => φ.map_lie x w
    let f0 : Fin n → M →ₗ[K] N := fun b =>
      co b ∘ₗ ψ ∘ₗ (TensorProduct.mk K M (Fin n → K)).flip (bv b)
    have key : ∀ {a b : Fin n}, a ≠ b → ∀ (p : H K) (m : M),
        ψ ((p • m) ⊗ₜ[K] (bv a : Fin n → K)) = (p • f0 b m) ⊗ₜ[K] (bv a : Fin n → K) := by
      intro a b h p m
      have h1 := hψ (p ⊗ₜ mu h) (m ⊗ₜ[K] (bv b : Fin n → K))
      rw [act_bv h p m] at h1
      exact h1.trans (act_mu h p _)
    have heq : ∀ {a b : Fin n}, a ≠ b → f0 a = f0 b := by
      intro a b h
      apply LinearMap.ext
      intro m
      have h1 := congrArg (co a) (key h 1 m)
      rw [one_smul, one_smul, co_bv] at h1
      exact h1
    have hall : ∀ a, f0 a = f0 o := by
      intro a
      by_cases h : a = o
      · rw [h]
      · exact heq h
    have key2 : ∀ (a : Fin n) (p : H K) (m : M),
        ψ ((p • m) ⊗ₜ[K] (bv a : Fin n → K)) = (p • f0 o m) ⊗ₜ[K] (bv a : Fin n → K) := by
      intro a p m
      obtain ⟨b, hb⟩ := exists_ne' hn a
      rw [key hb, hall b]
    have hlin : ∀ (p : H K) (m : M), f0 o (p • m) = p • f0 o m := by
      intro p m
      have h1 := congrArg (co o) (key2 o p m)
      rw [co_bv] at h1
      exact h1
    let F : M →ₗ[H K] N := { toFun := f0 o, map_add' := (f0 o).map_add, map_smul' := hlin }
    refine ⟨F, ?_⟩
    have hF : LinearMap.rTensor (Fin n → K) (f0 o) = ψ := by
      apply TensorProduct.ext
      apply LinearMap.ext
      intro m
      apply (Pi.basisFun K (Fin n)).ext
      intro a
      have h1 := key2 a 1 m
      rw [one_smul, one_smul] at h1
      rw [Pi.basisFun_apply]
      exact h1.symm
    apply LieModuleHom.ext
    intro w
    exact congrArg (fun t => t w) hF

end full

/-! ### Extensions over the Hecke algebra -/
section hecke
variable (K : Type) [Field K]

theorem pid : IsPrincipalIdealRing (H K) := by
  constructor
  intro I
  have hloc : IsLocalization.Away (Polynomial.X : Polynomial K) (LaurentPolynomial K) := inferInstance
  have h1 := IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial K))
    (LaurentPolynomial K) I
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal
    (Ideal.comap (algebraMap (Polynomial K) (LaurentPolynomial K)) I)
  refine ⟨algebraMap (Polynomial K) (LaurentPolynomial K) g, ?_⟩
  have hg' : Ideal.under (Polynomial K) I = Ideal.span {g} := hg
  rw [← h1, hg']
  change Ideal.map _ (Ideal.span {g}) = Ideal.span _
  rw [Ideal.map_span, Set.image_singleton]

theorem ext_zero (M N : Type) [AddCommGroup M] [Module K M] [Module (H K) M]
    [IsScalarTower K (H K) M] [Module.Finite K M] [AddCommGroup N] [Module (H K) N] (i : ℕ)
    (hi : 2 ≤ i) :
    Subsingleton (CategoryTheory.Abelian.Ext.{0} (ModuleCat.of (H K) M) (ModuleCat.of (H K) N) i) := by
  have := pid K
  have hd : IsDomain (H K) := inferInstanceAs (IsDomain (LaurentPolynomial K))
  have hf : Module.Finite (H K) M := Module.Finite.of_restrictScalars_finite K (H K) M
  obtain ⟨r, f, hs⟩ := Module.Finite.exists_fin' (H K) M
  obtain ⟨s, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun (H K) (Fin r)) (LinearMap.ker f)
  let S : CategoryTheory.ShortComplex (ModuleCat.{0} (H K)) :=
    CategoryTheory.ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f)
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact x.2)
  have hS : S.ShortExact :=
    { exact := by
        rw [CategoryTheory.ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).2 hs }
  have p1 : CategoryTheory.Projective S.X₁ := ModuleCat.projective_of_free b
  have p2 : CategoryTheory.Projective S.X₂ := ModuleCat.projective_of_free (Pi.basisFun (H K) (Fin r))
  have h3 : CategoryTheory.HasProjectiveDimensionLT S.X₃ 2 :=
    hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
  exact CategoryTheory.HasProjectiveDimensionLT.subsingleton (ModuleCat.of (H K) M) 2 (hX := h3) i hi _

end hecke

/-! ### The residue class on the loop side -/
section loop
variable (K : Type) [Field K] [CharZero K] (n : ℕ)

theorem trForm_apply (x y : sl K n) : trForm K n x y = (x.1 * y.1).trace := rfl

theorem trForm_symm : (trForm K n).IsSymm :=
  ⟨fun x y => by
    simp only [trForm_apply, RingHom.id_apply]
    exact Matrix.trace_mul_comm _ _⟩

theorem trForm_inv : (trForm K n).lieInvariant (sl K n) := by
  intro x y z
  simp only [trForm_apply]
  change ((x.1 * y.1 - y.1 * x.1) * z.1).trace = - (y.1 * (x.1 * z.1 - z.1 * x.1)).trace
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc x.1 y.1 z.1,
    Matrix.trace_mul_comm x.1 (y.1 * z.1), Matrix.mul_assoc y.1 z.1 x.1, Matrix.mul_assoc y.1 x.1 z.1]
  ring

noncomputable abbrev res : LinearMap.BilinForm K (Loop K n) :=
  LieAlgebra.LoopAlgebra.residuePairing K ℤ (sl K n) (trForm K n)

theorem res_alt (x : Loop K n) : res K n x x = 0 := by
  have h := twoCochain_alt
    (LieAlgebra.LoopAlgebra.twoCochainOfBilinear K ℤ (sl K n) (trForm K n) (trForm_symm K n)) x
  rw [LieAlgebra.LoopAlgebra.twoCochainOfBilinear_apply_apply] at h
  exact (LinearEquiv.map_eq_zero_iff _).1 h

theorem res_skew (x y : Loop K n) : res K n x y = - res K n y x := by
  have h := res_alt K n (x + y)
  simp only [map_add, LinearMap.add_apply, res_alt, zero_add, add_zero] at h
  linear_combination h

theorem res_cocycle (x y z : Loop K n) :
    res K n x ⁅y, z⁆ = res K n ⁅x, y⁆ z + res K n y ⁅x, z⁆ := by
  have h := (mem_twoCocycle_iff_of_trivial K (Loop K n) _ _).1
    (LieAlgebra.LoopAlgebra.twoCocycleOfBilinear K ℤ (sl K n) (trForm K n) (trForm_inv K n)
      (trForm_symm K n)).2 x y z
  simp only [LieAlgebra.LoopAlgebra.twoCocycleOfBilinear_coe,
    LieAlgebra.LoopAlgebra.twoCochainOfBilinear_apply_apply, ← map_add] at h
  exact (LinearEquiv.injective _) h

variable (M : Type) [AddCommGroup M] [Module K M] [Module (H K) M] [IsScalarTower K (H K) M]

/-- The residue cocycle times the identity. -/
noncomputable def cc : twoCochain K (Loop K n) (SW K n M →ₗ[K] SW K n M) :=
  ⟨(res K n).compr₂ (LinearMap.toSpanSingleton K _ LinearMap.id), by
    intro x
    change res K n x x • LinearMap.id = 0
    rw [res_alt, zero_smul]⟩

theorem cc_apply (x y : Loop K n) : cc K n M x y = res K n x y • LinearMap.id := rfl

theorem lie_scalar (x : Loop K n) (r : K) :
    ⁅x, (r • LinearMap.id : SW K n M →ₗ[K] SW K n M)⁆ = 0 := by
  apply LinearMap.ext
  intro m
  rw [LieHom.lie_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply, lie_smul, sub_self, LinearMap.zero_apply]

theorem cc_mem : cc K n M ∈ twoCocycle K (Loop K n) (SW K n M →ₗ[K] SW K n M) := by
  rw [mem_twoCocycle_iff]
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro z
  rw [d₂₃_apply]
  simp only [cc_apply, lie_scalar]
  have h : - res K n ⁅x, y⁆ z + res K n ⁅x, z⁆ y - res K n ⁅y, z⁆ x = 0 := by
    have h1 := res_cocycle K n x y z
    have h2 := res_skew K n x ⁅y, z⁆
    have h3 := res_skew K n y ⁅x, z⁆
    linear_combination h1 - h2 + h3
  have h' : (- res K n ⁅x, y⁆ z + res K n ⁅x, z⁆ y - res K n ⁅y, z⁆ x) •
      (LinearMap.id : SW K n M →ₗ[K] SW K n M) = 0 := by rw [h, zero_smul]
  rw [sub_smul, add_smul, neg_smul] at h'
  refine Eq.trans ?_ h'
  abel

theorem trace_lie [Module.Finite K M] (x : Loop K n) (g : SW K n M →ₗ[K] SW K n M) :
    LinearMap.trace K _ ⁅x, g⁆ = 0 := by
  have h : ⁅x, g⁆ = (act K n M x : Module.End K (SW K n M)) * g - g * act K n M x := by
    apply LinearMap.ext
    intro m
    rfl
  rw [h, map_sub, LinearMap.trace_mul_comm, sub_self]

theorem cc_not_mem (hn : 2 ≤ n) [Module.Finite K M] [Nontrivial M] :
    cc K n M ∉ LinearMap.range (d₁₂ K (Loop K n) (SW K n M →ₗ[K] SW K n M)) := by
  rintro ⟨g, hg⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [a, b])
  let h : sl K n := LieAlgebra.SpecialLinear.singleSubSingle a b 1
  have hv : h.1 = Matrix.single a a 1 - Matrix.single b b 1 := rfl
  have ht : trForm K n h h = 2 := by
    rw [trForm_apply, hv]
    simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.trace_sub]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hab, Matrix.single_mul_single_of_ne _ _ _ _ hab.symm]
    simp
    norm_num
  let x : Loop K n := AddMonoidAlgebra.single (1 : ℤ) (1 : K) ⊗ₜ h
  let y : Loop K n := AddMonoidAlgebra.single (-1 : ℤ) (1 : K) ⊗ₜ h
  have hxy : ⁅x, y⁆ = 0 := by
    change (_ : H K) ⊗ₜ[K] ⁅h, h⁆ = 0
    rw [lie_self, tmul_zero]
  have hr : res K n x y = -2 := by
    simp only [res, LieAlgebra.LoopAlgebra.residuePairing_apply_apply, x, y,
      LieAlgebra.LoopAlgebra.toFinsupp_single_tmul]
    rw [Finsupp.sum_single_index]
    · rw [neg_neg, Finsupp.single_eq_same, ht]; simp
    · simp
  have h1 : d₁₂ K (Loop K n) (SW K n M →ₗ[K] SW K n M) g x y = cc K n M x y := by rw [hg]
  rw [d₁₂_apply_apply, hxy, map_zero, sub_zero, cc_apply, hr] at h1
  have h2 := congrArg (LinearMap.trace K _) h1
  rw [map_sub, trace_lie, trace_lie, sub_zero, map_smul] at h2
  have hfin : Module.Finite K (SW K n M) := inferInstanceAs (Module.Finite K (M ⊗[K] (Fin n → K)))
  rw [LinearMap.trace_id] at h2
  have hrk : Module.finrank K (SW K n M) = Module.finrank K M * n := by
    change Module.finrank K (M ⊗[K] (Fin n → K)) = _
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
  have hpos : Module.finrank K M * n ≠ 0 :=
    Nat.mul_ne_zero Module.finrank_pos.ne' (by omega)
  rw [hrk, smul_eq_mul] at h2
  have h3 : ((Module.finrank K M * n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 hpos
  exact mul_ne_zero (neg_ne_zero.2 two_ne_zero) h3 h2.symm

end loop

end OMA.P_mo_433003

theorem OMA.solution : type_of% @OMA.S_mo_433003.main := by
  intro K _ _ n hn
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ _ _ _ _ _ _
    exact OMA.P_mo_433003.bij hn
  · intro M N _ _ _ _ _ _ _ i hi
    exact OMA.P_mo_433003.ext_zero K M N i hi
  · intro M _ _ _ _ _ _
    exact ⟨OMA.P_mo_433003.cc K n M, OMA.P_mo_433003.cc_mem K n M,
      fun x y => rfl, OMA.P_mo_433003.cc_not_mem K n M hn⟩
