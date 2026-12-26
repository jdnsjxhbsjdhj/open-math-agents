import OMAStatements.S_mo_405074
import Mathlib

namespace OMA.P_mo_405074

open OMA.S_mo_405074

private lemma exists_functional_eq_one {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} {v : V} (hv : v ∉ S) :
    ∃ α : V →ₗ[K] K, (∀ x ∈ S, α x = 0) ∧ α v = 1 := by
  let q : V ⧸ S := S.mkQ v
  have hqne : q ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let Lq : Submodule K (V ⧸ S) := Submodule.span K {q}
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl Lq
  let m : K →ₗ[K] V ⧸ S := LinearMap.toSpanSingleton K (V ⧸ S) q
  have hminj : Function.Injective m := fun r₁ r₂ hr => by
    have : (r₁ - r₂) • q = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hr
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hqne)
  have hmrange : LinearMap.range m = Lq := LinearMap.span_singleton_eq_range K (V ⧸ S) q |>.symm
  let e : K ≃ₗ[K] Lq := (LinearEquiv.ofInjective m hminj).trans (LinearEquiv.ofEq _ _ hmrange)
  let β : V ⧸ S →ₗ[K] K := e.symm.toLinearMap.comp (Submodule.projectionOnto Lq P hP)
  refine ⟨β.comp S.mkQ, fun x hx => ?_, ?_⟩
  · have hx0 : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    simp [hx0]
  · have hqmem : q ∈ Lq := Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩
    have hproj : Submodule.projectionOnto Lq P hP q = ⟨q, hqmem⟩ :=
      Submodule.projectionOnto_apply_left hP ⟨q, hqmem⟩
    have he1 : e 1 = ⟨q, hqmem⟩ := by
      apply Subtype.ext
      change (1 : K) • q = q
      exact one_smul K q
    change e.symm (Submodule.projectionOnto Lq P hP q) = 1
    rw [hproj, ← he1, e.symm_apply_apply]

private def evalFunc {K L W : Type u} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] (α : W →ₗ[K] K) :
    TensorProduct K L W →ₗ[L] L :=
  let b : L →ₗ[L] W →ₗ[K] L :=
    { toFun := fun l =>
        { toFun := fun w => l * algebraMap K L (α w)
          map_add' := fun w₁ w₂ => by rw [map_add, map_add, mul_add]
          map_smul' := fun r w => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, map_mul]
            rw [Algebra.smul_def]
            ring }
      map_add' := fun l₁ l₂ => by apply LinearMap.ext; intro w; exact add_mul l₁ l₂ _
      map_smul' := fun c l => by
        apply LinearMap.ext; intro w
        change (c * l) * algebraMap K L (α w) = c * (l * algebraMap K L (α w))
        ring }
  TensorProduct.AlgebraTensorModule.lift b

private lemma evalFunc_tmul {K L W : Type u} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] (α : W →ₗ[K] K) (l : L) (w : W) :
    evalFunc α (TensorProduct.tmul K l w) = l * algebraMap K L (α w) :=
  rfl

private lemma baseChange_injective_of_field (K L V W : Type u) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f g : V →ₗ[K] W} (h : f.baseChange L = g.baseChange L) : f = g := by
  ext v
  by_contra hne
  have hsub : (f - g) v ∉ (⊥ : Submodule K W) := by simp [sub_ne_zero.mpr hne]
  obtain ⟨α, _, hα⟩ := exists_functional_eq_one hsub
  have hbc : (f - g).baseChange L = 0 := by
    rw [LinearMap.baseChange_sub, h]
    exact sub_self (g.baseChange L)
  have h0 : evalFunc α (((f - g).baseChange L) (TensorProduct.tmul K (1 : L) v)) = 0 := by
    rw [hbc, LinearMap.zero_apply, map_zero]
  have h1 : evalFunc α (((f - g).baseChange L) (TensorProduct.tmul K (1 : L) v)) = 1 := by
    rw [LinearMap.baseChange_tmul, evalFunc_tmul, hα, map_one, mul_one]
  rw [h1] at h0
  exact one_ne_zero h0

private lemma exact_of_baseChange_exact (K L U V W : Type u) [Field K] [Field L] [Algebra K L]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (h : Function.Exact (f.baseChange L) (g.baseChange L)) :
    Function.Exact f g := by
  intro v
  constructor
  · intro hv
    have hbv : (g.baseChange L) (TensorProduct.tmul K (1 : L) v) = 0 := by
      rw [LinearMap.baseChange_tmul, hv, TensorProduct.tmul_zero]
    obtain ⟨t, ht⟩ := (h _).mp hbv
    by_contra hnot
    obtain ⟨α, hαS, hαv⟩ := exists_functional_eq_one (S := LinearMap.range f) hnot
    have hcomp0 : (evalFunc (L := L) α).comp (f.baseChange L) = 0 := by
      apply LinearMap.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l u =>
        change evalFunc α ((f.baseChange L) (TensorProduct.tmul K l u)) = 0
        rw [LinearMap.baseChange_tmul, evalFunc_tmul, hαS (f u) ⟨u, rfl⟩, map_zero, mul_zero]
      | add x y hx hy => simp [map_add, hx, hy]
    have h0 : evalFunc (L := L) α (TensorProduct.tmul K (1 : L) v) = 0 := by
      rw [← ht]
      exact congrFun (congrArg DFunLike.coe hcomp0) t
    have h1 : evalFunc (L := L) α (TensorProduct.tmul K (1 : L) v) = 1 := by
      rw [evalFunc_tmul, hαv, map_one, mul_one]
    rw [h1] at h0
    exact one_ne_zero h0
  · rintro ⟨u, rfl⟩
    have hcomp : (g.comp f).baseChange L = 0 := by
      apply LinearMap.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l u' =>
        change (g.baseChange L) ((f.baseChange L) (TensorProduct.tmul K l u')) = 0
        exact (h _).mpr ⟨TensorProduct.tmul K l u', rfl⟩
      | add x y hx hy => simp [map_add, hx, hy]
    have hgf : g.comp f = 0 := baseChange_injective_of_field K L U W (by simpa using hcomp)
    exact congrFun (congrArg DFunLike.coe hgf) u

private lemma baseChange_exact_of_exact (K L U V W : Type u) [Field K] [Field L] [Algebra K L]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Function.Exact (f.baseChange L) (g.baseChange L) := by
  let b := Module.Basis.ofVectorSpace K L
  let idx := ↥(Module.Basis.ofVectorSpaceIndex K L)
  classical
  let eV : TensorProduct K L V ≃ₗ[K] (idx →₀ V) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl K V)).trans
      ((TensorProduct.finsuppLeft K K K V idx).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.lid K V)))
  let eU : TensorProduct K L U ≃ₗ[K] (idx →₀ U) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl K U)).trans
      ((TensorProduct.finsuppLeft K K K U idx).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.lid K U)))
  let eW : TensorProduct K L W ≃ₗ[K] (idx →₀ W) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl K W)).trans
      ((TensorProduct.finsuppLeft K K K W idx).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.lid K W)))
  have hcomm_g : ∀ t i, eW ((g.baseChange L) t) i = g (eV t i) := by
    intro t i
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul l v =>
      simp [eW, eV, LinearMap.baseChange_tmul, TensorProduct.finsuppLeft_apply_tmul_apply, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hcomm_f : ∀ s i, eV ((f.baseChange L) s) i = f (eU s i) := by
    intro s i
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul l u =>
      simp [eV, eU, LinearMap.baseChange_tmul, TensorProduct.finsuppLeft_apply_tmul_apply, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  intro t
  constructor
  · intro ht
    classical
    have hcoord : ∀ i : idx, g (eV t i) = 0 := fun i => by
      rw [← hcomm_g, ht, map_zero, Finsupp.zero_apply]
    have hpre : ∀ i : idx, ∃ u : U, f u = eV t i := fun i => (h (eV t i)).mp (hcoord i)
    let su : idx →₀ U :=
      Finsupp.onFinset (eV t).support (fun i => if i ∈ (eV t).support then (hpre i).choose else 0)
        (fun i hi => by
          by_contra hnot
          simp [hnot] at hi)
    refine ⟨eU.symm su, eV.injective ?_⟩
    ext i
    rw [hcomm_f, eU.apply_symm_apply]
    dsimp [su, Finsupp.onFinset_apply]
    split_ifs with hi
    · exact (hpre i).choose_spec
    · rw [map_zero]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  · rintro ⟨s, rfl⟩
    apply eW.injective
    ext i
    rw [hcomm_g, hcomm_f, map_zero, Finsupp.zero_apply]
    exact (h _).mpr ⟨eU s i, rfl⟩

private lemma exact_comp_equiv {L A B C A' B' C' : Type u} [Field L]
    [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B] [AddCommGroup C] [Module L C]
    [AddCommGroup A'] [Module L A'] [AddCommGroup B'] [Module L B'] [AddCommGroup C'] [Module L C']
    (eA : A ≃ₗ[L] A') (eB : B ≃ₗ[L] B') (eC : C ≃ₗ[L] C')
    (f : A →ₗ[L] B) (g : B →ₗ[L] C) (f' : A' →ₗ[L] B') (g' : B' →ₗ[L] C')
    (hf : eB.toLinearMap.comp f = f'.comp eA.toLinearMap)
    (hg : eC.toLinearMap.comp g = g'.comp eB.toLinearMap)
    (hex : Function.Exact f g) : Function.Exact f' g' := by
  intro b'
  constructor
  · intro hb'
    have hgb : g (eB.symm b') = 0 := by
      apply eC.injective
      have := congrFun (congrArg DFunLike.coe hg) (eB.symm b')
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eB.apply_symm_apply] at this
      rw [this, hb', map_zero]
    obtain ⟨a, ha⟩ := (hex (eB.symm b')).mp hgb
    refine ⟨eA a, ?_⟩
    have := congrFun (congrArg DFunLike.coe hf) a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [← this, ha, eB.apply_symm_apply]
  · rintro ⟨a', rfl⟩
    have h1 := congrFun (congrArg DFunLike.coe hf) (eA.symm a')
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eA.apply_symm_apply] at h1
    have h2 := congrFun (congrArg DFunLike.coe hg) (f (eA.symm a'))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [← h1, ← h2]
    have h0 : g (f (eA.symm a')) = 0 := (hex _).mpr ⟨eA.symm a', rfl⟩
    rw [h0, map_zero]

private lemma part_real_obj (K L : Type u) [Field K] [Field L] [Algebra K L]
    (VB₁ VdR₁ VB₂ VdR₂ VB₃ VdR₃ : Type u)
    [AddCommGroup VB₁] [Module K VB₁] [FiniteDimensional K VB₁]
    [AddCommGroup VdR₁] [Module K VdR₁] [FiniteDimensional K VdR₁]
    [AddCommGroup VB₂] [Module K VB₂] [FiniteDimensional K VB₂]
    [AddCommGroup VdR₂] [Module K VdR₂] [FiniteDimensional K VdR₂]
    [AddCommGroup VB₃] [Module K VB₃] [FiniteDimensional K VB₃]
    [AddCommGroup VdR₃] [Module K VdR₃] [FiniteDimensional K VdR₃]
    (X : RealObj K L VB₁ VdR₁) (Y : RealObj K L VB₂ VdR₂) (Z : RealObj K L VB₃ VdR₃) :
    Module.finrank K VB₁ = Module.finrank K VdR₁ ∧
    (∀ f g : RealHom X Y, f.fB = g.fB ↔ f.fDR = g.fDR) ∧
    (∀ f : RealHom X Y, ∀ g : RealHom Y Z, Function.Exact f.fB g.fB ↔ Function.Exact f.fDR g.fDR) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Module.finrank_baseChange (S := K) (R := L) (M' := VB₁),
        ← Module.finrank_baseChange (S := K) (R := L) (M' := VdR₁)]
    exact X.period.finrank_eq
  · intro f g
    constructor
    · intro hB
      have heq : (f.fDR.baseChange L).comp X.period.toLinearMap =
          (g.fDR.baseChange L).comp X.period.toLinearMap := by
        rw [← f.comm, ← g.comm, hB]
      have hbc : f.fDR.baseChange L = g.fDR.baseChange L := by
        apply LinearMap.ext; intro t
        have := congrFun (congrArg DFunLike.coe heq) (X.period.symm t)
        simpa using this
      exact baseChange_injective_of_field K L VdR₁ VdR₂ hbc
    · intro hDR
      have heq : Y.period.toLinearMap.comp (f.fB.baseChange L) =
          Y.period.toLinearMap.comp (g.fB.baseChange L) := by
        rw [f.comm, g.comm, hDR]
      have hbc : f.fB.baseChange L = g.fB.baseChange L := by
        apply LinearMap.ext; intro t
        exact Y.period.injective (congrFun (congrArg DFunLike.coe heq) t)
      exact baseChange_injective_of_field K L VB₁ VB₂ hbc
  · intro f g
    constructor
    · intro hB
      have hbcB := baseChange_exact_of_exact K L VB₁ VB₂ VB₃ f.fB g.fB hB
      have hbcDR := exact_comp_equiv X.period Y.period Z.period _ _ _ _ f.comm g.comm hbcB
      exact exact_of_baseChange_exact K L VdR₁ VdR₂ VdR₃ f.fDR g.fDR hbcDR
    · intro hDR
      have hbcDR := baseChange_exact_of_exact K L VdR₁ VdR₂ VdR₃ f.fDR g.fDR hDR
      have hbcB := exact_comp_equiv X.period.symm Y.period.symm Z.period.symm _ _ _ _
        (by
          apply LinearMap.ext; intro t
          apply Y.period.injective
          have := congrFun (congrArg DFunLike.coe f.comm) (X.period.symm t)
          simpa using this.symm)
        (by
          apply LinearMap.ext; intro t
          apply Z.period.injective
          have := congrFun (congrArg DFunLike.coe g.comm) (Y.period.symm t)
          simpa using this.symm)
        hbcDR
      exact exact_of_baseChange_exact K L VB₁ VB₂ VB₃ f.fB g.fB hbcB

private lemma part_nontrivial_period :
    ∃ X Y : RealObj ℚ ℂ ℚ ℚ,
      ¬ ∃ (f : RealHom X Y) (g : RealHom Y X),
        f.fB.comp g.fB = LinearMap.id ∧ g.fB.comp f.fB = LinearMap.id := by
  let eC : TensorProduct ℚ ℂ ℚ ≃ₗ[ℂ] ℂ :=
    { toLinearMap := evalFunc (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      invFun := fun z => TensorProduct.tmul ℚ z (1 : ℚ)
      left_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul z q =>
          change TensorProduct.tmul ℚ (z * (q : ℂ)) (1 : ℚ) = TensorProduct.tmul ℚ z q
          rw [mul_comm, show (q : ℂ) * z = q • z from (Algebra.smul_def q z).symm,
            TensorProduct.smul_tmul, smul_eq_mul, mul_one]
        | add x y hx hy =>
          change ((evalFunc LinearMap.id) (x + y)) ⊗ₜ[ℚ] (1 : ℚ) = x + y
          rw [map_add, TensorProduct.add_tmul]
          exact congrArg₂ (· + ·) hx hy
      right_inv := fun z => by
        change evalFunc LinearMap.id (TensorProduct.tmul ℚ z (1 : ℚ)) = z
        rw [evalFunc_tmul]; simp }
  let mulI : ℂ ≃ₗ[ℂ] ℂ :=
    { toFun := fun z => Complex.I * z
      invFun := fun z => (-Complex.I) * z
      left_inv := fun z => by ring_nf; simp [Complex.I_sq]
      right_inv := fun z => by ring_nf; simp [Complex.I_sq]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c z => by simp [smul_eq_mul]; ring }
  let X : RealObj ℚ ℂ ℚ ℚ := ⟨LinearEquiv.refl ℂ _⟩
  let Y : RealObj ℚ ℂ ℚ ℚ := ⟨(eC.trans mulI).trans eC.symm⟩
  refine ⟨X, Y, ?_⟩
  rintro ⟨f, g, hfg, _⟩
  let q1 : ℚ := f.fB 1
  let q2 : ℚ := f.fDR 1
  have hc := congrArg eC (congrFun (congrArg DFunLike.coe f.comm) (TensorProduct.tmul ℚ (1 : ℂ) (1 : ℚ)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, X, Y,
    LinearEquiv.refl_apply, LinearEquiv.trans_apply, eC.apply_symm_apply] at hc
  have hl : mulI (eC (TensorProduct.tmul ℚ (1 : ℂ) (f.fB 1))) = Complex.I * (q1 : ℂ) := by
    change Complex.I * evalFunc LinearMap.id (TensorProduct.tmul ℚ (1 : ℂ) (f.fB 1)) =
      Complex.I * (q1 : ℂ)
    rw [evalFunc_tmul]; simp [q1]
  have hr : eC (TensorProduct.tmul ℚ (1 : ℂ) (f.fDR 1)) = (q2 : ℂ) := by
    change evalFunc LinearMap.id (TensorProduct.tmul ℚ (1 : ℂ) (f.fDR 1)) = (q2 : ℂ)
    rw [evalFunc_tmul]; simp [q2]
  rw [hl, hr] at hc
  have him : q1 = 0 := by
    have := congrArg Complex.im hc
    simp at this
    exact_mod_cast this
  have h1 : f.fB (g.fB 1) = 1 := congrFun (congrArg DFunLike.coe hfg) 1
  have hlin : f.fB (g.fB 1) = g.fB 1 * f.fB 1 := by
    simpa [smul_eq_mul] using f.fB.map_smul (g.fB 1) (1 : ℚ)
  rw [hlin, show f.fB 1 = q1 from rfl, him, mul_zero] at h1
  exact zero_ne_one h1

end OMA.P_mo_405074

theorem OMA.solution : type_of% @OMA.S_mo_405074.main := by
  refine ⟨OMA.P_mo_405074.part_real_obj, OMA.P_mo_405074.part_nontrivial_period, ?_⟩
  refine ⟨fun X => (X → ℚ) × (X → ℚ), fun _ => inferInstance, fun _ => inferInstance, ?_, ?_⟩
  · intro X Y
    refine ⟨{
      toFun := fun p => ((fun x => p.1 (Sum.inl x), fun x => p.2 (Sum.inl x)),
                        (fun y => p.1 (Sum.inr y), fun y => p.2 (Sum.inr y)))
      invFun := fun q => (fun s => Sum.elim q.1.1 q.2.1 s, fun s => Sum.elim q.1.2 q.2.2 s)
      left_inv := fun ⟨f, g⟩ => by ext s <;> cases s <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  · have h1 : Module.finrank ℚ ((PUnit × PUnit → ℚ) × (PUnit × PUnit → ℚ)) = 2 := by
      rw [Module.finrank_prod]; simp
    have h2 : Module.finrank ℚ ((PUnit → ℚ) × (PUnit → ℚ)) = 2 := by
      rw [Module.finrank_prod]; simp
    rw [h1, h2]
    norm_num
