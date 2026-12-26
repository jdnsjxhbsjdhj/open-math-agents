import OMAStatements.S_mo_295637
import Mathlib

open CategoryTheory TensorProduct OMA.S_mo_295637

namespace Aux295637

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]

section
variable {M : Type} [AddCommGroup M] [Module A M]

lemma next_tmul (e : A) (d : M →ₗ[A] M ⊗[A] B) (x : M) (b : B) :
    next B e d (x ⊗ₜ[A] b) = (d x) ⊗ₜ[A] b + e • ((x ⊗ₜ[A] b) ⊗ₜ[A] (1 : B)) := rfl

variable (M) in
/-- the contraction after base change: x (x) b (x) c goes to x (x) b c -/
noncomputable def con : (M ⊗[A] B) ⊗[A] B →ₗ[A] M ⊗[A] B :=
  (LinearMap.mul' A B).lTensor M ∘ₗ (TensorProduct.assoc A M B B).toLinearMap

lemma con_tmul (x : M) (b c : B) : con B M ((x ⊗ₜ[A] b) ⊗ₜ[A] c) = x ⊗ₜ[A] (b * c) := rfl

variable (M) in
/-- the coaugmentation -/
noncomputable def ins : M →ₗ[A] M ⊗[A] B := (TensorProduct.mk A M B).flip 1

lemma ins_apply (x : M) : ins B M x = x ⊗ₜ[A] (1 : B) := rfl

lemma con_ins (y : M ⊗[A] B) : con B M ((ins B M).rTensor B y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x c => rw [LinearMap.rTensor_tmul, ins_apply, con_tmul, one_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma con_next (e : A) (d : M →ₗ[A] M ⊗[A] B) (y : (M ⊗[A] B) ⊗[A] B) :
    con B (M ⊗[A] B) ((next B e d).rTensor B y) = d.rTensor B (con B M y) + e • y := by
  have h : con B (M ⊗[A] B) ∘ₗ (next B e d).rTensor B = d.rTensor B ∘ₗ con B M + e • LinearMap.id := by
    refine TensorProduct.ext_threefold fun x b c => ?_
    show con B (M ⊗[A] B) ((d x ⊗ₜ[A] b + e • ((x ⊗ₜ[A] b) ⊗ₜ[A] (1 : B))) ⊗ₜ[A] c) = d x ⊗ₜ[A] (b * c) + e • ((x ⊗ₜ[A] b) ⊗ₜ[A] c)
    rw [TensorProduct.add_tmul, map_add, ← TensorProduct.smul_tmul', map_smul, con_tmul, con_tmul, one_mul]
  exact LinearMap.congr_fun h y

lemma base : next B ((-1 : A) ^ (0 + 1)) (ins B M) ∘ₗ ins B M = 0 := by
  refine LinearMap.ext fun x => ?_
  show (x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B) + (-1 : A) ^ (0 + 1) • ((x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B)) = 0
  module

lemma step (e : A) (d : M →ₗ[A] M ⊗[A] B) (h : next B e d ∘ₗ d = 0) : next B (e * -1) (next B e d) ∘ₗ next B e d = 0 := by
  refine TensorProduct.ext' fun x b => ?_
  have h' : next B e d (d x) = 0 := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, next_tmul, map_add, map_smul, next_tmul, next_tmul, next_tmul, h', TensorProduct.zero_tmul,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', LinearMap.zero_apply]
  module

variable [Module.FaithfullyFlat A B]

lemma ins_inj : Function.Injective (ins (A := A) B M) := by
  intro x y h
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M (by
    have := congrArg (TensorProduct.comm A M B) h
    exact this)

lemma next_exact (e : A) (he : e * e = 1) (d : M →ₗ[A] M ⊗[A] B) (h : next B e d ∘ₗ d = 0) : Function.Exact d (next B e d) := by
  rw [← Module.FaithfullyFlat.rTensor_exact_iff_exact A B]
  intro y
  constructor
  · intro hy
    have h := con_next B e d y
    rw [hy, map_zero] at h
    refine ⟨-e • con B M y, ?_⟩
    have h1 : d.rTensor B (con B M y) = -(e • y) := eq_neg_of_add_eq_zero_left h.symm
    rw [map_smul, h1, smul_neg, neg_smul, neg_neg, smul_smul, he, one_smul]
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_zero]; rfl

end

variable (N : ModuleCat.{0} A)

lemma dd (n : ℕ) : next B ((-1 : A) ^ (n + 1)) (dT B N n) ∘ₗ dT B N n = 0 := by
  induction n with
  | zero => exact base B (M := N)
  | succ n ih =>
    have h := step B (M := T B N n) _ (dT B N n) ih
    rw [← pow_succ] at h
    exact h

variable [Module.FaithfullyFlat A B]

lemma exact (n : ℕ) : Function.Exact (dT B N n) (next B ((-1 : A) ^ (n + 1)) (dT B N n)) :=
  next_exact B _ (by rw [← pow_add, ← two_mul, pow_mul]; simp) _ (dd B N n)

omit [Module.FaithfullyFlat A B] in
lemma of_acyclic (X : ℕ → ModuleCat.{0} A) (d : ∀ n, X n ⟶ X (n + 1)) (sq : ∀ n, d n ≫ d (n + 1) = 0)
    (h0 : ∀ x : X 0, (d 0).hom x = 0 → x = 0) (hS : ∀ (n : ℕ) (x : X (n + 1)), (d (n + 1)).hom x = 0 → ∃ y : X n, (d n).hom y = x) :
    ((CochainComplex.of X d sq).extend ComplexShape.embeddingUpNat).Acyclic := by
  intro j
  by_cases hj : ∃ i : ℕ, ComplexShape.embeddingUpNat.f i = j
  · obtain ⟨i, hi⟩ := hj
    refine (HomologicalComplex.extend_exactAt_iff _ _ hi).2 ?_
    cases i with
    | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
      intro x hx
      have h2 : (CochainComplex.of.d X d 0 (0 + 1)).hom x = 0 := hx
      rw [CochainComplex.of_d] at h2
      exact ⟨0, by rw [map_zero]; exact (h0 x h2).symm⟩
    | succ i =>
      rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
      intro x hx
      have h2 : (CochainComplex.of.d X d (i + 1) (i + 1 + 1)).hom x = 0 := hx
      rw [CochainComplex.of_d] at h2
      obtain ⟨y, hy⟩ := hS i x h2
      refine ⟨y, ?_⟩
      show (CochainComplex.of.d X d i (i + 1)).hom y = x
      rw [CochainComplex.of_d]
      exact hy
  · exact HomologicalComplex.extend_exactAt _ _ _ fun i hi => hj ⟨i, hi⟩

lemma acyclic : (Aug B N).Acyclic := by
  refine of_acyclic (T B N) (fun n => (ModuleCat.ofHom (dT B N n) : T B N n ⟶ ModuleCat.of A (T B N n ⊗[A] B))) _ ?_ ?_
  · intro x hx
    have h1 : ins (A := A) B N x = ins (A := A) B N 0 := Eq.trans hx (map_zero (ins (A := A) B N)).symm
    exact ins_inj B (M := N) h1
  · intro n x hx
    exact (exact B N n x).1 hx

lemma descent_alg (F : Type) [CommRing F] [Algebra A F] (φ : F →ₐ[A] B) (h : ∀ x, φ x ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] φ x) :
    ∃! ψ : F →ₐ[A] A, ∀ x, algebraMap A B (ψ x) = φ x := by
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hmem : ∀ x, φ x ∈ (⊥ : Subalgebra A B) := by
    intro x
    have hex := next_exact B ((-1 : A) ^ (0 + 1)) (by simp) (ins B A) (base B (M := A))
    have h0 : next B ((-1 : A) ^ (0 + 1)) (ins B A) ((1 : A) ⊗ₜ[A] φ x) = 0 := by
      rw [next_tmul, ins_apply]
      let j : B →ₗ[A] A ⊗[A] B := (TensorProduct.lid A B).symm.toLinearMap
      have h1 : (j (1 : B)) ⊗ₜ[A] φ x = (j (φ x)) ⊗ₜ[A] (1 : B) := (congrArg (j.rTensor B) (h x)).symm
      have h2 : ((1 : A) ⊗ₜ[A] (1 : B)) ⊗ₜ[A] φ x = ((1 : A) ⊗ₜ[A] φ x) ⊗ₜ[A] (1 : B) := h1
      rw [h2]; module
    obtain ⟨a, ha⟩ := (hex _).1 h0
    have h3 := congrArg (TensorProduct.lid A B) ha
    rw [ins_apply, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h3
    rw [Algebra.mem_bot]
    exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one, h3]⟩
  let e := Algebra.botEquivOfInjective hinj
  have he : ∀ y : (⊥ : Subalgebra A B), algebraMap A B (e y) = y := by
    intro y
    obtain ⟨a, rfl⟩ := e.symm.surjective y
    rw [AlgEquiv.apply_symm_apply]
    exact (congrArg Subtype.val (e.symm.commutes a)).symm
  refine ⟨e.toAlgHom.comp (φ.codRestrict ⊥ hmem), fun x => he _, fun ψ hψ => AlgHom.ext fun x => hinj ?_⟩
  rw [hψ]; exact (he ⟨φ x, hmem x⟩).symm

end Aux295637

theorem OMA.solution : type_of% @OMA.S_mo_295637.main := by
  intro A B _ _ _ _
  refine ⟨fun N => ⟨Aux295637.ins_inj B (M := N), Aux295637.exact B N⟩, fun N L _ n f => ?_, Aux295637.descent_alg B⟩
  refine CochainComplex.IsKProjective.nonempty_homotopy_zero f ?_
  have h := (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic (Aug B N)).2 (Aux295637.acyclic B N)
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).1 (ObjectProperty.prop_of_iso _
    (((HomotopyCategory.quotient _ (.up ℤ)).commShiftIso n).symm.app (Aug B N)) ((HomotopyCategory.subcategoryAcyclic _).le_shift n _ h))
