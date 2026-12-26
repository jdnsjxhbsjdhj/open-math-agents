import OMAStatements.S_mo_363253
import Mathlib

universe u

namespace OMA_Helpers
open OMA.S_mo_363253 TensorProduct

variable {k : Type u} [Field k]

lemma cohomCongr {C D : ℕ → Type u}
    [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    [∀ p, AddCommGroup (D p)] [∀ p, Module k (D p)]
    (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)) (d' : ∀ p : ℕ, D p →ₗ[k] D (p + 1))
    (e : ∀ p, C p ≃ₗ[k] D p) (h : ∀ p x, e (p + 1) (d p x) = d' p (e p x)) (p : ℕ) :
    Nonempty (cohom C d p ≃ₗ[k] cohom D d' p) := by
  have hk : (LinearMap.ker (d p)).map (e p : C p →ₗ[k] D p) = LinearMap.ker (d' p) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : d p x = 0 := hx
      change d' p (e p x) = 0
      rw [← h, hx', map_zero]
    · intro hy
      have hy' : d' p y = 0 := hy
      refine ⟨(e p).symm y, ?_, by simp⟩
      change d p _ = 0
      apply (e (p + 1)).injective
      rw [h, LinearEquiv.apply_symm_apply, hy', map_zero]
  have hr : ∀ x, e p x ∈ prevRange d' p ↔ x ∈ prevRange d p := by
    intro x
    cases p with
    | zero => simp [prevRange]
    | succ q =>
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨(e q).symm y, ?_⟩
        apply (e (q + 1)).injective
        rw [h, LinearEquiv.apply_symm_apply, hy]
      · rintro ⟨y, hy⟩
        exact ⟨e q y, by rw [← h, hy]⟩
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules (e p) _ _ hk) ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hr x.1).2 hx
  · intro hy
    obtain ⟨x, rfl⟩ := (LinearEquiv.ofSubmodules (e p) _ _ hk).surjective y
    exact ⟨x, (hr x.1).1 hy, rfl⟩

lemma part1 (C : ℕ → Type u) [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)) (hd : ∀ p x, d (p + 1) (d p x) = 0)
    (V : Type u) [AddCommGroup V] [Module k V] (p : ℕ) :
    Nonempty (cohom (fun q => TensorProduct k (C q) V) (tensorDiff d V) p ≃ₗ[k]
      TensorProduct k (cohom C d p) V) := by
  have hle : prevRange d p ≤ LinearMap.ker (d p) := by
    cases p with
    | zero => exact bot_le
    | succ q => rintro _ ⟨y, rfl⟩; exact hd q y
  have hpr : prevRange (C := fun q => TensorProduct k (C q) V) (tensorDiff d V) p
      = LinearMap.range ((prevRange d p).subtype.rTensor V) := by
    cases p with
    | zero =>
      symm
      change LinearMap.range ((⊥ : Submodule k (C 0)).subtype.rTensor V) = ⊥
      have : (⊥ : Submodule k (C 0)).subtype = 0 := by
        ext ⟨x, hx⟩; simpa using hx
      rw [this, LinearMap.rTensor_zero, LinearMap.range_zero]
    | succ q =>
      change LinearMap.range ((d q).rTensor V)
        = LinearMap.range ((LinearMap.range (d q)).subtype.rTensor V)
      have h1 : (d q).rTensor V = ((LinearMap.range (d q)).subtype.rTensor V) ∘ₗ
          ((d q).rangeRestrict.rTensor V) := by
        rw [← LinearMap.rTensor_comp]; rfl
      rw [h1, LinearMap.range_comp_of_range_eq_top]
      exact LinearMap.range_eq_top.2
        (LinearMap.rTensor_surjective V (LinearMap.surjective_rangeRestrict _))
  set K := LinearMap.ker (d p) with hK
  have hinj : Function.Injective (K.subtype.rTensor V) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ K.injective_subtype
  have hex : Function.Exact (K.subtype.rTensor V) ((d p).rTensor V) :=
    Module.Flat.rTensor_exact V (LinearMap.exact_subtype_ker_map (d p))
  let Φ : TensorProduct k K V →ₗ[k] LinearMap.ker (tensorDiff d V p) :=
    (K.subtype.rTensor V).codRestrict _ (fun x => (hex _).2 ⟨x, rfl⟩)
  have hΦ : Function.Surjective Φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hex y).1 hy
    exact ⟨x, Subtype.ext hx⟩
  let N := (prevRange (C := fun q => TensorProduct k (C q) V) (tensorDiff d V) p).submoduleOf
    (LinearMap.ker (tensorDiff d V p))
  let N' := (prevRange d p).submoduleOf K
  let A := N.mkQ ∘ₗ Φ
  let B := N'.mkQ.rTensor V
  have hA : Function.Surjective A := N.mkQ_surjective.comp hΦ
  have hB : Function.Surjective B := LinearMap.rTensor_surjective V N'.mkQ_surjective
  have hexB : Function.Exact (N'.subtype.rTensor V) B :=
    rTensor_exact V (LinearMap.exact_subtype_mkQ N') N'.mkQ_surjective
  have hcomp : K.subtype.rTensor V ∘ₗ N'.subtype.rTensor V =
      (prevRange d p).subtype.rTensor V ∘ₗ
        ((Submodule.submoduleOfEquivOfLe hle).toLinearMap.rTensor V) := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]; rfl
  have hker : LinearMap.ker A = LinearMap.ker B := by
    ext x
    have h1 : x ∈ LinearMap.ker A ↔ K.subtype.rTensor V x ∈
        LinearMap.range ((prevRange d p).subtype.rTensor V) := by
      rw [← hpr]
      change N.mkQ (Φ x) = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    rw [h1]
    change _ ↔ B x = 0
    rw [hexB x]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective V
        (Submodule.submoduleOfEquivOfLe hle).surjective y
      refine ⟨z, hinj ?_⟩
      rw [← hy]
      exact LinearMap.congr_fun hcomp z
    · rintro ⟨z, rfl⟩
      exact ⟨_, (LinearMap.congr_fun hcomp z).symm⟩
  exact ⟨(A.quotKerEquivOfSurjective hA).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ B.quotKerEquivOfSurjective hB⟩

lemma ctm_tmul (M V : Type u) [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    (φ : M →ₗ[k] k) (v : V) (x : M) : coeffTensorMap (k := k) M V (φ ⊗ₜ v) x = φ x • v := rfl

lemma ctm_inj (M V : Type u) [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V] :
    Function.Injective (coeffTensorMap (k := k) M V) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Free.chooseBasis k V
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight (M := M →ₗ[k] k) b).symm.surjective t
  have hc : c = 0 := by
    ext i x
    have h2 := LinearMap.congr_fun ht x
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum,
      LinearMap.sum_apply] at h2
    simp only [ctm_tmul] at h2
    by_cases hi : i ∈ c.support
    · exact linearIndependent_iff'.1 b.linearIndependent c.support (fun j => c j x) h2 i hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  rw [hc, map_zero]

lemma ctm_surj_V (M V : Type u) [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : Function.Surjective (coeffTensorMap (k := k) M V) := by
  intro f
  let b := Module.finBasis k V
  refine ⟨∑ i, (b.coord i ∘ₗ f) ⊗ₜ b i, ?_⟩
  ext x
  rw [map_sum, LinearMap.sum_apply]
  simp only [ctm_tmul]
  exact b.sum_repr (f x)

lemma ctm_surj_M (M V : Type u) [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    [FiniteDimensional k M] : Function.Surjective (coeffTensorMap (k := k) M V) := by
  intro f
  let b := Module.finBasis k M
  refine ⟨∑ i, (b.coord i) ⊗ₜ f (b i), ?_⟩
  ext x
  rw [map_sum, LinearMap.sum_apply]
  simp only [ctm_tmul]
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp

lemma part23 (Ch : ℕ → Type u) [∀ p, AddCommGroup (Ch p)] [∀ p, Module k (Ch p)]
    (bd : ∀ p : ℕ, Ch (p + 1) →ₗ[k] Ch p) (hbd : ∀ p x, bd p (bd (p + 1) x) = 0)
    (V : Type u) [AddCommGroup V] [Module k V]
    (hs : ∀ p, Function.Surjective (coeffTensorMap (k := k) (Ch p) V)) (p : ℕ) :
    Nonempty (cohom (fun q => Ch q →ₗ[k] V) (dualDiff bd V) p ≃ₗ[k]
      TensorProduct k (cohom (fun q => Ch q →ₗ[k] k) (dualDiff bd k) p) V) := by
  obtain ⟨e1⟩ := part1 (fun q => Ch q →ₗ[k] k) (dualDiff bd k)
    (fun p f => by ext x; change f (bd p (bd (p + 1) x)) = 0; rw [hbd, map_zero]) V p
  obtain ⟨e2⟩ := cohomCongr (C := fun q => TensorProduct k (Ch q →ₗ[k] k) V)
    (D := fun q => Ch q →ₗ[k] V) (tensorDiff (dualDiff bd k) V) (dualDiff bd V)
    (fun q => LinearEquiv.ofBijective (coeffTensorMap (k := k) (Ch q) V) ⟨ctm_inj _ _, hs q⟩)
    (fun q t => by
      change coeffTensorMap (k := k) (Ch (q + 1)) V ((dualDiff bd k q).rTensor V t)
        = dualDiff bd V q (coeffTensorMap (k := k) (Ch q) V t)
      induction t with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul φ v => rfl) p
  exact ⟨e2.symm ≪≫ₗ e1⟩

lemma ctm_fin (M V : Type u) [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    (t : TensorProduct k (M →ₗ[k] k) V) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧ ∀ x, coeffTensorMap (k := k) M V t x ∈ S := by
  induction t with
  | zero => exact ⟨⊥, inferInstance, fun x => by simp⟩
  | tmul φ v =>
    exact ⟨k ∙ v, inferInstance, fun x => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
  | add a b ha hb =>
    obtain ⟨S, hS, h1⟩ := ha
    obtain ⟨T, hT, h2⟩ := hb
    refine ⟨S ⊔ T, inferInstance, fun x => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (h1 x) (h2 x)

lemma part4 : ¬ Function.Surjective
    (coeffTensorMap (k := k) (ULift.{u} ℕ →₀ k) (ULift.{u} ℕ →₀ k)) := by
  intro h
  obtain ⟨t, ht⟩ := h LinearMap.id
  obtain ⟨S, hS, h1⟩ := ctm_fin _ _ t
  have hT : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have := h1 x
    rwa [ht] at this
  subst hT
  have hf : Module.Finite k (ULift.{u} ℕ →₀ k) := Module.finite_def.2 (Submodule.fg_top _ |>.1 (Module.finite_def.1 hS))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ULift.{u} ℕ))
  exact not_finite (ULift.{u} ℕ)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_363253.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ d hd V _ _ p
    exact OMA_Helpers.part1 C d hd V p
  · intro Ch _ _ bd hbd V _ _ _ p
    exact OMA_Helpers.part23 Ch bd hbd V (fun q => OMA_Helpers.ctm_surj_V _ _) p
  · intro Ch _ _ _ bd hbd V _ _ p
    exact OMA_Helpers.part23 Ch bd hbd V (fun q => OMA_Helpers.ctm_surj_M _ _) p
  · exact OMA_Helpers.part4
