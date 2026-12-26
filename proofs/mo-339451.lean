import OMAStatements.S_mo_339451
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian OMA.S_mo_339451

universe w v u

namespace Aux339451

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

lemma obs_apply (S : ShortComplex C) {T : Type} [AddCommGroup T]
    (kappa : T →+ Ext.{w} S.X₂ S.X₂ 1) (t : T) :
    obstruction S kappa t =
      (Ext.mk₀ S.f).comp ((kappa t).comp (Ext.mk₀ S.g) (add_zero 1)) (zero_add 1) := rfl

lemma lifts_of_retraction (S : ShortComplex C) (hS : S.ShortExact) {M : C} (a : S.X₂ ⟶ M)
    (b : M ⟶ S.X₂) (z : a ≫ b = 0) (hM : (ShortComplex.mk a b z).ShortExact)
    (r : pullback b S.f ⟶ S.X₃)
    (hr : pullback.lift a 0 (by simp [z]) ≫ r = S.g) : SubobjectLifts S a b := by
  have := hS.mono_f
  have := hS.epi_g
  have : Mono a := hM.mono_f
  have : Epi b := hM.epi_g
  set i' : S.X₂ ⟶ pullback b S.f := pullback.lift a 0 (by simp [z]) with hi'
  have i1 : i' ≫ pullback.fst b S.f = a := pullback.lift_fst _ _ _
  have i2 : i' ≫ pullback.snd b S.f = 0 := pullback.lift_snd _ _ _
  have : Mono i' := by
    have : Mono (i' ≫ pullback.fst b S.f) := by rw [i1]; infer_instance
    exact mono_of_mono i' (pullback.fst b S.f)
  have fac : ∀ {Z : C} (x : Z ⟶ pullback b S.f), x ≫ pullback.snd b S.f = 0 →
      ∃ w : Z ⟶ S.X₂, w ≫ i' = x := by
    intro Z x hx
    have h1 : (x ≫ pullback.fst b S.f) ≫ b = 0 := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx, zero_comp]
    obtain ⟨w, hw⟩ := hM.exact.lift' (x ≫ pullback.fst b S.f) h1
    refine ⟨w, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, i1]; exact hw
    · rw [Category.assoc, i2, hx, comp_zero]
  have : Mono (pullback.fst b S.f) := inferInstance
  have za : (S.f ≫ i') ≫ r = 0 := by rw [Category.assoc, hr, S.zero]
  refine ⟨kernel r, kernel.lift r (S.f ≫ i') za, kernel.ι r ≫ pullback.snd b S.f, ?_,
    kernel.ι r ≫ pullback.fst b S.f, ?_, inferInstance, ?_, ?_⟩
  · rw [kernel.lift_ι_assoc, Category.assoc, i2, comp_zero]
  · have m1 : Mono (kernel.lift r (S.f ≫ i') za) := by
      have : Mono (kernel.lift r (S.f ≫ i') za ≫ kernel.ι r) := by
        rw [kernel.lift_ι]; infer_instance
      exact mono_of_mono _ (kernel.ι r)
    have e1 : Epi (kernel.ι r ≫ pullback.snd b S.f) := by
      rw [epi_iff_surjective_up_to_refinements]
      intro A x
      obtain ⟨A', p, hp, y, hy⟩ := surjective_up_to_refinements_of_epi (pullback.snd b S.f) x
      obtain ⟨A'', p', hp', h, hh⟩ := surjective_up_to_refinements_of_epi S.g (y ≫ r)
      refine ⟨A'', p' ≫ p, epi_comp _ _, kernel.lift r (p' ≫ y - h ≫ i') ?_, ?_⟩
      · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hr, hh, sub_self]
      · rw [kernel.lift_ι_assoc, Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc,
          i2, comp_zero, sub_zero, hy]
    refine { exact := ?_, mono_f := m1, epi_g := e1 }
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ ?_)
    intro Z x hx
    have hx' : (x ≫ kernel.ι r) ≫ pullback.snd b S.f = 0 := by simpa using hx
    have hw := (fac _ hx').choose_spec
    have h2 : (fac _ hx').choose ≫ S.g = 0 := by
      rw [← hr, ← Category.assoc, hw, Category.assoc, kernel.condition, comp_zero]
    refine ⟨hS.exact.lift _ h2, ?_⟩
    rw [← cancel_mono (kernel.ι r)]
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc, hS.exact.lift_f, hw]
  · rw [kernel.lift_ι_assoc, Category.assoc, i1]
  · rw [Category.assoc, Category.assoc, pullback.condition]

lemma pull_exact (S : ShortComplex C) (hS : S.ShortExact) {M : C} (a : S.X₂ ⟶ M)
    (b : M ⟶ S.X₂) (z : a ≫ b = 0) (hM : (ShortComplex.mk a b z).ShortExact) :
    (ShortComplex.mk (pullback.lift a 0 (by simp [z]) : S.X₂ ⟶ pullback b S.f) (pullback.snd b S.f)
      (pullback.lift_snd _ _ _)).ShortExact := by
  have : Mono a := hM.mono_f
  have : Epi b := hM.epi_g
  have m1 : Mono (pullback.lift a 0 (by simp [z]) : S.X₂ ⟶ pullback b S.f) := by
    have : Mono ((pullback.lift a 0 (by simp [z]) : S.X₂ ⟶ pullback b S.f) ≫ pullback.fst b S.f) := by
      rw [pullback.lift_fst]; infer_instance
    exact mono_of_mono _ (pullback.fst b S.f)
  refine { exact := ?_, mono_f := m1, epi_g := inferInstanceAs (Epi (pullback.snd b S.f)) }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ ?_)
  intro Z x hx
  have hx' : x ≫ pullback.snd b S.f = 0 := hx
  have h1 : (x ≫ pullback.fst b S.f) ≫ b = 0 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx', zero_comp]
  refine ⟨hM.exact.lift (x ≫ pullback.fst b S.f) h1, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]; exact hM.exact.lift_f _ h1
  · rw [Category.assoc, pullback.lift_snd, hx', comp_zero]

lemma part_one (S : ShortComplex C) (hS : S.ShortExact) {T : Type} [AddCommGroup T]
    (kappa : T →+ Ext.{w} S.X₂ S.X₂ 1) (t : T) {M : C} (a : S.X₂ ⟶ M) (b : M ⟶ S.X₂)
    (z : a ≫ b = 0) (hM : (ShortComplex.mk a b z).ShortExact) (ht : kappa t = hM.extClass) :
    obstruction S kappa t = 0 ↔ SubobjectLifts S a b := by
  rw [obs_apply, ht]
  constructor
  · intro h
    have hP := pull_exact S hS a b z hM
    let f : (ShortComplex.mk (pullback.lift a 0 (by simp [z]) : S.X₂ ⟶ pullback b S.f)
        (pullback.snd b S.f) (pullback.lift_snd _ _ _)) ⟶ ShortComplex.mk a b z :=
      { τ₁ := 𝟙 _, τ₂ := pullback.fst b S.f, τ₃ := S.f, comm₁₂ := (Category.id_comp _).trans (pullback.lift_fst _ _ _).symm,
        comm₂₃ := pullback.condition }
    have nat := ShortComplex.ShortExact.extClass_naturality hP hM f
    have nat' : hP.extClass = (Ext.mk₀ S.f).comp hM.extClass (zero_add 1) := by
      rw [← Ext.comp_mk₀_id hP.extClass]; exact nat
    have h0 : hP.extClass.comp (Ext.mk₀ S.g) (add_zero 1) = 0 := by
      rw [nat', Ext.comp_assoc_of_third_deg_zero]; exact h
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hP S.X₃ (Ext.mk₀ S.g) (add_zero 1) h0
    obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    refine lifts_of_retraction S hS a b z hM r ?_
    apply (Ext.mk₀_bijective _ _).1
    rw [← Ext.mk₀_comp_mk₀]; exact hx
  · rintro ⟨K', a', b', z', j, hK, -, h1, h2⟩
    let f : ShortComplex.mk a' b' z' ⟶ ShortComplex.mk a b z :=
      { τ₁ := S.f, τ₂ := j, τ₃ := S.f, comm₁₂ := h1.symm, comm₂₃ := h2 }
    have nat : hK.extClass.comp (Ext.mk₀ S.f) (add_zero 1) =
        (Ext.mk₀ S.f).comp hM.extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality hK hM f
    rw [← Ext.comp_assoc_of_third_deg_zero, ← nat, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]

end Aux339451

open Aux339451 in
theorem OMA.solution : type_of% @OMA.S_mo_339451.main := by
  intro C _ _ _ S hS T _ kappa
  have c0 : ∀ y : Abelian.Ext S.X₂ S.X₃ 1,
      connecting hS ((Ext.mk₀ S.f).comp y (zero_add 1)) = 0 := fun y =>
    ShortComplex.ShortExact.extClass_comp_assoc hS y (h := by norm_num)
  have ex1 : ∀ x, connecting hS x = 0 ↔
      ∃ y : Abelian.Ext S.X₂ S.X₃ 1, (Ext.mk₀ S.f).comp y (zero_add 1) = x := by
    intro x
    constructor
    · intro h
      exact Ext.contravariant_sequence_exact₁ hS S.X₃ x (by norm_num) h
    · rintro ⟨y, rfl⟩; exact c0 y
  have ex2 : ∀ y, restrictTwo S y = 0 ↔ ∃ x, connecting hS x = y := by
    intro y
    constructor
    · intro h
      exact Ext.contravariant_sequence_exact₃ hS S.X₃ y h (by norm_num)
    · rintro ⟨x, rfl⟩
      exact ShortComplex.ShortExact.comp_extClass_assoc hS x (by norm_num)
  refine ⟨fun t M a b z hM ht => part_one S hS kappa t a b z hM ht, ⟨fun t => c0 _, ex1, ex2⟩, ?_⟩
  intro hk hE
  have ex3 : ∀ x, connecting hS x = 0 ↔ ∃ t, obstruction S kappa t = x := by
    intro x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (ex1 x).1 h
      obtain ⟨y', hy'⟩ := Ext.covariant_sequence_exact₃ S.X₂ hS y (by norm_num : 1 + 1 = 2)
        (Subsingleton.elim _ _)
      obtain ⟨t, rfl⟩ := hk y'
      exact ⟨t, by rw [obs_apply, hy', hy]⟩
    · rintro ⟨t, rfl⟩; exact c0 _
  refine ⟨ex3, ?_⟩
  have hker : (connecting hS).ker = (obstruction S kappa).range := by
    ext x; rw [AddMonoidHom.mem_ker, ex3]; rfl
  have hran : (connecting hS).range = (restrictTwo S).ker := by
    ext y; rw [AddMonoidHom.mem_ker, ex2]; rfl
  refine ⟨((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivRange (connecting hS))).trans
    (AddEquiv.addSubgroupCongr hran), fun x => rfl⟩
