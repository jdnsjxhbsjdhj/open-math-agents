import OMAStatements.S_mo_14601
import Mathlib

namespace OMA_Helpers
open Function

lemma six {R A B C D E F : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (a : A →ₗ[R] B) (b : B →ₗ[R] C) (c : C →ₗ[R] D) (d : D →ₗ[R] E) (e : E →ₗ[R] F)
    (ha : Injective a) (hab : Exact a b) (hbc : Exact b c) (hcd : Exact c d) (hde : Exact d e)
    (he : Surjective e) :
    Module.length R E + (Module.length R A + Module.length R C)
      = Module.length R B + (Module.length R D + Module.length R F) := by
  have key : ∀ {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
      [AddCommGroup Z] [Module R Z] (u : X →ₗ[R] Y) (v : Y →ₗ[R] Z), Exact u v →
      Module.length R Y = Module.length R (LinearMap.range u) + Module.length R (LinearMap.range v) := by
    intro X Y Z _ _ _ _ _ _ u v h
    refine Module.length_eq_add_of_exact (LinearMap.range u).subtype v.rangeRestrict
      (Submodule.subtype_injective _) v.surjective_rangeRestrict ?_
    intro y
    rw [← Submodule.coe_eq_zero]
    change v y = 0 ↔ _
    rw [h y]
    simp
  have h1 := key a b hab
  have h2 := key b c hbc
  have h3 := key c d hcd
  have h4 := key d e hde
  rw [← (LinearEquiv.ofInjective a ha).length_eq] at h1
  rw [LinearMap.range_eq_top.mpr he, Module.length_top] at h4
  rw [h1, h2, h3, h4]
  ac_rfl

lemma mem_k {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : R) (x : M) :
    x ∈ LinearMap.ker (LinearMap.lsmul R M f) ↔ f • x = 0 := by simp

lemma mem_r {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : R) (x : M) :
    x ∈ LinearMap.range (LinearMap.lsmul R M f) ↔ ∃ y, f • y = x := by simp

lemma part1 {R : Type} [CommRing R] (f : R) (M' M M'' : Type) [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    (i : M' →ₗ[R] M) (p : M →ₗ[R] M'') (hi : Injective i) (hip : Exact i p) (hp : Surjective p) :
    OMA.S_mo_14601.tor0 R f M + (OMA.S_mo_14601.tor1 R f M' + OMA.S_mo_14601.tor1 R f M'')
      = OMA.S_mo_14601.tor1 R f M + (OMA.S_mo_14601.tor0 R f M' + OMA.S_mo_14601.tor0 R f M'') := by
  have h₁ : i.comp (LinearMap.lsmul R M' f) = (LinearMap.lsmul R M f).comp i := by ext; simp
  have h₂ : p.comp (LinearMap.lsmul R M f) = (LinearMap.lsmul R M'' f).comp p := by ext; simp
  let a : LinearMap.ker (LinearMap.lsmul R M' f) →ₗ[R] LinearMap.ker (LinearMap.lsmul R M f) :=
    i.restrict (fun x hx => by rw [mem_k] at *; rw [← map_smul, hx, map_zero])
  let b : LinearMap.ker (LinearMap.lsmul R M f) →ₗ[R] LinearMap.ker (LinearMap.lsmul R M'' f) :=
    p.restrict (fun x hx => by rw [mem_k] at *; rw [← map_smul, hx, map_zero])
  let d : (M' ⧸ LinearMap.range (LinearMap.lsmul R M' f)) →ₗ[R]
      (M ⧸ LinearMap.range (LinearMap.lsmul R M f)) :=
    Submodule.mapQ _ _ i (by rintro _ ⟨y, rfl⟩; exact ⟨i y, by simp⟩)
  let e : (M ⧸ LinearMap.range (LinearMap.lsmul R M f)) →ₗ[R]
      (M'' ⧸ LinearMap.range (LinearMap.lsmul R M'' f)) :=
    Submodule.mapQ _ _ p (by rintro _ ⟨y, rfl⟩; exact ⟨p y, by simp⟩)
  have q : ∀ (N : Type) [AddCommGroup N] [Module R N], Exact (LinearMap.lsmul R N f)
      (LinearMap.range (LinearMap.lsmul R N f)).mkQ := fun N _ _ => LinearMap.exact_map_mkQ_range _
  have k : ∀ (N : Type) [AddCommGroup N] [Module R N],
      Exact (LinearMap.ker (LinearMap.lsmul R N f)).subtype (LinearMap.lsmul R N f) :=
    fun N _ _ => LinearMap.exact_subtype_ker_map _
  refine six a b
    (SnakeLemma.δ' (LinearMap.lsmul R M' f) (LinearMap.lsmul R M f) (LinearMap.lsmul R M'' f)
      i p hip i p hip h₁ h₂ _ (k M'') _ (q M') hp hi) d e ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (hi (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      obtain ⟨y, rfl⟩ := (hip x).1 (congrArg Subtype.val h)
      refine ⟨⟨y, ?_⟩, rfl⟩
      rw [mem_k] at *
      apply hi
      rw [map_smul, hx, map_zero]
    · rintro ⟨y, h⟩
      apply Subtype.ext
      exact (hip x).2 ⟨y, congrArg Subtype.val h⟩
  · exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ _ (k M) _ _ _ _ _ _ b rfl
      (Submodule.subtype_injective _)
  · exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q M) _ _ d rfl
      (Submodule.mkQ_surjective _)
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (mem_r _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      obtain ⟨z, rfl⟩ := hp y
      obtain ⟨w, hw⟩ := (hip (x - f • z)).1 (by rw [map_sub, map_smul, hy, sub_self])
      refine ⟨Submodule.Quotient.mk w, (Submodule.Quotient.eq _).2 ((mem_r _ _).2 ⟨-z, ?_⟩)⟩
      rw [hw, smul_neg]; abel
    · rintro ⟨y, h⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← h]
      change Submodule.Quotient.mk (p (i y)) = _
      rw [hip.apply_apply_eq_zero]; rfl
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, rfl⟩ := hp x
    exact ⟨Submodule.Quotient.mk y, rfl⟩

lemma part2 {R : Type} [CommRing R] (f : R) (M : Type) [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) : OMA.S_mo_14601.tor0 R f M = OMA.S_mo_14601.tor1 R f M := by
  have h1 := Module.length_eq_add_of_exact (LinearMap.range (LinearMap.lsmul R M f)).subtype
    (LinearMap.range (LinearMap.lsmul R M f)).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have h2 := Module.length_eq_add_of_exact (LinearMap.ker (LinearMap.lsmul R M f)).subtype
    (LinearMap.lsmul R M f).rangeRestrict (Submodule.subtype_injective _)
    (LinearMap.surjective_rangeRestrict _) (by
      intro y
      rw [← Submodule.coe_eq_zero]
      change f • y = 0 ↔ _
      simp)
  have hr : Module.length R (LinearMap.range (LinearMap.lsmul R M f)) ≠ ⊤ :=
    Module.length_ne_top_iff.2 (h.of_injective (Submodule.subtype_injective _))
  rw [h1, add_comm (Module.length R (LinearMap.ker _))] at h2
  exact WithTop.add_left_cancel hr h2

lemma part3 {R : Type} [CommRing R] (f g : R) (M : Type) [AddCommGroup M] [Module R M] :
    OMA.S_mo_14601.tor0 R (f * g) M + (OMA.S_mo_14601.tor1 R f M + OMA.S_mo_14601.tor1 R g M)
      = OMA.S_mo_14601.tor1 R (f * g) M
        + (OMA.S_mo_14601.tor0 R f M + OMA.S_mo_14601.tor0 R g M) := by
  let a : LinearMap.ker (LinearMap.lsmul R M g) →ₗ[R] LinearMap.ker (LinearMap.lsmul R M (f * g)) :=
    LinearMap.id.restrict (fun x hx => by
      rw [mem_k] at *; rw [LinearMap.id_apply, mul_smul, hx, smul_zero])
  let b : LinearMap.ker (LinearMap.lsmul R M (f * g)) →ₗ[R] LinearMap.ker (LinearMap.lsmul R M f) :=
    (LinearMap.lsmul R M g).restrict (fun x hx => by
      rw [mem_k] at *; rw [LinearMap.lsmul_apply, ← mul_smul, hx])
  let c : LinearMap.ker (LinearMap.lsmul R M f) →ₗ[R] M ⧸ LinearMap.range (LinearMap.lsmul R M g) :=
    (Submodule.mkQ _).comp (Submodule.subtype _)
  let d : (M ⧸ LinearMap.range (LinearMap.lsmul R M g)) →ₗ[R]
      (M ⧸ LinearMap.range (LinearMap.lsmul R M (f * g))) :=
    Submodule.mapQ _ _ (LinearMap.lsmul R M f) (by
      rintro _ ⟨y, rfl⟩; exact ⟨y, mul_smul f g y⟩)
  let e : (M ⧸ LinearMap.range (LinearMap.lsmul R M (f * g))) →ₗ[R]
      (M ⧸ LinearMap.range (LinearMap.lsmul R M f)) :=
    Submodule.mapQ _ _ LinearMap.id (by
      rintro _ ⟨y, rfl⟩; exact ⟨g • y, (mul_smul f g y).symm⟩)
  have := six a b c d e ?_ ?_ ?_ ?_ ?_ ?_
  · unfold OMA.S_mo_14601.tor0 OMA.S_mo_14601.tor1
    rw [add_comm (Module.length R (LinearMap.ker (LinearMap.lsmul R M f))), this,
      add_comm (Module.length R (M ⧸ LinearMap.range (LinearMap.lsmul R M f)))]
  · intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      exact ⟨⟨x, (mem_k _ _).2 (congrArg Subtype.val h)⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, h⟩
      have h' := congrArg Subtype.val h
      obtain rfl : y = x := h'
      exact Subtype.ext ((mem_k _ _).1 hy)
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      obtain ⟨y, rfl⟩ := (mem_r _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      exact ⟨⟨y, by rw [mem_k] at *; rw [mul_smul, hx]⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, h⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_r _ _).2 ⟨y, congrArg Subtype.val h⟩)
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (mem_r _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      rw [LinearMap.lsmul_apply, mul_smul] at hy
      refine ⟨⟨x - g • y, by rw [mem_k, smul_sub, hy, sub_self]⟩,
        (Submodule.Quotient.eq _).2 ((mem_r _ _).2 ⟨-y, ?_⟩)⟩
      change _ = x - g • y - x
      rw [smul_neg]; abel
    · rintro ⟨⟨y, hy⟩, h⟩
      rw [← h]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      change f • y ∈ _
      rw [(mem_k _ _).1 hy]
      exact zero_mem _
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (mem_r _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      exact ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
    · rintro ⟨y, h⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← h]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_r _ _).2 ⟨y, rfl⟩)
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨Submodule.Quotient.mk x, rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_14601.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro f M' M M'' _ _ _ _ _ _ i p hi hip hp
    exact OMA_Helpers.part1 f M' M M'' i p hi hip hp
  · intro f M _ _ h
    exact OMA_Helpers.part2 f M h
  · intro f g M _ _
    exact OMA_Helpers.part3 f g M
