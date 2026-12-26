import OMAStatements.S_mo_268678
import Mathlib

open OMA.S_mo_268678 in
theorem OMA.solution : type_of% @OMA.S_mo_268678.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R V _ _ _ ω halt hnd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      simp [sympProdForm, halt]
    · intro u h
      refine Prod.ext (hnd _ fun y => ?_) (hnd _ fun y => ?_)
      · simpa [sympProdForm] using h (y, 0)
      · simpa [sympProdForm] using h (0, y)
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      simp [sympProdForm]
    · intro u h
      have h1 : u.1 - u.2 = 0 := hnd _ fun y => by
        simpa [sympProdForm] using h (y, y) ⟨y, rfl⟩
      exact ⟨u.1, Prod.ext rfl (sub_eq_zero.mp h1)⟩
  · intro K V _ _ _ _
    have hinj : Function.Injective (LinearMap.id.prod LinearMap.id : V →ₗ[K] V × V) :=
      fun a b h => congrArg Prod.fst h
    rw [diagSubmodule, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, two_mul]
  · intro R V _ _ _ ω f
    constructor
    · intro h x y
      have h1 := h (x, f x) ⟨x, rfl⟩ (y, f y) ⟨y, rfl⟩
      exact (sub_eq_zero.mp h1).symm
    · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact sub_eq_zero.mpr (h a b).symm
  · intro R V _ _ _ ω hnd e he u h
    have h1 : u.1 - e.symm u.2 = 0 := hnd _ fun y => by
      have h2 : ω u.1 y - ω u.2 (e y) = 0 := h (y, e y) ⟨y, rfl⟩
      have h3 := he (e.symm u.2) y
      rw [e.apply_symm_apply] at h3
      rw [map_sub, LinearMap.sub_apply, ← h3, h2]
    refine ⟨u.1, Prod.ext rfl ?_⟩
    change e u.1 = u.2
    rw [sub_eq_zero.mp h1, e.apply_symm_apply]
  · intro R V _ _ _ ω u w
    refine ⟨?_, ?_⟩
    · simp [sympProdForm]
    · rintro ⟨a, rfl⟩
      rfl
  · intro d x y u
    refine ⟨by ring, fun h => ?_, fun h z => ?_⟩
    · have := h 0
      omega
    · omega
