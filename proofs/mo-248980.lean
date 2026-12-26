import OMAStatements.S_mo_248980
import Mathlib

open OMA.S_mo_248980 in
theorem OMA.solution : type_of% @OMA.S_mo_248980.main := by
  intro A B C D _ _ _ _ _ _ _ _ S
  have asm : ∀ x, assembly S x = S.f_push (S.capM x S.fundClassM) := fun x => rfl
  have h13 : ∀ x, novikovV1 S x ↔ x - S.L_M ∈ LinearMap.ker (assembly S) := by
    intro x
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, asm, asm]
    rfl
  have h12 : ∀ x, novikovV1 S x ↔ novikovV2 S x := by
    intro x
    constructor
    · intro h α
      rw [S.cup_cap_adj, S.cup_cap_adj, ← S.adj_f, ← S.adj_f]
      exact congrArg _ h
    · intro h
      refine sub_eq_zero.mp (S.evalB_nondeg _ fun α => ?_)
      have := h α
      rw [S.cup_cap_adj, S.cup_cap_adj, ← S.adj_f, ← S.adj_f] at this
      rw [map_sub, this, sub_self]
  have h3 : S.posDeg ⊓ LinearMap.ker (assembly S) ≤ Submodule.span ℚ (realizedDiffs S) := by
    rintro L ⟨hp, hk⟩
    obtain ⟨R, hR, h⟩ := S.davis L hp hk
    obtain ⟨e, he⟩ := h 1
    have hR' : (R : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hR
    have hL : L = (R : ℚ)⁻¹ • (S.pullLN e - S.L_M) := by
      rw [he, one_mul, smul_smul, inv_mul_cancel₀ hR', one_smul]
    rw [hL]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  refine ⟨fun x => ⟨h12 x, h13 x⟩, ?_, ?_, ⟨h3, ?_⟩, ?_⟩
  · intro h
    rw [← S.proj_formula]
    rfl
  · intro L' hp hv
    have h1 : novikovV1 S L' := hv.elim id (h12 L').mpr
    obtain ⟨R, hR, h⟩ := S.davis _ hp ((h13 L').mp h1)
    refine ⟨R, hR, fun k => ?_⟩
    obtain ⟨e, he⟩ := h k
    exact ⟨e, by rw [← he]; abel⟩
  · intro L hp h0 hk
    obtain ⟨R, hR, h⟩ := S.davis L hp hk
    refine ⟨R, hR, ?_, fun k => ?_⟩
    · intro a b hab
      have h2 := smul_left_injective ℚ h0 hab
      exact mul_right_cancel₀ hR (Int.cast_injective h2)
    · obtain ⟨e, he⟩ := h k
      exact ⟨e, he.symm⟩
  · intro hN
    refine le_antisymm (Submodule.span_le.mpr ?_) h3
    rintro _ ⟨e, rfl⟩
    exact ⟨S.pullLN_sub_pos e, (h13 _).mp (hN e)⟩
