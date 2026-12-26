import OMAStatements.S_mo_425681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425681.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ d h2
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
    exact Matrix.det_vecMulVec d d
  · intro n K _ d h2 i0 i1 v
    have h01 : i1 ≠ i0 := by simp [i0, i1]
    have hv : ∀ j, v j = (if j = i0 then d i1 else 0) + (if j = i1 then -d i0 else 0) := by
      intro j
      by_cases h : j = i0
      · subst h
        simp [v, h01.symm]
      · simp [v, h]
    refine ⟨?_, ?_⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, hv, OMA.S_mo_425681.symSMatrix, Matrix.of_apply,
        mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Pi.zero_apply]
      ring
    · intro hd h0
      have := congrFun h0 i1
      simp [v, h01] at this
      exact hd this
  · intro G K _ _ b b'
    have key : ∀ x, x ∈ OMA.S_mo_425681.mugerCenter b' ↔ b x = 0 := by
      intro x
      constructor
      · intro h
        ext y
        exact h y
      · intro h y
        change Additive.toMul (b x y) = 1
        rw [h]
        rfl
    change _ ↔ Function.Injective b
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h x hx
      have := (key x).2 hx
      rw [h] at this
      exact this
    · intro h
      ext x
      rw [key]
      constructor
      · exact h x
      · rintro rfl
        exact map_zero b
  · intro G K _ _ _
    have h : OMA.S_mo_425681.mugerCenter (fun (_ _ : G) => (1 : K)) = Set.univ := by
      ext x
      simp [OMA.S_mo_425681.mugerCenter]
    refine ⟨h, ?_⟩
    rw [h]
    intro h'
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    have : x ∈ (Set.univ : Set G) := trivial
    rw [h'] at this
    exact hx this
  · intro n _ zeta hz x z
    have hp := AddChar.zmodChar_primitive_of_primitive_root n hz
    have hs := AddChar.sum_mulShift (x - z) hp
    rw [ZMod.card] at hs
    simp only [sub_eq_zero] at hs
    push_cast at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← AddChar.zmodChar_apply hz.pow_eq_one, ← AddChar.zmodChar_apply hz.pow_eq_one,
      ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
    congr 1
    ring
