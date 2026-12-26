import OMAStatements.S_mo_488006
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_488006

lemma multBy_app (R : Type*) [CommRing R] (k : ℕ) (x : R) : multBy R k x = (k : R) * x := by
  simp [multBy]

lemma bij_field (K : Type*) [Field K] (k : ℕ) (hk : (k : K) ≠ 0) :
    Function.Bijective (multBy K k) := by
  constructor
  · intro a b h
    rw [multBy_app, multBy_app] at h
    exact mul_left_cancel₀ hk h
  · intro y
    exact ⟨(k : K)⁻¹ * y, by rw [multBy_app, mul_inv_cancel_left₀ hk]⟩

end OMA_Helpers

open OMA.S_mo_488006 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_488006.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact bij_field ℚ k (by exact_mod_cast hk.ne')
  · intro k hk
    constructor
    · intro a b h
      rw [multBy_app, multBy_app] at h
      exact mul_left_cancel₀ (by omega) h
    · intro h
      obtain ⟨y, hy⟩ := h 1
      rw [multBy_app] at hy
      have h1 := Int.eq_one_of_mul_eq_one_right (by omega) hy
      omega
  · intro p k _
    constructor
    · intro h hd
      have h0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hd
      have : (1 : ZMod p) = 0 := h.1 (by rw [multBy_app, multBy_app, h0]; simp)
      exact one_ne_zero this
    · intro hd
      exact bij_field (ZMod p) k (fun h0 => hd ((ZMod.natCast_eq_zero_iff k p).1 h0))
  · intro p k _ hd
    have h0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hd
    ext
    rw [multBy_app, h0]
    simp
  · intro R _ F target _ _ toInf hcompat x L₁ L₂ h
    have mono : ReachedAt F target toInf hcompat x L₁ →
        ReachedAt F target toInf hcompat x L₂ := by
      rintro ⟨v, hv⟩
      exact ⟨F.trans h v, by rw [← hv, ← hcompat h]; rfl⟩
    refine ⟨mono, fun hs => ⟨mono, ?_⟩⟩
    rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨v, by rw [← hw, ← hcompat h]; rfl⟩
