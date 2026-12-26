import OMAStatements.S_mo_507042

namespace OMA.S_mo_507042.Sol3
open Polynomial

theorem p1 (n : ℕ) : (X - 1) * OMA.S_mo_507042.qInt n = (X : ℤ[X]) ^ n - 1 := by
  rw [mul_comm]; exact geom_sum_mul X n

theorem xne : (X - 1 : ℤ[X]) ≠ 0 := by
  have := X_sub_C_ne_zero (1 : ℤ); simpa using this

end OMA.S_mo_507042.Sol3

open Polynomial OMA.S_mo_507042.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_507042.main := by
  refine ⟨p1, ?_, ?_, ?_, ?_⟩
  · intro n; simp [OMA.S_mo_507042.qInt, eval_finsetSum]
  · intro m n
    apply mul_left_cancel₀ xne
    rw [p1, ← mul_assoc, p1]
    have h : (X ^ m - 1 : ℤ[X]) = ((X : ℤ[X]) - 1).comp (X ^ m) := by simp
    rw [h, ← mul_comp, p1]; simp [← pow_mul]
  · intro p hp f
    have := Fact.mk hp
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (f.comp (X ^ p) - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_comp]
      simp only [Polynomial.map_pow, map_X]
      rw [← ZMod.expand_card (f.map (Int.castRingHom (ZMod p))), expand_eq_comp_X_pow]
      simp
    have h2 := congrArg (fun g => g.coeff i) this
    beta_reduce at h2
    rw [coeff_map] at h2
    simpa using h2
  · intro p hp
    have := Fact.mk hp
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := by
      have := X_sub_C_ne_zero (1 : ZMod p); simpa using this
    apply mul_left_cancel₀ hne
    have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (p1 p)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] at h1
    rw [h1, ← pow_succ', Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]
