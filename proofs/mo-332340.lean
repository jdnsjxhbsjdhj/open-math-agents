import OMAStatements.S_mo_332340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332340.main := by
  intro p hp r k
  have hpr : p.Prime := hp.out
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card p,
      Fintype.card_fin, Fintype.card_fin, ← pow_add]
  · intro φ
    ext x
    have h0 : (p : ℚ) * φ x = 0 := by
      have hp0 : p • x = 0 := by
        rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
      have hmap : p • φ x = 0 := by rw [← map_nsmul, hp0, map_zero]
      simpa [nsmul_eq_mul] using hmap
    have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    exact (mul_eq_zero.mp h0).resolve_left hp_ne
  · intro hk
    exact ⟨by omega, Nat.pow_lt_pow_right hpr.one_lt (by omega)⟩
