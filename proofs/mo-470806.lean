import OMAStatements.S_mo_470806
import Mathlib

open OMA.S_mo_470806

theorem OMA.solution : type_of% @OMA.S_mo_470806.main := by
  have hgeom : ∀ k : ℕ, 1 ≤ k → (1 - PowerSeries.X ^ k) * geomSeries k = 1 := by
    intro k hk
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    unfold geomSeries
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hkm : k ≤ m
    · rw [if_pos hkm, PowerSeries.coeff_mk]
      have hdvd_iff : k ∣ m ↔ k ∣ m - k := by
        constructor
        · rintro ⟨q, hq⟩; exact ⟨q - 1, by
            have hq1 : 1 ≤ q := by nlinarith
            zify [hkm, hq1] at hq ⊢; linarith⟩
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by
            zify [hkm] at hq ⊢; linarith⟩
      by_cases hm0 : m = 0
      · omega
      · rw [if_neg hm0]
        by_cases hd : k ∣ m
        · rw [if_pos hd, if_pos (hdvd_iff.mp hd), sub_self]
        · rw [if_neg hd, if_neg (fun h => hd (hdvd_iff.mpr h)), sub_self]
    · rw [if_neg hkm, sub_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0, if_neg]
        rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          have : k ≤ k * q := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)
          omega
        rw [hq0, mul_zero] at hq
        exact hm0 hq
  refine ⟨?_, ?_, hgeom, ?_, ?_⟩
  · intro J ord1 ord2 m
    constructor
    · ext γ
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨ord1 γ, by omega, rfl, by omega⟩
      · rintro ⟨i, _, h1, h2⟩; omega
    · intro i j hne
      rw [Set.disjoint_left]
      intro γ h1 h2
      exact hne (h1.1.symm.trans h2.1)
  · intro J ord a m r ha
    constructor
    · intro hnd
      ext γ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hnd ⟨ord γ, h.symm⟩
    · ext γ
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ha h, fun h => by rw [h]⟩
  · intro μ1 μ2
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  · intro a b
    have h1 := hgeom (a + 1) (by omega)
    have h2 := hgeom (b + 1) (by omega)
    calc (1 - PowerSeries.X ^ (a + 1)) * (1 - PowerSeries.X ^ (b + 1)) *
            (((1 - PowerSeries.X) * geomSeries (a + 1)) * ((1 - PowerSeries.X) * geomSeries (b + 1)))
        = ((1 - PowerSeries.X ^ (a + 1)) * geomSeries (a + 1)) *
          ((1 - PowerSeries.X ^ (b + 1)) * geomSeries (b + 1)) * (1 - PowerSeries.X) ^ 2 := by ring
      _ = 1 * 1 * (1 - PowerSeries.X) ^ 2 := by rw [h1, h2]
      _ = (1 - PowerSeries.X) ^ 2 := by ring
