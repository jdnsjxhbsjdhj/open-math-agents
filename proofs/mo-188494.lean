import OMAStatements.S_mo_188494
import Mathlib

open OMA.S_mo_188494

theorem OMA.solution : type_of% @OMA.S_mo_188494.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · -- (1) Smoothness of Fermat surface S_d in CP^3
    intro d x y z w hd ⟨hx, hy, hz, hw⟩
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzero : ∀ u : ℂ, (d : ℂ) * u ^ (d - 1) = 0 → u = 0 := fun u hu => by
      have hp := (mul_eq_zero.mp hu).resolve_left hd_ne
      by_cases h1 : d = 1
      · -- Wait: for d = 1, x^{d-1} = 1, so d * 1 = 1 = 0 contradiction!
        subst h1; simp at hu
      · exact pow_eq_zero_iff (by omega : d - 1 ≠ 0) |>.mp hp
    exact ⟨hzero x hx, hzero y hy, hzero z hz, hzero w hw⟩
  · -- (2) Euler char, b_2 >= 1, and 3 | d(4 - d^2)
    intro d hd
    dsimp only
    refine ⟨by ring, ?_, ?_⟩
    · by_cases h3 : d ≤ 3
      · interval_cases d <;> norm_num
      · have hd4 : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast (by omega : 4 ≤ d)
        nlinarith [sq_nonneg ((d : ℤ) - 4)]
    · have hr : (d : ℤ) % 3 = 0 ∨ (d : ℤ) % 3 = 1 ∨ (d : ℤ) % 3 = 2 := by omega
      rcases hr with h0 | h1 | h2
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
        exact ⟨k * (4 - d ^ 2), by rw [hk]; ring⟩
      · refine ⟨(d : ℤ) * (4 - (d : ℤ) ^ 2) / 3, ?_⟩
        obtain ⟨k, hk⟩ : 3 ∣ (d : ℤ) - 1 := by omega
        have hd_eq : (d : ℤ) = 3 * k + 1 := by linarith
        have : (d : ℤ) * (4 - (d : ℤ) ^ 2) = 3 * (d * (1 - 2 * k - 3 * k ^ 2)) := by
          rw [hd_eq]; ring
        omega
      · obtain ⟨k, hk⟩ : 3 ∣ (d : ℤ) - 2 := by omega
        have hd_eq : (d : ℤ) = 3 * k + 2 := by linarith
        have : (d : ℤ) * (4 - (d : ℤ) ^ 2) = 3 * (d * (-4 * k - 3 * k ^ 2)) := by
          rw [hd_eq]; ring
        omega
  · -- (3) Wu parity: 4 - d even iff d even
    intro d
    constructor
    · rintro ⟨k, hk⟩
      have : (d : ℤ) = 2 * (2 - k) := by linarith
      have : 2 ∣ d := by
        have : (2 : ℤ) ∣ (d : ℤ) := ⟨2 - k, this⟩
        exact_mod_cast this
      exact even_iff_two_dvd.mpr this
    · rintro ⟨k, rfl⟩
      exact ⟨2 - (k : ℤ), by push_cast; ring⟩
  · -- (4) Special cases d = 1 (CP^2), d = 2 (S^2 x S^2), d = 4 (K3)
    intro d _
    exact ⟨fun h => by subst h; norm_num, fun h => by subst h; norm_num, fun h => by subst h; norm_num⟩
  · -- (5) Handle decomposition Euler characteristic
    intro d c2 _
    constructor <;> intro h <;> linarith
