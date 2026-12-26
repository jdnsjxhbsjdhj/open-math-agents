import OMAStatements.S_mo_295415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295415.main := by
  constructor
  · intro d r S hr hev
    have hiff : Even S.card ↔ Even (d - r) := by
      rw [Nat.even_add] at hev
      exact hev
    refine ⟨hiff, ?_⟩
    rintro rfl hd
    have hodd : Even (d - 1) ↔ Odd d := by
      rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
      · constructor
        · intro ⟨m, hm⟩; omega
        · intro ⟨m, hm⟩; omega
      · constructor
        · intro _; exact ⟨k, hk⟩
        · intro _; exact ⟨k, by omega⟩
    have hSodd : Even S.card ↔ Odd d := hiff.trans hodd
    refine ⟨hSodd, fun hd_ev ↦ ?_⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : Even S.card := by simp [hemp]
    have hdo := hSodd.mp h0
    exact (Nat.not_odd_iff_even.mpr hd_ev) hdo
  · intro N χ g
    by_cases hN : N = 0
    · simp [hN]
    · have : NeZero N := ⟨hN⟩
      rw [← map_pow]
      have hpow : g ^ Nat.totient N = 1 := by
        rw [← ZMod.card_units_eq_totient N]
        exact pow_card_eq_one
      rw [hpow, map_one]
