import OMAStatements.S_mo_354354
import Mathlib

open OMA.S_mo_354354

theorem OMA.solution : type_of% @OMA.S_mo_354354.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g r ι _ sw
    unfold chiGOS
    have hnn : 0 ≤ ∑ s : ι, (sw s : ℤ) := Finset.sum_nonneg fun s _ => Int.natCast_nonneg _
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have h0 : ∑ s : ι, (sw s : ℤ) = 0 := by linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Int.natCast_nonneg (sw s)).mp h0
      intro s
      exact_mod_cast hall s (Finset.mem_univ s)
    · intro hall
      have h0 : ∑ s : ι, (sw s : ℤ) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hall s]; rfl
      rw [h0, sub_zero]
  · intro g r1 r2 ι _ sw1 sw2
    unfold chiGOS
    push_cast
    rw [Finset.sum_add_distrib]
    ring
  · intro r sw0
    refine ⟨sub_self _, ?_, ?_, fun h => by omega⟩
    · unfold chiGOS; simp
    · unfold chiGOS; simp
  · intro G _ _ p hp hndvd P ⟨k, hk⟩
    have hdvd : Nat.card P ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card P
    have hk0 : k = 0 := by
      by_contra hne
      have hpdvd : p ∣ Fintype.card G :=
        dvd_trans (dvd_pow_self p hne) (hk ▸ hdvd)
      exact hndvd hpdvd
    have h1 : Nat.card P = 1 := by rw [hk, hk0, pow_zero]
    exact Subgroup.eq_bot_of_card_eq P h1
  · intro G _ _ H1 H2 hle
    exact ⟨Subgroup.card_dvd_of_le hle, by
      rw [← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card H1⟩
