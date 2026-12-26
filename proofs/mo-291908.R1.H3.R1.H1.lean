-- Credit: @GusEllerm
import OMAReductions.R_mo_291908_R1_H3_R1

open Finset

theorem OMA.solution : OMA.R_mo_291908_R1_H3_R1.H1 := by
  intro w S₀ hw
  let Q : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp =>
    pow_pos (Finset.mem_filter.mp hp).2.pos 2
  refine ⟨S₀ * Q + 1, fun k hk => ?_⟩
  let f : ℕ → ℕ := fun j => 1 + j * Q
  have hf_inj : Set.InjOn f (Finset.range S₀) := by
    intro a _ b _ hab
    dsimp [f] at hab
    have h1 : a * Q = b * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ_pos h1
  have hsub : (Finset.range S₀).image f ⊆
      (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by dsimp [f]; omega, ?_⟩, fun p hpw hp hdvd => ?_⟩
    · dsimp [f]
      have : j * Q ≤ S₀ * Q := Nat.mul_le_mul_right Q (Nat.le_of_lt hj)
      omega
    · have hp_mem : p ∈ (Finset.range (w + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      have hp2_dvd_Q : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp_mem
      have hp2_dvd_jQ : p ^ 2 ∣ j * Q := dvd_mul_of_dvd_right hp2_dvd_Q j
      have hp2_dvd_1 : p ^ 2 ∣ 1 := (Nat.dvd_add_left hp2_dvd_jQ).mp hdvd
      have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd one_pos hp2_dvd_1
      have hge : 4 ≤ p ^ 2 := by
        have := hp.two_le
        nlinarith
      omega
  calc S₀ = (Finset.range S₀).card := (Finset.card_range S₀).symm
    _ = ((Finset.range S₀).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ ((Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)).card :=
        Finset.card_le_card hsub
