import OMAReductions.R_mo_291908_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_291908_R1_H3_R1_H3_R1_H1

private lemma card_uncovered_and_lower_bound (w M₀ S₀ : ℕ) :
    ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k →
      let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
      S₀ ≤ U.card ∧
      ∀ n : ℕ, (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) ∣ n →
        (∀ m ∈ U, ¬ Squarefree (n + m)) → M₀ ≤ n := by
  let Q : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2
  have hQ_pos : 0 < Q := by
    refine Finset.prod_pos fun p hp => ?_
    exact pow_pos (Finset.mem_filter.mp hp).2.pos 2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max w M₀ + 1)
  have hw_lt_q : w < q := by
    have : w ≤ max w M₀ := le_max_left w M₀
    omega
  have hM₀_lt_q : M₀ < q := by
    have : M₀ ≤ max w M₀ := le_max_right w M₀
    omega
  refine ⟨max (S₀ * Q + 1) q, fun k hk => ?_⟩
  have hk_card : S₀ * Q + 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_q : q ≤ k := le_trans (le_max_right _ _) hk
  constructor
  · let f : ℕ → ℕ := fun t => t * Q + 1
    have hf_inj : Set.InjOn f (Finset.range S₀ : Set ℕ) := by
      intro a _ b _ hab
      dsimp [f] at hab
      have h1 : a * Q = b * Q := by omega
      exact Nat.eq_of_mul_eq_mul_right hQ_pos h1
    have hsub : (Finset.range S₀).image f ⊆
        (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      have ht_lt : t < S₀ := Finset.mem_range.mp ht
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by dsimp [f]; omega, ?_⟩, ?_⟩
      · have : t * Q ≤ S₀ * Q := Nat.mul_le_mul_right Q (le_of_lt ht_lt)
        dsimp [f]
        omega
      · intro p hpw hp_prime hp2_dvd
        have hp_mem : p ∈ (Finset.range (w + 1)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpw), hp_prime⟩
        have hp2_dvd_Q : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem _ hp_mem
        have hp2_dvd_tQ : p ^ 2 ∣ t * Q := dvd_mul_of_dvd_right hp2_dvd_Q t
        have hp2_dvd_one : p ^ 2 ∣ 1 := (Nat.dvd_add_right hp2_dvd_tQ).mp hp2_dvd
        have hp2_le_one : p ^ 2 ≤ 1 := Nat.le_of_dvd (by norm_num) hp2_dvd_one
        have hp_ge2 : 2 ≤ p := hp_prime.two_le
        nlinarith
    calc S₀ = (Finset.range S₀).card := (Finset.card_range S₀).symm
      _ = ((Finset.range S₀).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ ((Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)).card :=
        Finset.card_le_card hsub
  · intro n hQ_dvd hnsqf
    by_contra hn_lt
    have hn_lt_q : n < q := by omega
    let m : ℕ := q - n
    have hnm_eq : n + m = q := by omega
    have hm_mem : m ∈ (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro p hpw hp_prime hp2_dvd_m
      have hp_mem : p ∈ (Finset.range (w + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpw), hp_prime⟩
      have hp2_dvd_Q : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem _ hp_mem
      have hp2_dvd_n : p ^ 2 ∣ n := dvd_trans hp2_dvd_Q hQ_dvd
      have hp2_dvd_q : p ^ 2 ∣ q := by
        rw [← hnm_eq]
        exact dvd_add hp2_dvd_n hp2_dvd_m
      have hmul_dvd : p * p ∣ q := by simpa [sq] using hp2_dvd_q
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (hq_prime.squarefree p hmul_dvd))
    have hnot_sqf : ¬ Squarefree (n + m) := hnsqf m hm_mem
    rw [hnm_eq] at hnot_sqf
    exact hnot_sqf hq_prime.squarefree

end OMA.P_mo_291908_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_291908_R1_H3_R1_H3_R1.H1 := by
  intro w M₀ S₀ _
  exact OMA.P_mo_291908_R1_H3_R1_H3_R1_H1.card_uncovered_and_lower_bound w M₀ S₀
