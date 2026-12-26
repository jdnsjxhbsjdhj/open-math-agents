import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1

-- Chains of odd primes closed under p -> (p + 1) / 2 above a bound M.
-- Every p in S descends through (p + 1) / 2 to a start r in S with (r + 1) / 2 not in S, so
-- r <= M, and p = 2 ^ k * (r - 1) + 1 with all the intermediate terms in S. By Fermat,
-- r divides 2 ^ (r - 1) * (r - 1) + 1, which is larger than r, so k < r - 1 <= M.
-- Hence S lies in the image of [0, M] x [0, M] and has at most (M + 1) ^ 2 elements.

namespace OMA.P_Erdos1052_R6_chains

open Finset

theorem chain_bad (r : ℕ) (hr : r.Prime) (ho : Odd r) :
    ¬ (2 ^ (r - 1) * (r - 1) + 1).Prime := by
  intro hx
  have h3 : 3 ≤ r := by
    have := hr.two_le
    obtain ⟨m, hm⟩ := ho
    omega
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hferm : 2 ^ (r - 1) ≡ 1 [MOD r] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hr] at this
  have hmod : 2 ^ (r - 1) * (r - 1) + 1 ≡ 1 * (r - 1) + 1 [MOD r] :=
    (hferm.mul_right (r - 1)).add_right 1
  have hr1 : 1 * (r - 1) + 1 = r := by omega
  rw [hr1] at hmod
  have hdvd : r ∣ 2 ^ (r - 1) * (r - 1) + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have heq := (Nat.prime_dvd_prime_iff_eq hr hx).mp hdvd
  have hbig : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : 2 * (r - 1) ≤ 2 ^ (r - 1) * (r - 1) := Nat.mul_le_mul_right _ hbig
  omega

theorem desc (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ Odd p) :
    ∀ p, p ∈ S → ∃ r k : ℕ, r ∈ S ∧ (r + 1) / 2 ∉ S ∧ p = 2 ^ k * (r - 1) + 1 ∧
      ∀ j, j ≤ k → 2 ^ j * (r - 1) + 1 ∈ S := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    have h2 := (hS p hp).1.two_le
    obtain ⟨m, hm⟩ := (hS p hp).2
    by_cases hh : (p + 1) / 2 ∈ S
    · obtain ⟨r, k, hr, hr2, hpk, hall⟩ := ih ((p + 1) / 2) (by omega) hh
      have hm1 : (p + 1) / 2 = m + 1 := by omega
      rw [hm1] at hpk
      have hmk : m = 2 ^ k * (r - 1) := by omega
      have hp' : 2 ^ (k + 1) * (r - 1) + 1 = p := by
        rw [pow_succ, hm, hmk]
        ring
      refine ⟨r, k + 1, hr, hr2, hp'.symm, ?_⟩
      intro j hj
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact hall j (by omega)
      · have hj' : j = k + 1 := by omega
        rw [hj', hp']
        exact hp
    · refine ⟨p, 0, hp, hh, by rw [pow_zero, one_mul]; omega, ?_⟩
      intro j hj
      have hj' : j = 0 := by omega
      have hp0 : 2 ^ j * (p - 1) + 1 = p := by
        rw [hj', pow_zero, one_mul]
        omega
      rw [hp0]
      exact hp

end OMA.P_Erdos1052_R6_chains

open OMA.P_Erdos1052_R6_chains Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1.H2 := by
  intro M
  refine ⟨(M + 1) * (M + 1), ?_⟩
  intro S hS hM
  have hsub : S ⊆ ((range (M + 1)) ×ˢ (range (M + 1))).image
      (fun rk : ℕ × ℕ => 2 ^ rk.2 * (rk.1 - 1) + 1) := by
    intro p hp
    obtain ⟨r, k, hr, hr2, hpk, hall⟩ := desc S hS p hp
    have hrM : r ≤ M := hM r hr hr2
    have hk : k < r - 1 := by
      by_contra hk
      push_neg at hk
      have hx := hall (r - 1) hk
      exact chain_bad r (hS r hr).1 (hS r hr).2 (hS _ hx).1
    rw [mem_image]
    exact ⟨(r, k), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      hpk.symm⟩
  calc S.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = (M + 1) * (M + 1) := by rw [card_product, card_range]
