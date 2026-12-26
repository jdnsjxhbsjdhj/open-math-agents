import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H2_R1

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H2_R1_H2_R1

-- A five-term progression always survives the first four primes.
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 10 ≤ m → ∃ n : ℕ, (n ≥ 2 ∧ ∃ s : Multiset ℕ, s.card ≤ 3 ∧ n + (s.map (2 ^ ·)).sum = m) ∧ 11 ≤ n.minFac

-- At a prime q, if a multiple of q at least q² survives all earlier
-- primes, the q-sieve cannot wipe out the entire surviving set.
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 255 < m →
    (∀ s : Multiset ℕ, s.card ≤ 4 → (s.map (2 ^ ·)).sum ≠ m - 1) →
    ∀ q : ℕ, q.Prime → 11 ≤ q →
    (∃ n : ℕ, (n ≥ 2 ∧ ∃ s : Multiset ℕ, s.card ≤ 3 ∧ n + (s.map (2 ^ ·)).sum = m) ∧ n.minFac = q ∧ q ^ 2 ≤ n) →
    ∃ t : ℕ, (t ≥ 2 ∧ ∃ s : Multiset ℕ, s.card ≤ 3 ∧ t + (s.map (2 ^ ·)).sum = m) ∧ q < t.minFac

lemma wheel : ∀ r : Fin 105, ∃ i : Fin 5,
    (r.val + 2*i.val) % 3 ≠ 0 ∧ (r.val + 2*i.val) % 5 ≠ 0 ∧
    (r.val + 2*i.val) % 7 ≠ 0 := by
  decide +kernel

lemma initial_sieve : H1 := by
  intro m hm hb
  obtain ⟨i, h3, h5, h7⟩ := wheel ⟨(m-8)%105, by omega⟩
  let n := m - 8 + 2*i.val
  have hn : 2 ≤ n := by unfold n; omega
  refine ⟨n, ⟨hn, ?_⟩, ?_⟩
  · have hi := i.isLt
    generalize he : i.val = j at hi
    unfold n
    rw [he]
    interval_cases j
    · exact ⟨{3}, by simp, by norm_num; omega⟩
    · exact ⟨{1,2}, by simp, by norm_num; omega⟩
    · exact ⟨{2}, by simp, by norm_num; omega⟩
    · exact ⟨{1}, by simp, by norm_num; omega⟩
    · exact ⟨0, by simp, by norm_num; omega⟩
  · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hm with ⟨k,hk⟩
    change ((m-8)%105 + 2*i.val) % 3 ≠ 0 at h3
    change ((m-8)%105 + 2*i.val) % 5 ≠ 0 at h5
    change ((m-8)%105 + 2*i.val) % 7 ≠ 0 at h7
    by_contra! h
    generalize n.minFac = q at hp hd h
    unfold n at hd
    interval_cases q <;> norm_num at hp <;> omega

theorem main : H1 → H2 →
    OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H2_R1.H2 := by
  intro start step m hm hb hnb
  obtain ⟨n, hn, hq⟩ := start m hm (by omega)
  suffices aux : ∀ d t : ℕ, m - t.minFac = d → (t ≥ 2 ∧ ∃ s : Multiset ℕ, s.card ≤ 3 ∧ t + (s.map (2 ^ ·)).sum = m) → 11 ≤ t.minFac →
      m ∈ Erdos10.sumPrimeAndTwoPows 3 from aux _ n rfl hn hq
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro t he ht hmin
    obtain ⟨ht2, s, hs, heq⟩ := ht
    by_cases hp : t.Prime
    · exact ⟨t, s, hp, hs, heq⟩
    obtain ⟨u, hu, hgt⟩ := step m hm hb hnb t.minFac
      (Nat.minFac_prime (by omega)) hmin
      ⟨t, ⟨ht2, s, hs, heq⟩, rfl, Nat.minFac_sq_le_self (by omega) hp⟩
    have hlt : t.minFac < t := by
      have := Nat.minFac_sq_le_self (show 0 < t by omega) hp
      nlinarith
    exact ih (m - u.minFac) (by omega) u rfl hu (by omega)

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H2_R1_H2_R1
