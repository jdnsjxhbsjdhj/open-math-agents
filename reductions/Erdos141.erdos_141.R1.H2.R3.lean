import OMAReductions.R_Erdos141_erdos_141_R1

namespace OMA.R_Erdos141_erdos_141_R1_H2_R3

open Nat

/-- Finite CRT construction for arbitrary marked offsets. Assign each offset a
distinct prime above B, take their product M and solve a ≡ -t at each prime.
The empty family uses M = 1. -/
def H1 : Prop :=
  ∀ (B : ℕ) (S : Finset ℕ), ∃ a M : ℕ, 0 < M ∧
    (∀ t ∈ S, ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ M ∧ q ∣ a + t) ∧
    (∀ q : ℕ, q.Prime → q ∣ M → B < q ∧ ∃ t ∈ S, q ∣ a + t)

/-- A special case of Dickson's conjecture for the forms M x + a + i k!.
Primes dividing M are handled by the local hypothesis. For other primes
at most k all forbidden residues coincide, and larger primes have at most
k forbidden residues. There is no condition on intervening numbers. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ a M : ℕ, 0 < M →
    (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < k, ¬ q ∣ a + i * k.factorial) →
    ∃ p : ℕ, M < p ∧ p ≡ a [MOD M] ∧ ∀ i < k, (p + i * k.factorial).Prime

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_R1.H2 := by
  intro crt tuples k hk
  let d := k.factorial
  have hd : 0 < d := Nat.factorial_pos k
  let S := (Finset.range (k * d)).filter (fun t => ¬ d ∣ t)
  obtain ⟨a, M, hM, cover, factors⟩ := crt (k * d) S
  have localOK : ∀ q : ℕ, q.Prime → q ∣ M → ∀ i < k, ¬ q ∣ a + i * d := by
    intro q hq hdiv i hi bad
    obtain ⟨hlarge, t, ht, htq⟩ := factors q hq hdiv
    obtain ⟨htlt, hnd⟩ := Finset.mem_filter.mp ht
    have ht' := Finset.mem_range.mp htlt
    have hi' := Nat.mul_lt_mul_of_pos_right hi hd
    have he : t ≡ i * d [MOD q] :=
      Nat.ModEq.add_left_cancel' a (htq.modEq_zero_nat.trans bad.zero_modEq_nat)
    have heq : t = i * d := by
      change t % q = (i * d) % q at he
      rwa [Nat.mod_eq_of_lt (by omega : t < q),
        Nat.mod_eq_of_lt (by omega : i * d < q)] at he
    exact hnd (heq.symm ▸ Nat.dvd_mul_left d i)
  obtain ⟨p, hp, hres, primes⟩ := tuples k hk a M hM localOK
  apply OMA.R_Erdos141_erdos_141_R1.cpap (p := p) (d := d) hd primes
  intro n hn m lo hi hm
  let t := m - p
  have heq : p + t = m := by unfold t; omega
  have ht : t ∈ S := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have := Nat.mul_lt_mul_of_pos_right hn hd
      omega
    · rintro ⟨j, hj⟩
      rw [Nat.mul_comm] at hj
      rcases le_or_gt j n with h | h
      · have := Nat.mul_le_mul_right d h
        omega
      · have := Nat.mul_le_mul_right d (show n + 1 ≤ j from h)
        omega
  obtain ⟨q, hq, _, hdiv, hqt⟩ := cover t ht
  have hqm : q ∣ m := by
    rw [← heq]
    exact (((hres.of_dvd hdiv).add_right t).dvd_iff (dvd_refl q)).mpr hqt
  have hle := Nat.le_of_dvd hM hdiv
  have := hq.two_le
  rcases hm.eq_one_or_self_of_dvd q hqm with h | h <;> omega

end OMA.R_Erdos141_erdos_141_R1_H2_R3
