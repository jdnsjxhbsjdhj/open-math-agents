import OMAReductions.R_Erdos200_erdos_200_R1

namespace OMA.R_Erdos200_erdos_200_R1_H2_R2

/-- A nonzero step modulo a prime visits zero in one complete cycle.
This follows by inverting the step in ZMod p. -/
def H1 : Prop :=
  ∀ p a d : ℕ, p.Prime → ¬ p ∣ d → ∃ i < p, p ∣ a + i * d

/-- For fixed step divisible by all small primes, count starts surviving
the sieve by primes up to the step. The bound allows exceptional blocks. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ d : ℕ, 0 < d → d ≤ 2 ^ (C * m) →
      (∀ p : ℕ, p.Prime → p ≤ m → p ∣ d) →
      Set.ncard {b : ℕ | b ≤ 2 ^ (C * m) ∧
        ∀ i < m, ∀ p : ℕ, p.Prime → p ≤ d → ¬ p ∣ b + i * d} < m

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R1.H2 := by
  intro cycle sieve K hK
  obtain ⟨M, hM⟩ := sieve (5 * K) (by omega)
  refine ⟨2 ^ (K * (3 * M + 3)), ?_⟩
  intro n hn a d k hd hap
  by_contra! hsmall
  have hk : 3 * M + 3 < k := by
    by_contra! h
    exact hsmall.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left K h)).trans hn)
  let m := k / 3
  have hm : M ≤ m := by omega
  have hbox : n ≤ 2 ^ (5 * K * m) := by
    apply hsmall.le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [show 5 * K * m = K * (5 * m) by ring]
    exact Nat.mul_le_mul_left K (by omega)
  have hd' : d ≤ 2 ^ (5 * K * m) := by
    have h := (hap 1 (by omega)).1.trans hbox
    rw [one_mul] at h
    omega
  have avoid (j i p : ℕ) (hj : j < m) (hi : i < m) (hp : p.Prime)
      (hlt : p < a + (m + j + i) * d) :
      ¬ p ∣ a + (m + j) * d + i * d := by
    rw [add_assoc, ← Nat.add_mul]
    intro h
    have he := ((Nat.dvd_prime (hap (m + j + i) (by omega)).2).mp h)
    exact he.elim hp.ne_one hlt.ne
  have wheel : ∀ p : ℕ, p.Prime → p ≤ m → p ∣ d := by
    intro p hp hpm
    by_contra h
    obtain ⟨i, hi, hit⟩ := cycle p (a + (m + 0) * d) d hp h
    have ha := (hap 0 (by omega)).2.pos
    simp only [zero_mul, add_zero] at ha
    have hmul := Nat.mul_le_mul_left (m + 0 + i) (show 1 ≤ d from hd)
    rw [mul_one] at hmul
    exact avoid 0 i p (by omega) (by omega) hp (by omega) hit
  specialize hM m hm d hd hd' wheel
  let S : Set ℕ := {b : ℕ | b ≤ 2 ^ (5 * K * m) ∧
    ∀ i < m, ∀ p : ℕ, p.Prime → p ≤ d → ¬ p ∣ b + i * d}
  have fin : S.Finite := (Set.finite_Iic _).subset (fun _ h => h.1)
  let f : ℕ → ℕ := fun j => a + (m + j) * d
  have maps : Set.MapsTo f (Set.Iio m) S := by
    intro j hj
    change j < m at hj
    refine ⟨(hap (m + j) (by omega)).1.trans hbox, ?_⟩
    intro i hi p hp hpd
    have ha := (hap 0 (by omega)).2.pos
    simp only [zero_mul, add_zero] at ha
    have hmul := Nat.mul_le_mul_right d (show 1 ≤ m + j + i by omega)
    rw [one_mul] at hmul
    exact avoid j i p hj hi hp (by omega)
  have inj : Function.Injective f := by
    intro x y h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
  have lower := Set.ncard_le_ncard_of_injOn f maps inj.injOn fin
  rw [Set.ncard_Iio_nat] at lower
  exact hM.not_ge lower

end OMA.R_Erdos200_erdos_200_R1_H2_R2
