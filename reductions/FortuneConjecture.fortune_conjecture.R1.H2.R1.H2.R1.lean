import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

/-!
# Counting prime powers in the primorial interval

An odd prime base at least r allows at most one higher power per exponent
in the interval when r⁴ ≤ 16P. A count above the resulting logarithmic
bound therefore forces a prime. The count is a sufficient condition only.
-/

-- Credit: @erubboli

namespace OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1

/-- A lower count for distinct prime powers, allowing all positive exponents.
Only odd prime bases at least the next prime are counted. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
    let P := primorial (Nat.nth Nat.Prime n)
    let r := Nat.nth Nat.Prime (n+1)
    ∃ s : Finset ℕ, Nat.log r (P + r^2) - 1 < s.card ∧
      ∀ x ∈ s, P + 2 < x ∧ x < P + r^2 ∧
        ∃ p e : ℕ, p.Prime ∧ Odd p ∧ r ≤ p ∧ 1 ≤ e ∧ x = p^e

/-- The length of the interval is at most four times the square root of P. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
    (Nat.nth Nat.Prime (n+1))^4 ≤ 16 * primorial (Nat.nth Nat.Prime n)

/-- Two odd bases separated by at least two give a gap of at least 4p^(e-1).
For e ≥ 2 the square of this gap is at least 16p^e. -/
lemma power_gap {p q e P r : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q)
    (he : 2 ≤ e) (hP : P < p^e) (hr : r^4 ≤ 16 * P) : P + r^2 < q^e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have hsep : p + 2 ≤ q := by obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; omega
  have hpk : 1 ≤ p^k := Nat.one_le_pow _ _ (by obtain ⟨a, ha⟩ := hp; omega)
  have gap : p^(2+k) + 4*p*p^k ≤ q^(2+k) := by
    rw [pow_add, pow_add q]
    calc
      _ = (p^2 + 4*p)*p^k := by ring
      _ ≤ q^2 * q^k := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hlt.le _)
  have hs : r^2 ≤ 4*p*p^k := by
    have hsquare : (r^2)^2 ≤ (4*p*p^k)^2 := by
      calc
        _ = r^4 := by ring
        _ ≤ 16 * P := hr
        _ ≤ 16 * p^(2+k) := Nat.mul_le_mul_left _ hP.le
        _ = 16 * p^2 * p^k := by rw [pow_add]; ring
        _ ≤ 16 * p^2 * p^k * p^k := Nat.le_mul_of_pos_right _ hpk
        _ = _ := by ring
    exact le_of_not_gt (fun h ↦ hsquare.not_gt (Nat.pow_lt_pow_left h (by decide)))
  omega

/-- With no prime in the interval, selecting any witnessing exponent gives
an injection into the integers from 2 through the logarithmic cutoff. -/
theorem main : H1 → H2 → OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H2 := by
  classical
  intro count growth n hn
  let P := primorial (Nat.nth Nat.Prime n)
  let r := Nat.nth Nat.Prime (n+1)
  have hr : 1 < r := (Nat.prime_nth_prime (n+1)).one_lt
  obtain ⟨s, hcard, hs⟩ := count n hn
  by_contra hnone
  have witnesses : ∀ x ∈ s, ∃ p e : ℕ, p.Prime ∧ Odd p ∧ r ≤ p ∧ 2 ≤ e ∧ x = p^e := by
    intro x hx
    obtain ⟨lo, hi, p, e, hprime, hodd, hbase, he, hpow⟩ := hs x hx
    refine ⟨p, e, hprime, hodd, hbase, ?_, hpow⟩
    by_contra! h
    have he1 : e = 1 := by omega
    rw [he1, pow_one] at hpow
    exact hnone ⟨x, hpow.symm ▸ hprime, lo, hi⟩
  choose! p e hw using witnesses
  have bound : s.card ≤ (Finset.Icc 2 (Nat.log r (P + r^2))).card := by
    apply Finset.card_le_card_of_injOn e
    · intro x hx
      obtain ⟨_, _, hbase, hex, hpow⟩ := hw x hx
      refine Finset.mem_Icc.mpr ⟨hex, Nat.le_log_of_pow_le hr ?_⟩
      exact (Nat.pow_le_pow_left hbase _).trans (hpow ▸ (hs x hx).2.1.le)
    · intro x hx y hy hxy
      obtain ⟨_, hxp, _, hex, hxpow⟩ := hw x hx
      obtain ⟨_, hyp, _, _, hypow⟩ := hw y hy
      change e x = e y at hxy
      rw [← hxy] at hypow
      have ix : P < p x ^ e x ∧ p x ^ e x < P + r^2 := by
        rw [← hxpow]
        exact ⟨lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (hs x hx).1, (hs x hx).2.1⟩
      have iy : P < p y ^ e x ∧ p y ^ e x < P + r^2 := by
        rw [← hypow]
        exact ⟨lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (hs y hy).1, (hs y hy).2.1⟩
      rcases lt_trichotomy (p x) (p y) with h | h | h
      · exact (iy.2.not_ge (power_gap hxp hyp h hex ix.1 (growth n hn)).le).elim
      · exact hxpow.trans ((congrArg (fun z : ℕ ↦ z ^ e x) h).trans hypow.symm)
      · exact (ix.2.not_ge (power_gap hyp hxp h hex iy.1 (growth n hn)).le).elim
  rw [Nat.card_Icc] at bound
  change Nat.log r (P + r^2) - 1 < s.card at hcard
  omega

end OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1
