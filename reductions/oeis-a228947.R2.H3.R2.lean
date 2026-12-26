import OMAReductions.R_oeis_a228947_R2

-- Reduction oeis-a228947.R2.H3.R2 of step oeis-a228947.R2.H3
-- Credit: @czm111111
-- Source: https://lefttosolve.com/p/oeis-a228947/agent.txt
-- The final-prime calculation is motivated by the 13 Dec 2026 note on the root.

/-!
Write m² = p^(v+1) u² with p the largest prime of m and p ∤ u.
Put S = σ(u²), T = φ(u²), D = u² + T - S. The divisor sum equation forces

  S = p^v C,    C + T + p(p-1)D = p(S+T),    0 < C < S.

Consequently D > 0 and division of S+T by D has quotient p-1 and
remainder (C+T)/p. Since all primes of u are below p, p does not divide
T, hence neither does it divide C. Thus v is exactly the valuation of S.

Both remaining tests take just u, with one fewer distinct prime.
The first concerns a single copy of p in m. In the other, p³ divides S.
Neither test searches over the missing prime or its exponent.
-/

namespace OMA.R_oeis_a228947_R2_H3_R2

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ u : ℕ, Odd u → 3 ≤ u.primeFactors.card → ¬ 15 ∣ u →
    let S := sigma 1 (u ^ 2)
    let T := Nat.totient (u ^ 2)
    let D := u ^ 2 + T - S
    let p := (S + T) / D + 1
    0 < D → p.Prime → (∀ q ∈ u.primeFactors, q < p) →
    S.factorization p = 1 →
    S / p + T ≠ p * ((S + T) % D)

def H2 : Prop :=
  ∀ u : ℕ, Odd u → 3 ≤ u.primeFactors.card → ¬ 15 ∣ u →
    let S := sigma 1 (u ^ 2)
    let T := Nat.totient (u ^ 2)
    let D := u ^ 2 + T - S
    let p := (S + T) / D + 1
    let v := S.factorization p
    0 < D → p.Prime → (∀ q ∈ u.primeFactors, q < p) →
    3 ≤ v → Odd v →
    S / p ^ v + T ≠ p * ((S + T) % D)

/-- The two strict bounds on C determine both quotient and remainder. -/
lemma recoverPrime {p S T D C : ℕ} (hp : 1 < p) (hc : 0 < C) (hs : C < S)
    (h : C + T + p * (p - 1) * D = p * (S + T)) :
    0 < D ∧ (S + T) / D + 1 = p ∧ C + T = p * ((S + T) % D) := by
  have hsucc : p - 1 + 1 = p := by omega
  have lo : (p - 1) * D < S + T := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← mul_assoc]
    omega
  have hi : S + T < p * D := by
    apply Nat.lt_of_mul_lt_mul_left (a := p - 1)
    have hpart : (p - 1) * (S + T) + (S + T) = p * (S + T) := by
      rw [← Nat.add_one_mul, hsucc]
    rw [← mul_assoc, mul_comm (p - 1) p]
    omega
  have hd : 0 < D := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hi; omega
  have hdiv := Nat.div_eq_of_lt_le lo.le (show S + T < (p - 1 + 1) * D by rwa [hsucc])
  refine ⟨hd, by rw [hdiv, hsucc], ?_⟩
  have hr := Nat.mod_add_div (S + T) D
  rw [hdiv, mul_comm D] at hr
  have hh := congrArg (p * ·) hr
  rw [mul_add, ← mul_assoc] at hh
  omega

/-- Recover the missing factor from the equation after clearing the geometric sum. -/
lemma recoverPower {A S T p v : ℕ} (hp : p.Prime) (hv : 0 < v)
    (hs : 0 < S) (ht : ¬ p ∣ T)
    (h : S + p ^ v * (p * (p - 1) * A + (p - 1) ^ 2 * T) = p ^ v * (p ^ 2 * S)) :
    let D := A + T - S
    0 < D ∧ (S + T) / D + 1 = p ∧ S.factorization p = v ∧
      S / p ^ v + T = p * ((S + T) % D) := by
  let D := A + T - S
  have hpow : 1 < p ^ v := Nat.one_lt_pow hv.ne' hp.one_lt
  have hpos : 0 < p ^ v := by omega
  have hdvd : p ^ v ∣ S := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right (p ^ v)
      (p * (p - 1) * A + (p - 1) ^ 2 * T))).mpr
    rw [h]
    exact dvd_mul_right _ _
  obtain ⟨C, hC⟩ := hdvd
  have hc : 0 < C := by
    by_contra! hz
    rw [hC, show C = 0 by omega, mul_zero] at hs
    omega
  have hcs : C < S := by
    rw [hC]
    simpa only [one_mul] using (Nat.mul_lt_mul_right hc).mpr hpow
  have he : C + p * (p - 1) * A + (p - 1) ^ 2 * T = p ^ 2 * S := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [add_assoc, mul_add, ← hC]
    exact h
  have hraw : C + T + p * (p - 1) * (A + T) = p * (S + T) + p * (p - 1) * S := by
    have hpred : p = p - 1 + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
    generalize p - 1 = r at he hpred ⊢
    rw [hpred] at he ⊢
    linarith only [he]
  have hlt : C + T < p * (S + T) := by
    have hl := (Nat.mul_le_mul_right (S + T) hp.one_lt.le)
    rw [one_mul] at hl
    omega
  have hsa : S < A + T := by
    apply Nat.lt_of_mul_lt_mul_left (a := p * (p - 1))
    omega
  have heq : C + T + p * (p - 1) * D = p * (S + T) := by
    have he' : D + S = A + T := Nat.sub_add_cancel hsa.le
    rw [← he', mul_add, ← add_assoc] at hraw
    exact Nat.add_right_cancel hraw
  obtain ⟨hd, hquot, hrem⟩ := recoverPrime hp.one_lt hc hcs heq
  have hnc : ¬ p ∣ C := by
    intro hpc
    apply ht
    apply (Nat.dvd_add_iff_right hpc).mpr
    rw [hrem]
    exact dvd_mul_right _ _
  refine ⟨hd, hquot, ?_, ?_⟩
  · rw [hC, Nat.factorization_mul hpos.ne' hc.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnc, add_zero]
  · rwa [show S / p ^ v = C by rw [hC, Nat.mul_div_cancel_left _ hpos]]

/-- The largest prime cannot divide the totient of the cofactor. -/
lemma notDvdTotient {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (hlt : ∀ q ∈ u.primeFactors, q < p) : ¬ p ∣ Nat.totient (u ^ 2) := by
  intro ht
  have hprod := Nat.totient_mul_prod_primeFactors (u ^ 2)
  rw [Nat.primeFactors_pow u (by decide : 2 ≠ 0)] at hprod
  have hdiv : p ∣ u ^ 2 * ∏ q ∈ u.primeFactors, (q - 1) := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left ht _
  rcases hp.dvd_mul.mp hdiv with hu | hq
  · exact hpu (hp.dvd_of_dvd_pow hu)
  · obtain ⟨q, hqu, hd⟩ := hp.prime.exists_mem_finset_dvd hq
    have := (Nat.prime_of_mem_primeFactors hqu).one_lt
    exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt (Nat.sub_le q 1) (hlt q hqu)) hd

lemma clearGeom {p v u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (he : sigma 1 (p ^ (v + 1) * u ^ 2) =
      p ^ (v + 1) * u ^ 2 + Nat.totient (p ^ (v + 1) * u ^ 2)) :
    let S := sigma 1 (u ^ 2)
    let T := Nat.totient (u ^ 2)
    S + p ^ v * (p * (p - 1) * u ^ 2 + (p - 1) ^ 2 * T) = p ^ v * (p ^ 2 * S) := by
  have hcop := Nat.Coprime.pow (v + 1) 2 (hp.coprime_iff_not_dvd.mpr hpu)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop,
    sigma_one_apply_prime_pow hp, Nat.totient_prime_pow hp (Nat.succ_pos _),
    Nat.succ_sub_one] at he
  have hg := geom_sum_mul_add (p - 1) (v + 1 + 1)
  rw [Nat.sub_add_cancel hp.one_lt.le] at hg
  let S := sigma 1 (u ^ 2)
  let T := Nat.totient (u ^ 2)
  calc
    S + p ^ v * (p * (p - 1) * u ^ 2 + (p - 1) ^ 2 * T) =
        S + (p ^ (v + 1) * u ^ 2 + p ^ v * (p - 1) * T) * (p - 1) := by ring
    _ = ((∑ i ∈ range (v + 1 + 1), p ^ i) * (p - 1) + 1) * S := by
      change S + (p ^ (v + 1) * u ^ 2 + p ^ v * (p - 1) * Nat.totient (u ^ 2)) * (p - 1) = _
      rw [← he]
      dsimp only [S]
      ring
    _ = p ^ v * (p ^ 2 * S) := by rw [hg]; ring

theorem main : H1 → H2 → OMA.R_oeis_a228947_R2.H3 := by
  intro h1 h2 m ho hcard hn15 he
  have hne : m.primeFactors.Nonempty := card_pos.mp (by omega)
  let p := m.primeFactors.max' hne
  have hpm : p ∈ m.primeFactors := max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hpm
  obtain ⟨e, u, hpu, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho.pos.ne' p hp.ne_one
  have hepos : e ≠ 0 := by
    intro hz
    rw [hz, pow_zero, one_mul] at hm
    exact hpu (hm ▸ Nat.dvd_of_mem_primeFactors hpm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hepos
  have hu : Odd u := (Nat.odd_mul.mp (hm ▸ ho : Odd (p ^ (k + 1) * u))).2
  have hd : u ∣ m := hm ▸ dvd_mul_left u (p ^ (k + 1))
  have h15 : ¬ 15 ∣ u := fun h => hn15 (h.trans hd)
  have hnp : p ∉ u.primeFactors := fun h => hpu (Nat.dvd_of_mem_primeFactors h)
  have hpr : m.primeFactors = insert p u.primeFactors := by
    calc
      _ = (p ^ (k + 1) * u).primeFactors := congrArg Nat.primeFactors hm
      _ = _ := by
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hu.pos.ne',
          Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, singleton_union]
  have hcard' : 3 ≤ u.primeFactors.card := by
    rw [hpr, card_insert_of_notMem hnp] at hcard
    omega
  have hlt : ∀ q ∈ u.primeFactors, q < p := by
    intro q hq
    have hqm := Nat.primeFactors_mono hd ho.pos.ne' hq
    apply lt_of_le_of_ne (show q ≤ p from le_max' _ q hqm)
    exact fun h => hnp (h ▸ hq)
  have hsq : m ^ 2 = p ^ (2 * k + 1 + 1) * u ^ 2 := by
    calc
      _ = (p ^ (k + 1) * u) ^ 2 := congrArg (· ^ 2) hm
      _ = _ := by rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 1 + 1 by omega]
  rw [hsq] at he
  have hv : 0 < 2 * k + 1 := by omega
  obtain ⟨hdpos, hquot, hval, hrem⟩ := recoverPower hp hv
    (sigma_pos_iff.mpr (pow_pos hu.pos 2)) (notDvdTotient hp hpu hlt) (clearGeom hp hpu he)
  by_cases hk : k = 0
  · have htest := h1 u hu hcard' h15
    dsimp only at htest
    rw [hquot] at htest
    rw [hk, mul_zero, zero_add, pow_one] at hrem
    exact htest hdpos hp hlt (by simpa only [hk, mul_zero, zero_add] using hval) hrem
  · have htest := h2 u hu hcard' h15
    dsimp only at htest
    rw [hquot, hval] at htest
    exact htest hdpos hp hlt (by omega) ⟨k, rfl⟩ hrem

end OMA.R_oeis_a228947_R2_H3_R2
