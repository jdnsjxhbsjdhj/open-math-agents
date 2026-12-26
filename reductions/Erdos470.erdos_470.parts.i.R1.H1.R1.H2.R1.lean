import OMAReductions.R_Erdos470_erdos_470_parts_i_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- Recover a prime power from the support of the square root. -/
def H1 : Prop :=
  ∀ p u : ℕ, 1 < u → u.primeFactors = {p} → ∃ e : ℕ, 0 < e ∧ u = p ^ e

theorem support_power : H1 := by
  intro p u hu hs
  have hm : p ∈ u.primeFactors := by simp [hs]
  have hp := Nat.prime_of_mem_primeFactors hm
  refine ⟨u.factorization p, hp.factorization_pos_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors hm), ?_⟩
  have h : ∏ q ∈ u.primeFactors, q ^ u.factorization q = u := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (show u ≠ 0 by omega)
  simpa [hs] using h.symm

/-- A one-variable search. Divide twice, first to select the prime and
then to test the residual quotient for a square with prescribed support. -/
def H2 : Prop :=
  ∃ c : ℕ, Odd c ∧
    let a := 2 * c ^ 2
    let s := sigma 1 (c ^ 2)
    let d := a - s
    let p := a / d
    let r := a % d
    let b := s + 1 - p
    let u := Nat.sqrt (b / r)
    s < a ∧ p.Prime ∧ Odd p ∧ c.Coprime p ∧
    0 < r ∧ r ∣ b ∧ 1 < u ∧ u ^ 2 = b / r ∧ u.primeFactors = {p}

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1.H2 := by
  intro power hit
  obtain ⟨c, hc, hit⟩ := hit
  let a := 2 * c ^ 2
  let s := sigma 1 (c ^ 2)
  let d := a - s
  let p := a / d
  let r := a % d
  let b := s + 1 - p
  let u := Nat.sqrt (b / r)
  change s < a ∧ p.Prime ∧ Odd p ∧ c.Coprime p ∧
    0 < r ∧ r ∣ b ∧ 1 < u ∧ u ^ 2 = b / r ∧ u.primeFactors = {p} at hit
  obtain ⟨hs, hp, ho, hcop, hr, hd, hu, hsq, hpf⟩ := hit
  obtain ⟨e, he, heq⟩ := power p u hu hpf
  let x := p ^ (2 * e)
  have hx : x = b / r := by
    rw [← hsq, heq, ← pow_mul, mul_comm e]
  have hbx : r * x = b := by rw [hx, Nat.mul_div_cancel' hd]
  have hpos : 0 < b := hbx ▸ Nat.mul_pos hr (pow_pos hp.pos _)
  have hb : r * x + p = s + 1 := by rw [hbx]; unfold b at *; omega
  have ha : r + d * p = a := Nat.mod_add_div a d
  have hds : d + s = a := Nat.sub_add_cancel hs.le
  have hgeo : sigma 1 x * (p - 1) + 1 = x * p := by
    unfold x
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (2 * e + 1)
  have hpred : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have bal : s * sigma 1 x + 1 = a * x := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by have := hp.one_lt; omega)
    nlinarith only [congrArg (fun z : ℕ => s * z) hgeo,
      congrArg (fun z : ℕ => z * x) ha, congrArg (fun z : ℕ => z * p * x) hds,
      congrArg (fun z : ℕ => a * x * z) hpred, hb, hpred]
  apply OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1.cofactor_criterion.mpr
  have hcpos : 0 < c := by obtain ⟨k, hk⟩ := hc; omega
  have hpow := one_lt_pow₀ hp.one_lt he.ne'
  refine ⟨c * p ^ e, by nlinarith, hc.mul ho.pow, ?_⟩
  have ht : (c * p ^ e) ^ 2 = c ^ 2 * x := by unfold x; ring
  rw [← sigma_one_apply, ht, isMultiplicative_sigma.map_mul_of_coprime
    ((hcop.pow_left 2).pow_right (2 * e)), ← mul_assoc]
  exact bal

end OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1_H2_R1
