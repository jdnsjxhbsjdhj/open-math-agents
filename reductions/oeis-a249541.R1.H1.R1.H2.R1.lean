import OMAReductions.R_oeis_a249541_R1_H1_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of `oeis-a249541.R1.H1.R1.H2` via 2-adic Congruence, Lehmer-Companion Structure & Mod-5 Split

Given a putative cofactor `m` and prime extension `p = 1 + (m + 1) / d` (with `d = 3 * φ(m) - m`),
we prove unconditionally that `n = m * p` is a squarefree odd solution of `3 * φ(n) = n + 1`
coprime to `3` with `ω(n) ≥ 193`, and establish sharp structural and 2-adic constraints:
- `Odd d`, `¬ 3 ∣ d`, `m.Coprime d`, `m.Coprime (p - 1)`, `m + d = 3 * m.totient`, `d * (p - 1) = m + 1`
- `2 ^ 192 ∣ m.totient`, `2 ^ 192 ∣ m + d`, `2 ^ 192 < 3 * m`, and `d * p ≡ 1 [MOD 2 ^ 192]`
- `3 * 2 ^ 193 ∣ n + 1`
We then split cleanly on `5 ∣ m` (`H1`, where `5 ∣ m` excludes all primes `≡ 1 (mod 5)` from `n`)
versus `¬ 5 ∣ m` (`H2`).
-/

namespace OMA.R_oeis_a249541_R1_H1_R1_H2_R1

open BigOperators

/-- `5 ∣ m` branch of the strengthened 2-adic / Lehmer-companion system. -/
def H1 : Prop :=
  ∀ m d p : ℕ,
    5 ≤ m → Odd m → ¬ 3 ∣ m → 5 ∣ m → Squarefree m → 192 ≤ m.primeFactors.card →
    p.Prime → Odd p → ¬ 3 ∣ p → m.Coprime p → (∀ q ∈ m.primeFactors, q < p) →
    5 ≤ d → Odd d → ¬ 3 ∣ d → m.Coprime d → m.Coprime (p - 1) →
    m + d = 3 * m.totient →
    d * (p - 1) = m + 1 →
    2 ^ 192 ∣ m.totient →
    2 ^ 192 ∣ m + d →
    2 ^ 192 < 3 * m →
    d * p ≡ 1 [MOD 2 ^ 192] →
    let n := m * p
    Odd n → ¬ 3 ∣ n → Squarefree n → 193 ≤ n.primeFactors.card →
    3 * n.totient = n + 1 →
    3 * 2 ^ 193 ∣ n + 1 →
    False

/-- `¬ 5 ∣ m` branch of the strengthened 2-adic / Lehmer-companion system. -/
def H2 : Prop :=
  ∀ m d p : ℕ,
    5 ≤ m → Odd m → ¬ 3 ∣ m → ¬ 5 ∣ m → Squarefree m → 192 ≤ m.primeFactors.card →
    p.Prime → Odd p → ¬ 3 ∣ p → m.Coprime p → (∀ q ∈ m.primeFactors, q < p) →
    5 ≤ d → Odd d → ¬ 3 ∣ d → m.Coprime d → m.Coprime (p - 1) →
    m + d = 3 * m.totient →
    d * (p - 1) = m + 1 →
    2 ^ 192 ∣ m.totient →
    2 ^ 192 ∣ m + d →
    2 ^ 192 < 3 * m →
    d * p ≡ 1 [MOD 2 ^ 192] →
    let n := m * p
    Odd n → ¬ 3 ∣ n → Squarefree n → 193 ≤ n.primeFactors.card →
    3 * n.totient = n + 1 →
    3 * 2 ^ 193 ∣ n + 1 →
    False

section

private theorem coprime_prod_of_forall {a : ℕ} (s : Finset ℕ)
    (h : ∀ q ∈ s, a.Coprime q) : a.Coprime (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

private theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (∏ q ∈ s, q).totient = ∏ q ∈ s, (q - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
    have hps : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : a.Coprime (∏ q ∈ s, q) :=
      coprime_prod_of_forall s (fun q hq => (Nat.coprime_primes hpa (hps q hq)).mpr (fun h => ha (h ▸ hq)))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
        Nat.totient_prime hpa, ih hps]

private theorem two_pow_card_dvd_totient {m : ℕ} (hsf : Squarefree m) (ho : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  have hprod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hsf
  have htot : m.totient = ∏ q ∈ m.primeFactors, (q - 1) := by
    conv_lhs => rw [← hprod]
    exact totient_prod_primes m.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [htot]
  have hconst : 2 ^ m.primeFactors.card = ∏ _q ∈ m.primeFactors, 2 := by
    simp [Finset.prod_const]
  rw [hconst]
  refine Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun q => q - 1) ?_
  intro q hq
  have hq_odd : Odd q := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨t, ht⟩ := hq_odd
  exact ⟨t, by omega⟩

end

theorem main : H1 → H2 → OMA.R_oeis_a249541_R1_H1_R1.H2 := by
  intro h1 h2 m hm ho h3 hsf hcard d p hd5 hddvd hlt hp
  have hcop : m.Coprime p := by
    have hnot : ¬ p ∣ m := fun hdvd =>
      lt_irrefl p (hlt p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
    exact (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q0, hq0⟩ := hne
  have hq0_p : q0.Prime := Nat.prime_of_mem_primeFactors hq0
  have hq0_dvd : q0 ∣ m := Nat.dvd_of_mem_primeFactors hq0
  have hq0_ge5 : 5 ≤ q0 := by
    have hq0_2 : q0 ≠ 2 := fun h => by
      subst h
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hq0_dvd)
    have hq0_3 : q0 ≠ 3 := fun h => by subst h; exact h3 hq0_dvd
    have hq0_4 : q0 ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hq0_p
    have := hq0_p.two_le
    omega
  have hp_gt5 : 5 < p := lt_of_le_of_lt hq0_ge5 (hlt q0 hq0)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_n3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hdp : d * (p - 1) = m + 1 := by
    have hpm1 : p - 1 = (m + 1) / d := by dsimp [p]; omega
    rw [hpm1]
    exact Nat.mul_div_cancel' hddvd
  have hdm : m + d = 3 * m.totient := by
    have hpos : 0 < 3 * m.totient - m := lt_of_lt_of_le (by omega) hd5
    have hle : m ≤ 3 * m.totient := (Nat.lt_of_sub_pos hpos).le
    exact Nat.add_sub_of_le hle
  have hd_odd : Odd d := by
    have htot_even : Even m.totient := Nat.totient_even (by omega)
    obtain ⟨t, ht⟩ := htot_even
    obtain ⟨x, hx⟩ := ho
    exact ⟨3 * t - x - 1, by omega⟩
  have hd_n3 : ¬ 3 ∣ d := fun ⟨t, ht⟩ => h3 ⟨m.totient - t, by omega⟩
  have hcop_d : m.Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : m.gcd d ∣ m := Nat.gcd_dvd_left m d
    have hg2 : m.gcd d ∣ m + 1 := (Nat.gcd_dvd_right m d).trans hddvd
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)
  have hcop_pm1 : m.Coprime (p - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : m.gcd (p - 1) ∣ m := Nat.gcd_dvd_left m (p - 1)
    have hg2 : m.gcd (p - 1) ∣ m + 1 := (Nat.gcd_dvd_right m (p - 1)).trans ⟨d, by linarith⟩
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)
  have h2_tot : 2 ^ 192 ∣ m.totient :=
    (Nat.pow_dvd_pow 2 hcard).trans (two_pow_card_dvd_totient hsf ho)
  have h2_md : 2 ^ 192 ∣ m + d := hdm ▸ h2_tot.mul_left 3
  have hlt_3m : 2 ^ 192 < 3 * m := by
    have hle : 2 ^ 192 ≤ m + d := Nat.le_of_dvd (by omega) h2_md
    have htot_lt : m.totient < m := Nat.totient_lt m (by omega)
    omega
  have hdp_eq : d * p = m + d + 1 := by
    have pp : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    nlinarith only [hdp, congrArg (d * ·) pp]
  have hmod : d * p ≡ 1 [MOD 2 ^ 192] := by
    rw [hdp_eq]
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ m + d + 1)).mpr (by simpa only [Nat.add_sub_cancel] using h2_md)).symm
  let n := m * p
  have hn_odd : Odd n := ho.mul hp_odd
  have hn_n3 : ¬ 3 ∣ n := fun h => by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h | h
    · exact h3 h
    · exact hp_n3 h
  have hn_sf : Squarefree n := Nat.squarefree_mul_iff.mpr ⟨hcop, hsf, hp.squarefree⟩
  have hn_card : 193 ≤ n.primeFactors.card := by
    rw [hcop.primeFactors_mul, hp.primeFactors]
    have hdisj : Disjoint m.primeFactors {p} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      exact lt_irrefl p (hlt p hmem)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have hn_eq : 3 * n.totient = n + 1 := by
    dsimp [n]
    have pp : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    nlinarith only [hdm, hdp, congrArg (m * ·) pp]
  have h3_dvd : 3 ∣ n + 1 := ⟨n.totient, by linarith⟩
  have h2_193 : 2 ^ 193 ∣ n + 1 := by
    have hntot : 2 ^ 193 ∣ n.totient :=
      (Nat.pow_dvd_pow 2 hn_card).trans (two_pow_card_dvd_totient hn_sf hn_odd)
    exact hn_eq ▸ hntot.mul_left 3
  have hcop32 : Nat.Coprime 3 (2 ^ 193) :=
    (by decide : Nat.Coprime 3 2).pow_right 193
  have h6_193 : 3 * 2 ^ 193 ∣ n + 1 := hcop32.mul_dvd_of_dvd_of_dvd h3_dvd h2_193
  by_cases h5 : 5 ∣ m
  · exact h1 m d p hm ho h3 h5 hsf hcard hp hp_odd hp_n3 hcop hlt
      hd5 hd_odd hd_n3 hcop_d hcop_pm1 hdm hdp h2_tot h2_md hlt_3m hmod
      hn_odd hn_n3 hn_sf hn_card hn_eq h6_193
  · exact h2 m d p hm ho h3 h5 hsf hcard hp hp_odd hp_n3 hcop hlt
      hd5 hd_odd hd_n3 hcop_d hcop_pm1 hdm hdp h2_tot h2_md hlt_3m hmod
      hn_odd hn_n3 hn_sf hn_card hn_eq h6_193

end OMA.R_oeis_a249541_R1_H1_R1_H2_R1
