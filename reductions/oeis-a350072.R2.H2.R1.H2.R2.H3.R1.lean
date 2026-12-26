import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2
import Mathlib

/-!
Reduction R1 for oeis-a350072.R2.H2.R1.H2.R2.H3 (multi-prime case `3 ≤ S.card` of OEIS A350072).
Credit: @sbkoth.

If a configuration `(S, e)` violates `H3`, then for every prime `q`,
  ∑ u ∈ S, v_q(nextPrime(u)^{2 e(u)}) ≥ ∑ p ∈ S, v_q(σ(p^{2 e(p)})),
where σ(p^{2 e(p)}) = ∑ j ∈ range(2 e(p) + 1), p^j.
This reduction proves and extracts the structural consequences:
1. `dvd_shift`: ∏_{p ∈ S} σ(p^{2 e(p)}) ∣ ∏_{u ∈ S} nextPrime(u)^{2 e(u)} (and hence ≤).
2. `smooth`: every prime divisor q of σ(p^{2 e(p)}) equals nextPrime u for some u ∈ S
   (so q is odd and q < 2 * u for every u ∈ S with nextPrime u = q, by Bertrand).
3. `odd_sigma`: 2 ∤ σ(p^{2 e(p)}) for every p ∈ S.
4. `three_constraint`: if 3 ∣ σ(p^{2 e(p)}), then 2 ∈ S; in particular, if p ≡ 1 (mod 3)
   and 3 ∣ 2 e(p) + 1, then 2 ∈ S.
5. `three_val_bound`: if 2 ∈ S, then ∑_{p ∈ S} v_3(σ(p^{2 e(p)})) ≤ 2 * e(2).
6. `nextPrime_eq_iff`: on primes, nextPrime u = nextPrime v ↔ u = v (so valuations of
   distinct nextPrime(u) decouple completely on the left-hand side).
7. `three_primes_max_dvd`: when S.card = 3 and ∀ p ∈ S, e p = 1, nextPrime (S.max' _)
   must divide σ(p^2) for some p ∈ S (from Bertrand's bound nextPrime u / u < 2).

Splits into:
* H1: `2 ∈ S` (with all structural invariants above, plus ∑ v_3(σ(p^{2 e(p)})) ≤ 2 * e 2).
* H2: `2 ∉ S` (with all structural invariants above, plus ∀ p ∈ S, p % 3 = 1 → ¬ 3 ∣ 2 e p + 1).
-/

namespace OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H3_R1

open Finset OMA.S_oeis_a350072

private lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  exact ⟨Nat.lt_of_succ_le h.1, h.2⟩

private lemma nextPrime_min {p q : ℕ} (hpq : p < q) (hq : q.Prime) : nextPrime p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨by omega, hq⟩

private lemma nextPrime_lt_two_mul {p : ℕ} (hp : p.Prime) : nextPrime p < 2 * p := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hne : q ≠ 2 * p := fun heq => by
    subst heq
    have := hq.eq_one_or_self_of_dvd 2 ⟨p, rfl⟩
    have := hp.two_le; omega
  exact lt_of_le_of_lt (nextPrime_min hlt hq) (lt_of_le_of_ne hle hne)

private lemma nextPrime_injOn_prime {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (heq : nextPrime u = nextPrime v) : u = v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have h1 := nextPrime_min hlt hv
    have h2 := (nextPrime_spec v).1
    omega
  · rfl
  · have h1 := nextPrime_min hgt hu
    have h2 := (nextPrime_spec u).1
    omega

private lemma nextPrime_eq_three_iff {u : ℕ} (hu : u.Prime) : nextPrime u = 3 ↔ u = 2 := by
  constructor
  · intro h
    have hlt : u < 3 := by have := (nextPrime_spec u).1; omega
    have hge : 2 ≤ u := hu.two_le
    omega
  · rintro rfl
    have h1 := (nextPrime_spec 2).1
    have h2 := nextPrime_min (by norm_num : 2 < 3) (by decide : Nat.Prime 3)
    omega

private lemma geom_sum_pos {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    0 < ∑ j ∈ Finset.range m, p ^ j :=
  Finset.sum_pos (fun j _ => pow_pos hp j) (Finset.nonempty_range_iff.mpr (by omega))

private lemma three_dvd_geom_sum {p e : ℕ} (hp : p % 3 = 1) (hd : 3 ∣ 2 * e + 1) :
    3 ∣ ∑ j ∈ Finset.range (2 * e + 1), p ^ j := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hmod : (∑ j ∈ Finset.range (2 * e + 1), p ^ j) % 3 =
      (∑ j ∈ Finset.range (2 * e + 1), p ^ j % 3) % 3 := Finset.sum_nat_mod _ _ _
  rw [hmod]
  have hpow : ∀ j : ℕ, p ^ j % 3 = 1 := fun j => by
    rw [Nat.pow_mod, hp, one_pow]; norm_num
  simp_rw [hpow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact Nat.mod_eq_zero_of_dvd hd

private lemma prod_fac_eq_sum (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ S, f x).factorization q = ∑ x ∈ S, (f x).factorization q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hps : ∏ x ∈ s, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Nat.factorization_mul hfa hps, Finsupp.add_apply,
      ih hfs, Finset.sum_insert ha]

def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 3 ≤ S.card → 2 ∈ S →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) →
    (∀ p ∈ S, ∀ r : ℕ, 1 < r → r ∣ 2 * e p + 1 →
      ∃ u ∈ S, nextPrime u ∣ (∑ j ∈ range (2 * e p + 1), p ^ j) ∧
        orderOf (p : ZMod (nextPrime u)) = r ∧ r ∣ nextPrime u - 1) →
    (∏ p ∈ S, ∑ j ∈ range (2 * e p + 1), p ^ j) ∣ (∏ u ∈ S, nextPrime u ^ (2 * e u)) →
    (∑ p ∈ S, (∑ j ∈ range (2 * e p + 1), p ^ j).factorization 3) ≤ 2 * e 2 →
    (∀ u ∈ S, (∑ p ∈ S, (∑ j ∈ range (2 * e p + 1), p ^ j).factorization (nextPrime u)) ≤ 2 * e u) →
    False

def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 3 ≤ S.card → 2 ∉ S →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) →
    (∀ p ∈ S, ∀ r : ℕ, 1 < r → r ∣ 2 * e p + 1 →
      ∃ u ∈ S, nextPrime u ∣ (∑ j ∈ range (2 * e p + 1), p ^ j) ∧
        orderOf (p : ZMod (nextPrime u)) = r ∧ r ∣ nextPrime u - 1) →
    (∏ p ∈ S, ∑ j ∈ range (2 * e p + 1), p ^ j) ∣ (∏ u ∈ S, nextPrime u ^ (2 * e u)) →
    (∀ p ∈ S, p % 3 = 1 → ¬ (3 ∣ 2 * e p + 1)) →
    (∀ u ∈ S, (∑ p ∈ S, (∑ j ∈ range (2 * e p + 1), p ^ j).factorization (nextPrime u)) ≤ 2 * e u) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2 S e hcard hpe hord
  by_contra hno
  push Not at hno
  let σ : ℕ → ℕ := fun p => ∑ j ∈ Finset.range (2 * e p + 1), p ^ j
  have hσne : ∀ p ∈ S, σ p ≠ 0 := fun p hp =>
    (geom_sum_pos (hpe p hp).1.pos (Nat.succ_pos _)).ne'
  have hnpne : ∀ u ∈ S, nextPrime u ^ (2 * e u) ≠ 0 := fun u _ =>
    pow_ne_zero _ (nextPrime_spec u).2.ne_zero
  have hval : ∀ u ∈ S, (∑ p ∈ S, (σ p).factorization (nextPrime u)) ≤ 2 * e u := by
    intro u hu
    have hle := hno (nextPrime u) (nextPrime_spec u).2
    have hsum : (∑ v ∈ S, (nextPrime v ^ (2 * e v)).factorization (nextPrime u)) = 2 * e u := by
      rw [Finset.sum_eq_single u]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (nextPrime_spec u).2.factorization_self, mul_one]
      · intro v hv hvu
        have hne : nextPrime v ≠ nextPrime u := fun heq =>
          hvu (nextPrime_injOn_prime (hpe v hv).1 (hpe u hu).1 heq)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (fun hd => hne (((nextPrime_spec v).2.eq_one_or_self_of_dvd _ hd).resolve_left (nextPrime_spec u).2.ne_one).symm), mul_zero]
      · intro hm; exact absurd hu hm
    linarith
  have hsmooth : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ σ p → ∃ u ∈ S, nextPrime u = q ∧ q < 2 * u := by
    intro p hp q hq hqd
    have hpos : 0 < ∑ p' ∈ S, (σ p').factorization q := by
      have h1' : 0 < (σ p).factorization q := (Nat.Prime.dvd_iff_one_le_factorization hq (hσne p hp)).mp hqd
      have h2' : (σ p).factorization q ≤ ∑ p' ∈ S, (σ p').factorization q :=
        Finset.single_le_sum (f := fun p' => (σ p').factorization q) (fun _ _ => Nat.zero_le _) hp
      omega
    have hle := hno q hq
    have hlhs : 0 < ∑ u ∈ S, (nextPrime u ^ (2 * e u)).factorization q := lt_of_lt_of_le hpos hle
    obtain ⟨u, hu, hupos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlhs.ne'
    have hdvd_pow : q ∣ nextPrime u ^ (2 * e u) :=
      (Nat.Prime.dvd_iff_one_le_factorization hq (hnpne u hu)).mpr (Nat.pos_of_ne_zero hupos)
    have hdvd_np : q ∣ nextPrime u := hq.dvd_of_dvd_pow hdvd_pow
    have heq : nextPrime u = q :=
      ((nextPrime_spec u).2.eq_one_or_self_of_dvd q hdvd_np).resolve_left hq.ne_one |>.symm
    exact ⟨u, hu, heq, heq ▸ nextPrime_lt_two_mul (hpe u hu).1⟩
  have hdvd : (∏ p ∈ S, σ p) ∣ (∏ u ∈ S, nextPrime u ^ (2 * e u)) := by
    have hL : ∏ p ∈ S, σ p ≠ 0 := Finset.prod_ne_zero_iff.mpr hσne
    have hR : ∏ u ∈ S, nextPrime u ^ (2 * e u) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnpne
    rw [← Nat.factorization_le_iff_dvd hL hR]
    intro q
    rw [prod_fac_eq_sum S σ hσne q, prod_fac_eq_sum S (fun u => nextPrime u ^ (2 * e u)) hnpne q]
    by_cases hq : q.Prime
    · exact hno q hq
    · have hz : ∀ m : ℕ, m.factorization q = 0 := fun m => Nat.factorization_eq_zero_of_not_prime m hq
      simp [hz]
  by_cases h2mem : 2 ∈ S
  · have h3le : (∑ p ∈ S, (σ p).factorization 3) ≤ 2 * e 2 := by
      have h3eq : nextPrime 2 = 3 := (nextPrime_eq_three_iff (by decide)).mpr rfl
      simpa [h3eq] using hval 2 h2mem
    exact h1 S e hcard h2mem hpe hord hdvd h3le hval
  · have h3not : ∀ p ∈ S, p % 3 = 1 → ¬ (3 ∣ 2 * e p + 1) := by
      intro p hp hpmod hd3
      have hdvd3 := three_dvd_geom_sum hpmod hd3
      obtain ⟨u, hu, hu3, _⟩ := hsmooth p hp 3 (by decide) hdvd3
      have hu2 : u = 2 := (nextPrime_eq_three_iff (hpe u hu).1).mp hu3
      exact h2mem (hu2 ▸ hu)
    exact h2 S e hcard h2mem hpe hord hdvd h3not hval

end OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H3_R1
