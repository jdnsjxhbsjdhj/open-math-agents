import OMAReductions.R_mse_3534503_R3_H2_R1
import Mathlib

/-!
# A closed support of size three is impossible

Credit: @mjkang-estrella. Original conjecture by Tortar, MSE 3534503
https://math.stackexchange.com/questions/3534503
This proves H1 of reductions/mse-3534503.R3.H2.R1.lean (Albert Wang).
The elementary geometric sum, exact valuation and factorization arguments
at the start reuse that file. The common-index setup is from @Hiphex in R3.
See also @erubboli's note of Dec 25 on cycles in the common-index case.

Write S(x) = 1 + x + ... + x^(r-1). The support forces S(p) = r P^a
and S(P) = r p^b. The extra pP divisibility gives a ≥ 2 by comparing
pP with S(r). Also a ≤ r. Modulo the full P^a, we have p^r = 1 and
r(P-1)p^b = -1. Put c = -b mod r. Thus P^a divides p^c + r(P-1).
For c < r-1 this is a strictly smaller positive number. For c = r-1
compare with S(p). The remaining small terms must agree, contradicting
the fact that p^(r-1) is coprime to r.
-/

namespace ThreePrimes
open Finset

-- The next four private lemmas and the factorization argument below are
-- reproduced or adapted from reductions/mse-3534503.R3.H2.R1.lean.
private lemma sum_range_pow_mod_self (p r : ℕ) (hp : 1 < p) (hr : 0 < r) :
    (∑ i ∈ Finset.range r, p ^ i) % p = 1 := by
  cases r with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ', pow_zero]
    have hdvd : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) := by
      refine Finset.dvd_sum fun i _ => ?_
      exact dvd_pow_self p (Nat.succ_ne_zero i)
    rcases hdvd with ⟨t, ht⟩
    rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private lemma not_dvd_sum_range_pow_self (p r : ℕ) (hp : p.Prime) (hr : 0 < r) :
    ¬ p ∣ ∑ i ∈ Finset.range r, p ^ i := by
  intro hdvd
  have hmod := sum_range_pow_mod_self p r hp.one_lt hr
  have h0 : (∑ i ∈ Finset.range r, p ^ i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

private lemma one_lt_sum_range_pow (p r : ℕ) (hp : 1 < p) (hr : 2 ≤ r) :
    1 < ∑ i ∈ Finset.range r, p ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [Finset.sum_range_succ', pow_zero, Finset.sum_range_succ', pow_one]
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, p ^ (i + 2) := Nat.zero_le _
  omega

private lemma padicValNat_sum_range_pow_eq_one {r p : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hp : p.Prime) (hd : r ∣ p - 1) :
    padicValNat r (∑ i ∈ Finset.range r, p ^ i) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hnd : ¬ r ∣ p := fun h => by
    have := Nat.dvd_sub h hd
    rw [show p - (p - 1) = 1 by have := hp.two_le; omega] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have hgeom : p ^ r - 1 = (∑ i ∈ Finset.range r, p ^ i) * (p - 1) := by
    have h := geom_sum_mul (p : ℤ) r
    have hp1' : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    zify [hp1', hp.one_le]
    exact h.symm
  have hlte := padicValNat.pow_sub_pow (p := r) (hr.odd_of_ne_two (by omega))
    (x := p) (y := 1) (by have := hp.two_le; omega) hd hnd (n := r) hr.ne_zero
  have hS0 : ∑ i ∈ Finset.range r, p ^ i ≠ 0 := by
    have := one_lt_sum_range_pow p r hp.one_lt (by omega); omega
  rw [one_pow, hgeom, padicValNat.mul hS0 (by have := hp.two_le; omega), padicValNat_self] at hlte
  omega

private lemma support_pow {r p P : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hp : p.Prime) (hP : r < P) (hd : r ∣ p - 1)
    (hs : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range r, p ^ i → q = r ∨ q = p ∨ q = P) :
    ∃ a : ℕ, ∑ i ∈ range r, p ^ i = r * P ^ a := by
  let M := ∑ i ∈ range r, p ^ i
  have hM : M ≠ 0 := ne_of_gt ((one_lt_sum_range_pow p r hp.one_lt (by omega)).trans' zero_lt_one)
  have hsupp : M.factorization.support ⊆ {r,P} := by
    rw [Nat.support_factorization]
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hs q hq.1 hq.2.1 with rfl|rfl|rfl
    · simp
    · exact False.elim (not_dvd_sum_range_pow_self _ r hp hr.pos hq.2.1)
    · simp
  have hm : M.factorization r = 1 := by
    rw [Nat.factorization_def M hr]
    exact padicValNat_sum_range_pow_eq_one hr hr2 hp hd
  refine ⟨M.factorization P, ?_⟩
  change M = _
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  rw [Finsupp.prod, Finset.prod_subset hsupp]
  · rw [prod_pair hP.ne, hm, pow_one]
  · intro q _ hq
    rw [Finsupp.notMem_support_iff.mp hq, pow_zero]

private lemma geom_eq {x : ℕ} (hx : 1 ≤ x) (r : ℕ) :
    (∑ i ∈ range r, x ^ i) * (x - 1) + 1 = x ^ r := by
  zify [hx]
  have h := geom_sum_mul (x : ℤ) r
  rw [h]; ring

private lemma lifted {r p P a b : ℕ} (hr : 0 < r) (hp : 1 < p) (hP : 1 < P)
    (he : ∑ i ∈ range r, p ^ i = r * P ^ a)
    (hf : ∑ i ∈ range r, P ^ i = r * p ^ b) (ha : a ≤ r) :
    ∃ c : ℕ, c < r ∧ P ^ a ∣ p ^ c + r * (P - 1) := by
  let c := (r - b % r) % r
  have hc : c < r := Nat.mod_lt _ hr
  have hbc : r ∣ b + c := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold c
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
        Nat.add_sub_of_le (Nat.mod_lt b hr).le, Nat.mod_self]
  refine ⟨c,hc,?_⟩
  have hp1 := geom_eq hp.le r
  rw [he] at hp1
  have hP1 := geom_eq hP.le r
  rw [hf] at hP1
  let M := P ^ a
  have hpr : (p : ZMod M) ^ r = 1 := by
    have e := congrArg (fun t : ℕ => (t : ZMod M)) hp1.symm
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        show ((P ^ a : ℕ) : ZMod M) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl M),
        mul_zero, zero_mul, zero_add, Nat.cast_one] at e
    exact e
  have hpb : (p : ZMod M) ^ b * p ^ c = 1 := by
    rw [← pow_add]
    obtain ⟨k,hk⟩ := hbc
    rw [hk, pow_mul, hpr, one_pow]
  have e : ((r * p ^ b * (P - 1) + 1 : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hP1]; exact pow_dvd_pow P ha)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at e
  apply (ZMod.natCast_eq_zero_iff _ M).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
  linear_combination (p : ZMod M) ^ c * e - ((r : ZMod M) * ((P - 1 : ℕ) : ZMod M)) * hpb

private lemma impossible {r p P a c : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hp : p.Prime) (hrp : 2*r < p) (hpP : p < P)
    (he : ∑ i ∈ range r, p ^ i = r * P ^ a)
    (ha : 2 ≤ a) (hc : c < r) (hd : P ^ a ∣ p ^ c + r * (P - 1)) : False := by
  have hP2 : 2 * (r * (P-1)) < P ^ a := by
    have hpow := Nat.pow_le_pow_right (show 0 < P by omega) ha
    rw [sq] at hpow
    have hl := Nat.mul_lt_mul_of_pos_right (show 2*r < P by omega) (show 0 < P by omega)
    nlinarith [Nat.mul_le_mul_left r (Nat.sub_le P 1)]
  let S := ∑ i ∈ range (r-1), p ^ i
  have hsum : S + p ^ (r-1) = r * P ^ a := by
    unfold S
    rw [← sum_range_succ, Nat.sub_add_cancel hr.pos, he]
  have hsmall : 2 * S < P ^ a := by
    have eq : S * (p - 1) + 1 = p ^ (r - 1) := geom_eq hp.one_le _
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    have h := Nat.mul_le_mul_left S (show 2*r ≤ p-1 by omega)
    nlinarith
  by_cases ht : c < r-1
  · have hcs : p ^ c ≤ S :=
      single_le_sum (f := fun i : ℕ => p ^ i) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
    have := Nat.le_of_dvd (Nat.add_pos_left (pow_pos hp.pos c) _) hd
    omega
  · have hlast : c = r-1 := by omega
    rw [hlast] at hd
    have eq : r * (P-1) = S := by
      have h1 : p^(r-1)+r*(P-1) ≡ p^(r-1)+S [MOD P^a] := by
        have h2 : P ^ a ∣ p ^ (r-1) + S := by rw [add_comm, hsum]; exact dvd_mul_left _ _
        exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
      exact (Nat.ModEq.add_left_cancel' _ h1).eq_of_lt_of_lt (by omega) (by omega)
    have hdiv : r ∣ p ^ (r-1) := by
      apply (Nat.dvd_add_right (show r ∣ S by rw [← eq]; exact dvd_mul_right _ _)).mp
      rw [hsum]; exact dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdiv)
    omega

private lemma exclusion {r p P : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hp : p.Prime) (hP : P.Prime) (hrp : r < p) (hpP : p < P)
    (hd : r ∣ p - 1) (hD : r ∣ P - 1)
    (h : p * P ∣ ∑ i ∈ range r, r ^ i)
    (hs : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range r, p ^ i → q = r ∨ q = p ∨ q = P)
    (ht : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range r, P ^ i → q = r ∨ q = p ∨ q = P) :
    False := by
  obtain ⟨a,he⟩ := support_pow hr (by omega) hp (hrp.trans hpP) hd hs
  obtain ⟨b,hf⟩ := support_pow hr (by omega) hP hrp hD (P := p)
    (fun q hq hq' => by rcases ht q hq hq' with h|h|h <;> tauto)
  have hra : a ≤ r := by
    by_contra! hgt
    have hgeom := geom_eq hp.one_le r
    rw [he] at hgeom
    have hlo : p ^ r ≤ P ^ a := (Nat.pow_le_pow_left hpP.le r).trans
      (Nat.pow_le_pow_right hP.pos hgt.le)
    have hb := Nat.le_mul_of_pos_left (P^a) hr.pos
    have hc := Nat.le_mul_of_pos_right (r * P^a) (show 0 < p-1 by omega)
    omega
  have ha : 2 ≤ a := by
    by_contra! hle
    have heq := Nat.pow_le_pow_right hP.pos (show a ≤ 1 by omega)
    rw [pow_one] at heq
    have hs1 := one_lt_sum_range_pow r r hr.one_lt (by omega)
    have hh := Nat.le_of_dvd (show 0 < ∑ i ∈ range r, r ^ i by omega) h
    have hs2 : ∑ i ∈ range r, r ^ i ≤ ∑ i ∈ range r, p ^ i :=
      sum_le_sum fun _ _ => Nat.pow_le_pow_left hrp.le _
    have := Nat.mul_lt_mul_of_pos_right hrp hP.pos
    have := Nat.mul_le_mul_left r heq
    omega
  have h2r : 2*r < p := by
    obtain ⟨t,ht⟩ := hd
    have h2 : 2 ≤ t := by
      by_contra! hn
      have hr' := hr.odd_of_ne_two (by omega)
      have hp' := hp.odd_of_ne_two (by omega)
      obtain ⟨u,hu⟩ := hr'
      obtain ⟨v,hv⟩ := hp'
      interval_cases t <;> simp at ht <;> omega
    have := Nat.mul_le_mul_left r h2
    omega
  obtain ⟨c,hc,hdiv⟩ := lifted hr.pos hp.one_lt hP.one_lt he hf hra
  exact impossible hr hr7 hp h2r hpP he ha hc hdiv

end ThreePrimes

theorem OMA.solution : OMA.R_mse_3534503_R3_H2_R1.H1 := by
  intro r p P hr hr7 hp hP hrp hpP hd hD h hs ht
  exact ThreePrimes.exclusion hr hr7 hp hP hrp hpP hd hD h hs ht
