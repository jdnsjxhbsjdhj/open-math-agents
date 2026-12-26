import FormalConjectures.Wikipedia.Euclid
import Mathlib

/-!
# Partial orders and the two digits of a primorial quotient

Split the primorial as F G with F the initial segment and F ≤ G < F².
For each prime in F, a root of that prime order whose difference from
one is a unit forces every prime divisor of 1 + F G to be one modulo F.
These tests use only the initial segment, below the square root of the
candidate.

If the candidate is composite, its least prime divisor and complementary
factor must therefore be 1 + F a and 1 + F b. The two base F digits of G
are then a+b and ab. A carry would force G ≥ F². The remaining obstruction
is a square discriminant computed solely from the two prime products.
Both the recurrence of the root tests and the eventual exclusion of this
obstruction are open.
-/

namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3

open Finset EuclidNumbers

private lemma order_divides {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ N)
    (x : ZMod N) (hx : x ^ p = 1) (hu : IsUnit (x - 1)) : p ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let f := ZMod.castHom hd (ZMod q)
  have he : f x ^ p = 1 := by rw [← map_pow, hx, map_one]
  have hne : f x ≠ 1 := by
    have h := (hu.map f).ne_zero
    rw [map_sub, map_one] at h
    exact sub_ne_zero.mp h
  have h0 : f x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at he
    exact zero_ne_one he
  exact (orderOf_eq_prime he hne) ▸ ZMod.orderOf_dvd_card_sub_one h0

private lemma collect (k t : ℕ) (h : ∀ i < k, Nat.nth Nat.Prime i ∣ t) :
    (∏ i ∈ range k, Nat.nth Nat.Prime i) ∣ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    have hc : (∏ i ∈ range k, Nat.nth Nat.Prime i).Coprime (Nat.nth Nat.Prime k) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro i hi
      exact (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime k)).mpr
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hi)).ne
    exact hc.mul_dvd_of_dvd_of_dvd (ih fun i hi => h i (by omega)) (h k (by omega))

private lemma digits {F G a b : ℕ} (hf : 0 < F) (hg : G < F ^ 2)
    (ha : 0 < a) (hab : a ≤ b) (he : 1 + F * G = (1 + F * a) * (1 + F * b)) :
    (G % F) ^ 2 = 4 * (G / F) + (b - a) ^ 2 := by
  have expand : G = a + b + a * b * F := by
    apply Nat.mul_left_cancel hf
    linarith only [he]
  have hs : a + b < F := by
    by_contra! h
    have h1 : a + b ≤ a * b + 1 := by
      nlinarith [Nat.mul_le_mul_left (a - 1) (show 1 ≤ b by omega)]
    have h2 : F * F ≤ (a * b + 1) * F := Nat.mul_le_mul_right F (by omega)
    rw [pow_two] at hg
    linarith only [expand, h, h2, hg]
  have hm : G % F = a + b := by
    rw [expand, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hd : G / F = a * b := by
    rw [expand, Nat.add_mul_div_right _ _ hf, Nat.div_eq_of_lt hs, zero_add]
  rw [hm, hd]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  ring

private lemma certified {N F G : ℕ} (hf : 0 < F) (hlo : F ≤ G) (hhi : G < F ^ 2)
    (he : N = 1 + F * G) (hord : ∀ q : ℕ, q.Prime → q ∣ N → F ∣ q - 1)
    (hdisc : ∀ z : ℕ, (G % F) ^ 2 ≠ 4 * (G / F) + z ^ 2) : N.Prime := by
  have hn : 1 < N := by
    have := Nat.mul_pos hf (hf.trans_le hlo)
    omega
  by_contra hc
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime hn.ne'
  have hqd : q ∣ N := Nat.minFac_dvd N
  obtain ⟨r, hr⟩ := hqd
  have hqr : q ≤ r := by
    have hs : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hc
    rw [hr, pow_two] at hs
    exact Nat.le_of_mul_le_mul_left hs hq.pos
  obtain ⟨a, ha⟩ := hord q hq ⟨r, hr⟩
  have hq1 := hq.one_lt
  have eq : q = 1 + F * a := by omega
  have ha0 : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at eq
    omega
  have hs : 1 + F * G = r + F * (a * r) := by
    rw [← he, hr, eq]
    ring
  have er : r = 1 + F * (G - a * r) := by
    rw [Nat.mul_sub]
    omega
  have hab : a ≤ G - a * r := by
    apply Nat.le_of_mul_le_mul_left _ hf
    omega
  exact hdisc _ (digits hf hhi ha0 hab (by rw [← he, ← eq, ← er, hr]))

/-- Arbitrarily late splits with a nontrivial root at each prefix prime,
remaining nontrivial modulo every prime divisor of the candidate. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ n k : ℕ, L ≤ n ∧ k ≤ n ∧
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G ∧ G < F ^ 2 ∧
    ∀ i < k, ∃ x : ZMod (Euclid n), x ^ Nat.nth Nat.Prime i = 1 ∧ IsUnit (x - 1)

/-- Beyond a fixed index, no split in the indicated size range has
a square discriminant. This condition involves only the prime products. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n k : ℕ, B ≤ n → k ≤ n →
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G → G < F ^ 2 → ∀ z : ℕ, (G % F) ^ 2 ≠ 4 * (G / F) + z ^ 2

theorem main : H1 → H2 → type_of% @EuclidNumbers.infinite_prime_euclid_numbers := by
  rintro roots ⟨B, avoid⟩
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨n, k, hn, hk, hlo, hhi, test⟩ := roots (max B (L + 1))
  let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
  let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
  have hf : 0 < F := prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have he : Euclid n = 1 + F * G := by
    unfold Euclid F G
    rw [prod_range_mul_prod_Ico _ hk]
  refine ⟨n, certified hf hlo hhi he ?_ (avoid n k (by omega) hk hlo hhi), by omega⟩
  intro q hq hd
  apply collect
  intro i hi
  obtain ⟨x, hx, hu⟩ := test i hi
  exact order_divides (Nat.prime_nth_prime i) hq hd x hx hu

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3
