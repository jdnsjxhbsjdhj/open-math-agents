import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Excluding pure powers of two by rounding a totient

Write k = a+1, X = 2^k and m = X−1. The candidate divisor sum is
S = (2X−1)(2 X^(k−1)−1). For k at least eight we prove that no value
in the entire interval [(4X−3)X^(k−1),4X^k] can be σ(m^k).

For a prime power p^e in m, multiplying σ(p^(ek)) by φ(p^e) gives
p^(e(k+1)) − p^(e−1). Thus the relative loss is at most 3^(−k)
per prime. The total loss is at most k times this much, small
enough to bound the integer 4φ(m) from below by X−k−1.
The upper estimate on σ(m^k)φ(m) and a second Bernoulli bound give
4φ(m) < X−k. As X−k is even, this is impossible.

This proves the pure-power step directly. The stronger noncongruence
in the previous reduction is unnecessary here.

Source: https://math.stackexchange.com/questions/1402023
Credit: @winsid96. The pure-power formulation is due to
@bigdegenenergy in reduction mse-1402023.R1.H1.R1.H1.R1.H1.R1.
-/

namespace PurePower1402023

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A prime-power term has an exact defect independent of k. -/
theorem local_identity {p : ℕ} (hp : Nat.Prime p) (j k : ℕ) :
    σ 1 ((p^(j+1))^k) * (p^(j+1)).totient + p^j = (p^(j+1))^(k+1) := by
  rw [Nat.totient_prime_pow_succ hp, ← pow_mul, sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_of_one_le hp.one_lt.le ((j+1)*k+1)
  have hpow : 1 ≤ p^((j+1)*k+1) := Nat.one_le_pow _ _ hp.pos
  calc
    _ = p^j * ((∑ i ∈ Finset.range ((j+1)*k+1), p^i) * (p-1) + 1) := by ring
    _ = _ := by rw [h, Nat.sub_add_cancel hpow, ← pow_add, ← pow_mul,
        show j+((j+1)*k+1) = (j+1)*(k+1) by ring]

/-- Bound the defect of the Euler product. The witness b can be taken
to be the number of distinct prime factors, but only its cost matters. -/
theorem product_estimate (k n : ℕ) (hn : Odd n) :
    ∃ b : ℕ, 2^b ≤ n ∧ σ 1 (n^k) * n.totient ≤ n^(k+1) ∧
      3^k * n^(k+1) ≤ 3^k * (σ 1 (n^k) * n.totient) + b * n^(k+1) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hn
  | one => exact ⟨0, by simp⟩
  | prime_pow p e hp he =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    simp only [Nat.succ_eq_add_one] at he ⊢
    have h3 : 3 ≤ p := by
      have hpo := hn.of_dvd_nat (dvd_pow_self p he.ne')
      have := Nat.odd_iff.mp hpo
      have := hp.two_le
      omega
    have hj : p^j ≤ p^(j+1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hbase : 3 ≤ p^(j+1) :=
      h3.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega))
    have heq := local_identity hp j k
    refine ⟨1, by simpa using (show 2 ≤ p^(j+1) by omega), by omega, ?_⟩
    have hl : 3^k * p^j ≤ (p^(j+1))^(k+1) := by
      rw [pow_succ (p^(j+1))]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hj
    rw [← heq, mul_add, one_mul]
    omega
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp hn
    obtain ⟨i,hi,ua,la⟩ := iha ha
    obtain ⟨j,hj,ub,lb⟩ := ihb hb
    rw [mul_pow a b k, isMultiplicative_sigma.map_mul_of_coprime (hab.pow k k),
      Nat.totient_mul hab, mul_mul_mul_comm (σ 1 (a^k)) (σ 1 (b^k)), mul_pow a b (k+1)]
    refine ⟨i+j, by rw [pow_add]; exact Nat.mul_le_mul hi hj, Nat.mul_le_mul ua ub, ?_⟩
    calc
      _ = 3^k * a^(k+1) * b^(k+1) := by ring
      _ ≤ (3^k * (σ 1 (a^k) * a.totient) + i * a^(k+1)) * b^(k+1) :=
        Nat.mul_le_mul_right _ la
      _ = (σ 1 (a^k) * a.totient) * (3^k * b^(k+1)) + i * a^(k+1) * b^(k+1) := by ring
      _ ≤ (σ 1 (a^k) * a.totient) *
          (3^k * (σ 1 (b^k) * b.totient) + j * b^(k+1)) + i * a^(k+1) * b^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ lb) _
      _ = 3^k * (σ 1 (a^k) * a.totient * (σ 1 (b^k) * b.totient)) +
          (σ 1 (a^k) * a.totient) * (j*b^(k+1)) + i * a^(k+1)*b^(k+1) := by ring
      _ ≤ 3^k * (σ 1 (a^k) * a.totient * (σ 1 (b^k) * b.totient)) +
          a^(k+1) * (j*b^(k+1)) + i * a^(k+1)*b^(k+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ua) _) _
      _ = _ := by ring
/-- Two elementary forms of Bernoulli's inequality, with integer
coefficients and no division. -/
theorem adjacent (m k : ℕ) :
    (m+1)^(k+1) ≤ m^(k+1) + (k+1)*(m+1)^k ∧
    m^k*(m+k) ≤ (m+1)^k*m := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · have h := Nat.mul_le_mul_right (m+1) ih.1
      have he := Nat.pow_le_pow_left (show m ≤ m+1 by omega) (k+1)
      simp only [pow_succ] at h he ⊢
      nlinarith only [h, he]
    · have h := Nat.mul_le_mul_right (m+1) ih.2
      rw [pow_succ m k, pow_succ (m+1) k]
      nlinarith only [h, Nat.zero_le (k*m^k)]

theorem growth (k : ℕ) (hk : 8 ≤ k) :
    4*k^2 ≤ 2^k ∧ k*2^k < 3^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2, pow_succ 3]
    constructor
    · nlinarith [ih.1]
    · nlinarith only [ih.2, Nat.mul_le_mul_right (2^k) (show 2 ≤ k by omega)]

/-- Lower bound on four times the totient. The error from all primes
combined costs strictly less than one unit. -/
theorem lower_round (m k S F : ℕ) (hS : S ≤ 4*(m+1)^k)
    (hsmall : k*(m+1) < 3^k)
    (h : 3^k * m^(k+1) ≤ 3^k * (S*F) + k * m^(k+1)) :
    m+1 ≤ 4*F + k + 1 := by
  have h0 := Nat.mul_le_mul_left (3^k) (adjacent m k).1
  have h1 := Nat.mul_le_mul_left (3^k*F) hS
  have h2 := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show m ≤ m+1 by omega) (k+1))
  rw [pow_succ (m+1) k] at h0 h2
  have hc : (3^k*(m+1)) * (m+1)^k ≤
      (3^k*(4*F+k+1) + k*(m+1)) * (m+1)^k := by
    nlinarith only [h0,h1,h2,h]
  have hl := le_of_mul_le_mul_right hc (show 0 < (m+1)^k by positivity)
  by_contra! bad
  have hb := Nat.mul_le_mul_left (3^k) (show 4*F+k+1+1 ≤ m+1 by omega)
  rw [Nat.mul_add _ _ 1, mul_one] at hb
  omega

/-- Polynomial separation after clearing the two large powers. -/
theorem strict_gap (m k D : ℕ) (hk : 8 ≤ k) (hg : 4*k^2 ≤ m+1)
    (h : (4*m+1)*D*(m+k) ≤ 4*(m+1)*m^2) : D+k < m+1 := by
  by_contra! hbad
  have hs := Nat.mul_le_mul_right ((4*m+1)*(m+k)) hbad
  have ht := Nat.mul_le_mul_right (m+1) hg
  nlinarith only [h,hs,ht, Nat.mul_le_mul_left (m+1) (show 1 ≤ 4*k by omega),
    show k < k*k by nlinarith]

theorem upper_round (m k S F Q : ℕ) (hk : 8 ≤ k) (hg : 4*k^2 ≤ m+1)
    (hQ : (m+1)^k = (m+1)*Q) (hpos : 0 < Q)
    (hS : (4*m+1)*Q ≤ S) (h : S*F ≤ m^(k+1)) :
    4*F + k < m+1 := by
  apply strict_gap m k _ hk hg
  apply le_of_mul_le_mul_right _ hpos
  have aux := Nat.mul_le_mul_right m (adjacent m k).2
  rw [hQ] at aux
  calc
    _ = (4*m+1)*Q * F * (4*(m+k)) := by ring
    _ ≤ S * F * (4*(m+k)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ m^(k+1) * (4*(m+k)) := Nat.mul_le_mul_right _ h
    _ = 4 * (m^k * (m+k)*m) := by rw [pow_succ]; ring
    _ ≤ _ := by nlinarith only [aux]

/-- The two estimates locate 4 φ(2^k−1) between consecutive even
integers. Only the two-sided size bounds on the putative sum are used. -/
theorem impossible_interval (m k Q : ℕ) (hk : 8 ≤ k) (he : Even k)
    (hm : m+1 = 2^k) (hq : (m+1)^k = (m+1)*Q) (hp : 0 < Q)
    (lo : (4*m+1)*Q ≤ σ 1 (m^k)) (hi : σ 1 (m^k) ≤ 4*(m+1)^k) : False := by
  have ht : 2 ∣ (2:ℕ)^k := dvd_pow_self _ (by omega)
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨b,hb,hu,hl⟩ := product_estimate k m ho
  have hb' : b ≤ k := by
    by_contra! h
    have : (2:ℕ)^k < 2^b := (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)) h
    omega
  obtain ⟨hg,hs⟩ := growth k hk
  rw [← hm] at hs hg
  have upper := upper_round m k _ _ Q hk hg hq hp lo hu
  have lower := lower_round m k _ _ hi hs
    (hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (m^(k+1)) hb') _))
  obtain ⟨j,hj⟩ := he
  omega

theorem large (a : ℕ) (ha : Odd a) (ha7 : 7 ≤ a)
    (hid : σ 1 ((2^(a+1)-1)^(a+1)) = (2^(a+2)-1)*(2^(a*(a+1)+1)-1)) : False := by
  let k := a+1
  let m := 2^k-1
  let Q := (2^k)^a
  have hk : 8 ≤ k := by omega
  have hm : m+1 = 2^k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hq : (m+1)^k = (m+1)*Q := by rw [hm]; exact pow_succ' _ a
  have hp : 0 < Q := by unfold Q; positivity
  have hbig : 2*(m+1) ≤ Q := by
    rw [hm]
    calc
      _ ≤ 2^k * 2^k := Nat.mul_le_mul_right _ (by
        simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ k by omega))
      _ = (2^k)^2 := (sq _).symm
      _ ≤ Q := Nat.pow_le_pow_right (by positivity) (show 2 ≤ a by omega)
  have hright : σ 1 (m^k) = (2*m+1)*(2*Q-1) := by
    change σ 1 ((2^(a+1)-1)^(a+1)) = _
    rw [hid, show a+2 = k+1 by rfl, show a*(a+1)+1 = k*a+1 by
      unfold k; rw [Nat.mul_comm a], pow_succ' 2 k, pow_succ' 2 (k*a), pow_mul]
    change (2*2^k-1)*(2*Q-1) = _
    rw [show 2*2^k-1 = 2*m+1 by omega]
  apply impossible_interval m k Q hk ha.add_one hm hq hp
  · rw [hright, Nat.mul_sub (2*m+1) (2*Q) 1, mul_one, Nat.le_sub_iff_add_le (by
      have : 1 ≤ 2*Q := by omega
      simpa using Nat.mul_le_mul_left (2*m+1) this)]
    nlinarith only [hbig]
  · rw [hright, hq]
    exact (Nat.mul_le_mul (show 2*m+1 ≤ 2*(m+1) by omega)
      (Nat.sub_le (2*Q) 1)).trans_eq (by ring)

theorem sum_pair {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q) :
    (∑ a ∈ Finset.range (i+1), p^a) * (∑ b ∈ Finset.range (j+1), q^b) =
      σ 1 (p^i * q^j) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow i j),
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]

theorem all_odd (a : ℕ) (ha : Odd a)
    (hid : σ 1 ((2^(a+1)-1)^(a+1)) = (2^(a+2)-1)*(2^(a*(a+1)+1)-1)) : False := by
  by_cases h : 7 ≤ a
  · exact large a ha h hid
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hc : a = 1 ∨ a = 3 ∨ a = 5 := by obtain ⟨j,hj⟩ := ha; omega
  rcases hc with rfl|rfl|rfl
  · change σ 1 (3^2) = 7*7 at hid
    rw [sigma_one_apply_prime_pow h3] at hid
    revert hid
    decide
  · rw [show (2^(3+1)-1 : ℕ)^(3+1) = 3^4*5^4 by norm_num] at hid
    have bad := (sum_pair (i := 4) (j := 4) h3 h5 (by decide)).trans hid
    norm_num [Finset.sum_range_succ] at bad
  · rw [show (2^(5+1)-1 : ℕ)^(5+1) = 3^12*7^6 by norm_num] at hid
    have bad := (sum_pair (i := 12) (j := 6) h3 h7 (by decide)).trans hid
    norm_num [Finset.sum_range_succ] at bad

end PurePower1402023

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1.H1 :=
  PurePower1402023.all_odd
