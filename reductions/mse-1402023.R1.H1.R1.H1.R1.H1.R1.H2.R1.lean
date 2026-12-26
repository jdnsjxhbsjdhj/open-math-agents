import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Restricting the odd square in the divisor-product identity

Write n = 2^a r² with a and r odd, r > 1 and k = τ(n). We show that
the least prime p of r satisfies p ≥ 5 and a < p. If 2^(a+1) ≥ p²+p+1
then k < 2p. This leaves one odd prime or several, each with an
explicit restriction on the first prime power.

For every d dividing n with gcd(d,n/d) = 1, the proposed identity
implies 13 σ(d)^k φ(d) < 18 (2d)^k d. Indeed 3 divides σ(n), so the
three largest terms obtained by dividing σ(n)^k by 1, 3 and 9 give
the factor 13/9. Submultiplicativity cancels the complementary factor.
Apply the bound to d = 2^a p^(2e), where e is the exponent of p in r.
For p = 3 the resulting cutoffs leave only 18 and 162, checked directly.

Source: https://math.stackexchange.com/questions/1402023
Parent reduction: @bigdegenenergy, PR #349359.
-/

-- Credit: @winsid96

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- The local calculation also appears in the pure-power proof, PR #361609.
-- Credit: @winsid96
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

/-- A bound uniform in the exponent. -/
theorem upper (n k : ℕ) (hn : 0 < n) :
    σ 1 (n^k)*n.totient ≤ n^(k+1) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p e hp he =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    exact (Nat.le_add_right _ _).trans_eq (local_identity hp j k)
  | coprime a b ha hb hab iha ihb =>
    rw [mul_pow a b k, isMultiplicative_sigma.map_mul_of_coprime (hab.pow k k),
      Nat.totient_mul hab, mul_mul_mul_comm (σ 1 (a^k)) (σ 1 (b^k)), mul_pow a b (k+1)]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

theorem local_lower {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (p-1)*(p+1)*(p^(j+1))^2 ≤ p^2*(σ 1 (p^(j+1))*(p^(j+1)).totient) := by
  have h := local_identity hp j 1
  rw [pow_one, show (1:ℕ)+1=2 by rfl] at h
  have hle : p^2*p^j ≤ (p^(j+1))^2 := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hp' : (p-1)*(p+1)+1 = p^2 := by
    have := hp.one_lt
    obtain ⟨v,hv⟩ : ∃ v, p = v+1 := ⟨p-1,by omega⟩
    rw [hv,Nat.add_sub_cancel]
    ring
  have he := congrArg (fun b => p^2*b) h
  have he' := congrArg (fun b => b*(p^(j+1))^2) hp'
  nlinarith only [hle, he, he']

/-- Removing the smallest prime power raises the minimum possible
prime by at least one. This makes the local lower bounds telescope. -/
theorem lower (n : ℕ) (hn : 0 < n) (s : ℕ) (hs : 2 ≤ s)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ n → s ≤ p) :
    (s-1)*n^2 ≤ s*(σ 1 n*n.totient) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n; simp
    let p := n.minFac
    let e := n.factorization p
    let P := p^e
    let m := n/P
    have hp : p.Prime := Nat.minFac_prime hn1
    have sp : s ≤ p := hmin p hp (Nat.minFac_dvd n)
    have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)
    have hc : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
    have hd : P ∣ n := Nat.ordProj_dvd n p
    have hnm : P*m = n := Nat.mul_div_cancel' hd
    have hm : m < n := Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt he.ne')
    have hmn : m ∣ n := ⟨P, by rw [mul_comm,hnm]⟩
    have hpos : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
    have hnext (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : p+1 ≤ q := by
      have ge : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqm.trans hmn)
      have ne : p ≠ q := by
        intro hq'
        exact (hp.coprime_iff_not_dvd.mp hc) (by rw [hq']; exact hqm)
      omega
    have hb := ih m hm hpos (p+1) (by omega) hnext
    rw [Nat.add_sub_cancel] at hb
    have ha : (p-1)*(p+1)*P^2 ≤ p^2*(σ 1 P*P.totient) := by
      obtain ⟨j,hj⟩ : ∃ j, e = j+1 := ⟨e-1,by omega⟩
      unfold P
      rw [hj]
      exact local_lower hp j
    have step : (p-1)*n^2 ≤ p*(σ 1 n*n.totient) := by
      have cp : P.Coprime m := hc.pow_left e
      rw [← hnm, isMultiplicative_sigma.map_mul_of_coprime cp, Nat.totient_mul cp]
      apply le_of_mul_le_mul_right _ (show 0 < p*(p+1) from Nat.mul_pos hp.pos (Nat.succ_pos _))
      calc
        _ = ((p-1)*(p+1)*P^2) * (p*m^2) := by ring
        _ ≤ (p^2*(σ 1 P*P.totient))*((p+1)*(σ 1 m*m.totient)) := Nat.mul_le_mul ha hb
        _ = _ := by ring
    have cmp : (s-1)*p ≤ s*(p-1) := by
      have sp1 : s-1+1=s := by omega
      have pp1 : p-1+1=p := by omega
      nlinarith
    apply le_of_mul_le_mul_right _ hp.pos
    calc
      _ = (s-1)*p*n^2 := by ring
      _ ≤ s*(p-1)*n^2 := Nat.mul_le_mul_right _ cmp
      _ = s*((p-1)*n^2) := by ring
      _ ≤ s*(p*(σ 1 n*n.totient)) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

theorem self_le_sum (n : ℕ) (hn : 0 < n) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

/-- Replacing a number by a power grows its divisor sum by at most
twice the increase in the number itself. -/
theorem power_sum (n j : ℕ) (hn : 0 < n) :
    σ 1 (n^(j+1)) ≤ 2*σ 1 n*n^j := by
  have hl := lower n hn 2 le_rfl (fun _ hp _ => hp.two_le)
  norm_num at hl
  have hu := upper n (j+1) hn
  apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  calc
    _ ≤ σ 1 (n^(j+1))*(2*(σ 1 n*n.totient)) := Nat.mul_le_mul_left _ hl
    _ = 2*σ 1 n*(σ 1 (n^(j+1))*n.totient) := by ring
    _ ≤ 2*σ 1 n*n^(j+1+1) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

/-- An integer form of (σ(n)/(2n))^(k-1) < 8. -/
theorem ratio (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hi : σ 1 ((σ 1 n)^k) = (2^(k+1)-1)*σ 1 (n^k)) :
    (σ 1 n)^(k-1) < 8*(2*n)^(k-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one]
  have hb := hn.trans_le (self_le_sum n hn)
  apply lt_of_mul_lt_mul_right _ hb.le
  calc
    _ = (σ 1 n)^(j+1) := (pow_succ _ _).symm
    _ ≤ σ 1 ((σ 1 n)^(j+1)) := self_le_sum _ (by positivity)
    _ = _ := hi
    _ ≤ (2^(j+1+1)-1)*(2*σ 1 n*n^j) := Nat.mul_le_mul_left _ (power_sum n j hn)
    _ < 2^(j+1+1)*(2*σ 1 n*n^j) := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Three explicit divisors from a square factor. -/
theorem triple {p v : ℕ} (hp : 1 < p) (hv : 0 < v) :
    (p^2+p+1)*v ≤ σ 1 (p^2*v) ∧ 3 ≤ σ 0 (p^2*v) := by
  have h1 : v < p*v := by simpa using Nat.mul_lt_mul_of_pos_right hp hv
  have h2 : p*v < p^2*v := Nat.mul_lt_mul_of_pos_right
    (by rw [pow_two]; exact (by simpa using Nat.mul_lt_mul_of_pos_left hp (by omega : 0 < p))) hv
  have hn := (hv.trans h1).trans h2
  let S : Finset ℕ := {v,p*v,p^2*v}
  have hs : S ⊆ (p^2*v).divisors := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_,hn.ne'⟩
    rcases hd with rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_refl _)
    · exact dvd_refl _
  have hab : v ∉ ({p*v,p^2*v} : Finset ℕ) := by simp [h1.ne,(h1.trans h2).ne]
  have hbc : p*v ∉ ({p^2*v} : Finset ℕ) := by simp [h2.ne]
  rw [sigma_one_apply, sigma_zero_apply]
  constructor
  · calc
      _ = ∑ d ∈ S, d := by
        unfold S
        rw [Finset.sum_insert hab, Finset.sum_insert hbc,
          Finset.sum_singleton]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  · have hc : S.card = 3 := by
      unfold S
      rw [Finset.card_insert_of_notMem hab, Finset.card_insert_of_notMem hbc, Finset.card_singleton]
    exact hc.symm.le.trans (Finset.card_le_card hs)

theorem square_bound {r p : ℕ} (hr : 0 < r) (hp : 1 < p) (hd : p ∣ r) :
    (p^2+p+1)*r^2 ≤ p^2*σ 1 (r^2) ∧ 3 ≤ σ 0 (r^2) := by
  obtain ⟨v,hv⟩ := pow_dvd_pow_of_dvd hd 2
  have hv' : 0 < v := Nat.pos_of_dvd_of_pos (show v ∣ r^2 by rw [hv]; exact dvd_mul_left _ _)
    (by positivity)
  rw [hv]
  have h := triple hp hv'
  exact ⟨by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h.1,h.2⟩

open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6efaab7308eb783c7e1c2c4fdbc48da75b90eea/proofs/oeis-a378738.lean#L345-L351 (via LTS Wiki)
theorem sigma_mul_le (m n : ℕ) :
    ArithmeticFunction.sigma 1 (m * n)
      ≤ ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n := by
  simp only [ArithmeticFunction.sigma_one_apply]
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_image_le_of_nonneg (f := fun u => u) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (fun _ _ => Nat.zero_le _)
theorem sigma_pow_le (n k : ℕ) : σ 1 (n^k) ≤ (σ 1 n)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (sigma_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem by_three (b k : ℕ) (hb : 0 < b) (hk : 2 ≤ k) (hd : 3 ∣ b) :
    13*b^k ≤ 9*σ 1 (b^k) := by
  have hd' : 3^2 ∣ b^k := (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow b hk)
  obtain ⟨v,hv⟩ := hd'
  have hv' : 0 < v := Nat.pos_of_dvd_of_pos (show v ∣ b^k by rw [hv]; exact dvd_mul_left _ _)
    (by positivity)
  rw [hv, mul_left_comm]
  exact Nat.mul_le_mul_left _ (triple (show 1 < 3 by decide) hv').1

/-- Every unitary divisor d passes this test independently of its complement. -/
theorem unitary_bound {d m k : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hc : d.Coprime m) (hk : 2 ≤ k) (h3 : 3 ∣ σ 1 (d*m))
    (hi : σ 1 ((σ 1 (d*m))^k) = (2^(k+1)-1)*σ 1 ((d*m)^k)) :
    13*(σ 1 d)^k*d.totient < 18*(2*d)^k*d := by
  have ht := hm.trans_le (self_le_sum _ hm)
  have hb := (Nat.mul_pos hd hm).trans_le (self_le_sum _ (Nat.mul_pos hd hm))
  have hl := by_three _ k hb hk h3
  rw [hi, isMultiplicative_sigma.map_mul_of_coprime hc, mul_pow, mul_pow,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow k k)] at hl
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((σ 1 m)^k))
  calc
    _ = 13*((σ 1 d)^k*(σ 1 m)^k)*d.totient := by ring
    _ ≤ 9*((2^(k+1)-1)*(σ 1 (d^k)*σ 1 (m^k)))*d.totient := Nat.mul_le_mul_right _ hl
    _ = 9*(2^(k+1)-1)*((σ 1 (d^k)*d.totient)*σ 1 (m^k)) := by ring
    _ ≤ 9*(2^(k+1)-1)*(d^(k+1)*(σ 1 m)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (upper _ _ hd) (sigma_pow_le _ _))
    _ < 9*2^(k+1)*(d^(k+1)*(σ 1 m)^k) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by decide)) (by decide)
    _ = _ := by rw [mul_pow]; ring

/-- Compare powers of ratios by cross multiplication. -/
theorem compare_ratio {x y s t i k l r : ℕ}
    (hs : 0 < s) (hst : s ≤ t) (hxy : t*y ≤ s*x)
    (hl : r*s^i ≤ l*t^i) (hk : i ≤ k) : r*y^k ≤ l*x^k := by
  have h : r*s^k ≤ l*t^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hl (Nat.pow_le_pow_left hst j)
  apply le_of_mul_le_mul_right _ (show 0 < s^k by positivity)
  calc
    _ = r*s^k*y^k := by ring
    _ ≤ l*t^k*y^k := Nat.mul_le_mul_right _ h
    _ = l*(t*y)^k := by rw [mul_pow]; ring
    _ ≤ l*(s*x)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy k)
    _ = _ := by rw [mul_pow]; ring

-- The induction is the lower estimate in PR #361609.
theorem bernoulli (p k : ℕ) : p^k*(p+k) ≤ (p+1)^k*p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (p+1) ih
    rw [pow_succ p k, pow_succ (p+1) k]
    nlinarith only [h, Nat.zero_le (k*p^k)]

theorem dyadic (p : ℕ) (hp : 3 ≤ p) : p^2+p+1 ≤ 2^(p+1) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 (p+1)]
    nlinarith

theorem threshold {p a e k : ℕ} (hp : 3 ≤ p) (he : 0 < e)
    (h : 13*(p-1)*((2^(a+1)-1)*σ 1 ((p^e)^2))^k < 36*p*(2^(a+1)*(p^e)^2)^k)
    (hB : p^2+p+1 ≤ 2^(a+1)) :
    k < 3*p ∧ (5 ≤ p → k < 2*p) := by
  have pp : 0 < p := by omega
  have h0 := (square_bound (show 0 < p^e by positivity)
    (show 1 < p by omega) (dvd_pow_self p he.ne')).1
  have h1 : (p+1)*2^(a+1)*p ≤ (2^(a+1)-1)*(p^2+p+1) := by
    have hb : 2^(a+1)-1+1=2^(a+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    have hh := congrArg (fun t => t*(p^2+p+1)) hb
    nlinarith only [hh,hB]
  have h2 : (p+1)*(2^(a+1)*(p^e)^2) ≤ p*((2^(a+1)-1)*σ 1 ((p^e)^2)) := by
    apply le_of_mul_le_mul_right _ pp
    calc
      _ = (p+1)*2^(a+1)*p*(p^e)^2 := by ring
      _ ≤ (2^(a+1)-1)*(p^2+p+1)*(p^e)^2 := Nat.mul_le_mul_right _ h1
      _ = (2^(a+1)-1)*((p^2+p+1)*(p^e)^2) := by ring
      _ ≤ (2^(a+1)-1)*(p^2*σ 1 ((p^e)^2)) := Nat.mul_le_mul_left _ h0
      _ = _ := by ring
  have b : 2*p^p ≤ (p+1)^p := by
    apply le_of_mul_le_mul_right _ pp
    nlinarith only [bernoulli p p]
  have bound (j : ℕ) (hj : 36*p ≤ 13*(p-1)*2^j) : k < j*p := by
    by_contra! hk
    apply h.not_ge
    apply compare_ratio pp (Nat.le_succ p) h2 _ hk
    rw [mul_comm j p, pow_mul, pow_mul]
    calc
      _ ≤ 13*(p-1)*2^j*(p^p)^j := Nat.mul_le_mul_right _ hj
      _ = 13*(p-1)*(2*p^p)^j := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b j)
  exact ⟨bound 3 (by norm_num; omega), fun hp' => bound 2 (by norm_num; omega)⟩

-- From the parent reduction, by @bigdegenenergy.
theorem sigma_two_pow (b : ℕ) : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (b + 1)
  simp only [Nat.reduceAdd, mul_one] at h
  omega


theorem third (a : ℕ) (ha : Odd a) : 3 ∣ 2^(a+1)-1 := by
  obtain ⟨i,rfl⟩ := ha
  rw [show 2*i+1+1=2*(i+1) by ring, pow_mul]
  have h := geom_sum_mul_of_one_le (show 1 ≤ (2:ℕ)^2 by decide) (i+1)
  rw [← h]
  exact dvd_mul_left _ _

theorem prime_power_phi {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p*(p^e).totient = (p-1)*p^e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  ring

/-- Apply the unitary bound to just two prime powers. -/
theorem pair_bound {a p e m k : ℕ} (ha : Odd a) (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 0 < e) (hm : 0 < m) (ho : Odd m) (hc : p.Coprime m) (hk : 2 ≤ k)
    (hi : σ 1 ((σ 1 (2^a*(p^e*m)^2))^k) = (2^(k+1)-1)*σ 1 ((2^a*(p^e*m)^2)^k)) :
    13*(p-1)*((2^(a+1)-1)*σ 1 ((p^e)^2))^k < 36*p*(2^(a+1)*(p^e)^2)^k := by
  have ha0 : 0 < a := by obtain ⟨i,rfl⟩ := ha; omega
  have hp0 := hp.pos
  have c2 := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have c := (c2.pow_right e).pow a 2
  let d := 2^a*(p^e)^2
  have hd : 0 < d := by unfold d; positivity
  have cm : d.Coprime (m^2) :=
    ((Nat.coprime_two_left.mpr ho).pow a 2).mul_left ((hc.pow_left e).pow 2 2)
  have sd : σ 1 d = (2^(a+1)-1)*σ 1 ((p^e)^2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c, sigma_two_pow]
  have h3 : 3 ∣ σ 1 (d*m^2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cm, sd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (third a ha) _) _
  rw [mul_pow (p^e), ← mul_assoc] at hi
  have h := unitary_bound hd (show 0 < m^2 by positivity) cm hk h3 hi
  have phi : 2*p*d.totient = (p-1)*d := by
    unfold d
    rw [Nat.totient_mul c, mul_mul_mul_comm, prime_power_phi Nat.prime_two ha0,
      ← pow_mul, prime_power_phi hp (Nat.mul_pos he (by decide))]
    ring
  rw [sd] at h
  have heq : 2^(a+1)*(p^e)^2 = 2*d := by unfold d; ring
  rw [heq]
  apply lt_of_mul_lt_mul_right _ hd.le
  calc
    _ = 13*((2^(a+1)-1)*σ 1 ((p^e)^2))^k*((p-1)*d) := by ring
    _ = 13*((2^(a+1)-1)*σ 1 ((p^e)^2))^k*d.totient*(2*p) := by rw [← phi]; ring
    _ < 18*(2*d)^k*d*(2*p) := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring

/-- The first odd prime admits much sharper numerical cutoffs.
The ratio is at least 13/12, and at least 121/108 once e ≥ 2. -/
theorem three_cut {e k : ℕ} (he : 0 < e)
    (h : 13*(3-1)*((2^(1+1)-1)*σ 1 (((3:ℕ)^e)^2))^k < 36*3*(2^(1+1)*(3^e)^2)^k) :
    k < 18 ∧ (2 ≤ e → k < 14) := by
  have hx : 13*(2^(1+1)*(3^e)^2) ≤ 12*((2^(1+1)-1)*σ 1 (((3:ℕ)^e)^2)) := by
    have l := (square_bound (show 0 < (3:ℕ)^e by positivity)
      (show 1 < 3 by decide) (dvd_pow_self 3 he.ne')).1
    norm_num at l ⊢
    omega
  constructor
  · by_contra! hk
    exact h.not_ge (compare_ratio (by decide : 0 < 12) (by decide) hx (by decide) hk)
  intro he'
  have hx' : 121*(2^(1+1)*(3^e)^2) ≤ 108*((2^(1+1)-1)*σ 1 (((3:ℕ)^e)^2)) := by
    rw [← pow_mul, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    have h1 : 81 ≤ (3:ℕ)^(e*2) :=
      Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 4 ≤ e*2 by omega)
    have l := geom_sum_mul_of_one_le (show 1 ≤ (3:ℕ) by decide) (e*2+1)
    rw [pow_succ] at l
    norm_num at l ⊢
    omega
  by_contra! hk
  exact h.not_ge (compare_ratio (by decide : 0 < 108) (by decide) hx' (by decide) hk)

theorem count_square {p e m a : ℕ} (hp : p.Prime) (hc : p.Coprime m) :
    (a+1)*σ 0 ((p^e*m)^2) = (a+1)*(2*e+1)*σ 0 (m^2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left e).pow 2 2),
    ← pow_mul, sigma_zero_apply_prime_pow hp]
  ring

theorem three_reduce {a e m k : ℕ} (ha : Odd a) (he : 0 < e) (hm : 0 < m)
    (hk : k = (a+1)*(2*e+1)*σ 0 (m^2)) (hk' : 3*(a+1) ≤ k)
    (h : 13*(3-1)*((2^(a+1)-1)*σ 1 (((3:ℕ)^e)^2))^k < 36*3*(2^(a+1)*(3^e)^2)^k) :
    a = 1 ∧ m = 1 ∧ (e = 1 ∨ e = 2) := by
  have ha' : a = 1 := by
    by_contra hn
    have ha3 : 3 ≤ a := by obtain ⟨j,rfl⟩ := ha; omega
    have hb := (dyadic 3 le_rfl).trans (Nat.pow_le_pow_right
      (show 0 < (2:ℕ) by decide) (Nat.add_le_add_right ha3 1))
    have := (threshold (by decide : 3 ≤ 3) he h hb).1
    omega
  subst a
  have hz := three_cut he h
  have hm' : m = 1 := by
    by_contra hn
    have hc := (square_bound hm (show 1 < m by omega) (dvd_refl m)).2
    have lo := Nat.mul_le_mul (show 6 ≤ (1+1)*(2*e+1) by omega) hc
    omega
  subst m
  have ho : σ 0 ((1:ℕ)^2) = 1 := by simp
  rw [ho] at hk
  refine ⟨rfl,rfl,?_⟩
  by_cases hl : 2 ≤ e
  · have := hz.2 hl
    omega
  · omega

theorem prime_sum {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p^j) = (p^(j+1)-1)/(p-1) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Nat.eq_div_of_mul_eq_left (Nat.sub_pos_of_lt hp.one_lt).ne'
    (geom_sum_mul_of_one_le hp.one_lt.le (j+1))

theorem two_sums {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (i j k : ℕ) : σ 1 ((p^i*q^j)^k) =
    ((p^(i*k+1)-1)/(p-1))*((q^(j*k+1)-1)/(q-1)) := by
  rw [mul_pow, ← pow_mul, ← pow_mul,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _), prime_sum hp, prime_sum hq]

/-- The residual inputs n=18 and n=162 have divisor sums 39 and 363. -/
theorem small (e k : ℕ) (he : e = 1 ∨ e = 2) (hk : k = (1+1)*(2*e+1)*σ 0 ((1:ℕ)^2)) :
    σ 1 ((σ 1 (2^1*(3^e*1)^2))^k) ≠ (2^(k+1)-1)*σ 1 ((2^1*(3^e*1)^2)^k) := by
  have hp : Nat.Prime 3 := by decide
  have hc : Nat.Coprime 2 3 := by decide
  have ho : σ 0 ((1:ℕ)^2) = 1 := by simp
  rw [ho] at hk
  subst k
  rw [mul_one, ← pow_mul, two_sums Nat.prime_two hp hc,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _), prime_sum Nat.prime_two, prime_sum hp]
  rcases he with rfl|rfl
  · rw [show (2^(1+1)-1)/(2-1)*((3^(1*2+1)-1)/(3-1)) = 3^1*13^1 by decide]
    rw [two_sums hp (by decide : Nat.Prime 13) (by decide)]
    decide
  · rw [show (2^(1+1)-1)/(2-1)*((3^(2*2+1)-1)/(3-1)) = 3^1*11^2 by decide]
    rw [two_sums hp (by decide : Nat.Prime 11) (by decide)]
    decide

/-- Exactly one odd prime. The divisor count has no unknown factors. -/
def H1 : Prop :=
  ∀ a p e k : ℕ, Odd a → p.Prime → 5 ≤ p → 0 < e → a < p →
    k = (a+1)*(2*e+1) → (p^2+p+1 ≤ 2^(a+1) → k < 2*p) →
    13*(p-1)*((2^(a+1)-1)*σ 1 ((p^e)^2))^k < 36*p*(2^(a+1)*(p^e)^2)^k →
    σ 1 ((σ 1 (2^a*(p^e)^2))^k) = (2^(k+1)-1)*σ 1 ((2^a*(p^e)^2)^k) →
    False

/-- More than one odd prime. Every prime factor of m exceeds p.
The bound involving just p is independent of the other primes in m. -/
def H2 : Prop :=
  ∀ a p e m k : ℕ, Odd a → p.Prime → 5 ≤ p → 0 < e → a < p →
    Odd m → 1 < m → (∀ q : ℕ, q.Prime → q ∣ m → p < q) →
    k = (a+1)*(2*e+1)*σ 0 (m^2) → (p^2+p+1 ≤ 2^(a+1) → k < 2*p) →
    13*(p-1)*((2^(a+1)-1)*σ 1 ((p^e)^2))^k < 36*p*(2^(a+1)*(p^e)^2)^k →
    (σ 1 (2^a*(p^e*m)^2))^(k-1) < 8*(2*(2^a*(p^e*m)^2))^(k-1) →
    σ 1 ((σ 1 (2^a*(p^e*m)^2))^k) = (2^(k+1)-1)*σ 1 ((2^a*(p^e*m)^2)^k) →
    False

theorem least_odd {a p e m k : ℕ} (ha : Odd a) (hp : p.Prime)
    (hp3 : 3 ≤ p) (he : 0 < e) (hm : 0 < m) (ho : Odd m) (hc : p.Coprime m)
    (hk : k = (a+1)*(2*e+1)*σ 0 (m^2)) (hk' : 3*(a+1) ≤ k)
    (hi : σ 1 ((σ 1 (2^a*(p^e*m)^2))^k) = (2^(k+1)-1)*σ 1 ((2^a*(p^e*m)^2)^k)) :
    5 ≤ p ∧ a < p ∧ (p^2+p+1 ≤ 2^(a+1) → k < 2*p) ∧
    13*(p-1)*((2^(a+1)-1)*σ 1 ((p^e)^2))^k < 36*p*(2^(a+1)*(p^e)^2)^k := by
  have h := pair_bound ha hp hp3 he hm ho hc (by omega : 2 ≤ k) hi
  have hp5 : 5 ≤ p := by
    by_contra hn
    have hp4 : p ≠ 4 := by intro h4; rw [h4] at hp; exact (by decide : ¬Nat.Prime 4) hp
    obtain rfl : p = 3 := by omega
    obtain ⟨rfl,rfl,he'⟩ := three_reduce ha he hm hk hk' h
    exact small e k he' hk hi
  have ht (hb : p^2+p+1 ≤ 2^(a+1)) := (threshold hp3 he h hb).2 hp5
  refine ⟨hp5, ?_, ht, h⟩
  by_contra! hap
  have hb := (dyadic p hp3).trans (Nat.pow_le_pow_right
    (show 0 < (2:ℕ) by decide) (Nat.add_le_add_right hap 1))
  have := ht hb
  omega

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 a r ha hr hr1 hid
  have hr0 : 0 < r := by omega
  let k := (a+1)*σ 0 (r^2)
  have hk' : 3*(a+1) ≤ k := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (square_bound hr0 hr1 (dvd_refl r)).2
  have hi : σ 1 ((σ 1 (2^a*r^2))^k) = (2^(k+1)-1)*σ 1 ((2^a*r^2)^k) := by
    have c := Nat.coprime_two_left.mpr hr
    rw [isMultiplicative_sigma.map_mul_of_coprime (c.pow a 2), sigma_two_pow,
      mul_pow (2^a) (r^2), ← pow_mul, ← pow_mul,
      isMultiplicative_sigma.map_mul_of_coprime (c.pow (a*k) (2*k)), sigma_two_pow]
    exact hid
  let p := r.minFac
  let e := r.factorization p
  let m := r/(p^e)
  have hp : p.Prime := Nat.minFac_prime hr1.ne'
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hne : p ≠ 2 := by
      intro heq
      have hd : 2 ∣ r := heq ▸ (show p ∣ r from Nat.minFac_dvd r)
      exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hr)) hd
    omega
  have he : 0 < e := hp.factorization_pos_of_dvd hr0.ne' (Nat.minFac_dvd r)
  have hc : p.Coprime m := Nat.coprime_ordCompl hp hr0.ne'
  have hrm : p^e*m = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
  have hd : m ∣ r := ⟨p^e, by rw [mul_comm,hrm]⟩
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hd hr0
  have ho := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr hr).of_dvd_right hd)
  have hk : k = (a+1)*(2*e+1)*σ 0 (m^2) := by
    exact (congrArg (fun u => (a+1)*σ 0 (u^2)) hrm.symm).trans (count_square hp hc)
  have hi' : σ 1 ((σ 1 (2^a*(p^e*m)^2))^k) = (2^(k+1)-1)*σ 1 ((2^a*(p^e*m)^2)^k) := by
    rw [hrm]
    exact hi
  obtain ⟨hp5,hap,ht,h⟩ := least_odd ha hp hp3 he hm ho hc hk hk' hi'
  by_cases hm1 : m = 1
  · rw [hm1, one_pow, isMultiplicative_sigma.map_one, mul_one] at hk
    rw [hm1, mul_one] at hi'
    exact h1 a p e k ha hp hp5 he hap hk ht h hi'
  have hq (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : p < q := by
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqm.trans hd)
    exact lt_of_le_of_ne hle (by
      intro heq
      exact (hp.coprime_iff_not_dvd.mp hc) (by rw [heq]; exact hqm))
  have pp := hp.pos
  exact h2 a p e m k ha hp hp5 he hap ho (by omega) hq hk ht h
    (ratio _ k (by positivity) (by omega) hi') hi'

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H2_R1
