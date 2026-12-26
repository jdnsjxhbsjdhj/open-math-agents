import OMAReductions.R_oeis_a391938_R1_H1_R1

-- Reduction oeis-a391938.R1.H1.R1.H2.R1 of step oeis-a391938.R1.H1.R1.H2
-- Credit: @erubboli

/-!
At a fixed point every common prime divisor of the multiplicities in
the input would have to lie below its least prime factor. It would then
occur twice in every term of the primorial logarithm, and hence divide
the input, a contradiction. Thus no proper power survives.

A composite argument m of the arithmetic derivative satisfies
4m ≤ D(m)^2. Combining this with primorial growth and the stronger
bound on even arguments rules out every product of two primes.
The remaining two equations evaluate D only at smaller arguments.
-/

namespace OMA.R_oeis_a391938_R1_H1_R1_H2_R1

open OMA.S_oeis_a391938 Nat Finset

/-- Odd input: remove the single factor two from the logarithm.
The exponent vector is primitive and all small primes impose congruences. -/
def H1 : Prop :=
  ∀ k b : ℕ, 1 < k → Odd k → NoPP k → ¬ k.Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ≠ p*q) →
    (∀ q : ℕ, q.Prime → ∃ p ∈ k.primeFactors, ¬ q ∣ k.factorization p) →
    (∀ q : ℕ, q.Prime → q < k.minFac → primorialLog k ≡ q*k [MOD q^2]) →
    1 < b → b < k → Odd b → primorialLog k = 2*b → k ≠ b + 2*arithDeriv b

/-- Even input 2u: remove the least prime of 1 + L(u).
The remaining cofactor b satisfies a quadratic identity. -/
def H2 : Prop :=
  ∀ u b : ℕ, 1 < u → Odd u → ¬ u.Prime → NoPP (2*u) →
    let m := 1 + primorialLog u
    u.minFac ≤ m.minFac → m.minFac ≤ b → b < 2*u →
    m = m.minFac*b → m ≤ u^2 → b*(2*u-b) ≠ m*arithDeriv b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/facbe56ae02ec930ed5d8d69bca31876a8567c16/reductions/oeis-a391938.R3.lean (via LTS Wiki)
-- Credit: @vavo (logarithm bound, product rule, primorial growth)
lemma digit_pos {x p : ℕ} (h : p ∈ x.primeFactors) : 0 < x.factorization p :=
  Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff,Nat.support_factorization])

lemma log_lb {k P : ℕ} (hit : P ∈ k.primeFactors) :
    primorial (P-1) ≤ primorialLog k := by
  have le := Nat.mul_le_mul_right (primorial (P-1)) (show 1 ≤ k.factorization P from digit_pos hit)
  rw [one_mul] at le
  exact le.trans (Finset.single_le_sum (f:=fun p => k.factorization p * primorial (p-1))
    (fun _ _ => Nat.zero_le _) hit)

-- Product rule adapted to this summand order from @KKKkr-coder, A392873 note #1155089.
theorem arithDeriv_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithDeriv (a * b) = arithDeriv a * b + a * arithDeriv b := by
  classical
  let P := a.primeFactors ∪ b.primeFactors
  have sum_on_union (n : ℕ) (h : n.primeFactors ⊆ P) :
      arithDeriv n = ∑ p ∈ P, n.factorization p * (n / p) := by
    unfold arithDeriv
    apply Finset.sum_subset h
    intro p _ hp
    rw [← Nat.support_factorization] at hp
    simp [Finsupp.notMem_support_iff.mp hp]
  rw [sum_on_union a Finset.subset_union_left, sum_on_union b Finset.subset_union_right]
  unfold arithDeriv
  rw [Nat.primeFactors_mul ha hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  change (∑ p ∈ P, (a * b).factorization p * (a * b / p)) =
    ∑ p ∈ P, (a.factorization p * (a / p) * b + a * (b.factorization p * (b / p)))
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.add_mul]
  congr 1
  · by_cases hd : p ∣ a
    · rw [Nat.mul_comm a b, Nat.mul_div_assoc b hd]
      ring
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · by_cases hd : p ∣ b
    · rw [Nat.mul_div_assoc a hd]
      ring
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

lemma prime_one {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

lemma prime_primorial (p : ℕ) (pp : p.Prime) :
    primorial p = p * primorial (p-1) := by
  have eq : primesLE p = insert p (primesLE (p-1)) := by
    ext q
    simp only [mem_primesLE,mem_insert]
    have := pp.pos
    constructor
    · rintro ⟨h,u⟩
      exact or_iff_not_imp_left.mpr (fun ne => ⟨by omega,u⟩)
    · rintro (rfl|⟨h,u⟩)
      · exact ⟨le_rfl,pp⟩
      · exact ⟨by omega,u⟩
  rw [primorial_eq_prod_primesLE,eq,prod_insert,← primorial_eq_prod_primesLE]
  simp only [mem_primesLE]
  have := pp.pos
  omega

lemma cubic (n : ℕ) (hn : 13 ≤ n) : 2*(n+1)^3 ≤ primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 26
    · interval_cases n <;> decide
    obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
    have h := ih (p-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hp.one_lt.le] at h
    have g := primorial_mono (show p ≤ n by omega)
    rw [prime_primorial p hp] at g
    calc
      _ ≤ 2*(2*p)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8*(2*p^3) := by ring
      _ ≤ p * primorial (p-1) := Nat.mul_le_mul (by omega) h
      _ ≤ _ := g

lemma deriv_pos {n : ℕ} (hn : 1 < n) : 0 < arithDeriv n := by
  obtain ⟨q,hq,b,he⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hb : b ≠ 0 := by rintro rfl; simp at he; omega
  rw [he, arithDeriv_mul hq.ne_zero hb, prime_one hq]
  omega

lemma deriv_bound {m : ℕ} (hm : 0 < m) (hn : ¬m.Prime) (h : 1 < m) :
    4*m ≤ (arithDeriv m)^2 := by
  let p := m.minFac
  let b := m / p
  have hp : p.Prime := Nat.minFac_prime h.ne'
  have hpb : p ≤ b := Nat.minFac_le_div hm hn
  have hb : 1 < b := hp.one_lt.trans_le hpb
  have he : p*b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hd : b+p ≤ arithDeriv m := by
    rw [← he, arithDeriv_mul hp.ne_zero (by omega), prime_one hp, one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right p (deriv_pos hb)) _
  have step : 4*m ≤ (b+p)^2 := by nlinarith [sq_nonneg ((b:ℤ)-p)]
  exact step.trans (Nat.pow_le_pow_left hd 2)

lemma factor_two {m : ℕ} (hm : 0 < m) (hd : 2 ∣ m) : m ≤ 2*arithDeriv m := by
  obtain ⟨b,rfl⟩ := hd
  rw [arithDeriv_mul (by decide) (by omega), prime_one Nat.prime_two]
  omega

lemma square_dvd_derivative {m q : ℕ} (hq : q.Prime) (hd : q^2 ∣ m) :
    q ∣ arithDeriv m := by
  obtain ⟨b,rfl⟩ := hd
  by_cases hb : b = 0
  · simp [hb, arithDeriv]
  rw [arithDeriv_mul (pow_ne_zero _ hq.ne_zero) hb, sq, arithDeriv_mul hq.ne_zero hq.ne_zero]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma primitive {k : ℕ} (hk : 1 < k) (hn : NoPP k) (he : arithDeriv (primorialLog k) = k)
    (q : ℕ) (hq : q.Prime) : ∃ p ∈ k.primeFactors, ¬ q ∣ k.factorization p := by
  by_contra! hc
  have smaller (p : ℕ) (hp : p ∈ k.primeFactors) : q < p := by
    have hd := Nat.le_of_dvd (digit_pos hp) (hc p hp)
    by_contra! h
    exact hn p (Nat.prime_of_mem_primeFactors hp)
      (Nat.pow_dvd_of_le_of_pow_dvd (h.trans hd) (Nat.ordProj_dvd _ _))
  have hs : q^2 ∣ primorialLog k := by
    apply Finset.dvd_sum
    intro p hp
    rw [sq]
    exact Nat.mul_dvd_mul (hc p hp) (hq.dvd_primorial_iff.mpr (by have := smaller p hp; omega))
  have hdiv := square_dvd_derivative hq hs
  rw [he] at hdiv
  exact (smaller q (Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩)).false

lemma log_small {k q : ℕ} (hq : q.Prime) (hlt : q < k.minFac) : q ∣ primorialLog k := by
  apply Finset.dvd_sum
  intro p hp
  have hle := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
    (Nat.dvd_of_mem_primeFactors hp)
  exact dvd_mul_of_dvd_right (hq.dvd_primorial_iff.mpr (by omega)) _

lemma congr_small {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hd : q ∣ m) :
    m ≡ q * arithDeriv m [MOD q^2] := by
  obtain ⟨b,rfl⟩ := hd
  have hb : b ≠ 0 := by rintro rfl; simp at hm
  rw [arithDeriv_mul hq.ne_zero hb, prime_one hq, one_mul, Nat.mul_add, ← Nat.mul_assoc, ← sq]
  simp [Nat.ModEq]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma small_pair : ∀ p < 14, ∀ q < 14, Nat.Prime p → Nat.Prime q →
    arithDeriv (primorialLog (p*q)) ≠ p*q := by decide +kernel

lemma no_pair_ordered {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
    (he : arithDeriv (primorialLog (p*q)) = p*q) : False := by
  by_cases small : p < 14
  · exact small_pair p small q (by omega) hp hq he
  let m := primorialLog (p*q)
  have hit : p ∈ (p*q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hbig : 2*p^3 ≤ m := by
    have h := cubic (p-1) (by omega)
    rw [Nat.sub_add_cancel hp.one_lt.le] at h
    exact h.trans (log_lb hit)
  have hp2 : 1 < p := hp.one_lt
  have hl : 2*p^2 < m := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp2 (by decide : 2 < 3)) (by decide : 0 < 2)) hbig
  have hm : 1 < m := by have := Nat.one_le_pow 2 p hp.pos; omega
  change arithDeriv m = p*q at he
  by_cases hd : 2 ∣ q
  · have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    have hn : ¬m.Prime := by
      intro h
      rw [prime_one h, ← hq2] at he
      omega
    have h := deriv_bound (by omega) hn hm
    rw [he, ← hq2] at h
    nlinarith
  · have hpodd : ¬2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    have h2 : 2 < (p*q).minFac := by
      have hpq : 1 < p*q := lt_of_lt_of_le hp2 (Nat.le_mul_of_pos_right p hq.pos)
      have hmin := Nat.minFac_prime hpq.ne'
      have hn : (p*q).minFac ≠ 2 := by
        intro h
        have hdiv := Nat.minFac_dvd (p*q)
        rw [h] at hdiv
        exact (Nat.prime_two.dvd_mul.mp hdiv).elim hpodd hd
      exact lt_of_le_of_ne hmin.two_le (Ne.symm hn)
    have h := factor_two (show 0 < m by omega) (log_small Nat.prime_two h2)
    rw [he] at h
    nlinarith [Nat.mul_le_mul_left p hle]

lemma log_twice (u : ℕ) (hu : 0 < u) (ho : Odd u) :
    primorialLog (2*u) = 1 + primorialLog u := by
  have hn : ¬ 2 ∣ u := by have := Nat.odd_iff.mp ho; omega
  have hnot : 2 ∉ u.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  unfold primorialLog
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hu.ne', Nat.prime_two.primeFactors,
    Finset.singleton_union, Finset.sum_insert hnot, Nat.factorization_mul (by decide) hu.ne']
  simp only [Finsupp.add_apply, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hn]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hne : p ≠ 2 := fun h => hnot (h ▸ hp)
  simp [Nat.prime_two.factorization, hne]

theorem main : H1 → H2 → OMA.R_oeis_a391938_R1_H1_R1.H2 := by
  intro oddCase evenCase k hk hnp ht
  obtain ⟨hn,hle⟩ := ht
  apply lt_of_le_of_ne hle
  intro fixed
  have he : arithDeriv (primorialLog k) = k := fixed.symm
  have hgt : 1 < k := by
    by_contra! h
    have : k = 1 := by omega
    rw [this] at he
    simp [primorialLog, arithDeriv] at he
  have hm : 1 < primorialLog k := by
    by_contra! h
    rcases (show primorialLog k = 0 ∨ primorialLog k = 1 by omega) with h0|h0 <;>
      rw [h0] at he <;> simp [arithDeriv] at he <;> omega
  have hc : ¬(primorialLog k).Prime := fun h => by rw [prime_one h] at he; omega
  have pair : ∀ p q : ℕ, p.Prime → q.Prime → k ≠ p*q := by
    intro p q hp hq h
    rw [h] at he
    rcases le_total q p with hle|hle
    · exact no_pair_ordered hp hq hle he
    rw [Nat.mul_comm p q] at he
    exact no_pair_ordered hq hp hle he
  rcases Nat.even_or_odd k with even | odd
  · obtain ⟨u,hu⟩ := even
    rw [← two_mul] at hu
    subst k
    have hgtu : 1 < u := by
      by_contra! h
      have : u = 1 := by omega
      exact hnp (by rw [this, mul_one]; decide)
    have hou : Odd u := by
      have := hn 2 Nat.prime_two
      rw [Nat.odd_iff]; omega
    have hnu : ¬ u.Prime := fun h => pair 2 u Nat.prime_two h rfl
    rw [log_twice u (by omega) hou] at hm hc he
    let m := 1 + primorialLog u
    let b := m / m.minFac
    have hm' : 1 < m := hm
    have hprime : m.minFac.Prime := Nat.minFac_prime hm'.ne'
    have hmin : u.minFac ≤ m.minFac := by
      by_contra! h
      have hd := log_small hprime h
      have hdiv := Nat.minFac_dvd m
      unfold m at hdiv
      have h1 : m.minFac ∣ 1 := (Nat.dvd_add_iff_left hd).mpr hdiv
      exact hprime.not_dvd_one h1
    have hmb : m.minFac*b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hle : m.minFac ≤ b := Nat.minFac_le_div (by omega) hc
    have hb : 1 < b := hprime.one_lt.trans_le hle
    have hder : b + m.minFac * arithDeriv b = 2*u := by
      have h := arithDeriv_mul hprime.ne_zero (by omega : b ≠ 0)
      rw [prime_one hprime, one_mul, hmb] at h
      exact h.symm.trans he
    have hb2 : b < 2*u := by have := Nat.mul_pos hprime.pos (deriv_pos hb); omega
    have hbd : m ≤ u^2 := by
      have h := deriv_bound (by omega : 0 < m) hc hm'
      change arithDeriv m = 2*u at he
      rw [he] at h
      nlinarith
    apply evenCase u b hgtu hou hnu hn hmin hle hb2 hmb.symm hbd
    change b * (2*u-b) = m * arithDeriv b
    rw [show 2*u-b = m.minFac * arithDeriv b by omega]
    rw [← mul_assoc, Nat.mul_comm b, hmb]
  · have h2 : 2 < k.minFac := by
      have hprime := Nat.minFac_prime hgt.ne'
      have hne : k.minFac ≠ 2 := by
        intro h
        have hd := Nat.minFac_dvd k
        rw [h] at hd
        have := Nat.odd_iff.mp odd
        omega
      exact lt_of_le_of_ne hprime.two_le (Ne.symm hne)
    have ht (q : ℕ) (hq : q.Prime) (hl : q < k.minFac) : primorialLog k ≡ q*k [MOD q^2] := by
      have h := congr_small (by omega : 0 < primorialLog k) hq (log_small hq hl)
      rwa [he] at h
    obtain ⟨b,hb⟩ := log_small Nat.prime_two h2
    rw [hb] at he hm hc
    have hb' : 1 < b := by
      by_contra! h
      have : b = 1 := by omega
      exact hc (by rw [this,mul_one]; decide)
    rw [arithDeriv_mul (by decide) (by omega), prime_one Nat.prime_two, one_mul] at he
    have ho : Odd b := by have := Nat.odd_iff.mp odd; rw [Nat.odd_iff]; omega
    have hbk : b < k := by have := deriv_pos hb'; omega
    exact oddCase k b hgt odd hn hnp pair (primitive hgt hn fixed.symm) ht hb' hbk ho hb he.symm

end OMA.R_oeis_a391938_R1_H1_R1_H2_R1
