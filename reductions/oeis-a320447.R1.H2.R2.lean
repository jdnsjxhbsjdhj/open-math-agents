import OMAReductions.R_oeis_a320447_R1
import Mathlib

-- Reduction oeis-a320447.R1.H2.R2 of step oeis-a320447.R1.H2
-- Credit: @Falcury

/-!
The odd case is unconditional. In the central binomial argument there is
space for an exceptional prime since 1 is not prime. For the even case
take the least prime q missing from n. Only primes in the class of n
modulo q are needed. The missing prime has a logarithmic upper bound.
-/

namespace OMA.R_oeis_a320447_R1_H2_R2

open Nat Finset OMA.S_oeis_a320447

/-- A version of the argument of Mathlib.NumberTheory.Bertrand,
centralBinom_le_of_no_bertrand_prime, allowing a single exception.
The large factors are kept as a primorial for a second use. -/
lemma binom_bound (m b t : ℕ) (hm : 2 < m) (hb : 2 * m / 3 ≤ b)
    (exc : ∀ p : ℕ, p.Prime → m < p → p ≤ 2*m → b < p → p = t) :
    centralBinom m ≤ (2*m) ^ sqrt (2*m) * primorial b := by
  let S := (range (2*m+1)).filter fun p => p.Prime ∧ (p ≤ b ∨ p = t)
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have heq : ∏ p ∈ S, f p = centralBinom m := by
    refine Eq.trans ?_ m.prod_pow_factorization_centralBinom
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    have hu := mem_range.mp hp
    dsimp only [f]
    by_cases h : p.Prime
    · have hpb : ¬ (p ≤ b ∨ p = t) := fun h' => hnot (mem_filter.mpr ⟨hp, h, h'⟩)
      have hpm : p ≤ m := by
        by_contra! hgt
        exact hpb (.inr (exc p h hgt (by omega) (by omega)))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hm hpm (by omega), pow_zero]
    · rw [factorization_eq_zero_of_not_prime m.centralBinom h, pow_zero]
  have hpos : 1 ≤ 2*m := by omega
  rw [← heq, ← prod_filter_mul_prod_filter_not S (fun p => p ≤ sqrt (2*m) ∨ p = t)]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*m)).trans ?_
    · exact pow_factorization_choose_le hpos
    rw [prod_const]
    apply pow_right_mono₀ hpos
    have hsub : S.filter (fun p => p ≤ sqrt (2*m) ∨ p = t) ⊆
        insert t (Icc 2 (sqrt (2*m))) := by
      intro p hp
      obtain ⟨hS, h|h⟩ := mem_filter.mp hp
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨(mem_filter.mp hS).2.1.two_le, h⟩)
      · exact mem_insert.mpr (.inl h)
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    rw [Nat.card_Icc]
    have hs : 0 < sqrt (2*m) := Nat.sqrt_pos.mpr hpos
    omega
  · refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hS, h⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp hS).2.1.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp (by omega))
    unfold primorial
    refine Finset.prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
    intro p hp
    obtain ⟨hS, h⟩ := mem_filter.mp hp
    obtain ⟨_, hprime, hpb⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩

/-- The binomial estimate forces growth of the primorial whenever the
interval above m contributes at most one exceptional prime beyond b. -/
lemma growth (m b t : ℕ) (hm : 512 ≤ m) (hb : 2*m / 3 ≤ b)
    (exc : ∀ p : ℕ, p.Prime → m < p → p ≤ 2*m → b < p → p = t) :
    4 ^ (2*m / 3) < primorial b := by
  by_contra! h
  have hc := (binom_bound m b t (by omega) hb exc).trans (Nat.mul_le_mul_left _ h)
  have hlo := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hup := Nat.mul_le_mul_left m hc
  rw [← mul_assoc] at hup
  exact hlo.not_ge (hup.trans (bertrand_main_inequality hm))

/-- Bertrand with one freely forbidden value. -/
lemma avoid (m t : ℕ) (hm : 512 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ 2*m ∧ p ≠ t := by
  by_contra! h
  exact (growth m (2*m/3) t hm le_rfl (fun p hp hl hu _ => h p hp hl hu)).not_ge
    (primorial_le_four_pow _)

lemma odd_excluded (n : ℕ) (hn : 210 < n) (ho : n % 2 = 1) :
    n ∉ a320447Set := by
  intro hs
  have witness : ∃ p : ℕ, p.Prime ∧ n ≤ 2*p ∧ p < n ∧ p ≠ n-2 := by
    by_cases h : 512 ≤ n/2
    · obtain ⟨p,hp,hl,hu,ht⟩ := avoid (n/2) (n-2) h
      exact ⟨p,hp,by omega,by omega,ht⟩
    by_cases h₁ : n ≤ 398
    · exact ⟨199, by decide +kernel, by omega, by omega, by omega⟩
    by_cases h₂ : n ≤ 778
    · exact ⟨389, by decide +kernel, by omega, by omega, by omega⟩
    exact ⟨761, by decide +kernel, by omega, by omega, by omega⟩
  obtain ⟨p,hp,hl,hu,ht⟩ := witness
  have hp2 := hp.eq_two_or_odd
  have hr2 := (hs.2 p hp hl hu).eq_two_or_odd
  omega

/-- All smaller primes divide n. This gives both a divisibility constraint
and an explicit exponential cutoff for the growing moduli. -/
lemma missing (n : ℕ) (hn : 210 < n) (he : n % 2 = 0) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ ¬ q ∣ n ∧ primorial (q-1) ∣ n ∧
      (1025 ≤ q → 4 ^ ((q-1)/3) < n) := by
  have ex : ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n := by
    obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨q,hp,fun h => by have := Nat.le_of_dvd (by omega : 0 < n) h; omega⟩
  let q := Nat.find ex
  have hq : q.Prime ∧ ¬ q ∣ n := Nat.find_spec ex
  have hq3 : 3 ≤ q := by
    have := hq.1.two_le
    by_contra! h
    apply hq.2
    rw [show q = 2 by omega]
    exact Nat.dvd_of_mod_eq_zero he
  have hd : primorial (q-1) ∣ n := by
    apply Finset.prod_primes_dvd n (fun p hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hl, hpr⟩ := mem_filter.mp hp
    rw [mem_range] at hl
    by_contra hnd
    exact Nat.find_min ex (show p < q by omega) ⟨hpr,hnd⟩
  refine ⟨q,hq.1,hq3,hq.2,hd,?_⟩
  intro hl
  have ho := hq.1.eq_two_or_odd
  have heq : 2 * ((q-1)/2) = q-1 := by omega
  have hg := growth ((q-1)/2) (q-1) 0 (by omega) (by omega)
    (fun p _ _ hu hb => by omega)
  rw [heq] at hg
  exact hg.trans_le (Nat.le_of_dvd (by omega) hd)

/-- The four fixed moduli 3, 5, 7 and 11. -/
def H1 : Prop := ∀ n q : ℕ, 210 < n → n % 2 = 0 →
    q.Prime → 3 ≤ q → q ≤ 11 → ¬ q ∣ n →
    ∃ p : ℕ, p.Prime ∧ n ≤ 2*p ∧ p + q < n ∧ Nat.ModEq q p n

/-- Larger prime moduli, on multiples of the preceding primorial only. -/
def H2 : Prop := ∀ n q : ℕ, 210 < n → q.Prime → 11 < q → ¬ q ∣ n →
    primorial (q-1) ∣ n → (1025 ≤ q → 4 ^ ((q-1)/3) < n) →
    ∃ p : ℕ, p.Prime ∧ n ≤ 2*p ∧ p + q < n ∧ Nat.ModEq q p n

theorem main : H1 → H2 → OMA.R_oeis_a320447_R1.H2 := by
  intro small large n hn hs
  by_cases he : n % 2 = 0
  · obtain ⟨q,hq,h3,hnd,hd,hlog⟩ := missing n hn he
    have hw : ∃ p : ℕ, p.Prime ∧ n ≤ 2*p ∧ p + q < n ∧ Nat.ModEq q p n := by
      by_cases h : q ≤ 11
      · exact small n q hn he hq h3 h hnd
      · exact large n q hn hq (by omega) hnd hd hlog
    obtain ⟨p,hp,hl,hu,hr⟩ := hw
    have hprime := hs.2 p hp hl (by omega)
    have hdiv : q ∣ n - p := hr.dvd'
    have h := hprime.eq_one_or_self_of_dvd q hdiv
    omega
  · exact odd_excluded n hn (by omega) hs

end OMA.R_oeis_a320447_R1_H2_R2
