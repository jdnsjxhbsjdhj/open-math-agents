import OMAReductions.R_oeis_a387421_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

-- Reduction oeis-a387421.R1.H1.R2 of step oeis-a387421.R1.H1
-- Credit: @Falcury

/-
For an ordinary component p^(L−1) there are two sources of the Euler
prime q. The first is a factor q in the length L itself. The second is
a nonidentity residue with order dividing L, weighted by the q-adic
valuation of p^(q−1)−1. The geometric sum vanishes modulo q only
when p^gcd(L,q−1) is 1 modulo q. The identity residue has no second
contribution because the denominator p−1 cancels it.

We prove the exact formula and split by which source supplies a strict
majority of the odd exponent a. The remaining concentration questions
involve no divisor sums. In the first branch some L is at least q. In the
second branch we separate a root lifting modulo q² from the case
where every nonidentity root contributes only one Fermat factor.
-/

namespace OMA.R_oeis_a387421_R1_H1_R2

open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0335e3a8de5475430e4d174b480326c73e9e1ef6/reductions/oeis-a387421.R1.lean#L258-L338
-- Credit: @perturbedmuffin
private theorem coprime_sigma_prime_power {q : ℕ} (hq : q.Prime) (a : ℕ) :
    q.Coprime (sigma 1 (q^a)) := by
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ', pow_zero]
  apply (Nat.coprime_add_iff_right ?_).mpr (Nat.coprime_one_right _)
  exact Finset.dvd_sum fun i _ => dvd_pow_self q (by omega : i+1 ≠ 0)

private theorem perfect_sigma_split {q a m : ℕ} (hqm : q.Coprime m)
    (hN : (q^a*m^2).Perfect) : sigma 1 (q^a) * sigma 1 (m^2) = 2*(q^a*m^2) := by
  rw [← isMultiplicative_sigma.map_mul_of_coprime ((hqm.pow_left a).pow_right 2),
    sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN

private theorem sigma_square_prod {m : ℕ} (hm : m ≠ 0) :
    sigma 1 (m ^ 2) = ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm),
    Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
  simp [Nat.factorization_pow, Finsupp.smul_apply]

private theorem euler_sigma_square_factorization {q a m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q.Coprime m) (hN : (q ^ a * m ^ 2).Perfect) :
    (sigma 1 (m ^ 2)).factorization q = a := by
  have hm : m ≠ 0 := by rintro rfl; simpa using hN.2
  have hsplit := perfect_sigma_split hqm hN
  have hc := coprime_sigma_prime_power hq a
  have hq2' : ¬q ∣ 2 := fun h => hq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
  have hpow := pow_ne_zero a hq.ne_zero
  have hm2 := pow_ne_zero 2 hm
  have hval := congrArg (fun z : ℕ => z.factorization q) hsplit
  simp only [Nat.factorization_mul (sigma_pos 1 _ hpow).ne' (sigma_pos 1 _ hm2).ne',
    Nat.factorization_mul (by decide : 2 ≠ 0) (mul_ne_zero hpow hm2),
    Nat.factorization_mul hpow hm2, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2',
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hc),
    Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqm), smul_zero,
    zero_add, add_zero] at hval
  simpa [hq.factorization_self] using hval

/-- Exact q-weight of a prime-power divisor sum, with both sources explicit. -/
lemma component {q p : ℕ} (hq : q.Prime) (ho : Odd q)
    (hp : p.Prime) (hc : q.Coprime p) (e : ℕ) :
    let L := e+1
    (sigma 1 (p^e)).factorization q =
      (if q ∣ p ^ (Nat.gcd L (q-1)) - 1 then padicValNat q L else 0) +
      (if q ∣ p ^ (Nat.gcd L (q-1)) - 1 ∧ ¬q ∣ p-1
        then padicValNat q (p^(q-1)-1) else 0) := by
  intro L
  let : Fact q.Prime := ⟨hq⟩
  have hn : L ≠ 0 := Nat.succ_ne_zero _
  have hnq : q-1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.one_lt
  have hcp := hq.coprime_iff_not_dvd.mp hc
  have fermat : q ∣ p^(q-1)-1 :=
    (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_lt.le)).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hc.symm).symm
  have test : q ∣ p ^ (Nat.gcd L (q-1)) - 1 ↔ q ∣ p^L-1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact ⟨fun h => dvd_trans h (Nat.gcd_dvd_left _ _),fun h => Nat.dvd_gcd h fermat⟩
  have geom : sigma 1 (p^e) * (p-1) = p^L-1 := by
    rw [sigma_one_apply_prime_pow hp]
    exact geom_sum_mul_of_one_le hp.one_lt.le L
  rw [Nat.factorization_def _ hq]
  by_cases hg : q ∣ p ^ (Nat.gcd L (q-1)) - 1
  · have hL := test.mp hg
    have H := congrArg (padicValNat q) geom
    rw [padicValNat.mul (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
      (Nat.sub_ne_zero_of_lt hp.one_lt)] at H
    rw [if_pos hg]
    by_cases h1 : q ∣ p-1
    · have h := padicValNat.pow_sub_pow ho hp.one_lt h1 hcp hn
      rw [one_pow] at h
      rw [if_neg (fun h => h.2 h1)]
      omega
    · rw [if_pos ⟨hg,h1⟩]
      have hA := padicValNat.pow_sub_pow ho (one_lt_pow₀ hp.one_lt hn) hL
        (fun h => hcp (hq.dvd_of_dvd_pow h)) hnq
      have hB := padicValNat.pow_sub_pow ho (one_lt_pow₀ hp.one_lt hnq) fermat
        (fun h => hcp (hq.dvd_of_dvd_pow h)) hn
      have hnq' : ¬ q ∣ q-1 := fun h =>
        (Nat.not_le_of_lt (Nat.sub_lt hq.pos (by decide : 0 < 1)))
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hnq) h)
      rw [one_pow, ← pow_mul, mul_comm L, padicValNat.eq_zero_of_not_dvd hnq'] at hA
      rw [one_pow, ← pow_mul] at hB
      rw [padicValNat.eq_zero_of_not_dvd h1] at H
      omega
  · have H : ¬q ∣ sigma 1 (p^e) := by
      intro h
      apply hg
      apply test.mpr
      rw [← geom]
      exact dvd_mul_of_dvd_left h _
    rw [padicValNat.eq_zero_of_not_dvd H, if_neg hg, if_neg (fun h => hg h.1)]

/-- Two distinct positive summands force each summand to be strictly
below the total. -/
lemma below_total {S : Finset ℕ} (f : ℕ → ℕ) {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (fx : 0 < f x) (fy : 0 < f y)
    (z : ℕ) (hz : z ∈ S) : f z < ∑ i ∈ S, f i := by
  rw [← add_sum_erase _ _ hz]
  apply Nat.lt_add_of_pos_right
  by_cases hxz : x = z
  · subst z
    exact fy.trans_le (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm hxy,hy⟩))
  · exact fx.trans_le (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hxz,hx⟩))

/-- Lengths divisible by q account for a majority of the exponent. -/
def H1 : Prop :=
  ∀ q a m : ℕ, q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q^a*m^2) → (q^a*m^2).Perfect →
    let L := fun p => 2 * m.factorization p + 1
    let A := fun p : ℕ => if q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1
      then padicValNat q (L p) else 0
    let B := fun p : ℕ => if q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1 ∧ ¬q ∣ p-1
      then padicValNat q (p^(q-1)-1) else 0
    a < 2 * (∑ p ∈ m.primeFactors, A p) →
    ∃ p ∈ m.primeFactors, a ≤ A p + B p

/-- A nonidentity root lifts modulo q² in the majority regime. -/
def H2 : Prop :=
  ∀ q a m : ℕ, q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q^a*m^2) → (q^a*m^2).Perfect →
    let L := fun p => 2 * m.factorization p + 1
    let A := fun p : ℕ => if q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1
      then padicValNat q (L p) else 0
    let B := fun p : ℕ => if q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1 ∧ ¬q ∣ p-1
      then padicValNat q (p^(q-1)-1) else 0
    a < 2 * (∑ p ∈ m.primeFactors, B p) →
    (∃ p ∈ m.primeFactors, 2 ≤ B p) →
    ∃ p ∈ m.primeFactors, a ≤ A p + B p

/-- Only simple congruences modulo q. The bound allows up to a/2 distinct
nonidentity roots, without estimating their individual valuations. -/
def H3 : Prop :=
  ∀ q a m : ℕ, q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q^a*m^2) → (q^a*m^2).Perfect →
    let L := fun p => 2 * m.factorization p + 1
    2 * (m.primeFactors.filter fun p =>
      q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1 ∧ ¬q ∣ p-1).card ≤ a

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387421_R1.H1 := by
  intro h₁ h₂ h₃ q a m hq hq4 ha4 hc hodd hperf
  have hm : m ≠ 0 := by rintro rfl; simpa using hperf.2
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  let f := fun p => (sigma 1 (p^(2*m.factorization p))).factorization q
  let L := fun p => 2 * m.factorization p + 1
  let A := fun p : ℕ => if q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1
    then padicValNat q (L p) else 0
  let B := fun p : ℕ => if q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1 ∧ ¬q ∣ p-1
    then padicValNat q (p^(q-1)-1) else 0
  have nonzero (p : ℕ) (hp : p ∈ m.primeFactors) :
      sigma 1 (p^(2*m.factorization p)) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'
  have local_eq (p : ℕ) (hp : p ∈ m.primeFactors) : f p = A p + B p :=
    component hq ho (Nat.prime_of_mem_primeFactors hp)
      (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)) _
  have total : ∑ p ∈ m.primeFactors, f p = a := by
    have H := euler_sigma_square_factorization hq (by omega) hc hperf
    rw [sigma_square_prod hm, Nat.factorization_prod_apply nonzero] at H
    exact H
  have split_sum : (∑ p ∈ m.primeFactors, A p) + (∑ p ∈ m.primeFactors, B p) = a := by
    rw [← sum_add_distrib, ← total]
    exact sum_congr rfl fun p hp => (local_eq p hp).symm
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hne
  obtain ⟨hx,hxd⟩ := mem_filter.mp hx
  obtain ⟨hy,hyd⟩ := mem_filter.mp hy
  have fx : 0 < f x := hq.factorization_pos_of_dvd (nonzero x hx) hxd
  have fy : 0 < f y := hq.factorization_pos_of_dvd (nonzero y hy) hyd
  have strict := below_total f hx hy hne fx fy
  rw [total] at strict
  have ha : 5 ≤ a := by have := strict x hx; omega
  have big : ∃ p ∈ m.primeFactors, a ≤ A p + B p := by
    by_cases h : a < 2 * (∑ p ∈ m.primeFactors, A p)
    · exact h₁ q a m hq hq4 ha ha4 hc hodd hperf h
    · have h' : a < 2 * (∑ p ∈ m.primeFactors, B p) := by omega
      apply h₂ q a m hq hq4 ha ha4 hc hodd hperf h'
      by_contra! hsmall
      let S : ℕ → Prop := fun p => q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1 ∧ ¬q ∣ p-1
      letI : DecidablePred S := fun p => inferInstanceAs (Decidable
        (q ∣ p ^ (Nat.gcd (L p) (q-1)) - 1 ∧ ¬q ∣ p-1))
      have count : 2 * (m.primeFactors.filter S).card ≤ a :=
        h₃ q a m hq hq4 ha ha4 hc hodd hperf
      have le : (∑ p ∈ m.primeFactors, B p) ≤ (m.primeFactors.filter S).card := by
        rw [card_filter]
        apply sum_le_sum
        intro p hp
        by_cases hs : S p
        · rw [if_pos hs]
          exact Nat.le_of_lt_succ (hsmall p hp)
        · rw [if_neg hs]
          change (if S p then padicValNat q (p^(q-1)-1) else 0) ≤ 0
          rw [if_neg hs]
      omega
  obtain ⟨p,hp,hbig⟩ := big
  rw [← local_eq p hp] at hbig
  exact (strict p hp).not_ge hbig

end OMA.R_oeis_a387421_R1_H1_R2
