import FormalConjectures.ErdosProblems.«1053»

-- Reduction Erdos1053.erdos_1053.variants.guy.R3 of Erdős Problem 1053 — guy
-- Credit: @Ethant35
/-
A criterion for Guy's conjecture at a fixed multiplier.

H1 bounds only the number of different primes. H2 isolates the obstruction
from products of an odd multiply perfect number with even perfect numbers.
The lemma necessary proves that both conditions follow from Guy's conjecture.
The converse uses H3, a separate formalization task in Diophantine equations.

The fixed_width theorem is an integer-multiplier version of Kanold's theorem.
See H.-J. Kanold, Math. Ann. 132 (1956), 246–255, and C. Pomerance,
Multiply perfect numbers, Mersenne primes and effective computability,
Math. Ann. 226 (1977), 195–206, in particular pp. 201–203.

Split the prime powers across a large gap. Write C for the small components,
A for small primes with large powers and R for the remaining large primes.
For p in A write X p = p^(v_p(n)+1). The gap forces an exact identity
  sigma(Y)/Y = product over A of X p / (X p - 1),
where Y is the product of the components in R. Factor X p - 1 as a smooth
number times a divisor d p of Y. H3 ensures that these divisors are distinct
and exceed one. Their reciprocal sum contradicts the identity if A contains
an odd prime. Thus either every component is small, or the product of the
components outside C is an even perfect number. The odd part remaining in C
then has half the multiplier. No bound on the exponents is assumed.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R3

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- For each multiplier, bound the number of distinct prime factors. -/
def H1 : Prop := ∀ k ≥ 3, ∃ r : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → n.primeFactors.card ≤ r

/-- If any odd multiply perfect number of index at least two exists, there are only
finitely many even perfect numbers. -/
def H2 : Prop :=
  (∃ b m : ℕ, 2 ≤ b ∧ Odd m ∧ Nat.IsPerfectFor m 1 b) →
    {n : ℕ | Even n ∧ Nat.IsPerfectFor n 1 2}.Finite

/-- A consequence of the nondegenerate S-unit theorem of Evertse, Schlickewei and
Schmidt, Ann. of Math. 155 (2002), 807–836. The equation gives
x + v/u - vy/u = 1. All three summands are rational S-units for the primes up
to K. No subsum vanishes since x and y exceed one and differ. Only a bound
on the first coordinate is needed. This classical input remains a hypothesis. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ x y u v : ℕ, 1 < x → 1 < y → x ≠ y → 0 < u → 0 < v →
    x.primeFactors ⊆ Iic K → y.primeFactors ⊆ Iic K →
    u.primeFactors ⊆ Iic K → v.primeFactors ⊆ Iic K →
    u * (x - 1) = v * (y - 1) → x ≤ B

/-- Separate the factors supported on the small primes. Equality of two remaining
parts, or a part equal to one, would violate the S-unit bound. -/
lemma distinct_parts {K B P : ℕ} (A : Finset ℕ) (X : ℕ → ℕ)
    (hK : 2 ≤ K) (hP : 0 < P) (hrough : ∀ d : ℕ, 1 < d → d ∣ P → K < d)
    (hcut : ∀ x y u v : ℕ, 1 < x → 1 < y → x ≠ y → 0 < u → 0 < v →
      x.primeFactors ⊆ Iic K → y.primeFactors ⊆ Iic K →
      u.primeFactors ⊆ Iic K → v.primeFactors ⊆ Iic K →
      u * (x - 1) = v * (y - 1) → x ≤ B)
    (hx : ∀ i ∈ A, 2 < X i ∧ B < X i ∧ (X i).primeFactors ⊆ Iic K)
    (hinj : Set.InjOn X (A : Set ℕ))
    (hbal : (∏ i ∈ A, (X i - 1)) * σ 1 P = (∏ i ∈ A, X i) * P) :
    ∃ d : ℕ → ℕ, Set.InjOn d (A : Set ℕ) ∧
      ∀ i ∈ A, K < d i ∧ d i ∣ P ∧ d i ∣ X i - 1 := by
  classical
  have hprod : 0 < (∏ i ∈ A, X i) ∧ (∏ i ∈ A, X i).primeFactors ⊆ Iic K := by
    apply prod_induction X (fun t : ℕ => 0 < t ∧ t.primeFactors ⊆ Iic K)
    · rintro a b ⟨ha,sa⟩ ⟨hb,sb⟩
      exact ⟨Nat.mul_pos ha hb, by rw [Nat.primeFactors_mul ha.ne' hb.ne']; exact union_subset sa sb⟩
    · simp
    · intro i hi
      exact ⟨by have := (hx i hi).1; omega, (hx i hi).2.2⟩
  have hparts (i : ℕ) (hi : i ∈ A) :
      ∃ u v : ℕ, u ∣ ∏ j ∈ A, X j ∧ v ∣ P ∧ X i - 1 = u * v := by
    apply exists_dvd_and_dvd_of_dvd_mul
    rw [← hbal]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => X j - 1) hi) _
  choose! u v hu hv he using hparts
  have hsu (i : ℕ) (hi : i ∈ A) : (u i).primeFactors ⊆ Iic K :=
    (Nat.primeFactors_mono (hu i hi) hprod.1.ne').trans hprod.2
  have hpu (i : ℕ) (hi : i ∈ A) : 0 < u i := Nat.pos_of_dvd_of_pos (hu i hi) hprod.1
  refine ⟨v, ?_, ?_⟩
  · intro i hi j hj hij
    by_contra hne
    have hxi := hx i hi
    have hxj := hx j hj
    apply (not_le_of_gt hxi.2.1)
    refine hcut (X i) (X j) (u j) (u i) (by omega) (by omega)
      (fun h => hne (hinj hi hj h)) (hpu j hj) (hpu i hi)
      hxi.2.2 hxj.2.2 (hsu j hj) (hsu i hi) ?_
    rw [he i hi, he j hj, hij]
    ring
  · intro i hi
    have hxi := hx i hi
    have hvp : 0 < v i := Nat.pos_of_dvd_of_pos (hv i hi) hP
    have hv1 : v i ≠ 1 := by
      intro h
      apply (not_le_of_gt hxi.2.1)
      refine hcut (X i) 2 1 (u i) (by omega) (by decide) (by omega) (by decide)
        (hpu i hi) hxi.2.2 ?_ (by simp) (hsu i hi) ?_
      · rw [Nat.prime_two.primeFactors, singleton_subset_iff, mem_Iic]
        exact hK
      · rw [he i hi, h]
        simp
    exact ⟨hrough _ (by omega) (hv i hi), hv i hi, by rw [he i hi]; exact dvd_mul_left _ _⟩

/-- Each distinct nontrivial divisor contributes its reciprocal in addition to one. -/
lemma reciprocal_lower (A : Finset ℕ) (d : ℕ → ℕ) {P : ℕ} (hP : 0 < P)
    (hinj : Set.InjOn d (A : Set ℕ)) (hd : ∀ i ∈ A, 1 < d i ∧ d i ∣ P) :
    1 + ∑ i ∈ A, 1 / (d i : ℚ) ≤ (σ 1 P : ℚ) / P := by
  have he : (σ 1 P : ℚ) / P = ∑ t ∈ P.divisors, 1 / (t : ℚ) := by
    rw [sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl (fun t ht => ?_)
    have htp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ht) hP
    rw [pow_one, Nat.cast_div_charZero (Nat.dvd_of_mem_divisors ht)]
    field_simp
  have hne : 1 ∉ A.image d := by
    intro h
    obtain ⟨i, hi, heq⟩ := mem_image.mp h
    exact (hd i hi).1.ne heq.symm
  have hsub : insert 1 (A.image d) ⊆ P.divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, hP.ne'⟩
    rcases mem_insert.mp hx with rfl | h
    · exact one_dvd _
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (hd i hi).2
  rw [he]
  calc
    1 + ∑ i ∈ A, 1 / (d i : ℚ) =
        ∑ t ∈ insert 1 (A.image d), 1 / (t : ℚ) := by
          rw [sum_insert hne, sum_image hinj]
          simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Insert factors in increasing order. Every factor after a possible initial two
has increment at most half of the corresponding reciprocal. -/
lemma product_estimate (A : Finset ℕ) (a b : ℕ → ℚ)
    (hl : ∀ i ∈ A, 2 ≤ i)
    (hab : ∀ i ∈ A, 0 < a i ∧ a i ≤ b i ∧ (i ≠ 2 → 2 * a i ≤ b i))
    (hs : ∑ i ∈ A, b i < 1) :
    (∏ i ∈ A, (1 + a i)) ≤ 1 + ∑ i ∈ A, b i ∧
      ((∃ i ∈ A, i ≠ 2) → (∏ i ∈ A, (1 + a i)) < 1 + ∑ i ∈ A, b i) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert i S hi ih =>
    have hiS : i ∉ S := fun h => (hi i h).false
    have hmem := mem_insert_self i S
    obtain ⟨ha, hb, h2⟩ := hab i hmem
    have hpos := ha.trans_le hb
    rw [sum_insert hiS] at hs
    have hss : ∑ j ∈ S, b j < 1 := by linarith
    have hind := (ih (fun j hj => hl j (mem_insert_of_mem hj))
      (fun j hj => hab j (mem_insert_of_mem hj)) hss).1
    by_cases heq : i = 2
    · have hem : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hj2 := hl j (mem_insert_of_mem hj)
        have hji := hi j hj
        omega
      subst S
      subst i
      simpa using hb
    · have lt : (∏ j ∈ S, (1 + a j)) < 2 := by linarith
      have hlt : (∏ j ∈ insert i S, (1 + a j)) < 1 + ∑ j ∈ insert i S, b j := by
        rw [prod_insert hiS, sum_insert hiS]
        linarith only [hind, h2 heq, mul_lt_mul_of_pos_left lt ha]
      exact ⟨hlt.le, fun _ => hlt⟩

lemma small_sum {K : ℕ} (A : Finset ℕ) (d : ℕ → ℕ)
    (hcard : A.card ≤ K) (hd : ∀ i ∈ A, K < d i) :
    ∑ i ∈ A, 1 / (d i : ℚ) < 1 := by
  calc
    ∑ i ∈ A, 1 / (d i : ℚ) ≤ ∑ _i ∈ A, 1 / ((K : ℚ) + 1) := by
      refine sum_le_sum (fun i hi => one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.succ_le_of_lt (hd i hi)
    _ = (A.card : ℚ) / (K + 1) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_of_le hcard

/-- Compare the two evaluations of the divisor sum of the large-prime part. -/
lemma only_two {K B P : ℕ} (A : Finset ℕ) (X : ℕ → ℕ)
    (hK : 2 ≤ K) (hcard : A.card ≤ K) (hP : 0 < P) (ho : Odd P)
    (hrough : ∀ d : ℕ, 1 < d → d ∣ P → K < d)
    (hcut : ∀ x y u v : ℕ, 1 < x → 1 < y → x ≠ y → 0 < u → 0 < v →
      x.primeFactors ⊆ Iic K → y.primeFactors ⊆ Iic K →
      u.primeFactors ⊆ Iic K → v.primeFactors ⊆ Iic K →
      u * (x - 1) = v * (y - 1) → x ≤ B)
    (hx : ∀ i ∈ A, 2 < X i ∧ B < X i ∧ (X i).primeFactors ⊆ Iic K)
    (hp : ∀ i ∈ A, 2 ≤ i ∧ (i ≠ 2 → Odd (X i)))
    (hinj : Set.InjOn X (A : Set ℕ))
    (hbal : (∏ i ∈ A, (X i - 1)) * σ 1 P = (∏ i ∈ A, X i) * P) :
    ∀ i ∈ A, i = 2 := by
  obtain ⟨d, hin, hd⟩ := distinct_parts A X hK hP hrough hcut hx hinj hbal
  have hlow := reciprocal_lower A d hP hin
    (fun i hi => ⟨lt_of_le_of_lt (by omega) (hd i hi).1, (hd i hi).2.1⟩)
  let a (i : ℕ) := 1 / ((X i - 1 : ℕ) : ℚ)
  let b (i : ℕ) := 1 / (d i : ℚ)
  have hest (i : ℕ) (hi : i ∈ A) : 0 < a i ∧ a i ≤ b i ∧ (i ≠ 2 → 2 * a i ≤ b i) := by
    have hx1 : 0 < X i - 1 := by have := (hx i hi).1; omega
    obtain ⟨hdK,hdP,hdx⟩ := hd i hi
    have hd0 : 0 < d i := by omega
    unfold a b
    refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_, ?_⟩
    · exact_mod_cast Nat.le_of_dvd hx1 hdx
    · intro hi2
      have hev := Nat.Odd.sub_odd ((hp i hi).2 hi2) odd_one
      have ho' := ho.of_dvd_nat hdP
      obtain ⟨c,hc⟩ := hdx
      have hc2 : 2 ≤ c := by
        by_contra hc2
        interval_cases c
        · simp [hc] at hx1
        · rw [hc, mul_one] at hev
          exact (Nat.not_even_iff_odd.mpr ho') hev
      have hle : 2 * d i ≤ X i - 1 := by
        rw [hc, mul_comm 2]
        exact Nat.mul_le_mul_left _ hc2
      field_simp
      exact_mod_cast hle
  have hprod : (∏ i ∈ A, (1 + a i)) = (σ 1 P : ℚ) / P := by
    calc
      (∏ i ∈ A, (1 + a i)) = ∏ i ∈ A, ((X i : ℚ) / ((X i - 1 : ℕ) : ℚ)) := by
        refine prod_congr rfl (fun i hi => ?_)
        have hxi : 0 < X i - 1 := by have := (hx i hi).1; omega
        unfold a
        field_simp
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ X i from by omega))
      _ = _ := by
        rw [prod_div_distrib]
        have hden : 0 < ∏ i ∈ A, ((X i - 1 : ℕ) : ℚ) := by
          refine prod_pos (fun i hi => ?_)
          exact_mod_cast (show 0 < X i - 1 from by have := (hx i hi).1; omega)
        apply (div_eq_div_iff hden.ne' (by positivity)).mpr
        rw [mul_comm (σ 1 P : ℚ)]
        exact_mod_cast hbal.symm
  intro i hi
  by_contra hi2
  have hh := (product_estimate A a b (fun j hj => (hp j hj).1) hest
    (small_sum A d hcard (fun j hj => (hd j hj).1))).2 ⟨i,hi,hi2⟩
  rw [hprod] at hh
  exact (not_lt_of_ge hlow) hh

lemma block_sigma (n : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) :
    σ 1 (∏ p ∈ A, p ^ n.factorization p) =
      ∏ p ∈ A, σ 1 (p ^ n.factorization p) := by
  apply isMultiplicative_sigma.map_prod
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hA hp))
    (Nat.prime_of_mem_primeFactors (hA hq))).mpr hpq).pow_left _ |>.pow_right _

lemma block_pos (n : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) :
    0 < ∏ p ∈ A, p ^ n.factorization p :=
  prod_pos (fun _p hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors (hA hp)).pos)

lemma block_odd (n : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) (h2 : 2 ∉ A) :
    Odd (∏ p ∈ A, p ^ n.factorization p) := by
  apply prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro p hp
  exact ((Nat.prime_of_mem_primeFactors (hA hp)).odd_of_ne_two
    (fun h => h2 (h ▸ hp))).pow

lemma block_rough (n K : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors)
    (hK : ∀ p ∈ A, K < p) (d : ℕ) (hd : 1 < d) (hdv : d ∣ ∏ p ∈ A, p ^ n.factorization p) :
    K < d := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd.ne'
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd (hqd.trans hdv)
  have heq := (Nat.prime_of_mem_primeFactors (hA hp)).dvd_iff_eq hq.ne_one |>.mp
    (hq.dvd_of_dvd_pow hqp)
  subst q
  exact (hK p hp).trans_le (Nat.le_of_dvd (by omega) hqd)

lemma sigma_eq_self {Y : ℕ} (hy : 0 < Y) (hs : σ 1 Y = Y) : Y = 1 := by
  by_contra h
  have hsub : ({1,Y} : Finset ℕ) ⊆ Y.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    exact Nat.mem_divisors.mpr ⟨by rcases hx with rfl|rfl <;> simp,hy.ne'⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
    (fun i _ _ => Nat.zero_le i)
  rw [sum_insert (by simpa using Ne.symm h), sum_singleton, ← sigma_one_apply, hs] at ht
  omega

lemma narrow (n K B : ℕ) (A R : Finset ℕ) (hK : 2 ≤ K) (hc : A.card ≤ K)
    (hA : A ⊆ n.primeFactors) (hR : R ⊆ n.primeFactors)
    (hax : ∀ p ∈ A, p ≤ K ∧ K < p ^ n.factorization p ∧ B < p ^ n.factorization p)
    (hr : ∀ p ∈ R, K < p)
    (hcut : ∀ x y u v : ℕ, 1 < x → 1 < y → x ≠ y → 0 < u → 0 < v →
      x.primeFactors ⊆ Iic K → y.primeFactors ⊆ Iic K →
      u.primeFactors ⊆ Iic K → v.primeFactors ⊆ Iic K →
      u * (x - 1) = v * (y - 1) → x ≤ B)
    (hbal : (∏ p ∈ A, (p * p ^ n.factorization p - 1)) *
      (∏ p ∈ R, σ 1 (p ^ n.factorization p)) =
      (∏ p ∈ A, p * p ^ n.factorization p) * (∏ p ∈ R, p ^ n.factorization p)) :
    ∀ p ∈ A, p = 2 := by
  have h2 : 2 ∉ R := fun h => (not_lt_of_ge hK) (hr 2 h)
  rw [← block_sigma n R hR] at hbal
  refine only_two A (fun p => p * p ^ n.factorization p) hK hc
    (block_pos n R hR) (block_odd n R hR h2) (block_rough n K R hR hr)
    hcut ?_ ?_ ?_ hbal
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hA hp)
    obtain ⟨hk, hkp, hbp⟩ := hax p hp
    have hle := Nat.le_mul_of_pos_left (p ^ n.factorization p) hpp.pos
    refine ⟨by omega, by omega, ?_⟩
    rw [← pow_succ', Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hpp,
      singleton_subset_iff, mem_Iic]
    exact hk
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hA hp)
    exact ⟨hpp.two_le, fun h2 => (hpp.odd_of_ne_two h2).mul (hpp.odd_of_ne_two h2).pow⟩
  · intro p hp q hq he
    have hpp := Nat.prime_of_mem_primeFactors (hA hp)
    have hqq := Nat.prime_of_mem_primeFactors (hA hq)
    change p * p ^ n.factorization p = q * q ^ n.factorization q at he
    have hd : p ∣ q ^ (n.factorization q + 1) := by
      rw [pow_succ', ← he]
      exact dvd_mul_right _ _
    exact ((hqq.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hd)).symm

/-- At most d marked integers cannot meet every interval of a sufficiently long
chain of disjoint intervals. The endpoint bound is independent of the marks. -/
lemma finite_gap (g : ℕ → ℕ) (d L₀ : ℕ) :
    ∃ K : ℕ, L₀ ≤ K ∧ ∀ S : Finset ℕ, S.card ≤ d →
      ∃ x : ℕ, L₀ ≤ x ∧ x ≤ K ∧ ∀ y ∈ S, y ≤ x ∨ g x < y := by
  induction d with
  | zero =>
    refine ⟨L₀, le_rfl, fun S hs => ⟨L₀, le_rfl, le_rfl, ?_⟩⟩
    have hS := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [hS]
  | succ d ih =>
    obtain ⟨K, hK, h⟩ := ih
    let L := K + ∑ j ∈ range (K+1), g j
    have hKL : K ≤ L := Nat.le_add_right _ _
    refine ⟨L, hK.trans hKL, fun S hs => ?_⟩
    by_cases hL : ∀ y ∈ S, y ≤ L ∨ g L < y
    · exact ⟨L, hK.trans hKL, le_rfl, hL⟩
    push Not at hL
    obtain ⟨y, hy, hyl, -⟩ := hL
    obtain ⟨x, hx, hxk, he⟩ := h (S.erase y) (by rw [card_erase_of_mem hy]; omega)
    refine ⟨x, hx, hxk.trans hKL, fun z hz => ?_⟩
    by_cases hzy : z = y
    · subst z
      have hxg : g x ≤ ∑ j ∈ range (K+1), g j :=
        single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      right
      unfold L at hyl
      omega
    · exact he z (mem_erase.mpr ⟨hzy,hz⟩)

-- The following gap estimate and its auxiliary lemmas are due to northwind-forge.
-- We extend the core estimate from odd inputs to general inputs, retaining the
-- equality on the large components in place of the final parity argument.
namespace D9E1053

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L28-L35 (via LTS Wiki)
/-- Geometric sum, written with `p = t + 1`. -/
theorem geo (t v : ℕ) : (∑ k ∈ range (v + 1), (t + 1) ^ k) * t + 1 = (t + 1) ^ (v + 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, pow_succ (t + 1) (v + 1)]
    generalize (∑ k ∈ range (v + 1), (t + 1) ^ k) = S at ih ⊢
    generalize (t + 1) ^ (v + 1) = Q at ih ⊢
    nlinarith [ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L37-L40 (via LTS Wiki)
theorem sig_pp {p : ℕ} (hp : p.Prime) (v : ℕ) : σ 1 (p ^ v) * (p - 1) + 1 = p * p ^ v := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel, geo, pow_succ, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L43-L57 (via LTS Wiki)
/-- Products of factors that are close stay close. -/
theorem prod_close (F : ℕ) (s : Finset ℕ) (a b : ℕ → ℕ)
    (h : ∀ i ∈ s, a i ≤ b i ∧ F * b i ≤ F * a i + b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i ∧
      F * ∏ i ∈ s, b i ≤ F * ∏ i ∈ s, a i + s.card * ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨h3, h4⟩ := h i (mem_insert_self i s)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    refine ⟨Nat.mul_le_mul h3 h1, ?_⟩
    generalize ∏ j ∈ s, a j = A at h1 h2 ⊢
    generalize ∏ j ∈ s, b j = B at h1 h2 ⊢
    nlinarith [Nat.mul_le_mul_right B h4, Nat.mul_le_mul_left (a i) h2,
      Nat.mul_le_mul_left (s.card * B) h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L59-L62 (via LTS Wiki)
theorem le_two_of_close (F r c e : ℕ) (hF : 2 * r ≤ F) (hF0 : 0 < F)
    (h : F * e ≤ F * c + r * e) : e ≤ 2 * c := by
  have : F * e ≤ F * (2 * c) := by nlinarith [Nat.mul_le_mul_right e hF]
  exact Nat.le_of_mul_le_mul_left this hF0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L64-L105 (via LTS Wiki)
theorem close_eq (X Y a b c e F r : ℕ) (hab : a ≤ b) (hab' : F * b ≤ F * a + r * b)
    (hce : c ≤ e) (hce' : F * e ≤ F * c + r * e) (h : X * a * e = Y * b * c)
    (ha : 0 < a) (hc : 0 < c) (hX : 2 * r * X < F) (hY : 2 * r * Y < F) : X = Y := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have he : 0 < e := lt_of_lt_of_le hc hce
  have hF0 : 0 < F := by omega
  rcases lt_trichotomy X Y with hlt | heq | hgt
  · exfalso
    have hF : 2 * r ≤ F := by
      have : 2 * r * 1 ≤ 2 * r * Y := Nat.mul_le_mul_left _ (by omega)
      omega
    have he2 : e ≤ 2 * c := le_two_of_close F r c e hF hF0 hce'
    have h1 : (X + 1) * c ≤ X * e := by
      have h3 : b * ((X + 1) * c) ≤ b * (X * e) := by
        calc b * ((X + 1) * c) ≤ b * (Y * c) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlt)
          _ = X * a * e := by rw [h]; ring
          _ ≤ b * (X * e) := by nlinarith [Nat.mul_le_mul_left (X * e) hab]
      exact Nat.le_of_mul_le_mul_left h3 hb
    have h2 : F * c ≤ 2 * r * X * c := by
      nlinarith [Nat.mul_le_mul_left F h1, Nat.mul_le_mul_left X hce',
        Nat.mul_le_mul_left (X * r) he2]
    have := Nat.le_of_mul_le_mul_right h2 hc
    omega
  · exact heq
  · exfalso
    have hF : 2 * r ≤ F := by
      have : 2 * r * 1 ≤ 2 * r * X := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb2 : b ≤ 2 * a := le_two_of_close F r a b hF hF0 hab'
    have h1 : (Y + 1) * a ≤ Y * b := by
      have h3 : e * ((Y + 1) * a) ≤ e * (Y * b) := by
        calc e * ((Y + 1) * a) ≤ e * (X * a) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hgt)
          _ = Y * b * c := by rw [← h]; ring
          _ ≤ e * (Y * b) := by nlinarith [Nat.mul_le_mul_left (Y * b) hce]
      exact Nat.le_of_mul_le_mul_left h3 he
    have h2 : F * a ≤ 2 * r * Y * a := by
      nlinarith [Nat.mul_le_mul_left F h1, Nat.mul_le_mul_left Y hab',
        Nat.mul_le_mul_left (Y * r) hb2]
    have := Nat.le_of_mul_le_mul_right h2 ha
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L107-L109 (via LTS Wiki)
theorem close_pt (F u w Q : ℕ) (hg : (Q + w) * (F + u) + 1 = (F + u + 1) * Q) :
    F * (Q + w) ≤ F * Q + (Q + w) := by
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L113-L289 (via LTS Wiki)
theorem core (b d r K F : ℕ) (S : Finset ℕ) (q s : ℕ → ℕ) (hK : 1 ≤ K) (hd : 0 < d)
    (hr : S.card ≤ r) (hF : 2 * r * ((b + d) * K ^ (3 * r)) < F)
    (hpos : ∀ p ∈ S, 0 < p ∧ 0 < q p)
    (hgeo : ∀ p ∈ S, s p * (p - 1) + 1 = p * q p)
    (hlt : ∀ p ∈ S, q p < s p)
    (hsq : ∀ p ∈ S, q p ≤ K → s p ≤ K ^ 2)
    (hgap : ∀ p ∈ S, (p ≤ K ∨ F < p) ∧ (q p ≤ K ∨ F < q p))
    (heq : d * ∏ p ∈ S, s p = b * ∏ p ∈ S, q p) :
    let N := S.filter (fun p => ¬ q p ≤ K)
    let A := N.filter (fun p => p ≤ K)
    let P := N.filter (fun p => ¬ p ≤ K)
    (∏ p ∈ A, (p * q p - 1)) * (∏ p ∈ P, s p) =
      (∏ p ∈ A, (p * q p)) * (∏ p ∈ P, q p) := by
  classical
  have hF1 : 1 ≤ F := by omega
  obtain ⟨C, hC⟩ : ∃ C, C = S.filter (fun p => q p ≤ K) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = S.filter (fun p => ¬ q p ≤ K) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = N.filter (fun p => p ≤ K) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = N.filter (fun p => ¬ p ≤ K) := ⟨_, rfl⟩
  have split : ∀ f : ℕ → ℕ,
      ∏ p ∈ S, f p = (∏ p ∈ C, f p) * ((∏ p ∈ A, f p) * ∏ p ∈ P, f p) := by
    intro f
    rw [hA, hP, prod_filter_mul_prod_filter_not, hC, hN, prod_filter_mul_prod_filter_not]
  have hCS : ∀ p ∈ C, p ∈ S ∧ q p ≤ K := by
    intro p hp; rw [hC, mem_filter] at hp; exact hp
  have hNS : ∀ p ∈ N, p ∈ S ∧ F < q p := by
    intro p hp; rw [hN, mem_filter] at hp
    exact ⟨hp.1, ((hgap p hp.1).2).resolve_left hp.2⟩
  have hAS : ∀ p ∈ A, p ∈ S ∧ F < q p ∧ p ≤ K := by
    intro p hp; rw [hA, mem_filter] at hp
    exact ⟨(hNS p hp.1).1, (hNS p hp.1).2, hp.2⟩
  have hPS : ∀ p ∈ P, p ∈ S ∧ F < p := by
    intro p hp; rw [hP, mem_filter] at hp
    exact ⟨(hNS p hp.1).1, ((hgap p (hNS p hp.1).1).1).resolve_left hp.2⟩
  have hNr : N.card ≤ r := by rw [hN]; exact (card_filter_le _ _).trans hr
  have hCr : C.card ≤ r := by rw [hC]; exact (card_filter_le _ _).trans hr
  have hAr : A.card ≤ r := by rw [hA]; exact (card_filter_le _ _).trans hNr
  have hPr : P.card ≤ r := by rw [hP]; exact (card_filter_le _ _).trans hNr
  have hKr : ∀ n, n ≤ r → K ^ n ≤ K ^ r := fun n hn => Nat.pow_le_pow_right hK hn
  -- the pieces
  obtain ⟨SC, hSC⟩ : ∃ x, x = ∏ p ∈ C, s p := ⟨_, rfl⟩
  obtain ⟨QC, hQC⟩ : ∃ x, x = ∏ p ∈ C, q p := ⟨_, rfl⟩
  obtain ⟨SA, hSA⟩ : ∃ x, x = ∏ p ∈ A, s p := ⟨_, rfl⟩
  obtain ⟨QA, hQA⟩ : ∃ x, x = ∏ p ∈ A, q p := ⟨_, rfl⟩
  obtain ⟨SP, hSP⟩ : ∃ x, x = ∏ p ∈ P, s p := ⟨_, rfl⟩
  obtain ⟨QP, hQP⟩ : ∃ x, x = ∏ p ∈ P, q p := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ x, x = ∏ p ∈ A, p := ⟨_, rfl⟩
  obtain ⟨PhA, hPhA⟩ : ∃ x, x = ∏ p ∈ A, (p - 1) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ x, x = ∏ p ∈ A, (p * q p - 1) := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ x, x = ∏ p ∈ A, (p * q p) := ⟨_, rfl⟩
  have heq' : d * (SC * (SA * SP)) = b * (QC * (QA * QP)) := by
    rw [hSC, hSA, hSP, hQC, hQA, hQP, ← split s, ← split q]; exact heq
  have hUeq : SA * PhA = U := by
    rw [hSA, hPhA, hU, ← prod_mul_distrib]
    exact prod_congr rfl (fun p hp => Nat.eq_sub_of_add_eq (hgeo p (hAS p hp).1))
  have hApeq : Ap = RA * QA := by rw [hAp, hRA, hQA, ← prod_mul_distrib]
  have hXY : (d * SC * RA) * U * SP = (b * QC * PhA) * Ap * QP := by
    calc (d * SC * RA) * U * SP = (d * (SC * (SA * SP))) * (PhA * RA) := by rw [← hUeq]; ring
      _ = (b * (QC * (QA * QP))) * (PhA * RA) := by rw [heq']
      _ = (b * QC * PhA) * Ap * QP := by rw [hApeq]; ring
  -- sizes
  have hSCb : SC ≤ K ^ (2 * r) := by
    rw [hSC, pow_mul]
    exact (prod_le_pow_card _ _ _ (fun p hp => hsq p (hCS p hp).1 (hCS p hp).2)).trans
      (Nat.pow_le_pow_right (Nat.pow_pos hK) hCr)
  have hQCb : QC ≤ K ^ r := by
    rw [hQC]; exact (prod_le_pow_card _ _ _ (fun p hp => (hCS p hp).2)).trans (hKr _ hCr)
  have hRAb : RA ≤ K ^ r := by
    rw [hRA]; exact (prod_le_pow_card _ _ _ (fun p hp => (hAS p hp).2.2)).trans (hKr _ hAr)
  have hPhAb : PhA ≤ K ^ r := by
    rw [hPhA]
    exact (prod_le_pow_card _ _ _
      (fun p hp => (Nat.sub_le p 1).trans (hAS p hp).2.2)).trans (hKr _ hAr)
  have hK3 : K ^ (3 * r) = K ^ (2 * r) * K ^ r := by rw [← pow_add]; congr 1; ring
  have hK3' : K ^ r * K ^ r ≤ K ^ (3 * r) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hK (by omega)
  have hXb : d * SC * RA ≤ d * K ^ (3 * r) := by
    rw [hK3, mul_assoc]; exact Nat.mul_le_mul_left d (Nat.mul_le_mul hSCb hRAb)
  have hYb : b * QC * PhA ≤ b * K ^ (3 * r) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left b ((Nat.mul_le_mul hQCb hPhAb).trans hK3')
  have hFX : 2 * r * (d * SC * RA) < F := by
    have h1 : 2 * r * (d * SC * RA) ≤ 2 * r * (d * K ^ (3 * r)) := Nat.mul_le_mul_left _ hXb
    have h2 : 2 * r * (d * K ^ (3 * r)) ≤ 2 * r * ((b + d) * K ^ (3 * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have hFY : 2 * r * (b * QC * PhA) < F := by
    have h1 : 2 * r * (b * QC * PhA) ≤ 2 * r * (b * K ^ (3 * r)) := Nat.mul_le_mul_left _ hYb
    have h2 : 2 * r * (b * K ^ (3 * r)) ≤ 2 * r * ((b + d) * K ^ (3 * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    omega
  -- closeness
  have cA := prod_close F A (fun p => p * q p - 1) (fun p => p * q p) (by
    intro p hp
    obtain ⟨hpS, hFq, -⟩ := hAS p hp
    have hp1 : 1 ≤ p := (hpos p hpS).1
    have hle : q p ≤ p * q p := Nat.le_mul_of_pos_left _ hp1
    obtain ⟨n, hn⟩ : ∃ n, p * q p = n + 1 := ⟨p * q p - 1, by omega⟩
    simp only [hn, Nat.add_sub_cancel]
    refine ⟨Nat.le_succ n, ?_⟩
    have : F ≤ n := by omega
    rw [Nat.mul_succ]; omega)
  have cP := prod_close F P q s (by
    intro p hp
    obtain ⟨hpS, hFp⟩ := hPS p hp
    have hg := hgeo p hpS
    have hl := hlt p hpS
    obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hg
    obtain ⟨u, rfl⟩ : ∃ u, t = F + u := ⟨t - F, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, s (F + u + 1) = q (F + u + 1) + w := ⟨_, (Nat.add_sub_cancel' hl.le).symm⟩
    rw [hw] at hg ⊢
    exact ⟨Nat.le_add_right _ _, close_pt F u w _ hg⟩)
  rw [← hU, ← hAp] at cA
  rw [← hQP, ← hSP] at cP
  have cA2 : F * Ap ≤ F * U + r * Ap :=
    cA.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hAr) _)
  have cP2 : F * SP ≤ F * QP + r * SP :=
    cP.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hPr) _)
  have hU0 : 0 < U := by
    rw [hU]
    refine prod_pos (fun p hp => ?_)
    obtain ⟨hpS, hFq, -⟩ := hAS p hp
    have hp1 : 1 ≤ p := (hpos p hpS).1
    have hle : q p ≤ p * q p := Nat.le_mul_of_pos_left _ hp1
    omega
  have hQP0 : 0 < QP := by
    rw [hQP]; exact prod_pos (fun p hp => (hpos p (hPS p hp).1).2)
  have hXeqY : d * SC * RA = b * QC * PhA :=
    close_eq _ _ U Ap QP SP F r cA.1 cA2 cP.1 cP2 hXY hU0 hQP0 hFX hFY
  have hX0 : 0 < d * SC * RA := by
    refine Nat.mul_pos (Nat.mul_pos hd ?_) ?_
    · rw [hSC]; exact prod_pos (fun p hp => lt_of_le_of_lt (Nat.zero_le _) (hlt p (hCS p hp).1))
    · rw [hRA]; exact prod_pos (fun p hp => (hpos p (hAS p hp).1).1)
  have hcancel : U * SP = Ap * QP := by
    have h' : (d * SC * RA) * (U * SP) = (d * SC * RA) * (Ap * QP) := by
      calc (d * SC * RA) * (U * SP) = (d * SC * RA) * U * SP := (mul_assoc _ _ _).symm
        _ = (b * QC * PhA) * Ap * QP := hXY
        _ = (d * SC * RA) * Ap * QP := by rw [hXeqY]
        _ = (d * SC * RA) * (Ap * QP) := mul_assoc _ _ _
    exact Nat.eq_of_mul_eq_mul_left hX0 h'
  rw [hU, hSP, hAp, hQP, hA, hP, hN] at hcancel
  exact hcancel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3.lean#L291-L335 (via LTS Wiki)
theorem key (b d r K F m : ℕ) (hK : 1 ≤ K) (hd : 0 < d) (hm0 : m ≠ 0)
    (heq : d * σ 1 m = b * m) (hr : m.primeFactors.card ≤ r)
    (hF : 2 * r * ((b + d) * K ^ (3 * r)) < F)
    (hgap : ∀ p ∈ m.primeFactors,
      (p ≤ K ∨ F < p) ∧ (p ^ m.factorization p ≤ K ∨ F < p ^ m.factorization p)) :
    let q := fun p => p ^ m.factorization p
    let N := m.primeFactors.filter (fun p => ¬ q p ≤ K)
    let A := N.filter (fun p => p ≤ K)
    let P := N.filter (fun p => ¬ p ≤ K)
    (∏ p ∈ A, (p * q p - 1)) * (∏ p ∈ P, σ 1 (q p)) =
      (∏ p ∈ A, (p * q p)) * (∏ p ∈ P, q p) := by
  have hmq : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm0
    rw [Nat.prod_factorization_eq_prod_primeFactors] at this
    exact this
  have hms : σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hm0,
      Nat.prod_factorization_eq_prod_primeFactors]
  have hmain := core b d r K F m.primeFactors (fun p => p ^ m.factorization p)
    (fun p => σ 1 (p ^ m.factorization p)) hK hd hr hF
    (fun p hp => by
      have hpo := (Nat.prime_of_mem_primeFactors hp).pos
      exact ⟨hpo, Nat.pow_pos hpo⟩)
    (fun p hp => sig_pp (Nat.prime_of_mem_primeFactors hp) _)
    (fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hv : 0 < m.factorization p :=
        hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      have hq2 : 2 ≤ p ^ m.factorization p := hpp.two_le.trans (Nat.le_self_pow hv.ne' p)
      have hg := sig_pp hpp (m.factorization p)
      obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hpp.pos; omega⟩
      rw [Nat.add_sub_cancel] at hg
      by_contra hc
      have hc' := Nat.mul_le_mul_right t (not_lt.1 hc)
      nlinarith)
    (fun p hp hqK => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hv : 0 < m.factorization p :=
        hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      have hpq : p ≤ p ^ m.factorization p := Nat.le_self_pow hv.ne' p
      have hg := sig_pp hpp (m.factorization p)
      have h1 : σ 1 (p ^ m.factorization p) ≤ σ 1 (p ^ m.factorization p) * (p - 1) :=
        Nat.le_mul_of_pos_right _ (by have := hpp.two_le; omega)
      have h2 : p * p ^ m.factorization p ≤ K * K := Nat.mul_le_mul (hpq.trans hqK) hqK
      rw [sq]; omega)
    hgap (by rw [← hms, hmq]; exact heq)
  exact hmain

end D9E1053

/-- Classify one solution whose primes and full prime powers miss the chosen interval. -/
theorem bounded_or_product {n k r K F B : ℕ} (hk : 3 ≤ k)
    (hn : Nat.IsPerfectFor n 1 k) (hr : n.primeFactors.card ≤ r)
    (hK : 2 ≤ K) (hrK : r ≤ K) (hB : B ≤ F)
    (hF : 2 * r * ((k + 1) * K ^ (3 * r)) < F)
    (hcut : ∀ x y u v : ℕ, 1 < x → 1 < y → x ≠ y → 0 < u → 0 < v →
      x.primeFactors ⊆ Iic K → y.primeFactors ⊆ Iic K →
      u.primeFactors ⊆ Iic K → v.primeFactors ⊆ Iic K →
      u * (x - 1) = v * (y - 1) → x ≤ B)
    (hgap : ∀ p ∈ n.primeFactors,
      (p ≤ K ∨ F < p) ∧ (p ^ n.factorization p ≤ K ∨ F < p ^ n.factorization p)) :
    n ≤ K ^ r ∨ ∃ m e b : ℕ, n = m * e ∧ m ≤ K ^ r ∧ m.Coprime e ∧
      k = 2 * b ∧ 2 ≤ b ∧ Odd m ∧ Nat.IsPerfectFor m 1 b ∧ Even e ∧ Nat.IsPerfectFor e 1 2 := by
  let q (p : ℕ) := p ^ n.factorization p
  let C := n.primeFactors.filter (fun p => q p ≤ K)
  let N := n.primeFactors.filter (fun p => ¬ q p ≤ K)
  let A := N.filter (fun p => p ≤ K)
  let R := N.filter (fun p => ¬ p ≤ K)
  let m := ∏ p ∈ C, q p
  let e := ∏ p ∈ N, q p
  let y := ∏ p ∈ R, q p
  have hC : C ⊆ n.primeFactors := filter_subset _ _
  have hN : N ⊆ n.primeFactors := filter_subset _ _
  have hA : A ⊆ n.primeFactors := (filter_subset _ N).trans hN
  have hR : R ⊆ n.primeFactors := (filter_subset _ N).trans hN
  have split (f : ℕ → ℕ) : (∏ p ∈ N, f p) = (∏ p ∈ A, f p) * ∏ p ∈ R, f p :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  have hme : n = m * e := by
    have h := Nat.prod_factorization_pow_eq_self hn.1.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    unfold m e C N
    rw [prod_filter_mul_prod_filter_not]
    exact h.symm
  have hcop : m.Coprime e := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro l hl
    have hne : p ≠ l := fun h => (mem_filter.mp hl).2 (h ▸ (mem_filter.mp hp).2)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hC hp))
      (Nat.prime_of_mem_primeFactors (hN hl))).mpr hne).pow_left _ |>.pow_right _
  have hmK : m ≤ K ^ r :=
    (prod_le_pow_card C q K (fun _ hp => (mem_filter.mp hp).2)).trans
      (Nat.pow_le_pow_right (by omega) ((card_le_card hC).trans hr))
  have hsig : σ 1 n = k * n := hn.2
  have hbal :
      (∏ p ∈ A, (p * q p - 1)) * (∏ p ∈ R, σ 1 (q p)) =
        (∏ p ∈ A, (p * q p)) * y :=
    D9E1053.key k 1 r K F n (by omega) (by decide) hn.1.ne'
      (by rwa [one_mul]) hr hF hgap
  have hax (p : ℕ) (hp : p ∈ A) : p ≤ K ∧ K < q p ∧ B < q p := by
    obtain ⟨hpN, hpk⟩ := mem_filter.mp hp
    have hpk' := (mem_filter.mp hpN).2
    exact ⟨hpk, lt_of_not_ge hpk',
      hB.trans_lt (((hgap p (hA hp)).2).resolve_left hpk')⟩
  have hall := narrow n K B A R hK ((card_le_card hA).trans (hr.trans hrK)) hA hR hax
    (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2) hcut hbal
  have hsY : σ 1 y = ∏ p ∈ R, σ 1 (q p) := block_sigma n R hR
  have hey : e = (∏ p ∈ A, q p) * y := split q
  by_cases hAe : A = ∅
  · have hyy : σ 1 y = y := by simpa only [hAe, prod_empty, one_mul, ← hsY] using hbal
    have hye : y = 1 := sigma_eq_self (block_pos n R hR) hyy
    have he1 : e = 1 := by rw [hey, hAe, prod_empty, hye, one_mul]
    left
    rwa [hme, he1, mul_one]
  · obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hAe
    have h2A : 2 ∈ A := (hall p hp) ▸ hp
    have ha : A = {2} := by
      ext p
      exact ⟨fun hp => mem_singleton.mpr (hall p hp), fun hp => (mem_singleton.mp hp).symm ▸ h2A⟩
    have h2N : 2 ∈ N := (mem_filter.mp h2A).1
    have h2C : 2 ∉ C := fun h => (mem_filter.mp h2N).2 (mem_filter.mp h).2
    have hmo : Odd m := block_odd n C hC h2C
    have hepos : 0 < e := block_pos n N hN
    have hE : e = q 2 * y := by rw [hey, ha, prod_singleton]
    have hev : Even e := by
      have hexp := Nat.prime_two.factorization_pos_of_dvd hn.1.ne'
        (Nat.dvd_of_mem_primeFactors (hN h2N))
      rw [hE]
      exact (Even.pow_of_ne_zero even_two hexp.ne').mul_right _
    have hq2 : σ 1 (q 2) = 2 * q 2 - 1 := by
      have hh := D9E1053.sig_pp Nat.prime_two (n.factorization 2)
      simpa [q] using Nat.eq_sub_of_add_eq hh
    have hperf : σ 1 e = 2 * e := by
      have hes : σ 1 e = ∏ p ∈ N, σ 1 (q p) := block_sigma n N hN
      rw [hes, split (fun p => σ 1 (q p)), ha, prod_singleton, hq2]
      conv_rhs => rw [hE, ← mul_assoc]
      simpa only [ha, prod_singleton] using hbal
    have heq : 2 * σ 1 m = k * m := by
      apply Nat.eq_of_mul_eq_mul_right hepos
      rw [hme, isMultiplicative_sigma.map_mul_of_coprime hcop, hperf] at hsig
      calc
        2 * σ 1 m * e = σ 1 m * (2 * e) := by ring
        _ = k * (m * e) := hsig
        _ = _ := (mul_assoc _ _ _).symm
    have hke : 2 ∣ k := (Nat.coprime_two_left.mpr hmo).dvd_of_dvd_mul_right
      (by rw [← heq]; exact dvd_mul_right _ _)
    obtain ⟨b,hb⟩ := hke
    rw [hb, mul_assoc] at heq
    exact Or.inr ⟨m,e,b,hme,hmK,hcop,hb,by omega,hmo,
      ⟨hmo.pos,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq⟩,hev,hepos,hperf⟩

/-- Kanold-type decomposition for bounded width, conditional only on the S-unit input. -/
theorem fixed_width (h3 : H3) (k r : ℕ) (hk : 3 ≤ k) :
    ∃ L : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k → n.primeFactors.card ≤ r →
      n ≤ L ∨ ∃ m e b : ℕ, n = m * e ∧ m ≤ L ∧ m.Coprime e ∧ k = 2 * b ∧ 2 ≤ b ∧
        Odd m ∧ Nat.IsPerfectFor m 1 b ∧ Even e ∧ Nat.IsPerfectFor e 1 2 := by
  classical
  unfold H3 at h3
  choose B hB using h3
  let g (x : ℕ) := 2 * r * ((k + 1) * x ^ (3*r)) + B x + 1
  obtain ⟨K, -, hK⟩ := finite_gap g (2*r) (r+2)
  refine ⟨K ^ r, fun n hn hr => ?_⟩
  let S := n.primeFactors ∪ n.primeFactors.image (fun p => p ^ n.factorization p)
  have hS : S.card ≤ 2 * r := by
    unfold S
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hr (card_image_le.trans hr))
  obtain ⟨x, hx, hxk, hgap⟩ := hK S hS
  have hle := Nat.pow_le_pow_left hxk r
  have hsplit := bounded_or_product (K := x) (F := g x) hk hn hr (by omega) (by omega)
    (show B x ≤ g x from by unfold g; omega) (by unfold g; omega) (hB x)
    (fun _ hp => ⟨hgap _ (mem_union_left _ hp), hgap _ (mem_union_right _ (mem_image_of_mem _ hp))⟩)
  rcases hsplit with h | ⟨m,e,b,hme,hm,rest⟩
  · exact Or.inl (h.trans hle)
  · exact Or.inr ⟨m,e,b,hme,hm.trans hle,rest⟩

lemma suffices_bounds (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ k ≥ 3, {n : ℕ | Nat.IsPerfectFor n 1 k}.Finite := by
  intro k hk
  obtain ⟨r,hr⟩ := h1 k hk
  obtain ⟨L,hL⟩ := fixed_width h3 k r hk
  have hb : ∃ D : ℕ, ∀ b m e : ℕ, 2 ≤ b → Odd m → Nat.IsPerfectFor m 1 b →
      Even e → Nat.IsPerfectFor e 1 2 → e ≤ D := by
    by_cases h : ∃ b m : ℕ, 2 ≤ b ∧ Odd m ∧ Nat.IsPerfectFor m 1 b
    · obtain ⟨D, hD⟩ := (h2 h).bddAbove
      exact ⟨D, fun _ _ _ _ _ _ he hp => hD ⟨he,hp⟩⟩
    · exact ⟨0, fun b m _ hb hm hp => (h ⟨b,m,hb,hm,hp⟩).elim⟩
  obtain ⟨D,hD⟩ := hb
  refine (Set.finite_Iic (max L (L * D))).subset ?_
  intro n hn
  rcases hL n hn (hr n hn) with h | ⟨m,e,b,he,hm,-,-,hb,hmo,hmp,hev,hep⟩
  · exact h.trans (le_max_left _ _)
  · rw [he]
    exact (Nat.mul_le_mul hm (hD b m e hb hmo hmp hev hep)).trans (le_max_right _ _)

lemma sigma_two (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_of_one_le (x := (2 : ℕ)) (by decide) (a + 1)

lemma balance {n k : ℕ} (hn : Nat.IsPerfectFor n 1 k) :
    let a := n.factorization 2
    let m := n / 2 ^ a
    (2 ^ (a + 1) - 1) * σ 1 m = (k * 2 ^ a) * m := by
  let a := n.factorization 2
  let m := n / 2 ^ a
  have hcp : Nat.Coprime (2 ^ a) m := (Nat.coprime_ordCompl Nat.prime_two hn.1.ne').pow_left _
  have he : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h : σ 1 n = k * n := hn.2
  rw [← he, isMultiplicative_sigma.map_mul_of_coprime hcp, sigma_two, ← mul_assoc] at h
  exact h

/-- Euler’s argument shows that the odd part of an even perfect number is prime.
If it shares a prime with a fixed odd integer, its size is therefore bounded. -/
lemma coprime_or_small {e m : ℕ} (ho : Odd m) (hev : Even e)
    (he : Nat.IsPerfectFor e 1 2) : Nat.Coprime m e ∨ e ≤ (m+1)*m := by
  let a := e.factorization 2
  let p := e / 2 ^ a
  let t := 2 ^ (a + 1) - 1
  have hde : 2 ^ a * p = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hp : 0 < p := Nat.ordCompl_pos 2 he.1.ne'
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd he.1.ne' hev.two_dvd
  have hpow : 2 ≤ 2 ^ a := Nat.le_self_pow ha.ne' 2
  have ht : t + 1 = 2 * 2 ^ a := by unfold t; rw [pow_succ']; omega
  have hbal : t * σ 1 p = 2 * 2 ^ a * p := balance he
  have hs : t * (∑ d ∈ p.properDivisors, d) = p := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      mul_add, ← ht, add_mul, one_mul] at hbal
    omega
  have hpd : (∑ d ∈ p.properDivisors, d) ∣ p :=
    Dvd.intro t ((mul_comm _ _).trans hs)
  have hsum : (∑ d ∈ p.properDivisors, d) = 1 := by
    rcases Nat.sum_properDivisors_dvd hpd with h | h
    · exact h
    · rw [h] at hs
      have ht1 : t = 1 := Nat.eq_of_mul_eq_mul_right hp (hs.trans (one_mul p).symm)
      omega
  have hprime := Nat.sum_properDivisors_eq_one_iff_prime.mp hsum
  rw [hsum, mul_one] at hs
  by_cases hpm : p ∣ m
  · have hle := Nat.le_of_dvd ho.pos hpm
    right
    rw [← hde]
    exact Nat.mul_le_mul (by omega) hle
  · left
    rw [← hde]
    exact ((Nat.coprime_two_right.mpr ho).pow_right _).mul_right
      (hprime.coprime_iff_not_dvd.mpr hpm).symm

/-- Both arithmetic hypotheses are necessary, independently of the S-unit input. -/
lemma necessary (h : ∀ k ≥ 3, {n : ℕ | Nat.IsPerfectFor n 1 k}.Finite) : H1 ∧ H2 := by
  constructor
  · intro k hk
    obtain ⟨r,hr⟩ := ((h k hk).image (fun n => n.primeFactors.card)).bddAbove
    exact ⟨r, fun n hn => hr ⟨n,hn,rfl⟩⟩
  · rintro ⟨b,m,hb,ho,hm⟩
    obtain ⟨D,hD⟩ := (h (2*b) (by omega)).bddAbove
    refine (Set.finite_Iic (max D ((m+1)*m))).subset ?_
    rintro e ⟨hev,he⟩
    rcases coprime_or_small ho hev he with hc | hsmall
    · have hp : Nat.IsPerfectFor (m * e) 1 (2*b) := by
        refine ⟨Nat.mul_pos hm.1 he.1, ?_⟩
        change σ 1 (m * e) = 2 * b * (m * e)
        rw [isMultiplicative_sigma.map_mul_of_coprime hc,
          show σ 1 m = b * m from hm.2, show σ 1 e = 2 * e from he.2]
        ring
      exact ((Nat.le_mul_of_pos_left e hm.1).trans (hD hp)).trans (le_max_left _ _)
    · exact hsmall.trans (le_max_right _ _)

theorem criterion (h3 : H3) :
    (∀ k ≥ 3, {n : ℕ | Nat.IsPerfectFor n 1 k}.Finite) ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => suffices_bounds h.1 h.2 h3⟩

theorem main : H1 → H2 → H3 → type_of% @Erdos1053.erdos_1053.variants.guy := by
  intro h1 h2 h3
  exact (criterion h3).mpr ⟨h1,h2⟩

end OMA.R_Erdos1053_erdos_1053_variants_guy_R3
