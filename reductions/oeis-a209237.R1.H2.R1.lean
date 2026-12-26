import OMAReductions.R_oeis_a209237_R1

-- Credit: @kumagi
-- Source: https://oeis.org/A005153 (practical numbers and the Stewart criterion)

/-!
A prefix test involving only prime divisors replaces the subset-sum search.
For d = p*b with p the least prime divisor, the prefix below d contains
two disjoint blocks: the prefix below b, and b times the prefix below p.
This gives the composite inequalities, and hence completeness all the way
to the sum of divisors.

At a first dyadic multiple q, the failed prime test at q/2 locates an
obstruction p. We distinguish p larger than its cofactor from p at most
its cofactor. Both remaining interval problems use integer arithmetic.
-/

namespace OMA.R_oeis_a209237_R1_H2_R1

open Finset OMA.S_oeis_a209237

/-- The obstructing prime exceeds the entire cofactor. -/
def H1 : Prop :=
  ∀ p a : ℕ, Nat.Prime p → 0 < a → a < p →
  (∑ d ∈ a.divisors, d) + 1 < p →
  p ≤ (∑ d ∈ (2*a).divisors with d < p, d) + 1 →
  let good (x : ℕ) := 0 < x ∧ ∀ p ∈ x.divisors, Nat.Prime p →
      p ≤ (∑ d ∈ x.divisors with d < p, d) + 1
  let q := 2*(p*a)
  let n := ((range q).filter good).card
  128 < q → good q → 6 ≤ n →
  (∀ x ∈ range q, good x → 69 * x * Nat.log 2 x < 100 * n * (q-x)) →
  ∃ x ∈ range q, good x ∧ q^n < x^(n+1)

/-- The obstruction occurs at or below the cofactor. -/
def H2 : Prop :=
  ∀ p a : ℕ, Nat.Prime p → 0 < a → p ≤ a →
  (∑ d ∈ a.divisors with d < p, d) + 1 < p →
  p ≤ (∑ d ∈ (2*a).divisors with d < p, d) + 1 →
  let good (x : ℕ) := 0 < x ∧ ∀ p ∈ x.divisors, Nat.Prime p →
      p ≤ (∑ d ∈ x.divisors with d < p, d) + 1
  let q := 2*(p*a)
  let n := ((range q).filter good).card
  128 < q → good q → 6 ≤ n →
  (∀ x ∈ range q, good x → 69 * x * Nat.log 2 x < 100 * n * (q-x)) →
  ∃ x ∈ range q, good x ∧ q^n < x^(n+1)

theorem complete_sums (s : Finset ℕ)
    (h : ∀ d ∈ s, d ≤ (∑ t ∈ s with t < d, t) + 1) :
    ∀ z ≤ ∑ d ∈ s, d, ∃ t ⊆ s, t.sum id = z := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro z hz
    simp at hz
    exact ⟨∅, by simp, by simp [hz]⟩
  | insert a s ha ih =>
    have notin : a ∉ s := fun m => (lt_irrefl a) (ha a m)
    have step (d : ℕ) (hd : d ≤ a) :
        (insert a s).filter (· < d) = s.filter (· < d) := by
      rw [filter_insert, if_neg (not_lt.mpr hd)]
    have gap := h a (mem_insert_self _ _)
    rw [step _ le_rfl, filter_true_of_mem ha] at gap
    have old := ih (by
      intro d hd
      rw [← step d (ha d hd).le]
      exact h d (mem_insert_of_mem hd))
    intro z hz
    rw [sum_insert notin] at hz
    by_cases small : z ≤ ∑ d ∈ s, d
    · obtain ⟨t, ht, eq⟩ := old z small
      exact ⟨t, ht.trans (subset_insert _ _), eq⟩
    obtain ⟨t, ht, eq⟩ := old (z-a) (by omega)
    refine ⟨insert a t, insert_subset_insert a ht, ?_⟩
    rw [sum_insert (fun m => notin (ht m)), eq, id_eq]
    omega

theorem prefix_from_primes {x : ℕ} (hx : 0 < x)
    (h : ∀ p ∈ x.divisors, Nat.Prime p → p ≤ (∑ d ∈ x.divisors with d < p, d) + 1)
    (d : ℕ) (hd : d ∈ x.divisors) : d ≤ (∑ t ∈ x.divisors with t < d, t) + 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · omega
    let p := d.minFac
    have pr : Nat.Prime p := Nat.minFac_prime one
    obtain ⟨b, he⟩ : p ∣ d := Nat.minFac_dvd _
    have hdp := Nat.pos_of_mem_divisors hd
    have bp : 0 < b := Nat.pos_of_mul_pos_left (he ▸ hdp : 0 < p*b)
    have bd : b < d := by rw [he]; exact lt_mul_of_one_lt_left bp pr.one_lt
    have dd := (Nat.mem_divisors.mp hd).1
    have bx : b ∣ x := dvd_trans (show b ∣ d from ⟨p, he.trans (mul_comm _ _)⟩) dd
    have px : p ∣ x := dvd_trans (Nat.minFac_dvd d) dd
    have bnd := ih b bd (Nat.mem_divisors.mpr ⟨bx, hx.ne'⟩)
    have pnd := h p (Nat.mem_divisors.mpr ⟨px, hx.ne'⟩) pr
    let S (r : ℕ) := x.divisors.filter (· < r)
    let f : ℕ → ℕ := fun t => b*t
    have lower (t : ℕ) (ht : t ∈ S p) : b ≤ f t :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors (mem_filter.mp ht).1)
    have dis : Disjoint (S b) ((S p).image f) := by
      refine disjoint_left.mpr ?_
      intro u hu hv
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
      exact (not_lt.mpr (lower t ht)) (mem_filter.mp hu).2
    have sub : S b ∪ (S p).image f ⊆ S d := by
      intro u hu
      rcases mem_union.mp hu with h1 | h2
      · obtain ⟨hm, hlt⟩ := mem_filter.mp h1
        exact mem_filter.mpr ⟨hm, hlt.trans bd⟩
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h2
      obtain ⟨hm, hlt⟩ := mem_filter.mp ht
      have cop : Nat.Coprime b t :=
        (Nat.coprime_of_lt_minFac (Nat.pos_of_mem_divisors hm).ne' hlt).coprime_dvd_left
          (show b ∣ d from ⟨p, he.trans (mul_comm _ _)⟩)
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨cop.mul_dvd_of_dvd_of_dvd bx (Nat.mem_divisors.mp hm).1, hx.ne'⟩, ?_⟩
      exact (Nat.mul_lt_mul_of_pos_left hlt bp).trans_eq ((mul_comm b p).trans he.symm)
    have lb := sum_le_sum_of_subset (f := fun t : ℕ => t) sub
    have inj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left bp e
    rw [sum_union dis, sum_image inj.injOn] at lb
    change (∑ t ∈ S b, t) + (∑ t ∈ S p, b*t) ≤ ∑ t ∈ S d, t at lb
    rw [← mul_sum] at lb
    change b ≤ (∑ t ∈ S b, t) + 1 at bnd
    change p ≤ (∑ t ∈ S p, t) + 1 at pnd
    change d ≤ (∑ t ∈ S d, t) + 1
    have hp := Nat.mul_le_mul_left b pnd
    rw [mul_add, mul_one, mul_comm b p, ← he] at hp
    omega

theorem practical_iff_test (x : ℕ) : IsPractical x ↔ 0 < x ∧ ∀ p ∈ x.divisors, Nat.Prime p →
      p ≤ (∑ d ∈ x.divisors with d < p, d) + 1 := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    intro p hp pr
    have px := Nat.le_of_dvd hx (Nat.mem_divisors.mp hp).1
    obtain ⟨t, ht, eq⟩ := h (p-1) (by omega)
    have sub : t ⊆ x.divisors.filter (· < p) := by
      intro u hu
      have le : u ≤ t.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
      exact mem_filter.mpr ⟨ht hu, by have := pr.pos; omega⟩
    have le := sum_le_sum_of_subset (f := id) sub
    rw [eq] at le
    simp only [id_eq] at le
    omega
  · rintro ⟨hx, test⟩
    refine ⟨hx, ?_⟩
    intro z hz
    apply complete_sums x.divisors (prefix_from_primes hx test)
    exact hz.trans (single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hx.ne'⟩))

theorem odd_practical {x : ℕ} (hx : Odd x) (h : IsPractical x) : x = 1 := by
  by_contra hn
  let p := x.minFac
  have pr : Nat.Prime p := Nat.minFac_prime hn
  have px : p ∈ x.divisors := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, h.1.ne'⟩
  have hp := ((practical_iff_test x).mp h).2 p px pr
  have sub : x.divisors.filter (· < p) ⊆ {1} := by
    intro d hd
    obtain ⟨hm, hl⟩ := mem_filter.mp hd
    have := Nat.pos_of_mem_divisors hm
    apply mem_singleton.mpr
    by_contra ne
    exact (not_lt.mpr (Nat.minFac_le_of_dvd (by omega) (Nat.mem_divisors.mp hm).1)) hl
  have le := sum_le_sum_of_subset (f := fun t : ℕ => t) sub
  rw [sum_singleton] at le
  have pe : p = 2 := by have := pr.two_le; omega
  exact (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (pe ▸ (Nat.mem_divisors.mp px).1))

theorem missing_prime {y : ℕ} (hy : 0 < y) (h : ¬ IsPractical y) :
    ∃ p ∈ y.divisors, Nat.Prime p ∧ (∑ d ∈ y.divisors with d < p, d) + 1 < p := by
  rw [practical_iff_test] at h
  push Not at h
  exact h hy

/-- Every divisor of p*a below p divides a. -/
theorem strip_prime {p a : ℕ} (hp : Nat.Prime p) (ha : 0 < a) :
    (p*a).divisors.filter (· < p) = a.divisors.filter (· < p) := by
  ext d
  rw [mem_filter, mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨dvd, ne⟩, lt⟩
    have pos := Nat.pos_of_dvd_of_pos dvd (Nat.mul_pos hp.pos ha)
    have cop := hp.coprime_iff_not_dvd.mpr (fun h => lt.not_ge (Nat.le_of_dvd pos h))
    exact ⟨⟨cop.symm.dvd_of_dvd_mul_left dvd, ha.ne'⟩, lt⟩
  · rintro ⟨⟨dvd, _⟩, lt⟩
    exact ⟨⟨dvd_mul_of_dvd_right dvd _, (Nat.mul_pos hp.pos ha).ne'⟩, lt⟩

theorem int_gap {x n q : ℕ} (hx : 0 < x) (hxq : x < q)
    (h : x * Real.log x < (n : ℝ) * (q - (x : ℝ))) :
    69 * x * Nat.log 2 x < 100 * n * (q - x) := by
  have bound : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have lg := Real.log_le_log (by positivity) bound
  rw [Real.log_pow] at lg
  have low : (69 : ℝ) ≤ 100 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have est : (69 : ℝ) * Nat.log 2 x ≤ 100 * Real.log x := by
    nlinarith [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) (Nat.log 2 x))]
  have goal : (69 : ℝ) * x * Nat.log 2 x < 100 * n * ((q : ℝ) - x) := by
    nlinarith [mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (α := ℝ) x)]
  rw [← Nat.cast_sub hxq.le] at goal
  exact_mod_cast goal

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem small_endpoints :
    let good (x : ℕ) := 0 < x ∧ ∀ p ∈ x.divisors, Nat.Prime p →
      p ≤ (∑ d ∈ x.divisors with d < p, d) + 1
    ∀ q ∈ range 129, good q →
      let n := ((range q).filter good).card
      6 ≤ n → ∃ x ∈ range q, good x ∧ q^n < x^(n+1) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a209237_R1.H2 := by
  classical
  intro h1 h2 m k hm hq hmin
  cases k with
  | zero =>
    rw [pow_zero, one_mul] at hq
    have e := odd_practical hm hq
    subst m
    intro q₀ n₀ hn
    have le := Nat.count_le (p := IsPractical) (n := 1)
    change 6 ≤ Nat.count IsPractical 1 at hn
    omega
  | succ k =>
    have bad := hmin k (by omega)
    rw [pow_succ', mul_assoc] at hq ⊢
    have hy : 0 < 2^k*m := Nat.pos_of_mul_pos_left hq.1
    obtain ⟨p, hp, pr, fail⟩ := missing_prime hy bad
    obtain ⟨a, eq⟩ := (Nat.mem_divisors.mp hp).1
    rw [eq] at fail hq hy ⊢
    have ha : 0 < a := Nat.pos_of_mul_pos_left hy
    rw [strip_prime pr ha] at fail
    have step := ((practical_iff_test _).mp hq).2 p
      (Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_mul_right p a) 2, hq.1.ne'⟩) pr
    rw [mul_left_comm 2 p a, strip_prime pr (by omega)] at step
    let good (x : ℕ) := 0 < x ∧ ∀ p ∈ x.divisors, Nat.Prime p →
      p ≤ (∑ d ∈ x.divisors with d < p, d) + 1
    let q := 2*(p*a)
    let n := ((range q).filter good).card
    have eqn : Nat.count IsPractical q = n := by
      rw [Nat.count_eq_card_filter_range]
      unfold n
      congr 1
      exact filter_congr (fun x _ => practical_iff_test x)
    intro q₀ n₀ hn hard
    change 6 ≤ Nat.count IsPractical q at hn
    change ∀ x < q, IsPractical x → x * Real.log x <
      (Nat.count IsPractical q : ℝ) * (q - (x : ℝ)) at hard
    change ∃ x < q, IsPractical x ∧ q^(Nat.count IsPractical q) < x^(Nat.count IsPractical q+1)
    rw [eqn] at hn hard ⊢
    have gaps : ∀ x ∈ range q, good x → 69 * x * Nat.log 2 x < 100 * n * (q-x) := by
      intro x hx hg
      have hxq := mem_range.mp hx
      exact int_gap hg.1 hxq (hard x hxq ((practical_iff_test x).mpr hg))
    have goodq : good q := (practical_iff_test q).mp hq
    suffices ∃ x ∈ range q, good x ∧ q^n < x^(n+1) by
      obtain ⟨x, hx, hg, he⟩ := this
      exact ⟨x, mem_range.mp hx, (practical_iff_test x).mpr hg, he⟩
    by_cases large : 128 < q
    · rcases lt_or_ge a p with lt | ge
      · rw [filter_true_of_mem (fun d hd => (Nat.le_of_dvd ha
          (Nat.mem_divisors.mp hd).1).trans_lt lt)] at fail
        exact h1 p a pr ha lt fail step large goodq hn gaps
      · exact h2 p a pr ha ge fail step large goodq hn gaps
    exact small_endpoints q (mem_range.mpr (by omega)) goodq hn

end OMA.R_oeis_a209237_R1_H2_R1
