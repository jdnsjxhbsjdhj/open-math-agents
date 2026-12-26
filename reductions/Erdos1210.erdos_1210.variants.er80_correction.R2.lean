import FormalConjectures.ErdosProblems.«1210»
import Mathlib

/-! # A small-prime divisibility reduction for Erdős Problem 1210 -/

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R2

open Finset Nat

private lemma filter_prime_eq (s : Finset ℕ) :
    s.filter (fun p => _root_.Prime p) = s.filter Nat.Prime := by
  ext p
  simp only [mem_filter, Nat.prime_iff]

private lemma gap_one_or_prime {n m q : ℕ}
    (hd : ∀ p : ℕ, Nat.Prime p → p ^ 2 ≤ m - n → p ∣ n)
    (hnq : n < q) (hqm : q ≤ m) (hq : Nat.Prime q) : q - n = 1 ∨ Nat.Prime (q - n) := by
  by_cases h1 : q - n = 1
  · exact Or.inl h1
  right
  by_contra hp
  have hpos : 0 < q - n := by omega
  have htwo : 2 ≤ q - n := by omega
  have hprime : Nat.Prime (minFac (q - n)) := minFac_prime h1
  have hsquare : minFac (q - n) ^ 2 ≤ m - n :=
    (minFac_sq_le_self hpos hp).trans (by omega)
  have hdiv := Nat.dvd_add (hd _ hprime hsquare) (minFac_dvd (q - n))
  have hdivq : minFac (q - n) ∣ q := by simpa [Nat.add_sub_of_le hnq.le] using hdiv
  rcases (Nat.dvd_prime hq).mp hdivq with he | he
  · exact hprime.ne_one he
  · have hlt := (not_prime_iff_minFac_lt htwo).mp hp
    omega

private lemma sum_insert_le_add_one (s : Finset ℕ) (a : ℕ) (ha : 1 ≤ a) :
    (∑ p ∈ insert a s, (1 / (p : ℝ))) ≤ (∑ p ∈ s, (1 / (p : ℝ))) + 1 := by
  by_cases hm : a ∈ s
  · rw [insert_eq_of_mem hm]
    linarith
  · rw [sum_insert hm]
    have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hpos : (0 : ℝ) < (a : ℝ) := by linarith
    have hval : 1 / (a : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hpos).2
      simpa using ha'
    linarith

/-- The estimate on intervals whose starting point is divisible by all primes up to
    the square root of the interval length. -/
def H1 : Prop :=
  ∀ n m : ℕ, n < m → (∀ p : ℕ, Nat.Prime p → p ^ 2 ≤ m - n → p ∣ n) →
    ∑ q ∈ (Ioc n m).filter Nat.Prime, (1 / ((q : ℝ) - n)) <
      (∑ p ∈ (range (m - n)).filter Nat.Prime, (1 / (p : ℝ))) + 3

/-- The uniform estimate for intervals with an obstruction to the small-prime
    divisibility condition. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n m : ℕ, n < m →
    (∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ≤ m - n ∧ ¬ p ∣ n) →
    ∑ q ∈ (Ioc n m).filter Nat.Prime, (1 / ((q : ℝ) - n)) <
      (∑ p ∈ (range (m - n)).filter Nat.Prime, (1 / (p : ℝ))) + C

/-- Shift the primes to their gaps. Apart from 1 and the right endpoint, all gaps
    occur in the comparison sum. Each exceptional gap contributes at most 1. -/
theorem h1_proved : H1 := by
  intro n m hnm hd
  classical
  let s := (Ioc n m).filter Nat.Prime
  let t := (range (m - n)).filter Nat.Prime
  have hmem (q : ℕ) (hq : q ∈ s) : (n < q ∧ q ≤ m) ∧ Nat.Prime q := by
    simpa only [s, mem_filter, mem_Ioc] using hq
  have hsum : (∑ q ∈ s, (1 / ((q : ℝ) - n))) =
      ∑ p ∈ s.image (fun q => q - n), (1 / (p : ℝ)) := by
    rw [sum_image]
    · apply sum_congr rfl
      intro q hq
      rw [Nat.cast_sub (hmem q hq).1.1.le]
    · intro a ha b hb he
      have ha' := (hmem a ha).1.1
      have hb' := (hmem b hb).1.1
      change a - n = b - n at he
      omega
  have hsub : s.image (fun q => q - n) ⊆ insert 1 (insert (m - n) t) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨⟨hnq, hqm⟩, hqp⟩ := hmem q hq
    rcases gap_one_or_prime hd hnq hqm hqp with he | hprime
    · exact mem_insert.mpr (Or.inl he)
    · refine mem_insert.mpr (Or.inr ?_)
      by_cases he : q - n = m - n
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    hsub (by intro p _ _; positivity)
  have hleft := sum_insert_le_add_one (insert (m - n) t) 1 le_rfl
  have hright := sum_insert_le_add_one t (m - n) (by omega)
  change (∑ q ∈ s, (1 / ((q : ℝ) - n))) < (∑ p ∈ t, (1 / (p : ℝ))) + 3
  rw [hsum]
  linarith

/-- The larger of the two constants works, according to whether there is a
    small prime failing to divide the starting point. -/
theorem main : H1 → H2 → type_of% @Erdos1210.erdos_1210.variants.er80_correction := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 3 C, ?_⟩
  intro n m hnm
  simp only [filter_prime_eq]
  by_cases h : ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ≤ m - n ∧ ¬ p ∣ n
  · exact (hC n m hnm h).trans_le (add_le_add le_rfl (le_max_right 3 C))
  · have hd : ∀ p : ℕ, Nat.Prime p → p ^ 2 ≤ m - n → p ∣ n := by
      intro p hp hs
      by_contra hn
      exact h ⟨p, hp, hs, hn⟩
    exact (h1 n m hnm hd).trans_le (add_le_add le_rfl (le_max_left 3 C))

end OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R2
