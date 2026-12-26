import OMAReductions.R_Erdos971_erdos_971_R1

/-! Third-order inclusion-exclusion for prime occupancy at 1.05 times the natural scale.
The three estimates concern ordered tuples of distinct primes. Only the first
moment needs no information about correlations between primes. -/

namespace OMA.R_Erdos971_erdos_971_R1_H2_R2

open Filter Finset
open scoped Classical

/-- First moment upper bound, accessible by the prime number theorem. -/
def H1 : Prop :=
  ∀ᶠ d : ℕ in atTop,
    let x := (1 + (1 : ℝ) / 20) * (d.totient : ℝ) * Real.log (d : ℝ)
    let hits := fun a : ℕ => ((range (⌊x⌋₊ + 1)).filter
      (fun p => p.Prime ∧ p ≡ a [MOD d])).card
    10 * (∑ a ∈ (range d).filter (fun a => a.Coprime d), (hits a : ℝ)) ≤ 11 * d.totient

/-- Lower bound on ordered pairs in a common reduced class. -/
def H2 : Prop :=
  ∀ᶠ d : ℕ in atTop,
    let x := (1 + (1 : ℝ) / 20) * (d.totient : ℝ) * Real.log (d : ℝ)
    let hits := fun a : ℕ => ((range (⌊x⌋₊ + 1)).filter
      (fun p => p.Prime ∧ p ≡ a [MOD d])).card
    9 * (d.totient : ℝ) ≤
    10 * ∑ a ∈ (range d).filter (fun a => a.Coprime d), (hits a : ℝ) * ((hits a : ℝ) - 1)

/-- Upper bound on ordered triples in a common reduced class. -/
def H3 : Prop :=
  ∀ᶠ d : ℕ in atTop,
    let x := (1 + (1 : ℝ) / 20) * (d.totient : ℝ) * Real.log (d : ℝ)
    let hits := fun a : ℕ => ((range (⌊x⌋₊ + 1)).filter
      (fun p => p.Prime ∧ p ≡ a [MOD d])).card
    2 * (∑ a ∈ (range d).filter (fun a => a.Coprime d),
    (hits a : ℝ) * ((hits a : ℝ) - 1) * ((hits a : ℝ) - 2)) ≤ 3 * d.totient

lemma cubic (n : ℕ) :
    6 + 3 * ((n : ℝ) * (n - 1)) ≤
    6 * (n : ℝ) + (n : ℝ) * (n - 1) * (n - 2) + 6 * (if n = 0 then 1 else 0) := by
  by_cases h : n ≤ 2
  · interval_cases n <;> norm_num
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast Nat.lt_of_not_ge h
  rw [if_neg (show n ≠ 0 by omega)]
  have hprod : 0 ≤ ((n : ℝ) - 1) * (n - 2) * (n - 3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos971_erdos_971_R1.H2 := by
  intro h₁ h₂ h₃
  refine ⟨20, 10, by decide, by decide, ?_⟩
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop 1] with d hmean hpairs htrip hd
  let U := (range d).filter (fun a => a.Coprime d)
  let x := (1 + (1 : ℝ) / 20) * (d.totient : ℝ) * Real.log (d : ℝ)
  let hits := fun a : ℕ => ((range (⌊x⌋₊ + 1)).filter
      (fun p => p.Prime ∧ p ≡ a [MOD d])).card
  have hu : U.card = d.totient := by
    simp only [U, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hs := sum_le_sum (s := U) (fun a _ => cubic (hits a))
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hu,
    ← sum_filter] at hs
  have hb : (d.totient : ℝ) ≤ 10 *
      ((U.filter (fun a => hits a = 0)).card : ℝ) := by
    change 10 * (∑ a ∈ U, (hits a : ℝ)) ≤ 11 * d.totient at hmean
    change 9 * (d.totient : ℝ) ≤ 10 * ∑ a ∈ U,
      (hits a : ℝ) * ((hits a : ℝ) - 1) at hpairs
    change 2 * (∑ a ∈ U, (hits a : ℝ) * ((hits a : ℝ) - 1) *
      ((hits a : ℝ) - 2)) ≤ 3 * d.totient at htrip
    linarith! only [hs, hmean, hpairs, htrip]
  apply le_trans (show d.totient ≤ 10 *
    (U.filter (fun a => hits a = 0)).card by exact_mod_cast hb)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  obtain ⟨ha, hz⟩ := mem_filter.mp ha
  obtain ⟨har, hac⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨har, hac, ?_⟩
  intro p hp he
  simp only [Nat.cast_ofNat]
  change x < (p : ℝ)
  by_contra! hle
  have hc : 0 ≤ x := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
    unfold x
    positivity
  have hm : p ∈ (range (⌊x⌋₊ + 1)).filter
      (fun q => q.Prime ∧ q ≡ a [MOD d]) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hc).mpr hle)), hp, he⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨p, hm⟩)) hz

end OMA.R_Erdos971_erdos_971_R1_H2_R2
