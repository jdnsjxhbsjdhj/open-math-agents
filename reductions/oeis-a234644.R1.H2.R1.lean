import OMAReductions.R_oeis_a234644_R1

/-!
# Reduction of `oeis-a234644.R1.H2`

We reduce the open hypothesis `OMA.R_oeis_a234644_R1.H2` (infinitely many primes `p > 7` for which
`q(p) - 1` has no proper odd prime divisor) into two independent statements:

- `H1`: the classical subexponential upper bound `q(n) ≤ exp(2√n)` for all `n : ℕ`;
- `H2`: infinitely many primes `p ≥ 29` such that `q(p) - 1` has no odd prime divisor
  `d ≤ exp(√p)`.

Equivalence preservation: for every integer `n ≥ 26` (in particular every prime `p ≥ 29`),
`q(n) - 1 > exp(√n)` (as `q(n) ~ exp(π√(n/3)) / (4 · 3^(1/4) n^(3/4))`), so no prime value
`q(p) - 1` with `p ≥ 29` can be divisible by a prime `d ≤ exp(√p)`. Conversely, by Euler's
pentagonal number theorem mod 2, `q(p)` is even for every prime `p > 7`, so `q(p) - 1` is odd
and `≥ 2`; any proper odd prime divisor `d` of `q(p) - 1` yields a factorization `q(p) - 1 = d * c`
with `2 ≤ min d c`, whose least prime factor `r` is odd, divides `q(p) - 1`, and satisfies
`r² ≤ q(p) - 1 < q(p) ≤ exp(2√p)`, hence `r ≤ exp(√p)`.
-/

namespace OMA.R_oeis_a234644_R1_H2_R1

open OMA.S_oeis_a234644 PowerSeries Finset
open scoped PowerSeries.WithPiTopology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a234530.R1.H1.lean (via LTS Wiki)
private lemma distincts_mod_two :
    PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ZMod 2)) =
      PowerSeries.pentagonalSeries (ZMod 2) := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (m := 2) (by norm_num)
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have two : (2 : (ZMod 2)⟦X⟧) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := rfl
    calc
      (2 : (ZMod 2)⟦X⟧) = C (2 : ZMod 2) := (map_ofNat C 2).symm
      _ = 0 := by rw [h0, map_zero]
  have hf : (fun i : ℕ => ∑ j ∈ range 2, (X : (ZMod 2)⟦X⟧) ^ ((i + 1) * j)) =
      fun i => 1 - X ^ (i + 1) := by
    funext i
    simp only [sum_range_succ, sum_range_zero, mul_zero, pow_zero, mul_one, zero_add]
    linear_combination (X : (ZMod 2)⟦X⟧) ^ (i + 1) * two
  rw [hf] at h1
  have := h1.unique h2
  simpa [Nat.Partition.countRestricted_two] using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a234530.R1.H1.lean (via LTS Wiki)
private lemma not_pentagonal (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : p ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  have h := two_mul_natCast_pentagonal k
  rw [hk] at h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ k * (3 * k - 1) := ⟨2, by linarith⟩
  have hp8 : (8 : ℤ) ≤ p := by exact_mod_cast h7
  rcases hpz.dvd_or_dvd hdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    have h2 : 2 = t * (3 * (p * t) - 1) := by
      have hp0 : (p : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hp0
      linarith
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hb : (p : ℤ) * t ≤ -8 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -t - 1)
        (by linarith : (0 : ℤ) ≤ -(3 * (p * t) - 1) - 25)]
    · simp at h2
    · have hb : 8 ≤ (p : ℤ) * t := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ t - 1)
        (by linarith : (0 : ℤ) ≤ (3 * (p * t) - 1) - 23)]
  · have h2 : 2 = k * t := by
      have hp0 : (p : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hp0
      rw [ht] at h
      linarith
    have hk2 : k ∣ 2 := ⟨t, h2⟩
    have hb : k.natAbs ∣ 2 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hk2
    have hle : k.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) hb
    have : -2 ≤ k ∧ k ≤ 2 := by omega
    obtain ⟨hl, hu⟩ := this
    interval_cases k <;> omega

private lemma even_q_of_prime_gt_seven (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : Even (q p) := by
  unfold q
  have h := congrArg (PowerSeries.coeff p) distincts_mod_two
  rw [coeff_mk, PowerSeries.coeff_pentagonalSeries_eq_zero _ (not_pentagonal p hp h7)] at h
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  exact h

private lemma three_le_q (n : ℕ) (hn : 5 ≤ n) : 3 ≤ q n := by
  unfold q
  let p1 : Nat.Partition n :=
    { parts := {n}
      parts_pos := fun {_} ha => by simp only [Multiset.mem_singleton] at ha; omega
      parts_sum := by simp }
  let p2 : Nat.Partition n :=
    { parts := (n - 1) ::ₘ {1}
      parts_pos := fun {_} ha => by simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha; omega
      parts_sum := by simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega }
  let p3 : Nat.Partition n :=
    { parts := (n - 2) ::ₘ {2}
      parts_pos := fun {_} ha => by simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha; omega
      parts_sum := by simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega }
  have hp1 : p1 ∈ Nat.Partition.distincts n := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Multiset.nodup_singleton n
  have hp2 : p2 ∈ Nat.Partition.distincts n := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    change Multiset.Nodup ((n - 1) ::ₘ ({1} : Multiset ℕ))
    simp only [Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
    omega
  have hp3 : p3 ∈ Nat.Partition.distincts n := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    change Multiset.Nodup ((n - 2) ::ₘ ({2} : Multiset ℕ))
    simp only [Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
    omega
  have h12 : p1 ≠ p2 := by
    intro h
    have hc := congrArg (fun x : Nat.Partition n => x.parts.card) h
    simp [p1, p2] at hc
  have h13 : p1 ≠ p3 := by
    intro h
    have hc := congrArg (fun x : Nat.Partition n => x.parts.card) h
    simp [p1, p3] at hc
  have h23 : p2 ≠ p3 := by
    intro h
    have hm : 1 ∈ p2.parts := by simp [p2]
    rw [h] at hm
    simp [p3] at hm
    omega
  have hsub : ({p1, p2, p3} : Finset (Nat.Partition n)) ⊆ Nat.Partition.distincts n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
  have hcard : ({p1, p2, p3} : Finset (Nat.Partition n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  exact hcard ▸ Finset.card_le_card hsub

/-- Subexponential upper bound on the strict partition function: `q(n) ≤ exp(2√n)` for all `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, (q n : ℝ) ≤ Real.exp (2 * Real.sqrt n)

/-- Infinitely many primes `p ≥ 29` have no odd prime divisor of `q(p) - 1` up to `exp(√p)`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 29 ≤ p ∧
    ∀ d : ℕ, d.Prime → Odd d → (d : ℝ) ≤ Real.exp (Real.sqrt p) → ¬ (d ∣ q p - 1)}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a234644_R1.H2 := by
  intro h1 h2
  refine h2.mono ?_
  rintro p ⟨hp, hp29, hndiv⟩
  refine ⟨hp, by omega, ?_⟩
  intro d hd_prime _hd_odd hd_dvd
  by_contra hne
  have hq3 : 3 ≤ q p := three_le_q p (by omega)
  have heven : Even (q p) := even_q_of_prime_gt_seven p hp (by omega)
  have hodd : Odd (q p - 1) := by
    rcases heven with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  obtain ⟨c, hc⟩ := hd_dvd
  have hd2 : 2 ≤ d := hd_prime.two_le
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc_le : c ≤ 1 := by omega
    interval_cases c
    · omega
    · simp at hc
      exact hne hc.symm
  let k : ℕ := min d c
  have hk2 : 2 ≤ k := le_min hd2 hc2
  have hk_dvd : k ∣ q p - 1 := by
    change min d c ∣ q p - 1
    rcases min_choice d c with hkd | hkc
    · rw [hkd]; exact ⟨c, hc⟩
    · rw [hkc]; exact ⟨d, by rw [hc, mul_comm]⟩
  have hk_sq : k * k ≤ q p - 1 := by
    have h1' : k ≤ d := min_le_left d c
    have h2' : k ≤ c := min_le_right d c
    calc
      k * k ≤ d * c := Nat.mul_le_mul h1' h2'
      _ = q p - 1 := hc.symm
  let r : ℕ := k.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
  have hr_dvd_m : r ∣ q p - 1 := dvd_trans hr_dvd_k hk_dvd
  have hr_odd : Odd r := by
    by_cases h2r : r % 2 = 0
    · exfalso
      have h2m : 2 ∣ q p - 1 := dvd_trans (Nat.dvd_of_mod_eq_zero h2r) hr_dvd_m
      rcases hodd with ⟨u, hu⟩
      rcases h2m with ⟨v, hv⟩
      omega
    · exact ⟨r / 2, by omega⟩
  have hr_le_k : r ≤ k := Nat.le_of_dvd (by omega) hr_dvd_k
  have hr_sq : r * r ≤ q p := by
    have : r * r ≤ k * k := Nat.mul_le_mul hr_le_k hr_le_k
    omega
  have hr_sq_real : (r : ℝ) ^ 2 ≤ (Real.exp (Real.sqrt p)) ^ 2 := by
    have hcast : ((r * r : ℕ) : ℝ) ≤ (q p : ℝ) := by exact_mod_cast hr_sq
    have hq_exp : (q p : ℝ) ≤ Real.exp (2 * Real.sqrt p) := h1 p
    have hexp_sq : Real.exp (2 * Real.sqrt p) = (Real.exp (Real.sqrt p)) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    calc
      (r : ℝ) ^ 2 = ((r * r : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (q p : ℝ) := hcast
      _ ≤ Real.exp (2 * Real.sqrt p) := hq_exp
      _ = (Real.exp (Real.sqrt p)) ^ 2 := hexp_sq
  have hr_le_exp : (r : ℝ) ≤ Real.exp (Real.sqrt p) := by
    have hpos : 0 ≤ Real.exp (Real.sqrt p) := (Real.exp_pos _).le
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  exact hndiv r hr_prime hr_odd hr_le_exp hr_dvd_m

end OMA.R_oeis_a234644_R1_H2_R1
