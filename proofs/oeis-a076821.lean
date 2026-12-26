import OMAStatements.S_oeis_a076821

/-
OEIS A076821. Charles R. Greathouse IV recorded divergence in 2012.
Left to Solve statement #15434, first Lean proof #34313, previous shortening #223767.
Short proof by @science-prince. The comparison below works for any increasing
positive sequence with divergent reciprocal sum.
-/

-- Put x = √p and y = √q. If q - p ≤ √q, then 1/q ≤ 1/(q - p)².
-- Otherwise 2y(y - x) = (y² - x²) + (y - x)² ≥ y ≥ x, so 1/q ≤ 2/x - 2/y.
private lemma gap_bound {x y : ℝ} (hx : 0 < x) (h : x < y) :
    1 / y ^ 2 ≤ 1 / (y ^ 2 - x ^ 2) ^ 2 + (2 / x - 2 / y) := by
  have hy := hx.trans h
  have hg : 0 < y ^ 2 - x ^ 2 := by nlinarith
  rcases le_total (y ^ 2 - x ^ 2) y with e | e
  · exact le_add_of_le_of_nonneg (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hg.le e 2))
      (sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hx h.le))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    field_simp
    nlinarith [sq_nonneg (y - x)]

theorem OMA.solution : type_of% @OMA.S_oeis_a076821.main := by
  intro hs
  have hi := Nat.infinite_setOfPred_prime
  have h (n : ℕ) := Nat.nth_strictMono hi n.lt_succ_self
  simp only [Nat.cast_sub (h _).le] at hs
  let p (n : ℕ) : ℝ := Nat.nth Nat.Prime n
  have hp (n) : 0 < p n := by unfold p; exact_mod_cast (Nat.nth_mem_of_infinite hi n).pos
  have hl (n) : √(p n) < √(p (n + 1)) :=
    Real.sqrt_lt_sqrt (hp n).le (by unfold p; exact_mod_cast h n)
  let f (n : ℕ) := 2 / √(p n)
  have ht : Summable fun n => f n - f (n + 1) := by
    refine summable_of_sum_range_le (c := f 0) (fun n => sub_nonneg.mpr
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (hp n)) (hl n).le)) ?_
    intro n
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (by unfold f; positivity)
  have hs' : Summable fun n => 1 / p n := by
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun n => by unfold p; positivity) (fun n => ?_) (hs.add ht)
    change 1 / p (n + 1) ≤ 1 / (p (n + 1) - p n) ^ 2 + (f n - f (n + 1))
    simpa only [f, Real.sq_sqrt (hp n).le, Real.sq_sqrt (hp (n + 1)).le] using
      gap_bound (Real.sqrt_pos.mpr (hp n)) (hl n)
  apply not_summable_one_div_on_primes
  rw [← (Nat.nth_injective hi).summable_iff]
  · refine hs'.congr fun n => ?_
    exact (Set.indicator_of_mem (show Nat.nth Nat.Prime n ∈ {p | Nat.Prime p} from
      Nat.nth_mem_of_infinite hi n) (fun k : ℕ => (1 : ℝ) / k)).symm
  · intro x hx
    rw [Nat.range_nth_of_infinite hi] at hx
    exact Set.indicator_of_notMem hx _
