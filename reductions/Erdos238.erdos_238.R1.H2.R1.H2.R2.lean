import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# A finite binomial moment criterion for empty windows of close pairs

Count each prime left endpoint just once, with both primes required to lie
inside the window. Compare the binomial moments with those of a Poisson
law, allowing the intensity to vary in a bounded interval. Only errors
that decrease the odd Bonferroni lower bound consume the error allowance.
The estimate is a hypothesis. No independence of prime events is assumed.
-/

namespace OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2

open Filter Finset
open scoped Classical Topology

theorem exp_partial (x : ℝ) :
    Tendsto (fun n => ∑ j ∈ range n, x ^ j / j.factorial) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

/-- This order depends only on the upper bound L. The second inequality
selects the first even number of terms at which the tail is small enough. -/
theorem cutoff (L : ℝ) (hL : 0 ≤ L) :
    ∃ m : ℕ,
      Real.exp L - (∑ j ∈ range (2 * m + 2), L ^ j / j.factorial) < Real.exp (-L) / 2 ∧
      Real.exp (-L) / 2 ≤ Real.exp L - (∑ j ∈ range (2 * m), L ^ j / j.factorial) := by
  let tail (n : ℕ) := Real.exp L - (∑ j ∈ range n, L ^ j / j.factorial)
  have hlim : Tendsto tail atTop (𝓝 0) := by
    simpa [tail] using (tendsto_const_nhds (x := Real.exp L)).sub (exp_partial L)
  have hex : ∃ m, tail (2 * m + 2) < Real.exp (-L) / 2 := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually
      (gt_mem_nhds (half_pos (Real.exp_pos (-L)))))
    exact ⟨M, hM _ (by omega)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  by_cases hz : Nat.find hex = 0
  · rw [hz, mul_zero, sum_range_zero, sub_zero]
    exact (half_le_self (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by linarith))
  · have prev := le_of_not_gt (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
    rw [show 2 * (Nat.find hex - 1) + 2 = 2 * Nat.find hex by omega] at prev
    exact prev

/-- A uniform positive lower bound on the whole interval of possible rates. -/
theorem partial_lower {t L : ℝ} (ht : 0 ≤ t) (hL : t ≤ L) {n : ℕ}
    (hcut : Real.exp L - (∑ j ∈ range n, L ^ j / j.factorial) < Real.exp (-L) / 2) :
    Real.exp (-L) / 2 < ∑ j ∈ range n, (-t) ^ j / j.factorial := by
  have herr : Real.exp (-t) - (∑ j ∈ range n, (-t) ^ j / j.factorial) ≤
      Real.exp L - (∑ j ∈ range n, L ^ j / j.factorial) := by
    apply le_of_tendsto_of_tendsto ((exp_partial (-t)).sub_const _)
      ((exp_partial L).sub_const _)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [sum_range_sub_sum_range hk, sum_range_sub_sum_range hk]
    refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (-t) ^ j ≤ |(-t) ^ j| := le_abs_self _
      _ = t ^ j := by rw [abs_pow, abs_neg, abs_of_nonneg ht]
      _ ≤ L ^ j := pow_le_pow_left₀ ht hL _
  linarith [Real.exp_le_exp.mpr (neg_le_neg hL)]

theorem no_pairs (u T c : ℕ) :
    ((Icc u (u + T)).filter (fun p => p.Prime ∧
        ∃ q ∈ Icc u (u + T), q.Prime ∧ p < q ∧ q - p ≤ c)).card = 0 ↔
      ∀ p ∈ Icc u (u + T), ∀ q ∈ Icc u (u + T),
        p.Prime → q.Prime → p < q → c < q - p := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro h p hp q hq hpp hqp hlt
    exact lt_of_not_ge fun bad => h p (mem_filter.mpr ⟨hp, hpp, q, hq, hqp, hlt, bad⟩)
  · intro h p hp
    obtain ⟨hp, hpp, q, hq, hqp, hlt, bad⟩ := mem_filter.mp hp
    exact not_lt_of_ge bad (h p hp q hq hpp hqp hlt)

/-- Exact form of the odd Bonferroni inequality. -/
def H1 : Prop := ∀ (U : Finset ℕ) (X : ℕ → ℕ) (m : ℕ),
    ((U.filter (fun u => X u = 0)).card : ℝ) =
      (∑ j ∈ range (2 * m + 2), (-1 : ℝ) ^ j * ∑ u ∈ U, ((X u).choose j : ℝ)) +
      ∑ u ∈ U, (((X u - 1).choose (2 * m + 1)) : ℝ)

/-- A finite estimate with a single error budget for all harmful deviations. -/
theorem count_lower (bonf : H1) (U : Finset ℕ) (X : ℕ → ℕ) {m : ℕ} {t L : ℝ}
    (ht : 0 ≤ t) (hL : t ≤ L)
    (hcut : Real.exp L - (∑ j ∈ range (2 * m + 2), L ^ j / j.factorial) < Real.exp (-L) / 2)
    (herr : (∑ j ∈ range (2 * m + 2), max
        ((-t) ^ j / j.factorial * (U.card : ℝ) -
          (-1 : ℝ) ^ j * ∑ u ∈ U, ((X u).choose j : ℝ)) 0) ≤
      Real.exp (-L) / 4 * (U.card : ℝ)) :
    Real.exp (-L) / 4 * (U.card : ℝ) ≤ ((U.filter (fun u => X u = 0)).card : ℝ) := by
  have hsum : (∑ j ∈ range (2 * m + 2),
        ((-t) ^ j / j.factorial * (U.card : ℝ) -
          (-1 : ℝ) ^ j * ∑ u ∈ U, ((X u).choose j : ℝ))) ≤
      Real.exp (-L) / 4 * (U.card : ℝ) :=
    le_trans (sum_le_sum fun _ _ => le_max_left _ _) herr
  rw [sum_sub_distrib, ← sum_mul] at hsum
  have hpos := mul_le_mul_of_nonneg_right (partial_lower ht hL hcut).le
    (Nat.cast_nonneg (α := ℝ) U.card)
  rw [bonf U X m]
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)

/-- Only a fixed finite list of moments is tested. The rate t can change with N.
The positive part charges excesses at odd orders and deficits at even orders. -/
def H2 : Prop := ∀ a c : ℕ, 0 < a → 2 ≤ c → ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ,
    Real.exp L - (∑ j ∈ range (2 * m + 2), L ^ j / j.factorial) < Real.exp (-L) / 2 →
    Real.exp (-L) / 2 ≤ Real.exp L - (∑ j ∈ range (2 * m), L ^ j / j.factorial) →
    ∀ᶠ N : ℕ in atTop,
      let T := min (N / 4) (a * (Nat.log 2 (N + 1) + 1) ^ 2)
      let U := Ico (N / 2) (N - T)
      let X := fun u : ℕ => ((Icc u (u + T)).filter (fun p => p.Prime ∧
        ∃ q ∈ Icc u (u + T), q.Prime ∧ p < q ∧ q - p ≤ c)).card
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧
        (∑ j ∈ range (2 * m + 2), max
          ((-t) ^ j / j.factorial * (U.card : ℝ) -
            (-1 : ℝ) ^ j * ∑ u ∈ U, ((X u).choose j : ℝ)) 0) ≤
        Real.exp (-L) / 4 * (U.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R1_H2_R1.H2 := by
  intro bonf moments a c ha hc
  by_cases small : c < 2
  · refine ⟨1, by decide, ?_⟩
    filter_upwards [eventually_ge_atTop 6] with N hN
    intro T U
    rw [one_mul]
    apply card_le_card
    intro u hu
    refine mem_filter.mpr ⟨hu, ?_⟩
    intro p hp q hq hpp hqp hlt
    have hstart : N / 2 ≤ u := (mem_Ico.mp hu).1
    have hleft := (mem_Icc.mp hp).1
    have := hpp.eq_two_or_odd
    have := hqp.eq_two_or_odd
    omega
  obtain ⟨L, hL, hmom⟩ := moments a c ha (by omega)
  obtain ⟨m, hcut, hprev⟩ := cutoff L hL
  let δ := Real.exp (-L) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / δ)
  have hdp : (0 : ℝ) < d := (by positivity : (0 : ℝ) < 1 / δ).trans hd
  refine ⟨d, by exact_mod_cast hdp, ?_⟩
  filter_upwards [hmom m hcut hprev] with N hm
  intro T U
  let X := fun u : ℕ => ((Icc u (u + T)).filter (fun p => p.Prime ∧
    ∃ q ∈ Icc u (u + T), q.Prime ∧ p < q ∧ q - p ≤ c)).card
  obtain ⟨t, ht, htL, herr⟩ := hm
  have bound : δ * (U.card : ℝ) ≤ ((U.filter (fun u => X u = 0)).card : ℝ) :=
    count_lower bonf U X ht htL hcut herr
  have hfilter : U.filter (fun u => X u = 0) = U.filter (fun u =>
      ∀ p ∈ Icc u (u + T), ∀ q ∈ Icc u (u + T),
        p.Prime → q.Prime → p < q → c < q - p) := by
    exact filter_congr fun u _ => no_pairs u T c
  rw [← hfilter]
  have key : (U.card : ℝ) ≤ (d : ℝ) * ((U.filter (fun u => X u = 0)).card : ℝ) := by
    calc
      _ ≤ ((d : ℝ) * δ) * (U.card : ℝ) :=
        le_mul_of_one_le_left (by positivity) ((div_lt_iff₀ hδ).mp hd).le
      _ = (d : ℝ) * (δ * (U.card : ℝ)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hdp.le
  exact_mod_cast key

end OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2
