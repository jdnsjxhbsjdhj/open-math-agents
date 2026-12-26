import OMAStatements.S_mo_260770


/-! Proof adapted from #74603: by strong induction on k, P(X_n = k) converges. For 0 < z <= 1 the generating function
equals the first k terms plus z^k P(X = k) plus a tail of size at most z^(k+1); letting n grow and
then z small gives the k-th coefficient. Summing over j <= k gives the distribution functions. -/

open Filter Topology

open OMA.S_mo_260770 Finset

private lemma tail_bound {c : ℕ → ℝ} (hc : IsLaw c) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1)
    (k : ℕ) : pgf c z - ∑ j ∈ range k, z ^ j * c j - z ^ k * c k ∈
      Set.Icc 0 (z ^ (k + 1)) := by
  have hs : Summable (fun j => z ^ j * c j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hz _) (hc.1 j))
      (fun j => mul_le_of_le_one_left (hc.1 j) (pow_le_one₀ hz h1)) hc.2.summable
  rw [pgf, ← hs.sum_add_tsum_nat_add (k + 1), sum_range_succ, ← sub_add_eq_sub_sub,
    add_sub_cancel_left]
  refine ⟨tsum_nonneg fun j => mul_nonneg (pow_nonneg hz _) (hc.1 _), ?_⟩
  calc
    _ ≤ ∑' j, z ^ (k + 1) * c (j + (k + 1)) :=
      ((summable_nat_add_iff _).mpr hs).tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz h1 (by omega)) (hc.1 _))
        (((summable_nat_add_iff _).mpr hc.2.summable).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply mul_le_of_le_one_right (pow_nonneg hz _)
      rw [← hc.2.tsum_eq]
      exact tsum_comp_le_tsum_of_inj hc.2.summable hc.1 (i := fun j => j + (k + 1))
        (fun _ _ h => Nat.add_right_cancel h)

theorem OMA.solution : type_of% @OMA.S_mo_260770.main := by
  intro p q hp hq hψ m
  suffices h : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (q k)) from
    tendsto_finsetSum _ fun j _ => h j
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, hz'⟩ := exists_between (lt_min zero_lt_one (show 0 < ε / 3 by positivity))
  obtain ⟨h1, he⟩ := lt_min_iff.mp hz'
  have hS : Tendsto (fun n => ∑ j ∈ range k, z ^ j * p n j) atTop
      (𝓝 (∑ j ∈ range k, z ^ j * q j)) :=
    tendsto_finsetSum _ fun j hj => (ih j (mem_range.mp hj)).const_mul _
  have hd := (hψ z hz.le h1.le).sub hS
  filter_upwards [Metric.tendsto_nhds.mp hd _ (pow_pos hz (k+1))] with n hn
  have h₁ := tail_bound (hp n) hz.le h1.le k
  have h₂ := tail_bound hq hz.le h1.le k
  have h₃ := mul_lt_mul_of_pos_left he (pow_pos hz k)
  rw [Real.dist_eq, abs_lt] at hn ⊢
  constructor <;> apply lt_of_mul_lt_mul_left _ (pow_pos hz k).le <;>
    linarith [h₁.1, h₁.2, h₂.1, h₂.2, pow_succ z k]
