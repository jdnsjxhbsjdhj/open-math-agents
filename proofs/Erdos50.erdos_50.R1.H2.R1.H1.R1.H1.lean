import OMAReductions.R_Erdos50_erdos_50_R1_H2_R1_H1_R1

/-! A finite mean bound for the error of truncating Euler's product. -/

open Filter Finset Topology

noncomputable section

private def truncProd (m n : ℕ) : ℝ :=
  ∏ p ∈ (range (m+1)).filter (fun p => Nat.Prime p ∧ p ∣ n), (1 - (p : ℝ)⁻¹)

private def loss (m N n : ℕ) : ℝ :=
  ∑ p ∈ Ico (m+1) (N+1), if n ≠ 0 ∧ p ∣ n then (p : ℝ)⁻¹ else 0

private lemma mean_loss (m N : ℕ) (hm : 0 < m) (hN : m ≤ N) :
    ∑ n ∈ range N, loss m N n ≤ (N : ℝ) / m := by
  unfold loss
  rw [sum_comm]
  let g (p : ℕ) : ℝ := -(N : ℝ) / (p - 1 : ℕ)
  calc
    _ ≤ ∑ p ∈ Ico (m+1) (N+1), (g (p+1) - g p) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := (mem_Ico.mp hp).1
      have ht : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : ((#((range N).filter fun n => n ≠ 0 ∧ p ∣ n)) : ℝ) ≤ (N : ℝ) / p := by
        refine le_trans ?_ Nat.cast_div_le
        rw [← Nat.card_multiples']
        exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (range_mono (by omega))))
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p : ℝ)⁻¹)).trans ?_
      simp only [g, Nat.add_sub_cancel, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
      have : 0 < (p : ℝ) - 1 := by linarith
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [sum_Ico_sub g (by omega)]
      simp only [g, Nat.add_sub_cancel, neg_div]
      linarith [show 0 ≤ (N : ℝ) / N by positivity]

private lemma compare_prod (m N n : ℕ) (hn : n ≠ 0) (hnN : n < N) :
    (Nat.totient n : ℝ) ≤ n * truncProd m n ∧
    n * (truncProd m n - loss m N n) ≤ (Nat.totient n : ℝ) := by
  let s := (range (m+1)).filter (fun p => Nat.Prime p ∧ p ∣ n)
  let w (p : ℕ) := 1 - (p : ℝ)⁻¹
  have hs : s ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨_, h, d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h,d,hn⟩
  have bounds (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
      0 ≤ ∏ p ∈ t, w p ∧ ∏ p ∈ t, w p ≤ 1 := by
    have hw (p : ℕ) (hp : p ∈ t) : 0 ≤ w p := by
      have h : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.pos_of_mem_primeFactors (ht hp))
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    exact ⟨prod_nonneg hw, prod_le_one hw fun p _ => sub_le_self _ (by positivity)⟩
  have err (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
      1 - ∏ p ∈ t, w p ≤ ∑ p ∈ t, (p : ℝ)⁻¹ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      have hsub := (insert_subset_iff.mp ht).2
      rw [prod_insert hp, sum_insert hp]
      have he := mul_le_mul_of_nonneg_left (bounds t hsub).2 (by positivity : 0 ≤ (p : ℝ)⁻¹)
      unfold w at *
      linarith [ih hsub]
  let t := n.primeFactors \ s
  have hl : ∑ p ∈ t, (p : ℝ)⁻¹ ≤ loss m N n := by
    unfold loss
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    · intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h1
      have h := Nat.le_of_mem_primeFactors h1
      simp [s,pr,d] at h2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h2, by omega⟩, hn, d⟩
  have ht : t ⊆ n.primeFactors := sdiff_subset
  have eq : (Nat.totient n : ℝ) = n * ((∏ p ∈ t, w p) * ∏ p ∈ s, w p) := by
    rw [show (∏ p ∈ t, w p) * ∏ p ∈ s, w p = ∏ p ∈ n.primeFactors, w p from prod_sdiff hs]
    unfold w
    have he := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    simpa using he
  rw [eq]
  change _ ≤ (n : ℝ) * (∏ p ∈ s, w p) ∧ (n : ℝ) * ((∏ p ∈ s, w p) - _) ≤ _
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (bounds s hs).1
      (bounds t ht).2) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := mul_le_of_le_one_right (sub_nonneg.mpr (bounds t ht).2) (bounds s hs).2
    linarith [(err t ht).trans hl]

private lemma blocks (m k : ℕ) (a c : ℝ) :
    ∑ n ∈ range (m.factorial * k), (if truncProd m n ∈ Set.Ico a c then (1 : ℝ) else 0) =
    k * ∑ n ∈ range m.factorial, (if truncProd m n ∈ Set.Ico a c then (1 : ℝ) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have per (n : ℕ) : truncProd m (m.factorial * k + n) = truncProd m n := by
      unfold truncProd
      congr 1
      apply filter_congr
      intro p hp
      refine and_congr_right fun h => ?_
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
        (Nat.dvd_factorial h.pos (Nat.le_of_lt_succ (mem_range.mp hp))) k)).symm
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [per]

private lemma freq (c y : ℝ)
    (hy : {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity y) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      if (Nat.totient n : ℝ) < c * n then (1 : ℝ) else 0) / N) atTop (𝓝 y) := by
  refine hy.congr fun N => ?_
  have e : {n : ℕ | (Nat.totient n : ℝ) < c * n} ∩ Set.Iio N =
      ↑((range N).filter fun n => (Nat.totient n : ℝ) < c * n) := by
    ext; simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, e, Set.ncard_coe_finset, sum_boole]
  simp

private lemma pointwise_bound (a b h : ℝ) (hh : 0 < h) (m N n : ℕ) (hn : n < N) :
    (if (Nat.totient n : ℝ) < b * n then (1 : ℝ) else 0) -
    (if (Nat.totient n : ℝ) < a * n then (1 : ℝ) else 0) ≤
    (if truncProd m n ∈ Set.Ico a (b+h) then (1 : ℝ) else 0) + loss m N n / h := by
  have hl : 0 ≤ loss m N n := by
    unfold loss
    exact sum_nonneg fun p _ => by split <;> positivity
  have hd := div_nonneg hl hh.le
  split_ifs with hb ha <;> try linarith only [hd]
  have hn0 : n ≠ 0 := by rintro rfl; simp at hb
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨hu, hv⟩ := compare_prod m N n hn0 hn
  have low : a ≤ truncProd m n := by
    apply le_of_mul_le_mul_left _ hn'
    rw [mul_comm (n : ℝ) a]
    exact (le_of_not_gt ha).trans hu
  have high : truncProd m n - loss m N n < b := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    rw [mul_comm (n : ℝ) b]
    exact hv.trans_lt hb
  have he : b+h ≤ truncProd m n := le_of_not_gt fun he =>
    absurd (show truncProd m n ∈ Set.Ico a (b+h) from ⟨low, he⟩) (by assumption)
  simpa using (one_le_div hh).mpr (show h ≤ loss m N n by linarith)

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H2_R1_H1_R1.H1 := by
  intro f hf a b ha hab hb h hh m hm
  have hp := Nat.factorial_pos m
  have ht : Tendsto (fun k : ℕ => m.factorial * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hp) tendsto_id
  have lim := ((freq b _ (hf b ⟨ha.trans hab, hb⟩)).sub
    (freq a _ (hf a ⟨ha, hab.trans hb⟩))).comp ht
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop m] with k hk
  have hk0 := hm.trans_le hk
  have hN := hk.trans (Nat.le_mul_of_pos_left k hp)
  have he := sum_le_sum (s := range (m.factorial * k))
    (fun n hn => pointwise_bound a b h hh m _ n (mem_range.mp hn))
  rw [sum_sub_distrib, sum_add_distrib, blocks, ← sum_div] at he
  have hu := he.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mean_loss m _ hm hN) hh.le))
  simp only [Function.comp_apply, ← sub_div]
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [sum_boole, Nat.cast_mul]
  unfold truncProd
  field_simp
  <;> ring
