import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2_H2_R1

/-! Truncating the Euler product in the totient distribution. -/
open Finset Filter
open scoped Topology
noncomputable section

private def fac (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private lemma bounds (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 ≤ ∏ p ∈ s, fac p ∧ (∏ p ∈ s, fac p) ≤ 1 ∧
    1 - (∏ p ∈ s, fac p) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨a,b,c⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have e : 1 ≤ (p : ℝ) := by exact_mod_cast (hs p (mem_insert_self _ _)).one_le
    have d := inv_le_one_of_one_le₀ e
    have z : 0 ≤ (p : ℝ)⁻¹ := by positivity
    rw [prod_insert hp, sum_insert hp, fac]
    exact ⟨mul_nonneg (by linarith) a, by nlinarith, by nlinarith⟩

private def tail (m N n : ℕ) : ℝ :=
  ∑ p ∈ (Ico (m+1) (N+m+1)).filter (fun p => p ∣ n), (p : ℝ)⁻¹

private lemma avg (m N : ℕ) (hm : 0 < m) :
    (∑ i ∈ range N, tail m N (i+1)) ≤ N * (m : ℝ)⁻¹ := by
  let g := fun p : ℕ => -((p : ℝ) - 1)⁻¹
  simp only [tail, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ Ico (m+1) (N+m+1), (N : ℝ) * (g (p+1) - g p) := by
      apply sum_le_sum
      intro p hp
      have ep : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by have := (mem_Ico.mp hp).1; omega)
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
      refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity : 0 ≤ (p : ℝ)⁻¹)).trans ?_
      rw [div_eq_mul_inv, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have : 0 < (p : ℝ) - 1 := by linarith
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [← mul_sum, sum_Ico_sub g (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      linarith [show 0 ≤ ((N : ℝ) + m)⁻¹ by positivity]

private lemma period (M : ℕ) (w : ℕ → ℝ) (hw : ∀ n, w (n+M) = w n) (k : ℕ) :
    (∑ i ∈ range (k*M), w (i+1)) = k * ∑ i ∈ range M, w i := by
  have shift : (∑ i ∈ range M, w (i+1)) = ∑ i ∈ range M, w i := by
    have e := sum_range_succ' w M
    rw [sum_range_succ] at e
    have a := hw 0
    rw [zero_add] at a
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k*M), sum_range_add, shift]
    simp_rw [show ∀ i, M+i+1 = i+1+M by intros; omega, hw]
    rw [ih, Nat.cast_succ]
    ring

private def small (m : ℕ) := (range (m+1)).filter Nat.Prime
private def ratio (m n : ℕ) := ∏ p ∈ (small m).filter (fun p => p ∣ n), fac p
private def W (m : ℕ) (t : ℝ) (n : ℕ) : ℝ := if ratio m n < t then 1 else 0
private def A (t : ℝ) (n : ℕ) : ℝ := if (n.totient : ℝ) < t*n then 1 else 0

private lemma point (m N n : ℕ) (hn : 0 < n) (hn' : n ≤ N) (t h : ℝ) (hh : 0 < h) :
    W m t n ≤ A t n ∧ h * A t n ≤ h * W m (t+h) n + tail m N n := by
  let s := (small m).filter (fun p => p ∣ n)
  let d := n.primeFactors \ s
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp a).2,b,hn.ne'⟩
  have ds : d ⊆ (Ico (m+1) (N+m+1)).filter (fun p => p ∣ n) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp a
    have e := Nat.le_of_dvd hn dv
    have l : ¬ p < m+1 := fun lt => b (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr lt,pr⟩,dv⟩)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,dv⟩
  obtain ⟨a,b,_⟩ := bounds s (fun _ hp => (Nat.mem_primeFactors.mp (sub hp)).1)
  obtain ⟨_,c,e⟩ := bounds d (fun _ hp => (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1)
  have drop : 1 - (∏ p ∈ d, fac p) ≤ tail m N n :=
    e.trans (sum_le_sum_of_subset_of_nonneg ds (by intros; positivity))
  have eq : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, fac p := by
    simpa [fac] using congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  rw [← prod_sdiff sub] at eq
  have pos : 0 < (n : ℝ) := by positivity
  unfold W A
  rw [eq, mul_comm t]
  simp only [mul_lt_mul_iff_right₀ pos]
  have aux (r q v : ℝ) (a : 0 ≤ r) (b : r ≤ 1) (c : q ≤ 1) (e : 1-q ≤ v) :
      ((if r < t then (1:ℝ) else 0) ≤ (if q*r < t then 1 else 0)) ∧
      h * (if q*r < t then 1 else 0) ≤ h * (if r < t+h then 1 else 0) + v := by
    have lo := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
    have hi := mul_le_mul_of_nonneg_right c a
    constructor
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  exact aux _ _ _ a b c drop

private lemma lim (t y : ℝ)
    (hy : {n : ℕ | (n.totient : ℝ) < t*n}.HasDensity y) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, A t (i+1)) / N) atTop (𝓝 y) := by
  simp [Set.HasDensity, Set.partialDensity] at hy
  have l := hy.comp (tendsto_add_atTop_nat 1)
  have r : Tendsto (fun N : ℕ => 1 + (N : ℝ)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [← mul_one y]
  apply (l.mul r).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have eq : {n : ℕ | (n.totient : ℝ) < t*n} ∩ Set.Iio (N+1) =
      ↑((range (N+1)).filter fun n : ℕ => (n.totient : ℝ) < t*n) := by
    ext; simp [and_comm]
  simp only [Function.comp_apply, eq, Set.ncard_coe_finset, ← sum_boole, Nat.cast_add,
    Nat.cast_one]
  rw [sum_range_succ']
  simp only [A, Nat.totient_zero, Nat.cast_zero, mul_zero, lt_self_iff_false, if_false, add_zero]
  field_simp

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos50_erdos_50_R2_H2_R2_H2_R1.H1
  intro wheel f hf m h hh hm t ht
  have mp : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega] at hm
    norm_num at hm
  have budget : (m : ℝ)⁻¹ ≤ h^3 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    simpa [mul_comm] using hm
  let M := ∏ p ∈ small m, p
  have pos : 0 < M := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have wp (u : ℝ) (n : ℕ) : W m u (n+M) = W m u n := by
    have eq : (small m).filter (fun p => p ∣ n+M) = (small m).filter (fun p => p ∣ n) := by
      apply filter_congr
      intro p hp
      exact Nat.dvd_add_left (dvd_prod_of_mem (fun x : ℕ => x) hp)
    unfold W ratio
    rw [eq]
  have totals (k : ℕ) (u : ℝ) :
      (∑ i ∈ range (k*M), W m u (i+1)) = wheel m u * (↑(k*M) : ℝ) := by
    rw [period M _ (wp u), Nat.cast_mul]
    have eq : wheel m u = (∑ i ∈ range M, W m u i) / M := by
      simp only [W, sum_boole]
      rfl
    rw [eq]
    field_simp
  have tend : Tendsto (fun k : ℕ => k*M) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k pos) tendsto_id
  have L := (lim t (f t) (hf t ht)).comp tend
  constructor
  · apply ge_of_tendsto L
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Function.comp_apply, le_div_iff₀ (by positivity), ← totals]
    exact sum_le_sum fun i hi => (point m (k*M) (i+1) (by omega) (mem_range.mp hi) t h hh).1
  · apply le_of_tendsto L
    filter_upwards [eventually_gt_atTop 0] with k hk
    have e := sum_le_sum (s := range (k*M)) fun i hi =>
      (point m (k*M) (i+1) (by omega) (mem_range.mp hi) t h hh).2
    rw [← mul_sum, sum_add_distrib, ← mul_sum, totals] at e
    have b := (avg m (k*M) mp).trans (mul_le_mul_of_nonneg_left budget (by positivity))
    rw [Function.comp_apply, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hh
    linarith
