import OMAStatements.S_mo_194549

namespace OMA.S_mo_194549

open Finset Filter Topology
noncomputable section

private lemma constant_avg (x : ℝ) (n : ℕ) : uniform n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [uniform, ih]; ring

private lemma epoch_ge (w : Path) (j : ℕ) : j+1 ≤ epoch w j := by
  have h (i : ℕ) : 1 ≤ wait (w i) := by unfold wait; split <;> decide
  simpa [epoch] using sum_le_sum (s := range (j+1)) (fun i _ => h i)

private lemma epoch_prepend (w : Path) (j : ℕ) (c : Fin 4) :
    epoch (prepend c w) (j+1) = epoch w j + wait c := by
  unfold epoch
  rw [sum_range_succ']
  simp only [prepend]

private lemma split_one (g : ℕ → ℝ) (n : ℕ) (w : Path) (c : Fin 4)
    (hc : wait c = 1) :
    shot g (n+1) (prepend c w) = reward c * g n + shot g n w := by
  unfold shot
  rw [sum_range_succ', add_comm]
  have h0 : epoch (prepend c w) 0 = 1 := by simp [epoch, prepend, hc]
  simp only [h0, epoch_prepend, hc, prepend, Nat.add_le_add_iff_right,
    Nat.succ_sub_succ_eq_sub, if_pos (show 1 ≤ n+1 by omega), Nat.sub_zero]

private lemma split_two (g : ℕ → ℝ) (n : ℕ) (w : Path) (c : Fin 4)
    (hc : wait c = 2) (hz : reward c = 0) :
    shot g (n+2) (prepend c w) = shot g n w := by
  unfold shot
  rw [sum_range_succ']
  simp only [epoch_prepend, hc, prepend, hz, zero_mul, ite_self, add_zero,
    Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  rw [sum_range_succ, if_neg (by have := epoch_ge w n; omega), add_zero]

private lemma split_single (g : ℕ → ℝ) (w : Path) (c : Fin 4) (hz : reward c = 0) :
    shot g 1 (prepend c w) = 0 := by simp [shot, prepend, hz]

private lemma meanPath (g : ℕ → ℝ) (test : ℝ → ℝ) (n k : ℕ) (hk : n ≤ k) (x : ℝ) :
    uniform k (fun w => test (x + shot g n w)) = E g test n x := by
  induction n using Nat.twoStepInduction generalizing x k with
  | zero => simp [E, shot, constant_avg]
  | one =>
    cases k with
    | zero => omega
    | succ k =>
      rw [uniform]
      simp_rw [split_one g 0 _ 0 (by decide), split_one g 0 _ 1 (by decide),
        split_single g _ 2 (by norm_num [reward]), split_single g _ 3 (by norm_num [reward])]
      have h0 (w : Path) : shot g 0 w = 0 := by simp [shot]
      simp only [h0, add_zero, constant_avg, E]
      norm_num [reward, sub_eq_add_neg]
      ring
  | more n ih ih' =>
    cases k with
    | zero => omega
    | succ k =>
      rw [uniform]
      simp_rw [split_one g (n+1) _ 0 (by decide), split_one g (n+1) _ 1 (by decide),
        split_two g n _ 2 (by decide) (by norm_num [reward]),
        split_two g n _ 3 (by decide) (by norm_num [reward]), ← add_assoc x]
      rw [ih' k (by omega), ih' k (by omega), ih k (by omega), E]
      norm_num [reward, sub_eq_add_neg]
      ring

private lemma exactLaw : ExactLaw := by
  intro g test n
  simpa only [zero_add] using meanPath g test n n le_rfl 0


private lemma second (g : ℕ → ℝ) (test : ℝ → ℝ) (C : ℝ)
    (ht : ∀ x u, |test (x+u) + test (x-u) - 2*test x| ≤ C*u^2)
    (n : ℕ) (x u : ℝ) :
    |E g test n (x+u) + E g test n (x-u) - 2 * E g test n x| ≤ C*u^2 := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact ht x u
  | one =>
    simp only [E]
    rw [add_right_comm x u, add_sub_right_comm x u, sub_add_eq_add_sub x u, sub_right_comm x u]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ht x u), abs_le.mp (ht (x + g 0) u),
      abs_le.mp (ht (x - g 0) u)]
  | more n ih ih' =>
    simp only [E]
    rw [add_right_comm x u, add_sub_right_comm x u, sub_add_eq_add_sub x u, sub_right_comm x u]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ih x), abs_le.mp (ih' (x + g (n+1))),
      abs_le.mp (ih' (x - g (n+1)))]

private lemma limitTest : LimitTest := by
  intro g hg test C hC ht
  let F := fun n => E g test n 0
  let d := fun n => |F (n+1) - F n|
  have step (n : ℕ) : 2*d (n+1) ≤ d n + C/2 * g (n+1)^2 := by
    have hh := abs_le.mp (second g test C ht (n+1) 0 (g (n+1)))
    have h₁ : F (n+1) - F n ≤ d n := le_abs_self _
    have h₂ : -(d n) ≤ F (n+1) - F n := neg_abs_le _
    change 2 * |F (n+2) - F (n+1)| ≤ _
    rw [show F (n+2) = (E g test (n+1) (0 + g (n+1)) +
      E g test (n+1) (0 - g (n+1)) + 2 * F n) / 4 by unfold F; rw [E]]
    have hF : E g test (n+1) 0 = F (n+1) := rfl
    rw [hF] at hh
    rcases le_total 0 (E g test (n+1) (0 + g (n+1)) +
      E g test (n+1) (0 - g (n+1)) + 2 * F n - 4 * F (n+1)) with hp | hp
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  have bound (n : ℕ) : (∑ j ∈ range (n+1), d j) + d n ≤ C/2 * energy g (n+1) := by
    induction n with
    | zero =>
      rw [sum_range_one, energy, sum_range_one]
      have h₀ := abs_le.mp (ht 0 (g 0))
      simp only [d, F, E]
      rw [← two_mul]
      rw [mul_comm, ← le_div_iff₀ (show (0:ℝ) < 2 by norm_num), abs_le]
      constructor <;> linarith
    | succ n ih =>
      rw [sum_range_succ, energy, sum_range_succ (fun i => g i ^ 2)]
      unfold energy at ih
      linarith [step n]
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
  simp only [Real.dist_eq]
  have hsum : Summable d := by
    refine summable_of_sum_range_le (c := C/2 * ∑' j, g j ^ 2) (fun n => abs_nonneg _) ?_
    rintro (_|n)
    · simpa using mul_nonneg (by positivity : 0 ≤ C/2) (tsum_nonneg fun i => sq_nonneg (g i))
    · have hb : energy g (n+1) ≤ ∑' j, g j ^ 2 :=
        hg.sum_le_tsum _ (fun i _ => sq_nonneg _)
      have hd : 0 ≤ d n := abs_nonneg _
      linarith [bound n, mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C/2)]
  simpa [d, F, abs_sub_comm] using hsum

private lemma mean (g : ℕ → ℝ) (n : ℕ) (x : ℝ) : E g id n x = x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rfl
  | one => simp only [E, id_eq]; ring
  | more n ih ih' => rw [E, ih, ih', ih']; ring

private def V (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (g 0)^2 / 2
  | n+2 => (V g n + V g (n+1) + (g (n+1))^2) / 2

private lemma square (g : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    E g (fun y => y^2) n x = x^2 + V g n := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [E, V]
  | one => simp only [E, V]; ring
  | more n ih ih' => rw [E, ih, ih', ih', V]; ring

private lemma var_eq (g : ℕ → ℝ) (n : ℕ) : variance g n = V g n := by
  simp only [variance, mean, sub_zero, square, zero_pow (by decide : 2 ≠ 0), zero_add]

private lemma en_succ (g : ℕ → ℝ) (n : ℕ) :
    energy g (n+1) = energy g n + (g n)^2 := sum_range_succ _ _

private lemma balance (g : ℕ → ℝ) (n : ℕ) :
    2 * V g (n+1) + V g n = energy g (n+1) := by
  induction n with
  | zero => simp [V, energy]; ring
  | succ n ih =>
    rw [en_succ, V]
    linarith

private def err (g : ℕ → ℝ) (n : ℕ) := V g n - energy g n / 3

private lemma decay (g : ℕ → ℝ) (n : ℕ) :
    |err g (n+1)| ≤ (g n)^2 / 6 + |err g n| / 2 := by
  have he : err g (n+1) = (g n)^2 / 6 - err g n / 2 := by
    unfold err
    linarith [balance g n, en_succ g n]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ g n ^ 2 / 6), abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma asymptotic (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => variance g n - energy g n / 3) atTop (𝓝 0) := by
  simp_rw [var_eq]
  change Tendsto (err g) atTop (𝓝 0)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hsq : Tendsto (fun n => (g n)^2) atTop (𝓝 0) := by simpa using hg.pow 2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hsq.eventually_le_const hε)
  have h (k : ℕ) : |err g (N+k)| ≤ ε/2 + |err g N| * (1/2 : ℝ)^k := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      linarith [decay g (N+k), hN (N+k) (by omega)]
  have hpow : Tendsto (fun k : ℕ => |err g N| * (1/2 : ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul |err g N|
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N+K, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, show n = N+(n-N) by omega]
  linarith [h (n-N), hK (n-N) (by omega)]

private lemma B_one : 1 ≤ B := by
  unfold B
  exact le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)

private lemma base_pos (u : ℝ) : 0 < base u :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _

private lemma on_tail (u : ℝ) (hu : 1 ≤ u) : kernel u = u ^ (-(3/4 : ℝ)) := by
  unfold kernel base
  rw [max_eq_left hu, max_eq_right (by linarith [le_abs_self u] : 1 - 2 * |u| ≤ 0)]
  ring

private lemma sum_sq (r : ℝ) (hr : 0 < r) : Summable (fun j => samples r j ^ 2) := by
  have hc := Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1)
  rw [← summable_nat_add_iff 1] at hc ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hc
  dsimp only [samples]
  have hn : (1 : ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast Nat.succ_pos _
  rw [on_tail _ (by linarith), ← Real.rpow_mul_natCast (by positivity),
    show (-(3/4) : ℝ) * ↑(2 : ℕ) = -(3/2) by norm_num]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

private lemma phase (r : ℝ) (hr : 0 < r) :
    Tendsto (variance (samples r)) atTop (𝓝 ((∑' j, samples r j ^ 2) / 3)) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + r) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz : Tendsto (samples r) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/4)).comp htop).congr' ?_
    filter_upwards [htop.eventually (eventually_ge_atTop 1)] with j hj
    exact (on_tail _ hj).symm
  have hs := (sum_sq r hr).hasSum.tendsto_sum_nat.div_const (3 : ℝ)
  simpa [energy] using (asymptotic (samples r) hz).add hs

private lemma low (j : ℕ) : samples (3/4) j = base (j + 3/4) := by
  unfold samples kernel
  rw [max_eq_right (by linarith [le_abs_self ((j : ℝ) + 3/4), Nat.cast_nonneg (α := ℝ) j] :
    1 - 2 * |(j : ℝ) + 3/4| ≤ 0), mul_zero, add_zero]

private lemma high : 4 * B ≤ samples (1/4) 0 := by
  unfold samples kernel
  norm_num
  linarith [base_pos (1/4)]

private lemma cut_nonneg (x : ℝ) : 0 ≤ cut x :=
  le_min (by positivity) (sq_nonneg _)

private lemma cut_le (g : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    E g cut n x ≤ E g (fun y => y^2) n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact min_le_right _ _
  | one =>
    simp only [E, cut]
    gcongr <;> exact min_le_right _ _
  | more n ih ih' =>
    simp only [E]
    gcongr
    · exact ih' _
    · exact ih' _
    · exact ih _

private lemma test_le_var (g : ℕ → ℝ) (n : ℕ) : E g cut n 0 ≤ variance g n := by
  simp only [variance, mean, sub_zero]
  exact cut_le g n 0

private lemma big_first (g : ℕ → ℝ) (hg : 4*B ≤ g 0) (x : ℝ) :
    4*B^2 ≤ E g cut 1 x := by
  have hb : 0 ≤ B := by linarith [B_one]
  rw [E]
  rcases le_total 0 x with hx | hx
  · have h : cut (x + g 0) = 16*B^2 := by
      rw [cut, min_eq_left]
      nlinarith [sq_nonneg x, mul_nonneg (by linarith : 0 ≤ x + g 0 - 4*B)
        (by linarith : 0 ≤ x + g 0 + 4*B)]
    rw [h]
    linarith [cut_nonneg (x - g 0), cut_nonneg x]
  · have h : cut (x - g 0) = 16*B^2 := by
      rw [cut, min_eq_left]
      nlinarith [mul_nonneg (by linarith : 0 ≤ g 0 - x - 4*B)
        (by linarith : 0 ≤ g 0 - x + 4*B)]
    rw [h]
    linarith [cut_nonneg (x + g 0), cut_nonneg x]

private lemma big_all (g : ℕ → ℝ) (hg : 4*B ≤ g 0) (n : ℕ) (x : ℝ) :
    2*B^2 ≤ E g cut (n+1) x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => linarith [big_first g hg x, sq_nonneg B]
  | one =>
    rw [E]
    change _ ≤ (_ + _ + 2 * cut x) / 4
    linarith [big_first g hg (x + g 1), big_first g hg (x - g 1), cut_nonneg x]
  | more n ih ih' =>
    rw [show n+2+1 = n+1+2 by omega, E]
    linarith [ih x, ih' (x + g (n+1+1)), ih' (x - g (n+1+1))]

private lemma no_limit (a : ℝ → ℕ → ℝ)
    (hu : ∀ n, E (samples (1/4)) cut n 0 ≤ a (1/4) n)
    (hl : ∀ n, a (3/4) n ≤ variance (samples (3/4)) n) :
    ¬ CommonLimit a := by
  rintro ⟨L,hL⟩
  have h₁ : 2*B^2 ≤ L := ge_of_tendsto
    ((hL (1/4) (by constructor <;> norm_num)).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n => (big_all _ high n 0).trans (hu _))
  have h₂ : L ≤ (∑' j, samples (3/4) j ^ 2) / 3 :=
    le_of_tendsto_of_tendsto (hL (3/4) (by constructor <;> norm_num))
      (phase _ (by norm_num)) (Eventually.of_forall hl)
  simp_rw [low] at h₂
  have hb := B_one
  unfold B at hb h₁
  nlinarith

end
end OMA.S_mo_194549

open OMA.S_mo_194549 in
theorem OMA.solution : type_of% @OMA.S_mo_194549.main := by
  refine ⟨exactLaw, limitTest, fun g n => mean g n 0, asymptotic, ?_, ?_, on_tail,
    fun r hr => ⟨sum_sq r hr.1, phase r hr.1⟩,
    no_limit _ (test_le_var _) (fun _ => le_rfl), ?_,
    fun x => ⟨cut_nonneg x, min_le_left _ _⟩, no_limit _ (fun _ => le_rfl) (test_le_var _)⟩
  · have h : Continuous base := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (continuousAt_id.max continuousAt_const).rpow_const
        (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right x 1))))
    unfold kernel
    fun_prop
  · intro u
    have hb : 0 ≤ B := by linarith [B_one]
    exact add_pos_of_pos_of_nonneg (base_pos u)
      (mul_nonneg (by positivity) (le_max_right _ _))
  · unfold cut
    fun_prop
