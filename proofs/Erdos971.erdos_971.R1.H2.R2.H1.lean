import OMAReductions.R_Erdos971_erdos_971_R1_H2_R2

/-!
Adapted from @bennybuoy's #285190. The small-prime losses telescope after
enlarging the sum to all integers up to 2000.

An elementary Chebyshev estimate with a finite certificate. For each row (k,w,l)
we use w k copies of log (n/k)! (integer division). The two lists have equal
total weight w, cancelling the n log n and n terms. The last column bounds
4096 log₂ k from below on the positive side and from above on the negative side.
The remaining list supplies positive corrections w k ψ(n/k).
-/

open Filter Finset Real Chebyshev
open scoped Topology

namespace FirstMoment

private abbrev Rows := List (ℕ × ℕ × ℕ)

private def wt (f : ℕ → ℕ → ℕ) : Rows → ℕ
  | [] => 0
  | (k,w,l) :: t => w * f k l + wt f t

private def blocks (m : ℕ) := wt (fun k _ => k * (m / k))
private def steps (m : ℕ) := wt (fun k _ => if k ≤ m then k else 0)
private def mass := wt (fun _ _ => 1)
private def bits := wt (fun _ l => l)
private def scale : ℕ := 10000000000

private def plus : List (ℕ × ℕ × ℕ) :=
  [
    (1, 10000000001, 0), (6, 1666666667, 10588), (10, 1000000000, 13606),
    (14, 408863172, 15594), (15, 420368895, 16002), (21, 97316585, 17990),
    (22, 454545455, 18265), (26, 220157092, 19253), (28, 152711271, 19690),
    (31, 3721136, 20292), (33, 129573200, 20661), (34, 164962623, 20838),
    (35, 238548049, 21009), (38, 53780218, 21495), (39, 79461208, 21649),
    (46, 140770630, 22624), (54, 3377491, 23572), (55, 100758179, 23680),
    (57, 35853479, 23891), (58, 159459231, 23994), (60, 9483001, 24194),
    (61, 55121827, 24292), (63, 34467817, 24482), (69, 63641606, 25020),
    (74, 95995438, 25433), (76, 13537360, 25591), (80, 13191735, 25894)]

private def minus : List (ℕ × ℕ × ℕ) :=
  [
    (2, 5000000000, 4097), (3, 3333333333, 6493), (5, 2000000000, 9511),
    (7, 1428571429, 11499), (11, 909090909, 14170), (13, 440314185, 15158),
    (17, 588235294, 16743), (19, 107560436, 17400), (23, 434782609, 18529),
    (29, 318918463, 19899), (30, 235229934, 20099), (37, 199321694, 21338),
    (41, 188126154, 21945), (42, 1299056, 22087), (43, 64674010, 22226),
    (53, 108001593, 23462), (59, 166400262, 24096), (64, 30762859, 24577),
    (66, 64786600, 24758), (70, 58189516, 25106), (71, 65186137, 25190),
    (72, 33818289, 25273), (78, 39730604, 25746)]

private def extra : List (ℕ × ℕ × ℕ) :=
  [
    (15, 246297773, 0), (35, 47166237, 0), (87, 76992683, 0),
    (95, 20297822, 0), (208, 8558673, 0), (471, 2945593, 0),
    (768, 3929593, 0), (833, 65499, 0), (981, 435398, 0),
    (1064, 1391826, 0), (1253, 724063, 0), (1475, 932139, 0),
    (1600, 72711442, 0), (1, 100000, 0)]

private lemma balance : mass plus = mass minus := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma small : ∀ m : Fin 1600, m.val ≠ 0 →
    scale + blocks m.val minus ≤ blocks m.val plus + steps m.val extra := by
  decide +kernel

private lemma logs₁ : ∀ r ∈ plus, 0 < r.1 ∧ 2 ^ r.2.2 ≤ r.1 ^ 4096 := by
  decide +kernel

private lemma logs₂ : ∀ r ∈ minus, 0 < r.1 ∧ r.1 ^ 4096 ≤ 2 ^ r.2.2 := by
  decide +kernel

private lemma block_bounds (m : ℕ) (t : Rows) (ht : ∀ r ∈ t, 0 < r.1) :
    blocks m t ≤ mass t * m ∧ mass t * m ≤ blocks m t + wt (fun k _ => k) t := by
  induction t with
  | nil => simp [blocks, mass, wt]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    have hk : 0 < k := ht (k,w,l) (by simp)
    obtain ⟨ha,hb⟩ := ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    have h₁ := Nat.mul_le_mul_left w (Nat.mul_div_le m k)
    have h₂ := Nat.mul_le_mul_left w (Nat.lt_div_mul_add (a := m) hk).le
    rw [Nat.mul_comm (m / k), Nat.mul_add] at h₂
    simp only [blocks, mass, wt, mul_one, add_mul] at *
    constructor <;> omega

private lemma cover (m : ℕ) (hm : 0 < m) :
    scale + blocks m minus ≤ blocks m plus + steps m extra := by
  by_cases h : m < 1600
  · exact small ⟨m,h⟩ hm.ne'
  have h₁ := (block_bounds m minus (fun r hr => (logs₂ r hr).1)).1
  have h₂ := (block_bounds m plus (fun r hr => (logs₁ r hr).1)).2
  rw [balance] at h₂
  have h₃ : scale + wt (fun k _ => k) plus ≤ steps 1600 extra := by decide +kernel
  have h₄ : steps 1600 extra ≤ steps m extra := by
    generalize extra = t
    induction t with
    | nil => exact le_rfl
    | cons r t ih =>
      obtain ⟨k,w,l⟩ := r
      apply Nat.add_le_add _ ih
      apply Nat.mul_le_mul_left
      dsimp only
      split_ifs <;> omega
  omega

open ArithmeticFunction hiding log

private lemma log_fact (n : ℕ) :
    log (n.factorial : ℝ) = ∑ j ∈ Ioc 0 n, (↑(n / j) : ℝ) * Λ j := by
  have prod_eq : (∏ j ∈ Ioc 0 n, (j : ℝ)) = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
        ext i
        simp only [mem_Ioc, mem_insert]
        omega
      rw [he, prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
  rw [← prod_eq, Real.log_prod (fun j hj => by exact_mod_cast (mem_Ioc.mp hj).1.ne')]
  have hd (i : ℕ) (hi : i ∈ Ioc 0 n) :
      log (i : ℝ) = ∑ j ∈ Ioc 0 n, if j ∣ i then Λ j else 0 := by
    rw [← vonMangoldt_sum, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
      (Nat.le_of_dvd (mem_Ioc.mp hi).1 h.1).trans (mem_Ioc.mp hi).2⟩, h.1⟩,
      fun h => ⟨h.2, (mem_Ioc.mp hi).1.ne'⟩⟩
  rw [sum_congr rfl hd, sum_comm]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

private lemma extend_sum (n k : ℕ) (f : ℕ → ℕ → ℝ)
    (hz : ∀ j, f 0 j = 0) :
    (∑ j ∈ Ioc 0 (n/k), f (n/k/j) j) = ∑ j ∈ Ioc 0 n, f (n/j/k) j := by
  rw [sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n k)) (by
    intro j hj h
    have hlt : n / k < j := by simp only [mem_Ioc] at *; omega
    rw [Nat.div_eq_of_lt hlt, hz])]
  apply sum_congr rfl
  intro j _
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm k, ← Nat.div_div_eq_div_mul]

private noncomputable def total (f : ℕ → ℝ) : Rows → ℝ
  | [] => 0
  | (k,w,_) :: t => w * f k + total f t

private lemma blocks_sum (n : ℕ) (t : Rows) (ht : ∀ r ∈ t, 0 < r.1) :
    (∑ j ∈ Ioc 0 n, (blocks (n/j) t : ℝ) * Λ j) =
      total (fun k => k * log (↑(n/k).factorial : ℝ)) t := by
  induction t with
  | nil => simp [blocks, wt, total]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    specialize ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    simp only [total, blocks, wt, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum, log_fact, extend_sum n k (fun i j => (i : ℝ) * Λ j)
        (by simp)] at ih ⊢
    rw [ih]

private lemma steps_sum (n : ℕ) (t : Rows) (ht : ∀ r ∈ t, 0 < r.1) :
    (∑ j ∈ Ioc 0 n, (steps (n/j) t : ℝ) * Λ j) =
      total (fun k => k * ψ (↑(n/k) : ℝ)) t := by
  induction t with
  | nil => simp [steps, wt, total]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    have hk : 0 < k := ht (k,w,l) (by simp)
    specialize ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    have he : ((Ioc 0 n).filter fun j => k ≤ n / j) = Ioc 0 (n/k) := by
      ext j
      rw [mem_filter, mem_Ioc, mem_Ioc]
      by_cases hj : 0 < j
      · rw [Nat.le_div_iff_mul_le hj, Nat.le_div_iff_mul_le hk, Nat.mul_comm k]
        exact ⟨fun h => ⟨hj,h.2⟩, fun h => ⟨⟨hj,le_trans (Nat.le_div_iff_mul_le hk |>.mpr h.2)
          (Nat.div_le_self n k)⟩,h.2⟩⟩
      · simp [hj]
    simp only [steps, wt, total, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum] at ih ⊢
    rw [ih]
    simp only [apply_ite Nat.cast, Nat.cast_zero, ite_mul, zero_mul, ← sum_filter,
      he, mul_sum, psi, Nat.floor_natCast]

private lemma extra_pos : ∀ r ∈ extra, 0 < r.1 := by decide +kernel

private lemma weighted (n : ℕ) :
    (scale : ℝ) * ψ n + total (fun k => k * log (↑(n/k).factorial : ℝ)) minus ≤
      total (fun k => k * log (↑(n/k).factorial : ℝ)) plus +
      total (fun k => k * ψ (↑(n/k) : ℝ)) extra := by
  rw [← blocks_sum n minus (fun r hr => (logs₂ r hr).1),
    ← blocks_sum n plus (fun r hr => (logs₁ r hr).1), ← steps_sum n extra extra_pos,
    psi, Nat.floor_natCast, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
  exact_mod_cast cover (n/j) (Nat.div_pos (mem_Ioc.mp hj).2 (mem_Ioc.mp hj).1)

private lemma log_div_zero :
    Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma fact_limit :
    Tendsto (fun n : ℕ => log (n.factorial : ℝ) / n - log n) atTop (𝓝 (-1)) := by
  obtain ⟨a,ha,h⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have h₁ := (h.log ha.ne').div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := ((tendsto_const_nhds (x := log 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add log_div_zero
  have h₃ := (h₁.add (h₂.const_mul (1/2))).sub_const 1
  norm_num at h₃
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num) hn'.ne',
    log_div hn'.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

private noncomputable def term (n k : ℕ) : ℝ :=
  k * log (↑(n/k).factorial : ℝ) / n - (log n - 1)

private lemma term_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => term n k) atTop (𝓝 (-log k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : Tendsto (fun n : ℕ => (↑(n/k) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
    apply ((tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1 / (k : ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards with n
    simp [one_div, inv_mul_eq_div, Nat.floor_div_natCast]
  have hr : Tendsto (fun n : ℕ => (↑(n%k) : ℝ) * (log n / n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (k : ℝ) * (log n / n)) atTop (𝓝 0) by
        simpa using log_div_zero.const_mul (k : ℝ))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hk).le) (by positivity)
  have ht := (((hq.const_mul (k : ℝ)).mul
    ((fact_limit.comp (Nat.tendsto_div_const_atTop hk.ne')).add
      (hq.log (by positivity)))).add_const 1).sub hr
  rw [mul_one_div_cancel hk'.ne', one_mul, one_div, log_inv] at ht
  convert ht.congr' _ using 2
  · ring_nf
  filter_upwards [eventually_ge_atTop k] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hn
  have hm : (0 : ℝ) < ↑(n/k) := by exact_mod_cast Nat.div_pos hn hk
  have he : (↑(n%k) : ℝ) = n - (k : ℝ) * ↑(n/k) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div n k
  dsimp only [Function.comp_apply, term]
  rw [log_div hm.ne' hp.ne', he]
  field_simp
  ring

private lemma total_limit (t : Rows) (ht : ∀ r ∈ t, 0 < r.1) :
    Tendsto (fun n => total (fun k => k * log (↑(n/k).factorial : ℝ)) t / n -
      mass t * (log n - 1)) atTop (𝓝 (-total (fun k => log k) t)) := by
  induction t with
  | nil => simp [total, mass, wt]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    specialize ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    have h := ((term_limit k (ht (k,w,l) (by simp))).const_mul (w : ℝ)).add ih
    simp only [total, mass, wt, mul_one, Nat.cast_add, neg_add, mul_neg] at *
    apply h.congr'
    filter_upwards with n
    unfold term
    ring

private lemma cast_pow_bound {a b i j : ℕ} (h : a ^ i ≤ b ^ j) :
    (a : ℝ) ^ i ≤ (b : ℝ) ^ j := by exact_mod_cast h

private lemma log_lower (t : Rows)
    (ht : ∀ r ∈ t, 0 < r.1 ∧ 2 ^ r.2.2 ≤ r.1 ^ 4096) :
    (bits t : ℝ) * log 2 ≤ 4096 * total (fun k => log k) t := by
  induction t with
  | nil => simp [total, bits, wt]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    specialize ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    have he : (2 : ℝ) ^ l ≤ (k : ℝ) ^ 4096 := by
      simpa only [Nat.cast_ofNat] using cast_pow_bound (ht (k,w,l) (by simp)).2
    have h := log_le_log (by positivity) he
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
    simp only [bits, wt, Nat.cast_add, Nat.cast_mul, total, add_mul, mul_add] at *
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w)]) ih

private lemma log_upper (t : Rows)
    (ht : ∀ r ∈ t, 0 < r.1 ∧ r.1 ^ 4096 ≤ 2 ^ r.2.2) :
    4096 * total (fun k => log k) t ≤ (bits t : ℝ) * log 2 := by
  induction t with
  | nil => simp [total, bits, wt]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    specialize ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    have hk : 0 < k := (ht (k,w,l) (by simp)).1
    have he : (k : ℝ) ^ 4096 ≤ 2 ^ l := by
      simpa only [Nat.cast_ofNat] using cast_pow_bound (ht (k,w,l) (by simp)).2
    have h := log_le_log (by positivity) he
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
    simp only [bits, wt, Nat.cast_add, Nat.cast_mul, total, add_mul, mul_add] at *
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w)]) ih

private lemma cost :
    ∀ᶠ n : ℕ in atTop,
      total (fun k => k * log (↑(n/k).factorial : ℝ)) plus -
      total (fun k => k * log (↑(n/k).factorial : ℝ)) minus ≤ 9910000000 * n := by
  have h := (total_limit plus (fun r hr => (logs₁ r hr).1)).sub
    (total_limit minus (fun r hr => (logs₂ r hr).1))
  have he : -total (fun k => log k) plus - -total (fun k => log k) minus < 9910000000 := by
    have h₁ := log_lower plus logs₁
    have h₂ := log_upper minus logs₂
    rw [show bits plus = 93198900755665 by decide +kernel, Nat.cast_ofNat] at h₁
    rw [show bits minus = 151715873401708 by decide +kernel, Nat.cast_ofNat] at h₂
    linarith only [h₁,h₂,Real.log_two_lt_d9]
  filter_upwards [h.eventually (gt_mem_nhds he), eventually_gt_atTop 0] with n hn hp
  rw [balance, sub_sub_sub_cancel_right, ← sub_div] at hn
  exact (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < n)).mp hn.le

private lemma corrections (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ψ n ≤ C * n) (t : Rows) (ht : ∀ r ∈ t, 0 < r.1) :
    ∀ᶠ n : ℕ in atTop, total (fun k => k * ψ (↑(n/k) : ℝ)) t ≤ mass t * (C * n) := by
  induction t with
  | nil => simp [total, mass, wt]
  | cons r t ih =>
    obtain ⟨k,w,l⟩ := r
    have hk : 0 < k := ht (k,w,l) (by simp)
    filter_upwards [ih (fun r hr => ht r (List.mem_cons_of_mem _ hr)),
      (Nat.tendsto_div_const_atTop hk.ne').eventually h] with n hn he
    simp only [total, mass, wt, mul_one, Nat.cast_add, add_mul] at *
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg w)) hn
    calc
      _ ≤ (k : ℝ) * (C * ↑(n/k)) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)
      _ = C * (k * (↑(n/k) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n k) hc

private lemma improve (C D : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ψ n ≤ C * n)
    (hd : 9910000000 + 482548741 * C ≤ 10000000000 * D) :
    ∀ᶠ n : ℕ in atTop, ψ n ≤ D * n := by
  filter_upwards [cost, corrections C hc h extra extra_pos] with n h₁ h₂
  rw [show mass extra = 482548741 by decide +kernel, Nat.cast_ofNat] at h₂
  have h₃ := weighted n
  rw [scale, Nat.cast_ofNat] at h₃
  linarith only [h₁,h₂,h₃, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]

private lemma psi_bound : ∀ᶠ n : ℕ in atTop, ψ n ≤ 1.043 * n := by
  apply improve 1.055 _ (by norm_num) _ (by norm_num)
  apply improve 1.29 _ (by norm_num) _ (by norm_num)
  apply improve 6 _ (by norm_num) _ (by norm_num)
  filter_upwards with n
  apply (psi_le_const_mul_self (Nat.cast_nonneg n)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

private lemma prime_bound :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 1.044 * x / log x := by
  have hi := integral_theta_div_log_sq_isLittleO.bound (show (0 : ℝ) < 0.001 by norm_num)
  filter_upwards [eventually_ge_atTop 2, hi, tendsto_nat_floor_atTop.eventually psi_bound]
    with x hx h hψ
  have ht : θ x ≤ 1.043 * x := by
    apply (theta_le_psi x).trans
    rw [psi_eq_psi_coe_floor]
    exact hψ.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  have hp : 0 < log x := log_pos (by linarith)
  rw [primeCounting_eq_theta_div_log_add_integral hx,
    show (1.044 : ℝ) = 1.043 + 0.001 by norm_num, add_mul, add_div]
  rw [norm_of_nonneg (show 0 ≤ x / log x from div_nonneg (by linarith) hp.le),
    ← mul_div_assoc] at h
  exact add_le_add (div_le_div_of_nonneg_right ht hp.le) ((le_norm_self _).trans h)

/-- The contribution to log(d/φ(d)) from primes larger than 2000
is at most one thousandth of log d. -/
private lemma log_loss (p : ℕ) (hp : p.Prime) :
    log p - log (↑(p-1) : ℝ) ≤ 0.001 * log p +
      if p ≤ 2000 then log p - log (↑(p-1) : ℝ) else 0 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂ := log_le_log (by norm_num) hp'
  split_ifs with h
  · linarith [Real.log_two_gt_d9]
  rw [Nat.cast_sub hp.one_le, Nat.cast_one, ← log_div (by positivity) h₁.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ h₁]
  have h₃ : (2001 : ℝ) ≤ p := by exact_mod_cast Nat.lt_of_not_ge h
  nlinarith [Real.log_two_gt_d9]

private lemma totient_bound (d : ℕ) (hd : 0 < d) :
    0.999 * log d - 8 ≤ log d.totient := by
  have hp (p : ℕ) (h : p ∈ d.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors h
  have ha (p : ℕ) (h : p ∈ d.primeFactors) : (0 : ℝ) < p :=
    by exact_mod_cast (hp p h).pos
  have hb (p : ℕ) (h : p ∈ d.primeFactors) : (0 : ℝ) < ↑(p-1) :=
    by exact_mod_cast Nat.sub_pos_of_lt (hp p h).one_lt
  have he := congrArg (fun n : ℕ => log (n : ℝ)) (Nat.totient_mul_prod_primeFactors d)
  have hd' : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  rw [log_mul hd'.ne' (prod_pos ha).ne', log_mul (by positivity) (prod_pos hb).ne',
    log_prod (fun p h => (ha p h).ne'), log_prod (fun p h => (hb p h).ne')] at he
  have hs := sum_le_sum (s := d.primeFactors) (fun p h => log_loss p (hp p h))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_filter] at hs
  have hcard : ∑ p ∈ d.primeFactors.filter (· ≤ 2000),
      (log p - log (↑(p-1) : ℝ)) ≤ 8 := by
    calc
      _ ≤ ∑ p ∈ range 2001, (log p - log (↑(p-1) : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun p h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
        intro p _ _
        by_cases h : p ≤ 1
        · interval_cases p <;> simp
        exact sub_nonneg.mpr (log_le_log (by exact_mod_cast (show 0 < p-1 by omega))
          (by exact_mod_cast Nat.sub_le p 1))
      _ = log 2000 := by
        simpa using sum_range_sub (fun p : ℕ => log (↑(p-1) : ℝ)) 2001
      _ ≤ log ((2 : ℝ)^11) := log_le_log (by norm_num) (by norm_num)
      _ ≤ 8 := by rw [log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hsum : ∑ p ∈ d.primeFactors, log p ≤ log d := by
    rw [← log_prod (fun p h => (ha p h).ne')]
    apply log_le_log (prod_pos ha)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  linarith only [he, hs, hcard, hsum]

private lemma hits_le (d n : ℕ) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d),
      (((range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d])).card : ℝ)) ≤
      (Nat.primeCounting n : ℝ) := by
  let U := (range d).filter (fun a => a.Coprime d)
  let P := (range (n+1)).filter Nat.Prime
  have he (a : ℕ) (ha : a ∈ U) :
      (range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]) =
        P.filter (fun p => p % d = a) := by
    have h := mem_range.mp (mem_filter.mp ha).1
    ext p
    simp [P, Nat.ModEq, Nat.mod_eq_of_lt h, and_assoc]
  rw [sum_congr rfl (fun a ha => congrArg (fun s : Finset ℕ => (s.card : ℝ)) (he a ha)),
    ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  have hP : Nat.primeCounting n = P.card := Nat.count_eq_card_filter_range _ _
  rw [hP]
  exact_mod_cast card_le_card (filter_subset _ _)

end FirstMoment

open FirstMoment

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos971_erdos_971_R1_H2_R2.H1
  obtain ⟨X, hX⟩ := eventually_atTop.1 prime_bound
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop 8000),
    hl.eventually (eventually_ge_atTop X)] with d hd hlog hlarge
  let x := (1 + (1 : ℝ) / 20) * (d.totient : ℝ) * log d
  change 8000 ≤ log d at hlog
  change X ≤ log d at hlarge
  have ht : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hx : X ≤ x := by
    apply hlarge.trans
    unfold x
    nlinarith
  have hphi : (d.totient : ℝ) ≤ x := by
    unfold x
    nlinarith
  have h₁ : 0.998 * log d ≤ log x := by
    have h := log_le_log (by linarith : (0 : ℝ) < d.totient) hphi
    linarith [totient_bound d hd]
  have h₂ : 0 < log x := by linarith
  have h₃ : 10 * (1.044 * x / log x) ≤ 11 * d.totient := by
    rw [← mul_div_assoc, div_le_iff₀ h₂]
    unfold x at h₁ ⊢
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) d.totient),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d.totient) (show 0 ≤ log d by linarith)]
  exact le_trans (mul_le_mul_of_nonneg_left ((hits_le d ⌊x⌋₊).trans (hX x hx))
    (by norm_num)) h₃
