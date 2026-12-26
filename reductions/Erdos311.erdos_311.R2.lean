import FormalConjectures.ErdosProblems.«311»

-- Reduction Erdos311.erdos_311.R2 of Erdős Problem 311 — erdos 311
-- Credit: @Ethant35
/-!
# A sparse two-scale criterion for the Egyptian fraction gap
Author: Ethan

Convergence on powers of two alone permits oscillations between them.
A one-sided tripling estimate along each fixed geometric sequence
3^j · 2^n propagates the lower bound. The upper bound follows by continuing
to a power of three just below a dyadic multiple. Density and compactness
then give the full limit. Both conditions are necessary as well.
-/

namespace OMA.R_Erdos311_erdos_311_R2

open Filter Set Topology Erdos311

/- Only a dyadic limit and a one-sided tripling inequality on the sparse set of
   3-smooth indices are needed. In H2 the starting exponent j is fixed before
   n grows. No uniformity in j or in the loss parameter is required. -/

def H1 : Prop :=
  ∃ c ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n : ℕ => -Real.log (delta (2 ^ n)) / (↑(2 ^ n : ℕ) : ℝ)) atTop (𝓝 c)

def H2 : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    delta (3 ^ (j + 1) * 2 ^ n) ≤
      Real.exp (ε * (↑(3 ^ (j + 1) * 2 ^ n : ℕ) : ℝ)) * delta (3 ^ j * 2 ^ n) ^ 3

lemma delta_attained (N : ℕ) :
    delta N ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, delta N = |1 - ∑ i ∈ A, (1 : ℝ) / i| := by
  let S := {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ i ∈ A, (1 : ℝ) / i|}
  have ne : S.Nonempty := ⟨1, one_ne_zero, ∅, Finset.empty_subset _, by simp⟩
  have fin : S.Finite := by
    refine (((Finset.Icc 1 N).powerset.finite_toSet.image
      (fun A : Finset ℕ => |1 - ∑ i ∈ A, (1 : ℝ) / i|))).subset ?_
    rintro x ⟨_, A, hA, rfl⟩
    exact ⟨A, Finset.mem_powerset.mpr hA, rfl⟩
  exact ne.csInf_mem fin

lemma delta_pos (N : ℕ) : 0 < delta N := by
  obtain ⟨hn, A, _, he⟩ := delta_attained N
  exact lt_of_le_of_ne (he ▸ abs_nonneg _) (Ne.symm hn)

lemma delta_anti : Antitone delta := by
  intro a b hab
  obtain ⟨hn, A, ha, he⟩ := delta_attained a
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨_, S, _, rfl⟩
    exact abs_nonneg _
  · exact ⟨hn, A, ha.trans (Finset.Icc_subset_Icc le_rfl hab), he⟩

lemma log_ratio_irrational : Irrational (Real.log 3 / Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨q, hq⟩
  have pq : 0 < q := by
    have : 0 < (q : ℝ) := by rw [hq]; positivity
    exact_mod_cast this
  have pn := Rat.num_pos.mpr pq
  have pd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Rat.cast_def, div_eq_div_iff pd h2.ne'] at hq
  have he : (3 : ℝ) ^ q.den = 2 ^ q.num.toNat := by
    apply Real.log_injOn_pos (show 0 < (3 : ℝ)^q.den by positivity)
      (show 0 < (2 : ℝ)^q.num.toNat by positivity)
    rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg pn.le]
    linarith
  have he' : (3 : ℕ) ^ q.den = 2 ^ q.num.toNat := by exact_mod_cast he
  have heven : Even ((2 : ℕ) ^ q.num.toNat) := even_two.pow_of_ne_zero (by omega)
  rw [← he'] at heven
  exact Nat.not_even_iff_odd.mpr ((by decide : Odd (3 : ℕ)).pow) heven

/-- Ratios of powers of three to powers of two hit any positive interval,
even with an arbitrarily large lower bound on the numerator exponent. -/
lemma dense_ratios {a b : ℝ} (ha : 0 < a) (hab : a < b) (J : ℕ) :
    ∃ j m : ℕ, J ≤ j ∧ a < (3 : ℝ)^j / 2^m ∧ (3 : ℝ)^j / 2^m < b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let : Fact (0 < Real.log 2) := ⟨h2⟩
  have hd : DenseRange (fun n : ℕ => n • (↑(Real.log 3) : AddCircle (Real.log 2))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr log_ratio_irrational)
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log b / Real.log 3)
  let K := k + J
  have hb : Real.log b < K * Real.log 3 :=
    (div_lt_iff₀ h3).mp (hk.trans_le (Nat.cast_le.mpr (Nat.le_add_right k J)))
  let U := Ioo (Real.log a - K * Real.log 3) (Real.log b - K * Real.log 3)
  let f := fun x : ℝ => (↑x : AddCircle (Real.log 2))
  have ho : IsOpenMap f := QuotientAddGroup.isOpenMap_coe
  have hu : U.Nonempty := nonempty_Ioo.mpr (sub_lt_sub_right (Real.log_lt_log ha hab) _)
  obtain ⟨n, x, hx, hn⟩ := hd.exists_mem_open (ho U isOpen_Ioo) (hu.image f)
  have hex : (↑(n • Real.log 3 - x) : AddCircle (Real.log 2)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_nsmul, sub_eq_zero]
    exact hn.symm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).mp hex
  rw [zsmul_eq_mul, nsmul_eq_mul] at hz
  have hx1 := hx.1
  have hx2 := hx.2
  have hz0 : 0 ≤ z := by
    by_contra! h
    have : (z : ℝ) < 0 := by exact_mod_cast h
    linarith [mul_neg_of_neg_of_pos this h2, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h3.le]
  refine ⟨n + K, z.toNat, by unfold K; omega, ?_⟩
  rw [← Real.log_lt_log_iff ha (by positivity), ← Real.log_lt_log_iff (by positivity) (ha.trans hab),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_add, ← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hz0]
  constructor <;> linarith

/-- Logarithms turn the tripling estimate into a one-sided comparison of rates. -/
lemma tripling_iff (j n : ℕ) (ε : ℝ) :
    delta (3 ^ (j + 1) * 2 ^ n) ≤
        Real.exp (ε * (↑(3 ^ (j + 1) * 2 ^ n : ℕ) : ℝ)) * delta (3 ^ j * 2 ^ n) ^ 3 ↔
    -Real.log (delta (3 ^ j * 2 ^ n)) / (↑(3 ^ j * 2 ^ n : ℕ) : ℝ) ≤
      -Real.log (delta (3 ^ (j + 1) * 2 ^ n)) / (↑(3 ^ (j + 1) * 2 ^ n : ℕ) : ℝ) + ε := by
  have ha := delta_pos (3 ^ j * 2 ^ n)
  have hb := delta_pos (3 ^ (j + 1) * 2 ^ n)
  have id3 : (↑(3 ^ (j + 1) * 2 ^ n : ℕ) : ℝ) = 3 * (↑(3 ^ j * 2 ^ n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [← Real.log_le_log_iff hb (mul_pos (Real.exp_pos _) (pow_pos ha 3)),
    Real.log_mul (Real.exp_pos _).ne' (pow_pos ha 3).ne', Real.log_exp, Real.log_pow, id3]
  have hX : 0 < (↑(3 ^ j * 2 ^ n : ℕ) : ℝ) := by positivity
  generalize (↑(3 ^ j * 2 ^ n : ℕ) : ℝ) = X at hX ⊢
  norm_num
  field_simp
  constructor <;> intro h <;> linarith

lemma iterate_tripling (r : ℕ → ℝ)
    (h : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      r (3 ^ j * 2 ^ n) ≤ r (3 ^ (j + 1) * 2 ^ n) + ε)
    {i j : ℕ} (hij : i ≤ j) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, r (3 ^ i * 2 ^ n) ≤ r (3 ^ j * 2 ^ n) + ε := by
  induction j, hij using Nat.le_induction generalizing ε with
  | base => exact Eventually.of_forall fun _ => le_add_of_nonneg_right he.le
  | succ j _ ih =>
    filter_upwards [ih (ε / 2) (half_pos he), h j (ε / 2) (half_pos he)] with n hn hj
    linarith


/-- Every fixed ray inherits the dyadic limit. For the upper estimate one
continues along the tripling chain until just below a dyadic multiple. -/
lemma ray_limit (r : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hm : ∀ a b : ℕ, 0 < a → a ≤ b → (a : ℝ) * r a ≤ b * r b)
    (h0 : Tendsto (fun n : ℕ => r (2 ^ n)) atTop (𝓝 c))
    (ht : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      r (3 ^ j * 2 ^ n) ≤ r (3 ^ (j + 1) * 2 ^ n) + ε)
    (i : ℕ) : Tendsto (fun n : ℕ => r (3 ^ i * 2 ^ n)) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro L hL
    have he := half_pos (sub_pos.mpr hL)
    filter_upwards [h0.eventually (lt_mem_nhds (show L + (c - L) / 2 < c by linarith)),
      iterate_tripling r ht (Nat.zero_le i) _ he] with n hn hi
    simp only [pow_zero, one_mul] at hi
    linarith
  · intro L hL
    let v := (L + c) / 2
    have hv : c < v := by unfold v; linarith
    have hvL : v < L := by unfold v; linarith
    have hv0 := hc.trans hv
    obtain ⟨j, m, hj, hlo, hhi⟩ :=
      dense_ratios (div_pos hc hv0) ((div_lt_one hv0).mpr hv) i
    have hcv : c < (3 : ℝ)^j / 2^m * v := (div_lt_iff₀ hv0).mp hlo
    have h32 : (3 : ℕ)^j < 2^m := by
      have h := (div_lt_one (by positivity : (0 : ℝ) < 2^m)).mp hhi
      exact_mod_cast h
    have hshift := (tendsto_add_atTop_iff_nat m).mpr h0
    filter_upwards [hshift.eventually (gt_mem_nhds hcv),
      iterate_tripling r ht hj (L - v) (sub_pos.mpr hvL)] with n hn hi
    have hass : (3 : ℕ)^j * 2^n ≤ 2^(n + m) := by
      rw [add_comm n m, pow_add]
      exact Nat.mul_le_mul_right _ h32.le
    have hmul := hm _ _ (by positivity) hass
    have hr : (3 : ℝ)^j / 2^m * r (3^j * 2^n) ≤ r (2^(n+m)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2^m)]
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^n by positivity)
      push_cast at hmul
      rw [pow_add] at hmul
      linarith
    have hjv := lt_of_mul_lt_mul_left (hr.trans_lt hn) (by positivity : (0 : ℝ) ≤ 3^j / 2^m)
    linarith


/-- The same limits can be sampled with any fixed dyadic shift. -/
lemma shifted_ray (r : ℕ → ℝ) {c : ℝ}
    (h : ∀ j : ℕ, Tendsto (fun n : ℕ => r (3 ^ j * 2 ^ n)) atTop (𝓝 c))
    (j m : ℕ) :
    Tendsto (fun n : ℕ => r (3 ^ j * 2 ^ (n - m))) atTop (𝓝 c) ∧
    ∀ᶠ n : ℕ in atTop,
      (↑(3 ^ j * 2 ^ (n - m) : ℕ) : ℝ) = (3 : ℝ)^j / 2^m * 2^n := by
  constructor
  · apply (tendsto_add_atTop_iff_nat m).mp
    simpa only [Nat.add_sub_cancel] using h j
  · filter_upwards [eventually_ge_atTop m] with n hn
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 : ℝ)^m ≠ 0),
      mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

/-- Find two rays whose mantissas a,b enclose x. Their separation is small
enough that monotonicity alone gives the desired bounds between them. -/
lemma local_interval (r : ℕ → ℝ) {c L U x : ℝ} (hL : 0 ≤ L) (hl : L < c)
    (hu : c < U) (hx : 0 < x)
    (hm : ∀ a b : ℕ, 0 < a → a ≤ b → (a : ℝ) * r a ≤ b * r b)
    (h : ∀ j : ℕ, Tendsto (fun n : ℕ => r (3 ^ j * 2 ^ n)) atTop (𝓝 c)) :
    ∃ W ∈ 𝓝 x, ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, (N : ℝ) / 2^n ∈ W → L < r N ∧ r N < U := by
  have hc := hL.trans_lt hl
  have hU := hc.trans hu
  let t := max (L / c) (c / U)
  have ht : 0 < t := lt_of_lt_of_le (div_pos hc hU) (le_max_right _ _)
  have ht1 : t < 1 := max_lt ((div_lt_one hc).mpr hl) ((div_lt_one hU).mpr hu)
  obtain ⟨i, k, _, hi, hi'⟩ :=
    dense_ratios (mul_pos ht hx) (mul_lt_of_lt_one_left hx ht1) 0
  let a := (3 : ℝ)^i / 2^k
  have ha : 0 < a := (mul_pos ht hx).trans hi
  obtain ⟨j, m, _, hj, hj'⟩ :=
    dense_ratios hx ((lt_div_iff₀ ht).mpr (by rwa [mul_comm])) 0
  let b := (3 : ℝ)^j / 2^m
  have hb : 0 < b := hx.trans hj
  have hba : b * t < a := (lt_div_iff₀ ht).mp hj'
  have hca : b * L / a < c := by
    rw [div_lt_iff₀ ha, mul_comm c a, ← div_lt_iff₀ hc, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le).trans_lt hba
  have hcb : c < a * U / b := by
    rw [lt_div_iff₀ hb, mul_comm c b, ← div_lt_iff₀ hU, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le).trans_lt hba
  obtain ⟨hai, hai'⟩ := shifted_ray r h i k
  obtain ⟨hbj, hbj'⟩ := shifted_ray r h j m
  refine ⟨Ioo a b, Ioo_mem_nhds hi' hj, ?_⟩
  filter_upwards [hai.eventually (lt_mem_nhds hca), hbj.eventually (gt_mem_nhds hcb),
    hai', hbj'] with n hleft hright hy hz
  intro N hN
  let y := 3 ^ i * 2 ^ (n - k)
  let z := 3 ^ j * 2 ^ (n - m)
  have hpow : (0 : ℝ) < 2^n := by positivity
  have hyN : (y : ℝ) < N := hy.trans_lt ((lt_div_iff₀ hpow).mp hN.1)
  have hNz : (N : ℝ) < z := ((div_lt_iff₀ hpow).mp hN.2).trans_eq hz.symm
  have hyN' : y < N := by exact_mod_cast hyN
  have hNz' : N < z := by exact_mod_cast hNz
  have hy0 : 0 < y := by unfold y; positivity
  have hN0 := hy0.trans hyN'
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hly : b * L < r y * a := (div_lt_iff₀ ha).mp hleft
  have hzu : r z * b < a * U := (lt_div_iff₀ hb).mp hright
  constructor
  · apply lt_of_mul_lt_mul_left _ hN0'.le
    calc
      (N : ℝ) * L ≤ z * L := mul_le_mul_of_nonneg_right hNz.le hL
      _ < y * r y := by
        change (↑(3 ^ j * 2 ^ (n - m) : ℕ) : ℝ) * L <
          (↑(3 ^ i * 2 ^ (n - k) : ℕ) : ℝ) * r y
        rw [hy, hz]
        change b * 2^n * L < a * 2^n * r y
        linarith [mul_lt_mul_of_pos_right hly hpow]
      _ ≤ N * r N := hm _ _ hy0 hyN'.le
  · apply lt_of_mul_lt_mul_left _ hN0'.le
    calc
      (N : ℝ) * r N ≤ z * r z := hm _ _ hN0 hNz'.le
      _ < y * U := by
        change (↑(3 ^ j * 2 ^ (n - m) : ℕ) : ℝ) * r z <
          (↑(3 ^ i * 2 ^ (n - k) : ℕ) : ℝ) * U
        rw [hy, hz]
        change b * 2^n * r z < a * 2^n * U
        linarith [mul_lt_mul_of_pos_right hzu hpow]
      _ ≤ N * U := mul_le_mul_of_nonneg_right hyN.le hU.le


/-- A finite cover of [1,2] makes the estimates uniform in the mantissa. -/
lemma all_indices (r : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hm : ∀ a b : ℕ, 0 < a → a ≤ b → (a : ℝ) * r a ≤ b * r b)
    (h : ∀ j : ℕ, Tendsto (fun n : ℕ => r (3 ^ j * 2 ^ n)) atTop (𝓝 c)) :
    Tendsto r atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let L := max 0 (c - ε)
  let U := c + ε
  have hL : 0 ≤ L := le_max_left _ _
  have hl : L < c := max_lt hc (sub_lt_self _ he)
  have hu : c < U := lt_add_of_pos_right _ he
  have hloc : ∀ x : ℝ, ∃ W ∈ 𝓝 x, x ∈ Icc (1 : ℝ) 2 →
      ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (N : ℝ) / 2^n ∈ W → L < r N ∧ r N < U := by
    intro x
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · obtain ⟨W, hW, hw⟩ := local_interval r hL hl hu (zero_lt_one.trans_le hx.1) hm h
      exact ⟨W, hW, fun _ => hw⟩
    · exact ⟨univ, univ_mem, fun hy => (hx hy).elim⟩
  choose W hW hloc' using hloc
  obtain ⟨t, ht, hcov⟩ := (isCompact_Icc : IsCompact (Icc (1 : ℝ) 2)).elim_nhds_subcover
    W (fun x _ => hW x)
  have hevt : ∀ᶠ n : ℕ in atTop, ∀ x ∈ t, ∀ N : ℕ,
      (N : ℝ) / 2^n ∈ W x → L < r N ∧ r N < U :=
    (eventually_all_finset t).mpr fun x hx => hloc' x (ht x hx)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevt
  filter_upwards [eventually_ge_atTop (2^M : ℕ)] with N hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  let n := Nat.log 2 N
  have hn : M ≤ n := Nat.le_log_of_pow_le (by decide) hN
  have hpow : (0 : ℝ) < 2^n := by positivity
  have hw : (N : ℝ) / 2^n ∈ Icc (1 : ℝ) 2 := by
    constructor
    · rw [le_div_iff₀ hpow, one_mul]
      exact_mod_cast Nat.pow_log_le_self 2 hN0.ne'
    · rw [div_le_iff₀ hpow, mul_comm, ← pow_succ]
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.mp (hcov hw)
  obtain ⟨hl', hu'⟩ := hM n hn x hx N hx'
  rw [Real.dist_eq, abs_lt]
  unfold U at hu'
  constructor <;> linarith [show c - ε ≤ L from le_max_right _ _]

theorem main : H1 → H2 → type_of% @Erdos311.erdos_311 := by
  rintro ⟨c, hc, h0⟩ ht
  let r := fun N : ℕ => -Real.log (delta N) / (N : ℝ)
  have hm : ∀ a b : ℕ, 0 < a → a ≤ b → (a : ℝ) * r a ≤ b * r b := by
    intro a b ha hab
    have hb := ha.trans_le hab
    unfold r
    rw [mul_div_cancel₀ _ (by positivity : (a : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by positivity : (b : ℝ) ≠ 0)]
    exact neg_le_neg (Real.log_le_log (delta_pos b) (delta_anti hab))
  refine ⟨c, hc, all_indices r hc.1 hm (ray_limit r hc.1 hm h0 ?_)⟩
  intro j ε he
  filter_upwards [ht j ε he] with n hn
  exact (tripling_iff j n ε).mp hn

/-- The sparse criterion loses no information. A full limit forces both
the dyadic convergence and the one-sided tripling estimate. -/
theorem necessary :
    (∃ c ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ => -Real.log (delta N) / N) atTop (𝓝 c)) → H1 ∧ H2 := by
  rintro ⟨c, hc, h⟩
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  have hray (j : ℕ) : Tendsto (fun n : ℕ => 3^j * 2^n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by positivity)) hpow
  refine ⟨⟨c, hc, h.comp hpow⟩, ?_⟩
  intro j ε he
  filter_upwards [(h.comp (hray j)).eventually (gt_mem_nhds (show c < c + ε / 2 by linarith)),
    (h.comp (hray (j+1))).eventually (lt_mem_nhds (show c - ε / 2 < c by linarith))] with n ha hb
  apply (tripling_iff j n ε).mpr
  simp only [Function.comp_apply] at ha hb
  linarith

end OMA.R_Erdos311_erdos_311_R2
