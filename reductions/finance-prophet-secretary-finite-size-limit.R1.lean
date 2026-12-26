import OMAStatements.S_finance_prophet_secretary_finite_size_limit

-- Reduction finance-prophet-secretary-finite-size-limit.R1
-- Credit: @Ico-NLE
-- Source: https://arxiv.org/abs/2612.28096v1
-- The error from intermediate sizes is paid by a bounded increasing
-- function of the target size. See potential_of_squares and finite_charges.

open Filter MeasureTheory
open scoped NNReal Topology
open OMA.S_finance_prophet_secretary_finite_size_limit

namespace OMA.R_finance_prophet_secretary_finite_size_limit_R1

/-- Normalized compactified optimizers with uniformly bounded sum of
quarter moments. The scalar is paid upon reaching the label.
This follows from Li, Section 3, with the pure scalar for n = 1. -/
def H1 : Prop :=
  let pay := fun {n : ℕ} (μ : Laws n) (a : Fin n → ℝ) =>
    let step := fun (v : Finset (Fin n) → ℝ) (s : Finset (Fin n)) =>
      bellman μ v s + (∑ i ∈ s, a i) / (s.card : ℝ)
    step^[n] (fun _ => 0) Finset.univ
  let size := fun {n : ℕ} (μ : Laws n) (a : Fin n → ℝ) (i : Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x : ℝ)) ∂(μ i).toMeasure
  ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ+, ∃ (μ : Laws n.val) (a : Fin n.val → ℝ),
    (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) ∧ (∀ i, 0 ≤ a i) ∧
    1 / 4 ≤ ∑ i, a i ∧ prophet μ + ∑ i, a i = 1 ∧
    (∑ i, size μ a i) ≤ M ∧ pay μ a ≤ worstRatio n

/-- A finite comparison for arbitrary normalized compactified data and
any common lower bound s on ordinary ratios. The u_i are nonnegative
charges. The sum of their squares is paid for by the initial excess, while
the square of their sum controls the cost of the new ordinary instance.
Only the labels of weight at most T/m enter the error sum. -/
def H2 : Prop :=
  let pay := fun {n : ℕ} (μ : Laws n) (a : Fin n → ℝ) =>
    let step := fun (v : Finset (Fin n) → ℝ) (s : Finset (Fin n)) =>
      bellman μ v s + (∑ i ∈ s, a i) / (s.card : ℝ)
    step^[n] (fun _ => 0) Finset.univ
  let size := fun {n : ℕ} (μ : Laws n) (a : Fin n → ℝ) (i : Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x : ℝ)) ∂(μ i).toMeasure
  ∀ s : ℝ, 0 ≤ s →
    (∀ (k : ℕ+) (ν : Laws k.val), Admissible ν → s ≤ online ν / prophet ν) →
  ∀ M : ℝ, 1 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∃ T C : ℝ, 0 ≤ T ∧ 0 < C ∧ ∃ N : ℕ+,
    ∀ (n : ℕ+) (μ : Laws n.val) (a : Fin n.val → ℝ),
      (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) → (∀ i, 0 ≤ a i) →
      1 / 4 ≤ ∑ i, a i → prophet μ + ∑ i, a i = 1 →
      (∑ i, size μ a i) ≤ M →
    ∀ m : ℕ+, N ≤ m →
      ∃ (u : Fin n.val → ℝ) (ν : Laws m.val),
        (∀ i, 0 ≤ u i ∧ u i ≤ C * size μ a i) ∧
        (∑ i, u i ^ 2) ≤ pay μ a - s ∧ Admissible ν ∧
        (m.val : ℝ) * (online ν / prophet ν - s) ≤ (∑ i, u i) ^ 2 + ε +
          C * ((m.val : ℝ) * (pay μ a - s) + (m.val : ℝ) *
            ∑ i, if (m.val : ℝ) * size μ a i ≤ T then size μ a i ^ 2 else 0)

variable {n : ℕ}

theorem online_nonneg (μ : Laws n) : 0 ≤ online μ := by
  cases n with
  | zero => simp [online]
  | succ n =>
    rw [online, Function.iterate_succ_apply', bellman]
    split_ifs
    · refine div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
        le_trans (NNReal.coe_nonneg x) (le_max_left _ _)) (by positivity)
    · exact le_rfl

theorem worstRatio_nonneg (n : ℕ+) : 0 ≤ worstRatio n := by
  apply Real.sInf_nonneg
  rintro r ⟨μ, hμ, rfl⟩
  exact div_nonneg (online_nonneg μ) hμ.2.le

theorem limitingRatio_nonneg : 0 ≤ limitingRatio :=
  Real.sInf_nonneg fun _ ⟨n, e⟩ => e ▸ worstRatio_nonneg n

theorem gap_nonneg (n : ℕ+) : 0 ≤ worstRatio n - limitingRatio := by
  refine sub_nonneg.mpr (csInf_le ?_ (Set.mem_range_self n))
  exact ⟨0, fun _ ⟨m, e⟩ => e ▸ worstRatio_nonneg m⟩

theorem worstRatio_le {m : ℕ+} {μ : Laws m.val} (h : Admissible μ) :
    worstRatio m ≤ online μ / prophet μ := by
  refine csInf_le ?_ ⟨μ, h, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨ν, hν, rfl⟩
  exact div_nonneg (online_nonneg ν) hν.2.le

theorem arbitrarily_close (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ+, worstRatio n - limitingRatio < ε := by
  have h : sInf (Set.range worstRatio) < ε + limitingRatio := by
    exact lt_add_of_pos_left _ hε
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty worstRatio) h
  exact ⟨n, sub_lt_iff_lt_add.mpr hn⟩

/-- A uniformly bounded nondecreasing function of the target size cannot
pay a fixed positive charge at arbitrarily many disjoint scales. -/
theorem finite_charges (a : ℕ+ → ℝ) (P : ℕ+ → ℕ+ → ℝ)
    (b B h : ℝ) (hh : 0 < h) (N : ℕ+)
    (hP : ∀ n m, 0 ≤ P n m ∧ P n m ≤ B)
    (hmono : ∀ n, Monotone (P n))
    (hsmall : ∃ᶠ n in atTop, a n < b)
    (bad : ℕ+ → Prop)
    (hcharge : ∀ m ≥ N, bad m → ∀ᶠ n in atTop,
      a n < b → P n m + h ≤ P n (m + m)) :
    ∀ᶠ m in atTop, ¬bad m := by
  by_contra hb
  have hbad : ∃ᶠ m in atTop, bad m := hb
  have build : ∀ k : ℕ, ∃ t : ℕ+, ∀ᶠ n in atTop, a n < b → (k : ℝ) * h ≤ P n t := by
    intro k
    induction k with
    | zero =>
      exact ⟨N, Eventually.of_forall fun n _ => by simpa using (hP n N).1⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨m, hm, hbadm⟩ := frequently_atTop.mp hbad (max N t)
      obtain ⟨hNm, htm⟩ := max_le_iff.mp hm
      refine ⟨m + m, ?_⟩
      filter_upwards [ht, hcharge m hNm hbadm] with n hn hn'
      intro ha
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ((hn ha).trans (hmono n htm)) h).trans (hn' ha)
  obtain ⟨k, hk⟩ := exists_nat_gt (B / h)
  obtain ⟨t, ht⟩ := build k
  obtain ⟨n, ha, hn⟩ := (hsmall.and_eventually ht).exists
  exact (not_le_of_gt ((div_lt_iff₀ hh).mp hk)) ((hn ha).trans (hP n t).2)

/-- A finite-size comparison principle. Each source size has its own
potential, with a bound independent of the source. -/
theorem scaled_limit_of_transfer (g : ℕ+ → ℝ)
    (hpos : ∀ n, 0 ≤ g n)
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ n, g n < ε)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∃ C B : ℝ, 0 < C ∧
       ∃ (N : ℕ+) (P : ℕ+ → ℕ+ → ℝ),
       (∀ n m, 0 ≤ P n m ∧ P n m ≤ B) ∧ (∀ n, Monotone (P n)) ∧
       ∀ (n m : ℕ+), N ≤ m →
       (m.val : ℝ) * g m ≤ min C ((n.val : ℝ) * g n) + ε +
          C * ((m.val : ℝ) * g n) + (P n (m + m) - P n m)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ+ => (n.val : ℝ) * g n) atTop (𝓝 L) := by
  let a := fun n : ℕ+ => (n.val : ℝ) * g n
  have hlo : IsBoundedUnder (· ≥ ·) atTop a := by
    refine isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (hpos n)
  have hub : ∃ D : ℝ, ∀ᶠ n in atTop, a n ≤ D := by
    obtain ⟨C,B,hC,N,P,hP,_,h⟩ := hcomp 1 zero_lt_one
    refine ⟨C + 1 + C + B, ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (0 : ℝ) < m.val := by exact_mod_cast m.pos
    obtain ⟨n, hn⟩ := hclose (1 / (m.val : ℝ)) (by positivity)
    have hc : C * ((m.val : ℝ) * g n) ≤ C := by
      have hh := (lt_div_iff₀ hm').mp hn
      rw [mul_comm] at hh
      exact mul_le_of_le_one_right hC.le hh.le
    have hmin := min_le_left C ((n.val : ℝ) * g n)
    exact (h n m hm).trans (by linarith [(hP n (m+m)).2, (hP n m).1])
  obtain ⟨D,hD⟩ := hub
  have hhi : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of_eventually_le hD
  have hg : Tendsto g atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ+ => (n.val : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_nhds.div_atTop (a := D) ht)
      (Eventually.of_forall hpos) ?_
    filter_upwards [hD] with n hn
    have hn' : (0 : ℝ) < n.val := by exact_mod_cast n.pos
    exact (le_div_iff₀ hn').mpr (by rw [mul_comm]; exact hn)
  refine ⟨liminf a atTop, tendsto_order.mpr ⟨fun _ h =>
    eventually_lt_of_lt_liminf h hlo, ?_⟩⟩
  intro y hy
  obtain ⟨b,hb,hby⟩ := exists_between hy
  let ε := (y-b) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C,B,_,N,P,hP,hmono,h⟩ := hcomp ε he
  have hsmall : ∃ᶠ n in atTop, a n < b :=
    frequently_lt_of_liminf_lt hhi.isCoboundedUnder_ge hb
  have hcharge : ∀ m ≥ N, y ≤ a m → ∀ᶠ n in atTop,
      a n < b → P n m + ε ≤ P n (m + m) := by
    intro m hm hy'
    have hc : Tendsto (fun n => C * ((m.val : ℝ) * g n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hg.const_mul (m.val : ℝ)).const_mul C
    filter_upwards [hc.eventually (gt_mem_nhds he)] with n hn
    intro han
    have hmin := (min_le_right C (a n)).trans han.le
    have hstep := h n m hm
    change C * ((m.val : ℝ) * g n) < ε at hn
    change a m ≤ min C (a n) + ε + C * ((m.val : ℝ) * g n) +
      (P n (m + m) - P n m) at hstep
    have heq : y = b + 3 * ε := by dsimp [ε]; ring
    linarith
  simpa only [not_le] using finite_charges a P b B ε he N hP hmono hsmall
    (fun m => y ≤ a m) hcharge

/-- The truncated second moments can be charged to increments of a
bounded potential. No tightness assumption on the second moments is needed. -/
theorem potential_of_squares {ι : Type} [Fintype ι] (r : ι → ℝ)
    (M T C : ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i ≤ M)
    (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∃ P : ℕ+ → ℝ, (∀ m, 0 ≤ P m ∧ P m ≤ C * (2 * T * M)) ∧ Monotone P ∧
      ∀ m : ℕ+, C * ((m.val : ℝ) *
        ∑ i, if (m.val : ℝ) * r i ≤ T then r i ^ 2 else 0) ≤ P (m+m) - P m := by
  let f := fun (m : ℕ+) (i : ι) => min (2 * T * r i) ((m.val : ℝ) * r i ^ 2)
  have fmono : ∀ i, Monotone (fun m => f m i) := by
    intro i m n h
    have hc : (m.val : ℝ) ≤ n.val := by exact_mod_cast (PNat.coe_le_coe m n).mpr h
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  refine ⟨fun m => C * ∑ i, f m i, ?_, ?_, ?_⟩
  · intro m
    constructor
    · refine mul_nonneg hC (Finset.sum_nonneg fun i _ => ?_)
      exact le_min (mul_nonneg (by positivity) (hr i)) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ hC
      refine le_trans (Finset.sum_le_sum (fun i _ => min_le_left (2 * T * r i)
        ((m.val : ℝ) * r i ^ 2))) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
  · exact fun _ _ h => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => fmono i h) hC
  · intro m
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : m ≤ m + m := (PNat.coe_le_coe m (m+m)).mp (by
      change m.val ≤ m.val + m.val
      omega)
    split_ifs with h
    · have hcast : ((m+m).val : ℝ) = (m.val : ℝ) + m.val := by
        change ((m.val + m.val : ℕ) : ℝ) = _
        rw [Nat.cast_add]
      have hcap : ((m+m).val : ℝ) * r i ^ 2 ≤ 2 * T * r i := by
        rw [hcast]
        nlinarith [mul_le_mul_of_nonneg_right h (hr i)]
      unfold f
      rw [min_eq_right hcap, hcast]
      linarith [min_le_right (2*T*r i) ((m.val : ℝ) * r i ^ 2)]
    · rw [mul_zero]
      exact sub_nonneg.mpr (fmono i hle)

theorem scaled_limit_of_square_transfer (g : ℕ+ → ℝ)
    (hpos : ∀ n, 0 ≤ g n)
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ n, g n < ε)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∃ M T C : ℝ, 0 ≤ T ∧ 0 < C ∧
       ∃ N : ℕ+, ∀ n : ℕ+, ∃ r : Fin n.val → ℝ,
       (∀ i, 0 ≤ r i) ∧ (∑ i, r i ≤ M) ∧
       ∀ m : ℕ+, N ≤ m →
       (m.val : ℝ) * g m ≤ min C ((n.val : ℝ) * g n) + ε +
          C * ((m.val : ℝ) * g n + (m.val : ℝ) *
            ∑ i, if (m.val : ℝ) * r i ≤ T then r i ^ 2 else 0)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ+ => (n.val : ℝ) * g n) atTop (𝓝 L) := by
  refine scaled_limit_of_transfer g hpos hclose ?_
  intro ε he
  obtain ⟨M,T,C,hT,hC,N,h⟩ := hcomp ε he
  choose r hr hs hstep using h
  choose P hP hmono hpay using
    fun n => potential_of_squares (r n) M T C (hr n) (hs n) hT hC.le
  refine ⟨C, C * (2*T*M), hC, N, P, hP, hmono, ?_⟩
  intro n m hm
  refine (hstep n m hm).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add_right (hpay n m) _

theorem compare_charges {n : ℕ+} (M C X : ℝ) (hC : 0 < C)
    (r u : Fin n.val → ℝ) (hs : ∑ i, r i ≤ M)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ C * r i)
    (hq : (∑ i, u i ^ 2) ≤ X) :
    (∑ i, u i) ^ 2 ≤ min (C + (C * M)^2) ((n.val : ℝ) * X) := by
  refine le_min ?_ ?_
  · have hb : ∑ i, u i ≤ C * M := by
      exact (Finset.sum_le_sum fun i _ => (hu i).2).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hs hC.le))
    have hu0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => (hu i).1
    exact (pow_le_pow_left₀ hu0 hb 2).trans (le_add_of_nonneg_left hC.le)
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) u
    have hc' : (∑ i, u i)^2 ≤ (n.val : ℝ) * ∑ i, u i^2 := by simpa using hc
    exact hc'.trans (mul_le_mul_of_nonneg_left hq (by positivity))

theorem main : H1 → H2 → type_of% @OMA.S_finance_prophet_secretary_finite_size_limit.main := by
  intro h₁ h₂
  refine scaled_limit_of_square_transfer (fun n => worstRatio n - limitingRatio)
    gap_nonneg arbitrarily_close ?_
  intro ε he
  obtain ⟨M, hM, opt⟩ := h₁
  have hmin : ∀ (k : ℕ+) (ν : Laws k.val), Admissible ν →
      limitingRatio ≤ online ν / prophet ν :=
    fun k _ h => (sub_nonneg.mp (gap_nonneg k)).trans (worstRatio_le h)
  obtain ⟨T, C, hT, hC, N, trans⟩ := h₂ limitingRatio limitingRatio_nonneg hmin M hM ε he
  let K := C + (C * M)^2
  have hCK : C ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨M, T, K, hT, hC.trans_le hCK, N, ?_⟩
  intro n
  obtain ⟨μ,a,hμ,ha,hA,hD,hs,hV⟩ := opt n
  let r := fun i : Fin n.val =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x : ℝ)) ∂(μ i).toMeasure
  refine ⟨r, fun i => add_nonneg (ha i) (integral_nonneg fun x => Real.sqrt_nonneg _),
    hs, ?_⟩
  intro m hm
  obtain ⟨u,ν,hu,hq,hν,hstep⟩ := trans n μ a hμ ha hA hD hs m hm
  have hgap := gap_nonneg n
  have hw : (∑ i, u i^2) ≤ worstRatio n - limitingRatio :=
    hq.trans (sub_le_sub_right hV limitingRatio)
  have hc := compare_charges M C _ hC r u hs hu hw
  refine (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (worstRatio_le (m := m) hν) limitingRatio)
    (Nat.cast_nonneg m.val)).trans (hstep.trans ?_)
  refine add_le_add (add_le_add_left hc ε) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hV limitingRatio) (Nat.cast_nonneg m.val)) _) hC.le) ?_
  apply mul_le_mul_of_nonneg_right hCK
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) hgap)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ?_))
  intro i _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

end OMA.R_finance_prophet_secretary_finite_size_limit_R1
