import OMAStatements.S_finance_prophet_secretary_finite_size_limit

-- Credit: @Ico-NLE
-- Source: Dongchen Li, arXiv:2612.28096v1, section 7, question 2.
-- The compactified model uses the scalar rewards of section 3.
-- All bounds needed below are proved in this file.
--
-- Proof guide
-- PSFinite proves convergence from a comparison of two finite sizes.
-- PSRegular reduces this comparison to one with a positive scalar flow.
-- Game through Moment construct normalized optimizers with bounded total weight.
-- Flow through Output reserve the flow and bound its discretization error.
-- FiniteInput through Regroup reduce the problem to uniform costs of equal splits.
-- Finish composes the reductions, with LocalEstimate as its only hypothesis.
-- Velocity through Continuity prove the uniform estimate for the online game
-- using insertion gains, Bernoulli averages and a bound on occupation near atoms.
-- Tail treats the prophet. Price through Quote prove LocalEstimate using
-- one fixed test distribution per class. Complete discharges the hypothesis.

open Filter MeasureTheory
open scoped NNReal Topology
open OMA.S_finance_prophet_secretary_finite_size_limit

noncomputable section

namespace PSFinite

/-- Normalized compactified optimizers with uniformly bounded sum of
quarter moments. The scalar is paid upon reaching the label.
This follows from Li, Section 3, with the pure scalar for n = 1. -/
def H1 : Prop :=
  let pay := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) =>
    let step := fun (v:Finset (Fin n) → ℝ) (s:Finset (Fin n)) =>
      bellman μ v s + (∑ i ∈ s, a i) / (s.card : ℝ)
    step^[n] (fun _ => 0) Finset.univ
  let size := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure
  ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ+, ∃ (μ:Laws n.val) (a:Fin n.val → ℝ),
    (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) ∧ (∀ i, 0 ≤ a i) ∧
    1 / 4 ≤ ∑ i, a i ∧ prophet μ + ∑ i, a i = 1 ∧
    (∑ i, size μ a i) ≤ M ∧ pay μ a ≤ worstRatio n

/-- A finite comparison for arbitrary normalized compactified data and
any common lower bound s on ordinary ratios. The u_i are nonnegative
charges. The sum of their squares is paid for by the initial excess, while
the square of their sum controls the cost of the new ordinary instance.
Only the labels of weight at most T/m enter the error sum. -/
def H2 : Prop :=
  let pay := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) =>
    let step := fun (v:Finset (Fin n) → ℝ) (s:Finset (Fin n)) =>
      bellman μ v s + (∑ i ∈ s, a i) / (s.card : ℝ)
    step^[n] (fun _ => 0) Finset.univ
  let size := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure
  ∀ s : ℝ, 0 ≤ s →
    (∀ (k:ℕ+) (ν:Laws k.val), Admissible ν → s ≤ online ν / prophet ν) →
  ∀ M : ℝ, 1 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∃ T C : ℝ, 0 ≤ T ∧ 0 < C ∧ ∃ N : ℕ+,
    ∀ (n:ℕ+) (μ:Laws n.val) (a:Fin n.val → ℝ),
      (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) → (∀ i, 0 ≤ a i) →
      1 / 4 ≤ ∑ i, a i → prophet μ + ∑ i, a i = 1 →
      (∑ i, size μ a i) ≤ M →
    ∀ m : ℕ+, N ≤ m →
      ∃ (u:Fin n.val → ℝ) (ν:Laws m.val),
        (∀ i, 0 ≤ u i ∧ u i ≤ C * size μ a i) ∧
        (∑ i, u i ^ 2) ≤ pay μ a - s ∧ Admissible ν ∧
        (m.val : ℝ) * (online ν / prophet ν - s) ≤ (∑ i, u i) ^ 2 + ε +
          C * ((m.val : ℝ) * (pay μ a - s) + (m.val : ℝ) *
            ∑ i, if (m.val : ℝ) * size μ a i ≤ T then size μ a i ^ 2 else 0)

variable {n:ℕ}

lemma online_nonneg (μ:Laws n) : 0 ≤ online μ := by
  cases n with
  | zero => simp [online]
  | succ n =>
    rw [online, Function.iterate_succ_apply', bellman]
    split_ifs
    · refine div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
        le_trans (NNReal.coe_nonneg x) (le_max_left _ _)) (by positivity)
    · exact le_rfl

lemma worstRatio_nonneg (n:ℕ+) : 0 ≤ worstRatio n := by
  apply Real.sInf_nonneg
  rintro r ⟨μ, hμ, rfl⟩
  exact div_nonneg (online_nonneg μ) hμ.2.le

lemma limitingRatio_nonneg : 0 ≤ limitingRatio :=
  Real.sInf_nonneg fun _ ⟨n, e⟩ => e ▸ worstRatio_nonneg n

lemma gap_nonneg (n:ℕ+) : 0 ≤ worstRatio n - limitingRatio := by
  refine sub_nonneg.mpr (csInf_le ?_ (Set.mem_range_self n))
  exact ⟨0, fun _ ⟨m, e⟩ => e ▸ worstRatio_nonneg m⟩

lemma worstRatio_le {m:ℕ+} {μ:Laws m.val} (h:Admissible μ) :
    worstRatio m ≤ online μ / prophet μ := by
  refine csInf_le ?_ ⟨μ, h, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨ν, hν, rfl⟩
  exact div_nonneg (online_nonneg ν) hν.2.le

lemma arbitrarily_close (ε:ℝ) (hε:0 < ε) :
    ∃ n : ℕ+, worstRatio n - limitingRatio < ε := by
  have h : sInf (Set.range worstRatio) < ε + limitingRatio := by
    exact lt_add_of_pos_left _ hε
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty worstRatio) h
  exact ⟨n, sub_lt_iff_lt_add.mpr hn⟩

/-- A uniformly bounded nondecreasing function of the target size cannot
pay a fixed positive charge at arbitrarily many disjoint scales. -/
lemma finite_charges (a:ℕ+ → ℝ) (P:ℕ+ → ℕ+ → ℝ)
    (b B h:ℝ) (hh:0 < h) (N:ℕ+)
    (hP:∀ n m, 0 ≤ P n m ∧ P n m ≤ B)
    (hmono:∀ n, Monotone (P n))
    (hsmall:∃ᶠ n in atTop, a n < b)
    (bad:ℕ+ → Prop)
    (hcharge:∀ m ≥ N, bad m → ∀ᶠ n in atTop,
      a n < b → P n m + h ≤ P n (m + m)) :
    ∀ᶠ m in atTop, ¬bad m := by
  by_contra hb
  have hbad : ∃ᶠ m in atTop, bad m := hb
  have build : ∀ k : ℕ, ∃ t : ℕ+, ∀ᶠ n in atTop, a n < b → (k:ℝ) * h ≤ P n t := by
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
lemma scaled_limit_of_transfer (g:ℕ+ → ℝ)
    (hpos:∀ n, 0 ≤ g n)
    (hclose:∀ ε : ℝ, 0 < ε → ∃ n, g n < ε)
    (hcomp:∀ ε : ℝ, 0 < ε → ∃ C B : ℝ, 0 < C ∧
       ∃ (N:ℕ+) (P:ℕ+ → ℕ+ → ℝ),
       (∀ n m, 0 ≤ P n m ∧ P n m ≤ B) ∧ (∀ n, Monotone (P n)) ∧
       ∀ (n m:ℕ+), N ≤ m →
       (m.val : ℝ) * g m ≤ min C ((n.val : ℝ) * g n) + ε +
          C * ((m.val : ℝ) * g n) + (P n (m + m) - P n m)) :
    ∃ L : ℝ, Tendsto (fun n:ℕ+ => (n.val : ℝ) * g n) atTop (𝓝 L) := by
  let a := fun n : ℕ+ => (n.val : ℝ) * g n
  have hlo : IsBoundedUnder (· ≥ ·) atTop a := by
    refine isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (hpos n)
  have hub : ∃ D : ℝ, ∀ᶠ n in atTop, a n ≤ D := by
    obtain ⟨C,B,hC,N,P,hP,_,h⟩ := hcomp 1 zero_lt_one
    refine ⟨C + 1 + C + B, ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (0:ℝ) < m.val := by exact_mod_cast m.pos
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
    have ht : Tendsto (fun n:ℕ+ => (n.val : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_nhds.div_atTop (a := D) ht)
      (Eventually.of_forall hpos) ?_
    filter_upwards [hD] with n hn
    have hn' : (0:ℝ) < n.val := by exact_mod_cast n.pos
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
lemma potential_of_squares {ι:Type} [Fintype ι] (r:ι → ℝ)
    (M T C:ℝ) (hr:∀ i, 0 ≤ r i) (hs:∑ i, r i ≤ M)
    (hT:0 ≤ T) (hC:0 ≤ C) :
    ∃ P : ℕ+ → ℝ, (∀ m, 0 ≤ P m ∧ P m ≤ C * (2 * T * M)) ∧ Monotone P ∧
      ∀ m : ℕ+, C * ((m.val : ℝ) *
        ∑ i, if (m.val : ℝ) * r i ≤ T then r i ^ 2 else 0) ≤ P (m+m) - P m := by
  let f := fun (m:ℕ+) (i:ι) => min (2 * T * r i) ((m.val : ℝ) * r i ^ 2)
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

lemma scaled_limit_of_square_transfer (g:ℕ+ → ℝ)
    (hpos:∀ n, 0 ≤ g n)
    (hclose:∀ ε : ℝ, 0 < ε → ∃ n, g n < ε)
    (hcomp:∀ ε : ℝ, 0 < ε → ∃ M T C : ℝ, 0 ≤ T ∧ 0 < C ∧
       ∃ N : ℕ+, ∀ n : ℕ+, ∃ r : Fin n.val → ℝ,
       (∀ i, 0 ≤ r i) ∧ (∑ i, r i ≤ M) ∧
       ∀ m : ℕ+, N ≤ m →
       (m.val : ℝ) * g m ≤ min C ((n.val : ℝ) * g n) + ε +
          C * ((m.val : ℝ) * g n + (m.val : ℝ) *
            ∑ i, if (m.val : ℝ) * r i ≤ T then r i ^ 2 else 0)) :
    ∃ L : ℝ, Tendsto (fun n:ℕ+ => (n.val : ℝ) * g n) atTop (𝓝 L) := by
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

lemma compare_charges {n:ℕ+} (M C X:ℝ) (hC:0 < C)
    (r u:Fin n.val → ℝ) (hs:∑ i, r i ≤ M)
    (hu:∀ i, 0 ≤ u i ∧ u i ≤ C * r i)
    (hq:(∑ i, u i ^ 2) ≤ X) :
    (∑ i, u i) ^ 2 ≤ min (C + (C * M)^2) ((n.val : ℝ) * X) := by
  refine le_min ?_ ?_
  · have hb : ∑ i, u i ≤ C * M := by
      exact (Finset.sum_le_sum fun i _ => (hu i).2).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hs hC.le))
    have hu0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => (hu i).1
    exact (pow_le_pow_left₀ hu0 hb 2).trans (le_add_of_nonneg_left hC.le)
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) u
    have hc' : (∑ i, u i)^2 ≤ (n.val : ℝ) * ∑ i, u i^2 := by simpa using hc
    exact hc'.trans (mul_le_mul_of_nonneg_left hq (by positivity))

theorem main : H1 → H2 →
    ∃ L : ℝ, Tendsto (fun n:ℕ+ => (n.val : ℝ) * (worstRatio n - limitingRatio))
      atTop (𝓝 L) := by
  intro h₁ h₂
  refine scaled_limit_of_square_transfer (fun n => worstRatio n - limitingRatio)
    gap_nonneg arbitrarily_close ?_
  intro ε he
  obtain ⟨M, hM, opt⟩ := h₁
  have hmin : ∀ (k:ℕ+) (ν:Laws k.val), Admissible ν →
      limitingRatio ≤ online ν / prophet ν :=
    fun k _ h => (sub_nonneg.mp (gap_nonneg k)).trans (worstRatio_le h)
  obtain ⟨T, C, hT, hC, N, trans⟩ := h₂ limitingRatio limitingRatio_nonneg hmin M hM ε he
  let K := C + (C * M)^2
  have hCK : C ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨M, T, K, hT, hC.trans_le hCK, N, ?_⟩
  intro n
  obtain ⟨μ,a,hμ,ha,hA,hD,hs,hV⟩ := opt n
  let r := fun i : Fin n.val =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure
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

end PSFinite

namespace PSRegular

/-- Comparing the discrete game to the one with continuous scalar flow.
A small amount of scalar rewards can be reserved without increasing the
value. Conversely the flow can be replaced by m-n labels with a uniform
bound on the increase. -/
def H1 : Prop :=
  let V := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) =>
    let F := fun i y => (∫ x : ℝ≥0, max (x:ℝ) y ∂(μ i).toMeasure) + a i
    let B := fun (v:Finset (Fin n) → ℝ → ℝ) (S:Finset (Fin n)) (t:ℝ) =>
      t/(S.card+1:ℝ) + ∑ j ∈ S, ∫ u in (0:ℝ)..1,
        u^(S.card-1) * F j (v (S.erase j) (u*t))
    B^[n] (fun _ => id) Finset.univ
  let w := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure
  let D := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) => prophet μ + ∑ i, a i
  let pay := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) =>
    let step := fun (v:Finset (Fin n) → ℝ) (S:Finset (Fin n)) =>
      bellman μ v S + (∑ i ∈ S, a i) / (S.card:ℝ)
    step^[n] (fun _ => 0) Finset.univ
  ∀ (n:ℕ) (μ:Laws n) (a:Fin n → ℝ),
    (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) → (∀ i, 0 ≤ a i) →
    (∀ i, 0 ≤ w μ a i) ∧
    (∀ c : ℝ, 0 < c → c ≤ 1/4 → 1/4 ≤ ∑ i, a i →
      ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ w μ b i ≤ w μ a i) ∧
        D μ b + c = D μ a ∧ V μ b c ≤ pay μ a) ∧
    (∀ (m:ℕ) (c M e:ℝ), n < m → 0 < c → c ≤ 1 →
      (∑ i, w μ a i) ≤ M → 0 < e →
      ∃ ν : Laws m, Admissible ν ∧
        online ν / prophet ν * (D μ a + c) ≤ V μ a c +
          (c + 2 * Real.sqrt c * M) / ((m:ℝ)-n) + e)

/-- Regrouping in the presence of a fixed positive scalar flow c.
The weights r are allowed to be upper bounds for the actual weights.
Uniformity as c tends to zero is not required. -/
def H2 : Prop :=
  let V := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) =>
    let F := fun i y => (∫ x : ℝ≥0, max (x:ℝ) y ∂(μ i).toMeasure) + a i
    let B := fun (v:Finset (Fin n) → ℝ → ℝ) (S:Finset (Fin n)) (t:ℝ) =>
      t/(S.card+1:ℝ) + ∑ j ∈ S, ∫ u in (0:ℝ)..1,
        u^(S.card-1) * F j (v (S.erase j) (u*t))
    B^[n] (fun _ => id) Finset.univ
  let w := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure
  let D := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) => prophet μ + ∑ i, a i
  ∀ s : ℝ, 0 ≤ s →
    (∀ (k:ℕ+) (ν:Laws k.val), Admissible ν → s ≤ online ν / prophet ν) →
  ∀ M c e : ℝ, 1 ≤ M → 0 < c → c ≤ 1/4 → 0 < e →
    ∃ T C : ℝ, 0 ≤ T ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (n:ℕ) (μ:Laws n) (a r:Fin n → ℝ),
      (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) → (∀ i, 0 ≤ a i) →
      D μ a + c = 1 → (∀ i, w μ a i ≤ r i) → (∑ i, r i) ≤ M →
    ∃ (u:Fin n → ℝ) (ν:Laws k) (b:Fin k → ℝ),
      (∀ i, 0 ≤ u i ∧ u i ≤ C * r i) ∧ (∑ i, u i ^ 2) ≤ V μ a c - s ∧
      (∀ j, ∀ᵐ x ∂(ν j).toMeasure, x ≤ 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w ν b j) ≤ M ∧ 1-e ≤ D ν b + c ∧
      (k:ℝ) * (V ν b c - s * (D ν b + c)) ≤ (∑ i, u i)^2 + e +
        C * ((k:ℝ) * (V μ a c - s) + (k:ℝ) *
          ∑ i, if (k:ℝ) * r i ≤ T then r i^2 else 0)

lemma choose_amount (M d:ℝ) (hM:1 ≤ M) (hd:0 < d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ c + 2 * Real.sqrt c * M ≤ d^2/8 := by
  let z := min (1/2:ℝ) (d^2 / (8*(2*M+1)))
  have hp : 0 < 2*M+1 := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z ≤ 1/2 := min_le_left _ _
  have hb : z*(8*(2*M+1)) ≤ d^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨z^2, by positivity, by nlinarith, ?_⟩
  rw [Real.sqrt_sq hz.le]
  nlinarith


lemma choose_count {d:ℝ} (hd:0 < d) (hd':d ≤ 1/4) (K:ℕ) :
    ∃ N : ℕ+, ∀ m : ℕ+, N ≤ m → ∃ k : ℕ,
      K ≤ k ∧ k < m.val ∧ (m.val:ℝ) ≤ (1+d)*k ∧
        (m.val:ℝ)* (d^2/8) ≤ d * ((m.val:ℝ)-k) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*(K:ℝ)) (4/d))
  have hN' : 0 < N := by
    exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) (max_lt_iff.mp hN).2)
  refine ⟨⟨N,hN'⟩, ?_⟩
  intro m hm
  have hnm : (N:ℝ) ≤ m.val := by
    exact_mod_cast (PNat.coe_le_coe _ _).mpr hm
  have ha := max_lt_iff.mp (hN.trans_le hnm)
  have hm' : (0:ℝ) < m.val := by exact_mod_cast m.pos
  have h4 := (div_lt_iff₀ hd).mp ha.2
  let k := ⌈(1-d/2)*(m.val:ℝ)⌉₊
  have hl : (1-d/2)*(m.val:ℝ) ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) < (1-d/2)*m.val + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) hm'.le)
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · have hb := ha.1
    exact_mod_cast (show (K:ℝ) ≤ k by nlinarith)
  · exact_mod_cast (show (k:ℝ) < m.val by linarith)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hm'.le (by nlinarith)
  have he : (m.val:ℝ)*(d/8) ≤ (m.val:ℝ)-k := by linarith
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he hd.le)


lemma scale_output {d U P m k x s D W b:ℝ} (hd:0 < d) (hd':d ≤ 1/4)
    (hU:0 ≤ U) (hP:0 ≤ P) (hm:0 < m) (hk:k < m)
    (hkm:m ≤ (1+d)*k) (hb:m*b ≤ d*(m-k)) (hD:1-d ≤ D)
    (hW:k*(W-s*D) ≤ U+d+P)
    (hx:x*D ≤ W + b/(m-k) + d/m) :
    m*(x-s) ≤ (1+4*d)*U + 8*d + 4*P := by
  by_cases hn : 0 ≤ m*(x-s)
  · have hstep : m*(W-s*D) ≤ (1+d)*(U+d+P) := by
      rcases le_total (W-s*D) 0 with h|h
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hm.le h) (by positivity)
      exact (mul_le_mul_of_nonneg_right hkm h).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hW (by positivity))
    have hcost : m * (b/(m-k)) ≤ d := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (sub_pos.mpr hk)).mpr hb
    have hu : m*(x-s)*(1-d) ≤ (1+d)*(U+d+P) + 2*d := by
      refine (mul_le_mul_of_nonneg_left hD hn).trans ?_
      have he := mul_le_mul_of_nonneg_left hx hm.le
      rw [mul_add,mul_add,mul_div_cancel₀ _ hm.ne'] at he
      linarith only [hstep,he,hcost]
    refine le_of_mul_le_mul_right (hu.trans ?_) (show 0 < 1-d by linarith)
    have h1 : (1+d)*U ≤ (1+4*d)*U*(1-d) := by
      rw [mul_right_comm (1+4*d)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hU
    have h2 : (1+d)*P ≤ 4*P*(1-d) := by
      rw [mul_right_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_right (by linarith) hP
    nlinarith only [h1,h2,hd,hd']
  exact (le_of_not_ge hn).trans (by positivity)


lemma light_mono {ι:Type} [Fintype ι] (r:ι → ℝ) (hr:∀ i, 0 ≤ r i)
    {k m T T':ℝ} (hk:0 ≤ k) (hm:k ≤ m) (hm':m ≤ 2*k) (hT:2*T ≤ T') :
    k * (∑ i, if k * r i ≤ T then r i^2 else 0) ≤
      m * (∑ i, if m * r i ≤ T' then r i^2 else 0) := by
  refine mul_le_mul hm (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_nonneg fun i _ => by split_ifs; exact sq_nonneg _; exact le_rfl) (hk.trans hm)
  by_cases h : k * r i ≤ T
  · have hh : m * r i ≤ T' := calc
      _ ≤ 2*k * r i := mul_le_mul_of_nonneg_right hm' (hr i)
      _ = 2*(k*r i) := mul_assoc _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num:(0:ℝ) ≤ 2)).trans hT
    rw [if_pos h, if_pos hh]
  rw [if_neg h]
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl


/-- The factor 1+4d pays for the denominator and the labels set aside
for approximating the scalar flow. -/
lemma loose (h1:H1) (h2:H2) :
  let pay := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) =>
    let step := fun (v:Finset (Fin n) → ℝ) (s:Finset (Fin n)) =>
      bellman μ v s + (∑ i ∈ s, a i) / (s.card : ℝ)
    step^[n] (fun _ => 0) Finset.univ
  let size := fun {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) =>
    a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure
  ∀ s : ℝ, 0 ≤ s →
    (∀ (k:ℕ+) (ν:Laws k.val), Admissible ν → s ≤ online ν / prophet ν) →
  ∀ M : ℝ, 1 ≤ M → ∀ d : ℝ, 0 < d → d ≤ 1/4 →
    ∃ T C : ℝ, 0 ≤ T ∧ 0 < C ∧ ∃ N : ℕ+,
    ∀ (n:ℕ+) (μ:Laws n.val) (a:Fin n.val → ℝ),
      (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ 1) → (∀ i, 0 ≤ a i) →
      1 / 4 ≤ ∑ i, a i → prophet μ + ∑ i, a i = 1 →
      (∑ i, size μ a i) ≤ M →
    ∀ m : ℕ+, N ≤ m →
      ∃ (u:Fin n.val → ℝ) (ν:Laws m.val),
        (∀ i, 0 ≤ u i ∧ u i ≤ C * size μ a i) ∧
        (∑ i, u i ^ 2) ≤ pay μ a - s ∧ Admissible ν ∧
        (m.val : ℝ) * (online ν / prophet ν - s) ≤ (1+4*d) * (∑ i, u i) ^ 2 + 8*d +
          C * ((m.val : ℝ) * (pay μ a - s) + (m.val : ℝ) *
            ∑ i, if (m.val : ℝ) * size μ a i ≤ T then size μ a i ^ 2 else 0) := by
  intro pay size s hs hl M hM d hd hd'
  obtain ⟨c,hc,hc',hcost⟩ := choose_amount M d hM hd
  obtain ⟨T,C,hT,hC,hall⟩ := h2 s hs hl M c d hM hc hc' hd
  obtain ⟨K,hK⟩ := eventually_atTop.1 hall
  obtain ⟨N,hN⟩ := choose_count hd hd' K
  refine ⟨2*T,4*C,by positivity,by positivity,N,?_⟩
  intro n μ a hμ ha hsum hD hw m hm
  obtain ⟨k,hk,hkm,hmk,hb⟩ := hN m hm
  obtain ⟨hr,hin,_⟩ := h1 _ μ a hμ ha
  obtain ⟨b,hb',hD',hv⟩ := hin c hc hc' hsum
  have hD'' := hD'.trans hD
  obtain ⟨u,ν,y,hu,hu',hν,hy,hwy,hdν,hout⟩ :=
    hK k hk n.val μ b (size μ a) hμ (fun i => (hb' i).1) hD'' (fun i => (hb' i).2) hw
  have hm' : (0:ℝ) < m.val := by exact_mod_cast m.pos
  have hkle : (k:ℝ) < m.val := by exact_mod_cast hkm
  obtain ⟨τ,hτ,he⟩ := (h1 _ ν y hν hy).2.2 m.val c M (d/m.val) hkm hc
    (by linarith only [hc']) hwy (div_pos hd hm')
  refine ⟨u,τ,fun i => ⟨(hu i).1,(hu i).2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hC]) (hr i))⟩,hu'.trans (sub_le_sub_right hv s),hτ,?_⟩
  let P := (m.val:ℝ) * (pay μ a - s) + (m.val:ℝ) *
    ∑ i, if (m.val:ℝ) * size μ a i ≤ 2*T then size μ a i ^ 2 else 0
  have hgap := (Finset.sum_nonneg fun i _ => sq_nonneg (u i)).trans hu'
  have hnn : 0 ≤ P := add_nonneg
    (mul_nonneg hm'.le (hgap.trans (sub_le_sub_right hv s)))
    (mul_nonneg hm'.le (Finset.sum_nonneg fun i _ => by
      split_ifs; exact sq_nonneg _; exact le_rfl))
  have hs' := light_mono (size μ a) hr (Nat.cast_nonneg k) hkle.le
    (hmk.trans (mul_le_mul_of_nonneg_right (by linarith only [hd']) (Nat.cast_nonneg _)))
    (le_refl (2*T))
  have hp := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul hkle.le (sub_le_sub_right hv s) hgap hm'.le) hs') hC.le
  rw [mul_assoc (4:ℝ) C]
  exact scale_output hd hd' (sq_nonneg _) (mul_nonneg hC.le hnn) hm' hkle hmk
    ((mul_le_mul_of_nonneg_left hcost hm'.le).trans hb) hdν
    (hout.trans (add_le_add_right hp _)) he


lemma fee_mono {ι:Type} [Fintype ι] (r:ι → ℝ)
    {x m T T' C C':ℝ} (hm:0 ≤ m) (hx:0 ≤ x) (hT:T ≤ T')
    (hC:0 ≤ C) (hC':C ≤ C') :
    C * (m*x + m * ∑ i, if m * r i ≤ T then r i^2 else 0) ≤
      C' * (m*x + m * ∑ i, if m * r i ≤ T' then r i^2 else 0) := by
  apply mul_le_mul hC' _ _ (hC.trans hC')
  · refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hm) _
    intro i _
    by_cases h : m * r i ≤ T
    · rw [if_pos h, if_pos (h.trans hT)]
    rw [if_neg h]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  refine add_nonneg (mul_nonneg hm hx) (mul_nonneg hm (Finset.sum_nonneg ?_))
  intro i _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- First obtain a cap with a fixed coarse flow. Then choose a smaller
loss factor relative to the cap, before choosing the new flow. -/
theorem main : H1 → H2 → PSFinite.H2 := by
  intro h1 h2
  unfold PSFinite.H2
  intro pay size s hs hl M hM ε hε
  obtain ⟨T₀,C₀,hT₀,hC₀,N₀,h₀⟩ :=
    loose h1 h2 s hs hl M hM (1/4) (by norm_num) le_rfl
  let B := 2*(C₀*M)^2+2
  have hB : 0 < B := by dsimp [B]; positivity
  let d := min (1/4) (ε/(4*B+8))
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall : d*(4*B+8) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨T,C,hT,hC,N,h⟩ := loose h1 h2 s hs hl M hM d hd (min_le_left _ _)
  refine ⟨max T₀ T,max C₀ C,hT₀.trans (le_max_left _ _),hC₀.trans_le (le_max_left _ _),
    max N₀ N,?_⟩
  intro n μ a hμ ha hsum hD hw m hm
  obtain ⟨u,ν,hu,hq,hν,hstep⟩ := h n μ a hμ ha hsum hD hw m (le_trans (le_max_right _ _) hm)
  have hr : ∀ i, 0 ≤ size μ a i := (h1 _ μ a hμ ha).1
  have hgap := (Finset.sum_nonneg fun i _ => sq_nonneg (u i)).trans hq
  have hub : ∀ i, 0 ≤ u i ∧ u i ≤ max C₀ C * size μ a i :=
    fun i => ⟨(hu i).1, (hu i).2.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (hr i))⟩
  by_cases hb : (∑ i, u i)^2 ≤ B
  · refine ⟨u,ν,hub,hq,hν,hstep.trans (add_le_add ?_ (fee_mono (size μ a)
      (Nat.cast_nonneg _) hgap (le_max_right _ _) hC.le (le_max_right _ _)))⟩
    linarith only [hsmall,mul_le_mul_of_nonneg_left hb hd.le]
  obtain ⟨v,τ,hv,_,hτ,hm'⟩ := h₀ n μ a hμ ha hsum hD hw m (le_trans (le_max_left _ _) hm)
  refine ⟨u,τ,hub,hq,hτ,hm'.trans (add_le_add ?_ (fee_mono (size μ a)
    (Nat.cast_nonneg _) hgap (le_max_left _ _) hC₀.le (le_max_left _ _)))⟩
  have hnn := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hv i).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hv i).2
  rw [← Finset.mul_sum] at hhi
  have hpow := pow_le_pow_left₀ hnn (hhi.trans (mul_le_mul_of_nonneg_left hw hC₀.le)) 2
  dsimp only [B] at hb
  linarith only [hb,hpow,hε]


end PSRegular

namespace PSLimit

section Game

variable {ι:Type} [DecidableEq ι]

def act (F:ι → ℝ → ℝ) (v:Finset ι → ℝ) (S:Finset ι) : ℝ :=
  (∑ j ∈ S, F j (v (S.erase j))) / S.card

def game (F:ι → ℝ → ℝ) (z:ℝ) (S:Finset ι) : ℝ :=
  (act F)^[S.card] (fun _ => z) S

variable {F G:ι → ℝ → ℝ} {S T:Finset ι} {z z':ℝ}

@[simp] theorem game_empty (F:ι → ℝ → ℝ) (z:ℝ) :
    game F z ∅ = z := by simp [game]

lemma game_eq (F:ι → ℝ → ℝ) (z:ℝ) (h:S.Nonempty) :
    game F z S = (∑ j ∈ S, F j (game F z (S.erase j))) / S.card := by
  let k := S.card - 1
  have he : S.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr h)).symm
  unfold game
  conv_lhs => rw [he, Function.iterate_succ_apply', act]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.card_erase_of_mem hj]

lemma game_mul (F:ι → ℝ → ℝ) (z:ℝ) (S:Finset ι) :
    (S.card : ℝ) * game F z S = ∑ j ∈ S, F j (game F z (S.erase j)) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [game_eq F z h, mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr h).ne')]

lemma game_mul_insert {i:ι} (F:ι → ℝ → ℝ) (z:ℝ) (hi:i ∉ S) :
    ((S.card : ℝ) + 1) * game F z (insert i S) =
      F i (game F z S) + ∑ j ∈ S, F j (game F z (insert i (S.erase j))) := by
  have h := game_mul F z (insert i S)
  rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.sum_insert hi,
    Finset.erase_insert hi] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.erase_insert_of_ne (show i ≠ j from fun he => hi (he ▸ hj))]

lemma game_ind_le (v:Finset ι → ℝ) (hbase:v ∅ ≤ z)
    (hstep:∀ T ⊆ S, T.Nonempty → (T.card : ℝ) * v T ≤
      ∑ j ∈ T, F j (v (T.erase j)))
    (hmono:∀ i ∈ S, Monotone (F i)) : v S ≤ game F z S := by
  suffices ∀ T ⊆ S, v T ≤ game F z T from this S (Finset.Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with h|h
    · simpa [h] using hbase
    have hc : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr h
    apply le_of_mul_le_mul_left _ hc
    rw [game_mul]
    refine (hstep T hT h).trans (Finset.sum_le_sum fun j hj => ?_)
    exact hmono j (hT hj) (ih _ (Finset.erase_ssubset hj)
      ((Finset.erase_subset _ _).trans hT))

lemma game_le_ind (v:Finset ι → ℝ) (hbase:z ≤ v ∅)
    (hstep:∀ T ⊆ S, T.Nonempty → (∑ j ∈ T, F j (v (T.erase j))) ≤
      (T.card : ℝ) * v T)
    (hmono:∀ i ∈ S, Monotone (F i)) : game F z S ≤ v S := by
  suffices ∀ T ⊆ S, game F z T ≤ v T from this S (Finset.Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with h|h
    · simpa [h] using hbase
    have hc : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr h
    apply le_of_mul_le_mul_left _ hc
    rw [game_mul]
    refine le_trans (Finset.sum_le_sum ?_) (hstep T hT h)
    intro j hj
    exact hmono j (hT hj) (ih _ (Finset.erase_ssubset hj)
      ((Finset.erase_subset _ _).trans hT))

lemma game_mono (hmono:∀ i ∈ S, Monotone (G i)) (hz:z ≤ z')
    (h:∀ i ∈ S, ∀ x, F i x ≤ G i x) : game F z S ≤ game G z' S := by
  refine game_ind_le _ (by simpa) (fun T hT _ => ?_) hmono
  rw [game_mul]
  exact Finset.sum_le_sum fun j hj => h j (hT hj) _

lemma game_ge_terminal (hmono:∀ i, Monotone (F i))
    (h:∀ i x, x ≤ F i x) (z:ℝ) (S:Finset ι) : z ≤ game F z S := by
  refine game_ind_le (fun _ => z) le_rfl (fun T _ _ => ?_) (fun i _ => hmono i)
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := T) (fun i _ => h i z))

lemma game_le_sum (hmono:∀ i, Monotone (F i)) (m:ι → ℝ)
    (hm:∀ i, 0 ≤ m i) (h:∀ i x, 0 ≤ x → F i x ≤ x + m i)
    (hz:0 ≤ z) (S:Finset ι) : game F z S ≤ z + ∑ i ∈ S, m i := by
  refine game_le_ind (fun T => z + ∑ i ∈ T, m i) (by simp)
    (fun T _ _ => ?_) (fun i _ => hmono i)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (h i _ (add_nonneg hz (Finset.sum_nonneg fun j _ => hm j))).trans ?_
  rw [add_assoc, Finset.sum_erase_add _ _ hi]

lemma game_insert_le {i:ι} (hi:i ∉ S) (hmono:∀ j, Monotone (F j))
    (hid:∀ T ⊆ S, game F z T ≤ F i (game F z T)) :
    game F z S ≤ game F z (insert i S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card + 1 by positivity)
    rw [game_mul_insert _ _ hi, add_mul, one_mul, game_mul, add_comm]
    refine add_le_add (hid S (Finset.Subset.refl _)) (Finset.sum_le_sum fun j hj => ?_)
    refine hmono j (ih _ (Finset.erase_ssubset hj)
      (fun he => hi (Finset.mem_of_mem_erase he)) ?_)
    exact fun T hT => hid T (hT.trans (Finset.erase_subset _ _))

lemma game_subset (hmono:∀ j, Monotone (F j)) (hid:∀ i x, x ≤ F i x)
    (z:ℝ) (h:S ⊆ T) : game F z S ≤ game F z T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T ⊆ S
    · rw [Finset.Subset.antisymm h he]
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp he
    have hs : S ⊆ T.erase i := Finset.subset_erase.mpr ⟨h,hi'⟩
    refine (ih _ (Finset.erase_ssubset hi) hs).trans ?_
    have h' := game_insert_le (Finset.notMem_erase i T) hmono
      (fun U _ => hid i (game F z U))
    rwa [Finset.insert_erase hi] at h'

end Game

section Data

variable {n:ℕ}

/-- Laws with finite first moments. -/

def Moments (μ:Laws n) : Prop :=
  ∀ i, Integrable (fun x:ℝ≥0 => (x:ℝ)) (μ i).toMeasure

def Supported (μ:Laws n) (B:ℝ≥0) : Prop :=
  ∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ≤ B

def Op (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) (t:ℝ) : ℝ :=
  (∫ x : ℝ≥0, max (x:ℝ) t ∂(μ i).toMeasure) + a i

def pay (μ:Laws n) (a:Fin n → ℝ) : ℝ :=
  game (Op μ a) 0 Finset.univ

def cost (μ:Laws n) (a:Fin n → ℝ) : ℝ :=
  prophet μ + ∑ i, a i

def wt (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) : ℝ :=
  a i + ∫ x : ℝ≥0, Real.sqrt (Real.sqrt (x:ℝ)) ∂(μ i).toMeasure

def mass (μ:Laws n) (a:Fin n → ℝ) (i:Fin n) : ℝ :=
  (∫ x : ℝ≥0, (x:ℝ) ∂(μ i).toMeasure) + a i

variable {μ ν:Laws n} {a b:Fin n → ℝ} {B:ℝ≥0}

lemma op_act (μ:Laws n) (a:Fin n → ℝ)
    (v:Finset (Fin n) → ℝ) (S:Finset (Fin n)) :
    act (Op μ a) v S = bellman μ v S + (∑ i ∈ S, a i) / S.card := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h, act, bellman]
  simp only [act, Op, bellman, if_pos h, Finset.sum_add_distrib, add_div]

lemma pay_eq (μ:Laws n) (a:Fin n → ℝ) :
    pay μ a =
    (fun (v:Finset (Fin n) → ℝ) (s:Finset (Fin n)) =>
      bellman μ v s + (∑ i ∈ s, a i) / (s.card : ℝ))^[n] (fun _ => 0) Finset.univ := by
  unfold pay game
  rw [Finset.card_univ, Fintype.card_fin, funext fun v => funext (op_act μ a v)]

lemma pay_zero (μ:Laws n) : pay μ 0 = online μ := by
  simp [pay_eq, online]

lemma joint_prob (μ:Laws n) : IsProbabilityMeasure (jointLaw μ) := by
  unfold jointLaw
  infer_instance

lemma maxValue_cont : Continuous (@maxValue n) := by
  unfold maxValue
  exact NNReal.continuous_coe.comp (Continuous.finset_sup_apply (f := fun i (x:Fin n → ℝ≥0) => x i)
    (s := Finset.univ) fun i _ => continuous_apply i)

lemma maxValue_ge (x:Fin n → ℝ≥0) (i:Fin n) : (x i:ℝ) ≤ maxValue x :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := x) (Finset.mem_univ i))

lemma maxValue_le {x:Fin n → ℝ≥0} {y:ℝ} (hy:0 ≤ y)
    (h:∀ i, (x i:ℝ) ≤ y) : maxValue x ≤ y := by
  let z : ℝ≥0 := ⟨y,hy⟩
  have hx : Finset.univ.sup x ≤ z :=
    Finset.sup_le fun i _ => NNReal.coe_le_coe.mp (h i)
  exact NNReal.coe_le_coe.mpr hx

lemma joint_eval (μ:Laws n) (i:Fin n) :
    MeasurePreserving (Function.eval i) (jointLaw μ) (μ i).toMeasure :=
  measurePreserving_eval (fun j => (μ j).toMeasure) i

lemma moments_of_max (h:Integrable maxValue (jointLaw μ)) : Moments μ := by
  intro i
  have hc : AEStronglyMeasurable (fun x:ℝ≥0 => (x:ℝ)) (μ i).toMeasure :=
    NNReal.continuous_coe.aestronglyMeasurable
  apply ((joint_eval μ i).integrable_comp hc).mp
  refine h.mono (NNReal.continuous_coe.comp (continuous_apply i)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖(x i:ℝ)‖ ≤ ‖maxValue x‖
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg
    (show 0 ≤ maxValue x from NNReal.coe_nonneg _)]
  exact maxValue_ge x i

lemma Supported.moments (h:Supported μ B) : Moments μ := by
  intro i
  refine Integrable.of_bound NNReal.continuous_coe.aestronglyMeasurable B ?_
  filter_upwards [h i] with x hx
  simpa only [Real.norm_of_nonneg (NNReal.coe_nonneg _)] using NNReal.coe_le_coe.mpr hx

lemma Supported.joint (h:Supported μ B) :
    ∀ᵐ x ∂jointLaw μ, ∀ i, x i ≤ B := by
  rw [ae_all_iff]
  exact fun i => (joint_eval μ i).quasiMeasurePreserving.ae (h i)

lemma Supported.integrable (h:Supported μ B) :
    Integrable maxValue (jointLaw μ) := by
  have := joint_prob μ
  refine Integrable.of_bound maxValue_cont.aestronglyMeasurable B ?_
  filter_upwards [h.joint] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ maxValue x from NNReal.coe_nonneg _)]
  exact maxValue_le (NNReal.coe_nonneg _) (fun i => NNReal.coe_le_coe.mpr (hx i))

lemma prophet_nonneg (μ:Laws n) : 0 ≤ prophet μ :=
  integral_nonneg fun _ => NNReal.coe_nonneg _

lemma Supported.prophet_le (h:Supported μ B) : prophet μ ≤ B := by
  have := joint_prob μ
  have hh : prophet μ ≤ ∫ _ : (Fin n → ℝ≥0), (B:ℝ) ∂jointLaw μ := by
    refine integral_mono_ae h.integrable (integrable_const _) ?_
    filter_upwards [h.joint] with x hx
    exact maxValue_le (NNReal.coe_nonneg _) (fun i => NNReal.coe_le_coe.mpr (hx i))
  simpa using hh

lemma Moments.int_max (h:Moments μ) (i:Fin n) (t:ℝ) :
    Integrable (fun x:ℝ≥0 => max (x:ℝ) t) (μ i).toMeasure :=
  (h i).sup (integrable_const t)

lemma Moments.mono (h:Moments μ) (a:Fin n → ℝ) (i:Fin n) :
    Monotone (Op μ a i) := by
  intro s t hst
  exact add_le_add_left (integral_mono (h.int_max i s) (h.int_max i t)
    fun x => max_le_max le_rfl hst) _

lemma Moments.extensive (h:Moments μ) (ha:∀ i, 0 ≤ a i) (i:Fin n) (t:ℝ) :
    t ≤ Op μ a i t := by
  have hc : (∫ _ : ℝ≥0, t ∂(μ i).toMeasure) ≤
      ∫ x : ℝ≥0, max (x:ℝ) t ∂(μ i).toMeasure :=
    integral_mono (integrable_const _) (h.int_max i t) fun _ => le_max_right _ _
  exact le_add_of_le_of_nonneg (by simpa using hc) (ha i)

lemma Moments.op_upper (h:Moments μ) (a:Fin n → ℝ) (i:Fin n) (t:ℝ)
    (ht:0 ≤ t) : Op μ a i t ≤ t + mass μ a i := by
  have hh := integral_mono (h.int_max i t) ((integrable_const t).add (h i))
    (fun x => max_le (le_add_of_nonneg_left ht) (le_add_of_nonneg_right (NNReal.coe_nonneg x)))
  rw [integral_add' (integrable_const t) (h i)] at hh
  simpa [Op, mass, add_assoc] using add_le_add_left hh (a i)

lemma Moments.op_lip (h:Moments μ) (a:Fin n → ℝ) (i:Fin n) {s t:ℝ}
    (hst:s ≤ t) : Op μ a i t ≤ Op μ a i s + (t-s) := by
  have hh := integral_mono (h.int_max i t) ((h.int_max i s).add (integrable_const (t-s)))
    (fun x => max_le (le_add_of_le_of_nonneg (le_max_left _ _) (sub_nonneg.mpr hst))
      (by change t ≤ max (x:ℝ) s + (t-s); linarith [le_max_right (x:ℝ) s]))
  rw [integral_add' (h.int_max i s) (integrable_const (t-s))] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  unfold Op
  linarith

lemma mass_nonneg (μ:Laws n) (ha:∀ i, 0 ≤ a i) (i:Fin n) :
    0 ≤ mass μ a i :=
  add_nonneg (integral_nonneg fun x => NNReal.coe_nonneg x) (ha i)

end Data

section Maps

variable {n:ℕ} {μ ν:Laws n} {a:Fin n → ℝ} {B:ℝ≥0}

def push (μ:Laws n) (f:Fin n → ℝ≥0 → ℝ≥0) (hf:∀ i, Measurable (f i)) :
    Laws n := fun i => (μ i).map (hf i).aemeasurable

lemma push_int {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i))
    (i:Fin n) (g:ℝ≥0 → ℝ) (hg:Measurable g) :
    (∫ x, g x ∂(push μ f hf i).toMeasure) =
      ∫ x, g (f i x) ∂(μ i).toMeasure := by
  rw [push, ProbabilityMeasure.toMeasure_map, integral_map
    (hf i).aemeasurable hg.aestronglyMeasurable]

lemma push_supported {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i))
    (he:∀ i, ∀ᵐ x ∂(μ i).toMeasure, f i x ≤ B) :
    Supported (push μ f hf) B := by
  intro i
  rw [push, ProbabilityMeasure.toMeasure_map, ae_map_iff (hf i).aemeasurable
    (show MeasurableSet {x:ℝ≥0 | x ≤ B} from measurableSet_Iic)]
  exact he i

lemma push_op {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i)) (a:Fin n → ℝ)
    (i:Fin n) (t:ℝ) :
    Op (push μ f hf) a i t =
      (∫ x, max (f i x:ℝ) t ∂(μ i).toMeasure) + a i := by
  unfold Op
  rw [push_int hf i (fun x:ℝ≥0 => max (x:ℝ) t) (by fun_prop)]

lemma joint_push {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i)) :
    jointLaw (push μ f hf) =
      (jointLaw μ).map (fun x i => f i (x i)) := by
  simp only [jointLaw, ProbabilityMeasure.toMeasure_pi, push,
    ProbabilityMeasure.toMeasure_map, Measure.pi_map_pi (μ := fun i => (μ i).toMeasure)
      (fun i => (hf i).aemeasurable)]

lemma prophet_push {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i)) :
    prophet (push μ f hf) = ∫ x, maxValue (fun i => f i (x i)) ∂jointLaw μ := by
  rw [prophet, joint_push, integral_map _ maxValue_cont.aestronglyMeasurable]
  exact (measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i)).aemeasurable

lemma int_max_push {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i))
    (h:Integrable maxValue (jointLaw (push μ f hf))) :
    Integrable (fun x => maxValue (fun i => f i (x i))) (jointLaw μ) := by
  rw [joint_push] at h
  have hm : Measurable (fun (x:Fin n → ℝ≥0) i => f i (x i)) :=
    measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i)
  exact (integrable_map_measure maxValue_cont.aestronglyMeasurable hm.aemeasurable).mp h

def shift (μ:Laws n) (d:ℝ) : Laws n :=
  push μ (fun _ x => ((x:ℝ)-d).toNNReal) (fun _ => by fun_prop)

lemma Supported.shifted (h:Supported μ B) {d:ℝ} (hd:0 ≤ d) :
    Supported (shift μ d) B := by
  refine push_supported _ (fun i => ?_)
  filter_upwards [h i] with x hx
  rw [Real.toNNReal_le_iff_le_coe]
  exact (sub_le_self _ hd).trans (NNReal.coe_le_coe.mpr hx)

lemma Supported.shift_prophet (h:Supported μ B) {d:ℝ} (hd:0 ≤ d) :
    prophet μ ≤ prophet (shift μ d) + d := by
  have := joint_prob μ
  have h' := int_max_push _ (h.shifted hd).integrable
  unfold shift at *
  rw [prophet_push]
  have hc : (∫ _ : (Fin n → ℝ≥0), d ∂jointLaw μ) = d := by simp
  conv_rhs => rhs; rw [← hc]
  rw [← integral_add h' (integrable_const d)]
  refine integral_mono h.integrable (h'.add (integrable_const d)) (fun x => ?_)
  refine maxValue_le (add_nonneg (NNReal.coe_nonneg _) hd) (fun i => ?_)
  rw [← sub_le_iff_le_add]
  exact (Real.le_coe_toNNReal _).trans (maxValue_ge (fun j => ((x j:ℝ)-d).toNNReal) i)

lemma shift_op (μ:Laws n) (a:Fin n → ℝ) (i:Fin n)
    (d t:ℝ) (ht:0 ≤ t) (h:Moments μ) :
    Op (shift μ d) a i t = Op μ a i (t+d) - d := by
  rw [shift, push_op, Op]
  have he : ∀ x : ℝ≥0, max (((x:ℝ)-d).toNNReal : ℝ) t = max (x:ℝ) (t+d) - d := by
    intro x
    rw [Real.coe_toNNReal', max_assoc, max_eq_right ht]
    rcases le_total (x:ℝ) (t+d) with hle|hle
    · rw [max_eq_right hle, add_sub_cancel_right, max_eq_right (sub_le_iff_le_add.mpr hle)]
    · rw [max_eq_left hle, max_eq_left (le_sub_iff_add_le.mpr hle)]
  simp_rw [he]
  rw [integral_sub (h.int_max i (t+d)) (integrable_const d), integral_const,
    probReal_univ, one_smul]
  ring

lemma shift_game (h:Supported μ B) (ha:∀ i, 0 ≤ a i) {d:ℝ} (hd:0 ≤ d)
    (S:Finset (Fin n)) :
    game (Op (shift μ d) a) 0 S = game (Op μ a) d S - d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · simp [hS]
    have hc : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    apply mul_left_cancel₀ hc.ne'
    rw [mul_sub, game_mul, game_mul, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h' := (h.shifted hd).moments
    have hg := game_ge_terminal (h'.mono a) (h'.extensive ha) 0 (S.erase j)
    rw [shift_op _ _ _ _ _ hg h.moments, ih _ (Finset.erase_ssubset hj),
      sub_add_cancel]

end Maps

section Normalize

variable {n:ℕ} {μ:Laws n} {a:Fin n → ℝ} {B:ℝ≥0}

def scale (μ:Laws n) (r:ℝ≥0) : Laws n :=
  push μ (fun _ x => r*x) (fun _ => by fun_prop)

lemma scale_supported (h:Supported μ B) {r:ℝ≥0} (hr:r*B ≤ 1) :
    Supported (scale μ r) 1 := by
  refine push_supported _ (fun i => ?_)
  filter_upwards [h i] with x hx
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ r from bot_le)).trans hr

lemma maxValue_scale (r:ℝ≥0) (x:Fin n → ℝ≥0) :
    maxValue (fun i => r*x i) = (r:ℝ)*maxValue x := by
  refine le_antisymm (maxValue_le
    (mul_nonneg r.coe_nonneg (NNReal.coe_nonneg _)) (fun i => ?_)) ?_
  · rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (maxValue_ge x i) r.coe_nonneg
  rcases (show 0 ≤ r from bot_le).eq_or_lt with hr|hr
  · rw [← hr, NNReal.coe_zero, zero_mul]
    exact NNReal.coe_nonneg _
  have hr' : 0 < (r:ℝ) := NNReal.coe_pos.mpr hr
  rw [mul_comm, ← le_div_iff₀ hr']
  refine maxValue_le (div_nonneg (NNReal.coe_nonneg _) hr'.le) (fun i => ?_)
  rw [le_div_iff₀ hr', mul_comm, ← NNReal.coe_mul]
  exact maxValue_ge (fun j => r*x j) i

lemma scale_prophet (μ:Laws n) (r:ℝ≥0) :
    prophet (scale μ r) = (r:ℝ) * prophet μ := by
  rw [scale, prophet_push]
  simp_rw [maxValue_scale]
  rw [integral_const_mul, prophet]

lemma scale_game (μ:Laws n) (a:Fin n → ℝ) (r:ℝ≥0) (S:Finset (Fin n)) :
    game (Op (scale μ r) (fun i => (r:ℝ)*a i)) 0 S =
      (r:ℝ)*game (Op μ a) 0 S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    rw [game_eq _ _ h, game_eq (Op μ a) 0 h, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih _ (Finset.erase_ssubset hj), scale, push_op, Op]
    simp_rw [NNReal.coe_mul, ← mul_max_of_nonneg _ _ r.coe_nonneg, integral_const_mul, mul_add]

lemma scale_cost (μ:Laws n) (a:Fin n → ℝ) (r:ℝ≥0) :
    cost (scale μ r) (fun i => (r:ℝ)*a i) = (r:ℝ)*cost μ a := by
  rw [cost, scale_prophet, cost, ← Finset.mul_sum, mul_add]

def clip (μ:Laws n) (y:ℝ≥0) : Laws n :=
  push μ (fun _ x => min x y) (fun _ => by fun_prop)

def payoffAbove (y x:ℝ≥0) : ℝ := max (x:ℝ) (y:ℝ) - (y:ℝ)

def excessPay (μ:Laws n) (y:ℝ≥0) (i:Fin n) : ℝ :=
  ∫ x, payoffAbove y x ∂(μ i).toMeasure

lemma excess_nn (y x:ℝ≥0) : 0 ≤ payoffAbove y x :=
  sub_nonneg.mpr (le_max_right _ _)

lemma excessPay_nn (μ:Laws n) (y:ℝ≥0) (i:Fin n) : 0 ≤ excessPay μ y i :=
  integral_nonneg (excess_nn y)

lemma clip_supported (μ:Laws n) (y:ℝ≥0) : Supported (clip μ y) y :=
  push_supported _ fun _ => Eventually.of_forall fun _ => min_le_right _ _

lemma Moments.excess_int (h:Moments μ) (y:ℝ≥0) (i:Fin n) :
    Integrable (payoffAbove y) (μ i).toMeasure :=
  (h.int_max i y).sub (integrable_const _)

lemma clip_op (h:Moments μ) (y:ℝ≥0) (i:Fin n) (t:ℝ) (ht:t ≤ y) :
    Op (clip μ y) (excessPay μ y) i t = Op μ 0 i t := by
  rw [clip, push_op, excessPay, Op, Pi.zero_apply, add_zero]
  have hi : Integrable (fun x:ℝ≥0 => max ((min x y:ℝ≥0) : ℝ) t) (μ i).toMeasure := by
    have hh := (clip_supported μ y).moments.int_max i t
    rw [clip, push, ProbabilityMeasure.toMeasure_map] at hh
    exact (integrable_map_measure (by fun_prop)
      (show Measurable (fun x:ℝ≥0 => min x y) by fun_prop).aemeasurable).mp hh
  rw [← integral_add hi (h.excess_int y i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [payoffAbove, NNReal.coe_min]
  rcases le_total (x:ℝ) (y:ℝ) with hxy|hxy
  · rw [min_eq_left hxy, max_eq_right hxy, sub_self, add_zero]
  · rw [min_eq_right hxy, max_eq_left ht, max_eq_left hxy, max_eq_left (ht.trans hxy)]
    ring

lemma clip_game (h:Moments μ) (y:ℝ≥0) (he:online μ = y)
    (S:Finset (Fin n)) :
    game (Op (clip μ y) (excessPay μ y)) 0 S = game (Op μ 0) 0 S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · simp [hS]
    rw [game_eq _ _ hS, game_eq (Op μ 0) _ hS]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih _ (Finset.erase_ssubset hi)]
    apply clip_op h
    rw [← he, ← pay_zero, pay]
    exact game_subset (h.mono 0) (h.extensive (a := 0) fun _ => le_rfl) 0
      (Finset.subset_univ _)

lemma clip_cost (h:Integrable maxValue (jointLaw μ)) (y:ℝ≥0) :
    prophet μ ≤ cost (clip μ y) (excessPay μ y) := by
  let f := fun (i:Fin n) (x:Fin n → ℝ≥0) => payoffAbove y (x i)
  have he := (moments_of_max h).excess_int y
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) (jointLaw μ) :=
    fun i _ => ((joint_eval μ i).integrable_comp (he i).aestronglyMeasurable).mpr (he i)
  have hi : ∀ i, (∫ x, f i x ∂jointLaw μ) = excessPay μ y i := by
    intro i
    have hh := integral_map (μ := jointLaw μ) (joint_eval μ i).measurable.aemeasurable
      (f := payoffAbove y) (by unfold payoffAbove; fun_prop)
    rw [(joint_eval μ i).map_eq] at hh
    exact hh.symm
  have hj := int_max_push _ (clip_supported μ y).integrable
  rw [cost, clip, prophet_push, show (∑ i, excessPay μ y i) =
    ∫ x, ∑ i, f i x ∂jointLaw μ from by
      rw [integral_finsetSum _ hf]
      exact Finset.sum_congr rfl fun i _ => (hi i).symm]
  rw [← integral_add hj (integrable_finsetSum _ hf)]
  refine integral_mono h (hj.add (integrable_finsetSum _ hf)) (fun x => ?_)
  have hf' : ∀ i ∈ Finset.univ, 0 ≤ f i x := fun i _ => excess_nn y (x i)
  refine maxValue_le (add_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg hf')) (fun i => ?_)
  refine le_trans ?_ (add_le_add (maxValue_ge (fun j => min (x j) y) i)
    (Finset.single_le_sum hf' (Finset.mem_univ i)))
  simp only [f, payoffAbove, NNReal.coe_min]
  rcases le_total (x i:ℝ) (y:ℝ) with hxy|hxy
  · rw [min_eq_left hxy, max_eq_right hxy, sub_self, add_zero]
  · rw [min_eq_right hxy, max_eq_left hxy]
    linarith

/-- Compress an arbitrary tuple with ratio at most one into the compact box. -/
lemma normalize (h:Admissible μ) (hr:online μ ≤ prophet μ) :
    ∃ (ν:Laws n) (a:Fin n → ℝ), Supported ν 1 ∧ (∀ i, 0 ≤ a i) ∧
      cost ν a = 1 ∧ 1 ≤ pay ν a + ∑ i, a i ∧ pay ν a ≤ online μ / prophet μ := by
  have hm := moments_of_max h.1
  have hn : 0 ≤ online μ := by
    rw [← pay_zero, pay]
    exact game_ge_terminal (hm.mono 0) (hm.extensive (a := 0) fun _ => le_rfl) _ _
  let y : ℝ≥0 := ⟨online μ,hn⟩
  let ν := clip μ y
  let a := excessPay μ y
  let D := cost ν a
  have hD : prophet μ ≤ D := clip_cost h.1 y
  have hp := h.2.trans_le hD
  have hv : pay ν a = online μ := by
    change game (Op (clip μ y) (excessPay μ y)) 0 Finset.univ = _
    rw [clip_game hm y rfl, ← pay, pay_zero]
  let r := (D⁻¹).toNNReal
  have her : (r:ℝ) = D⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hp.le)
  have hy : r*y ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, her, inv_mul_le_iff₀ hp, mul_one]
    exact hr.trans hD
  have hc : cost (scale ν r) (fun i => (r:ℝ)*a i) = 1 := by
    rw [scale_cost, her]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨scale ν r, fun i => (r:ℝ)*a i, scale_supported (clip_supported μ y) hy,
    (fun i => mul_nonneg r.coe_nonneg (excessPay_nn μ y i)), hc, ?_, ?_⟩
  · rw [← hc, cost, scale_prophet, pay, scale_game, ← pay, hv]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (clip_supported μ y).prophet_le
      r.coe_nonneg) _
  · rw [pay, scale_game, ← pay, hv, her, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hn h.2 hD

end Normalize

section Compact

abbrev Box := Set.Icc (0:ℝ≥0) 1
abbrev Param (n:ℕ) := (Fin n → ProbabilityMeasure Box) × (Fin n → Box)

variable {n:ℕ}

def unbox (p:Param n) : Laws n :=
  fun i => (p.1 i).map (show Measurable (fun x:Box => x.val) from
    measurable_subtype_coe).aemeasurable

def coins (p:Param n) (i:Fin n) : ℝ := ((p.2 i).val : ℝ)

lemma coin_nn (p:Param n) (i:Fin n) : 0 ≤ coins p i := NNReal.coe_nonneg _

lemma unbox_supported (p:Param n) : Supported (unbox p) 1 := by
  intro i
  rw [unbox, ProbabilityMeasure.toMeasure_map, ae_map_iff
    measurable_subtype_coe.aemeasurable (show MeasurableSet {x:ℝ≥0 | x ≤ 1} from
      measurableSet_Iic)]
  exact Eventually.of_forall fun x => x.property.2

lemma box_surj {μ:Laws n} {a:Fin n → ℝ} (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hc:cost μ a = 1) : ∃ p : Param n, unbox p = μ ∧ coins p = a := by
  let f : ℝ≥0 → Box := fun x => ⟨min x 1,bot_le,min_le_right _ _⟩
  have hf : Measurable f := by unfold f; fun_prop
  have hae : ∀ i, a i ≤ 1 := by
    intro i
    refine (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans ?_
    unfold cost at hc
    linarith [prophet_nonneg μ]
  let b : Fin n → Box := fun i =>
    ⟨⟨a i, ha i⟩, bot_le, NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact hae i)⟩
  let p : Param n := (fun i => (μ i).map hf.aemeasurable, b)
  refine ⟨p, ?_, rfl⟩
  funext i
  apply ProbabilityMeasure.toMeasure_injective
  simp only [p, unbox, ProbabilityMeasure.toMeasure_map, Measure.map_map
    measurable_subtype_coe hf]
  conv_rhs => rw [← Measure.map_id (μ := (μ i).toMeasure)]
  apply Measure.map_congr
  filter_upwards [h i] with x hx
  exact min_eq_left hx

lemma continuous_coin (i:Fin n) : Continuous (fun p:Param n => coins p i) := by
  unfold coins
  fun_prop

lemma continuous_prophet : Continuous (fun p:Param n => prophet (unbox p)) := by
  let g : (Fin n → Box) → Fin n → ℝ≥0 := fun x i => (x i).val
  have hg : Continuous g := by unfold g; fun_prop
  let f : C((Fin n → Box), ℝ) := ⟨maxValue ∘ g, maxValue_cont.comp hg⟩
  have he : ∀ p : Param n, prophet (unbox p) =
      ∫ x, f x ∂(ProbabilityMeasure.pi p.1).toMeasure := by
    intro p
    have hm : jointLaw (unbox p) = (ProbabilityMeasure.pi p.1).toMeasure.map g := by
      unfold g
      simp only [jointLaw, ProbabilityMeasure.toMeasure_pi, unbox,
        ProbabilityMeasure.toMeasure_map]
      exact (Measure.pi_map_pi (μ := fun i => (p.1 i).toMeasure)
        (f := fun _ (x:Box) => x.val) fun _ => measurable_subtype_coe.aemeasurable).symm
    rw [prophet, hm, integral_map hg.measurable.aemeasurable
      maxValue_cont.aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact (ProbabilityMeasure.continuous_integral_continuousMap f).comp
    (ProbabilityMeasure.continuous_pi.comp continuous_fst)

lemma continuous_cost : Continuous (fun p:Param n => cost (unbox p) (coins p)) :=
  continuous_prophet.add (continuous_finsetSum _ fun i _ => continuous_coin i)

lemma continuous_fixed_op (i:Fin n) (t:ℝ) :
    Continuous (fun p:Param n => Op (unbox p) (coins p) i t) := by
  let f : C(Box, ℝ) := ⟨fun x => max (x.val : ℝ) t, by fun_prop⟩
  have he : ∀ p : Param n, Op (unbox p) (coins p) i t =
      (∫ x, f x ∂(p.1 i).toMeasure) + coins p i := by
    intro p
    rw [Op, unbox, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
    rfl
  simp_rw [he]
  exact ((ProbabilityMeasure.continuous_integral_continuousMap f).comp
    ((continuous_apply i).comp continuous_fst)).add (continuous_coin i)

lemma op_cont_bound (p:Param n) (i:Fin n) (s t:ℝ) :
    Op (unbox p) (coins p) i s ≤ Op (unbox p) (coins p) i t + |s-t| := by
  have hm := (unbox_supported p).moments
  rcases le_total s t with h|h
  · exact le_add_of_le_of_nonneg (hm.mono _ _ h) (abs_nonneg _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hm.op_lip _ _ h

lemma continuous_op (i:Fin n) {v:Param n → ℝ} (hv:Continuous v) :
    Continuous (fun p => Op (unbox p) (coins p) i (v p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc := (continuous_fixed_op i (v p)).continuousAt (x := p)
  have hz : Tendsto (fun q => |v q-v p|) (𝓝 p) (𝓝 0) := by
    simpa using ((hv.continuousAt (x := p)).tendsto.sub_const (v p)).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun q => Op (unbox q) (coins q) i (v p) - |v q-v p|) (𝓝 p)
      (𝓝 (Op (unbox p) (coins p) i (v p))) from by simpa using hc.tendsto.sub hz)
    (show Tendsto (fun q => Op (unbox q) (coins q) i (v p) + |v q-v p|) (𝓝 p)
      (𝓝 (Op (unbox p) (coins p) i (v p))) from by simpa using hc.tendsto.add hz) ?_
    (fun q => op_cont_bound q i (v q) (v p))
  intro q
  exact sub_le_iff_le_add.mpr (by rw [abs_sub_comm]; exact op_cont_bound q i _ _)

lemma continuous_game (S:Finset (Fin n)) :
    Continuous (fun p:Param n => game (Op (unbox p) (coins p)) 0 S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h, continuous_const]
    simp_rw [game_eq _ _ h]
    exact (continuous_finsetSum _ (fun j hj => continuous_op j
      (ih _ (Finset.erase_ssubset hj)))).div_const _

lemma continuous_pay : Continuous (fun p:Param n => pay (unbox p) (coins p)) :=
  continuous_game Finset.univ

end Compact

section Mix

def atom (x:ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨Measure.dirac x, inferInstance⟩

def mix (p q:ProbabilityMeasure ℝ≥0) (t:ℝ)
    (ht:0 ≤ t) (ht':t ≤ 1) : ProbabilityMeasure ℝ≥0 :=
  ⟨ENNReal.ofReal (1-t) • p.toMeasure + ENNReal.ofReal t • q.toMeasure, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht') ht, sub_add_cancel, ENNReal.ofReal_one]⟩

lemma mix_integral {X:Type} [MeasurableSpace X] {p q:Measure X}
    {t:ℝ} (ht:0 ≤ t) (ht':t ≤ 1) {f:X → ℝ}
    (hp:Integrable f p) (hq:Integrable f q) :
    (∫ x, f x ∂(ENNReal.ofReal (1-t) • p + ENNReal.ofReal t • q)) =
    (1-t)*(∫ x, f x ∂p) + t*(∫ x, f x ∂q) := by
  rw [integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top)
    (hq.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht'), ENNReal.toReal_ofReal ht, smul_eq_mul, smul_eq_mul]

lemma atom_ae (y:ℝ≥0) : ∀ᵐ x ∂(atom y).toMeasure, x = y := by
  change ∀ᵐ x ∂Measure.dirac y, x = y
  simp

lemma mix_ae {p q:ProbabilityMeasure ℝ≥0} {t:ℝ} {ht:0 ≤ t} {ht':t ≤ 1}
    {P:ℝ≥0 → Prop} (hp:∀ᵐ x ∂p.toMeasure, P x) (hq:∀ᵐ x ∂q.toMeasure, P x) :
    ∀ᵐ x ∂(mix p q t ht ht').toMeasure, P x := by
  rw [ae_iff] at hp hq ⊢
  simp [mix, Measure.add_apply, Measure.smul_apply, hp, hq]

variable {n:ℕ} {μ ν:Laws n} {a:Fin n → ℝ} {B:ℝ≥0}

lemma update_prod (μ:Laws n) (i:Fin n) (p:ProbabilityMeasure ℝ≥0)
    (s:Fin n → Set ℝ≥0) :
    (∏ j, (Function.update μ i p j).toMeasure (s j)) =
      p.toMeasure (s i) * ∏ j ∈ Finset.univ.erase i, (μ j).toMeasure (s j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma joint_mix (μ:Laws n) (i:Fin n) (p:ProbabilityMeasure ℝ≥0)
    {t:ℝ} (ht:0 ≤ t) (ht':t ≤ 1) :
    jointLaw (Function.update μ i (mix (μ i) p t ht ht')) =
      ENNReal.ofReal (1-t) • jointLaw μ + ENNReal.ofReal t • jointLaw (Function.update μ i p) := by
  unfold jointLaw
  simp only [ProbabilityMeasure.toMeasure_pi]
  apply Measure.pi_eq
  intro s _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.pi_pi, Measure.pi_pi, update_prod, update_prod,
    ← Finset.mul_prod_erase Finset.univ (fun j => (μ j).toMeasure (s j)) (Finset.mem_univ i)]
  rw [show (mix (μ i) p t ht ht').toMeasure =
      ENNReal.ofReal (1-t) • (μ i).toMeasure + ENNReal.ofReal t • p.toMeasure from rfl,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma Supported.updated (h:Supported μ B) {J:ℝ≥0} (i:Fin n)
    (p:ProbabilityMeasure ℝ≥0) (hp:∀ᵐ x ∂p.toMeasure, x ≤ J) :
    Supported (Function.update μ i p) (max B J) := by
  intro j
  by_cases he : j = i
  · rw [he, Function.update_self]
    exact hp.mono fun _ hx => le_max_of_le_right hx
  · rw [Function.update_of_ne he]
    exact (h j).mono fun _ hx => le_max_of_le_left hx

lemma Supported.update_atom (h:Supported μ B) (i:Fin n) (x:ℝ≥0) :
    Supported (Function.update μ i (atom x)) (max B x) :=
  h.updated i (atom x) ((atom_ae x).mono fun _ hx => hx.le)

lemma Supported.update_mix (h:Supported μ B) (i:Fin n) (x:ℝ≥0)
    {t:ℝ} (ht:0 ≤ t) (ht':t ≤ 1) :
    Supported (Function.update μ i (mix (μ i) (atom x) t ht ht')) (max B x) := by
  have hh : ∀ᵐ y ∂(mix (μ i) (atom x) t ht ht').toMeasure, y ≤ max B x :=
    mix_ae ((h i).mono fun _ hy => le_max_of_le_left hy)
      ((atom_ae x).mono fun _ hy => le_max_of_le_right hy.le)
  simpa only [← max_assoc, max_self] using h.updated i _ hh

lemma Supported.prophet_update (h:Supported μ B) (i:Fin n) (x:ℝ≥0) :
    (x:ℝ) ≤ prophet (Function.update μ i (atom x)) := by
  let ν := Function.update μ i (atom x)
  have := joint_prob ν
  have ha : ∀ᵐ y ∂(ν i).toMeasure, y = x := by
    simp only [ν, Function.update_self]
    exact atom_ae x
  have hc : (∫ _ : (Fin n → ℝ≥0), (x:ℝ) ∂jointLaw ν) ≤ prophet ν := by
    refine integral_mono_ae (integrable_const _) (h.update_atom i x).integrable ?_
    filter_upwards [(joint_eval ν i).quasiMeasurePreserving.ae ha] with y hy
    change y i = x at hy
    exact (congrArg (fun z:ℝ≥0 => (z:ℝ)) hy).symm.le.trans (maxValue_ge y i)
  simpa using hc

lemma Supported.prophet_mix (h:Supported μ B) (i:Fin n) (x:ℝ≥0)
    {t:ℝ} (ht:0 ≤ t) (ht':t ≤ 1) :
    (1-t)*prophet μ + t*(x:ℝ) ≤
      prophet (Function.update μ i (mix (μ i) (atom x) t ht ht')) := by
  unfold prophet
  rw [joint_mix, mix_integral ht ht' h.integrable (h.update_atom i x).integrable]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.prophet_update i x) ht) _

lemma Moments.pay_mix (h:Moments μ) (a:Fin n → ℝ) (i:Fin n) (x:ℝ≥0)
    {t:ℝ} (ht:0 ≤ t) (ht':t ≤ 1) (hx:t*(x:ℝ) = a i) :
    pay (Function.update μ i (mix (μ i) (atom x) t ht ht'))
      (Function.update a i 0) ≤ pay μ a := by
  refine game_mono (fun j _ => h.mono a j) le_rfl (fun j _ z => ?_)
  by_cases hj : j = i
  · subst j
    rw [Op, Function.update_self, Function.update_self, add_zero, Op]
    rw [show (mix (μ i) (atom x) t ht ht').toMeasure =
      ENNReal.ofReal (1-t) • (μ i).toMeasure + ENNReal.ofReal t • Measure.dirac x from rfl,
      mix_integral ht ht' (h.int_max i z) (integrable_dirac (by finiteness)), integral_dirac]
    let E := ∫ u : ℝ≥0, max (u:ℝ) z ∂(μ i).toMeasure
    have hz : z ≤ E := by
      have hh := integral_mono (integrable_const z) (h.int_max i z)
        (fun _ => le_max_right _ _)
      simpa [E] using hh
    have hn : 0 ≤ E := integral_nonneg fun u =>
      (NNReal.coe_nonneg u).trans (le_max_left _ _)
    have hb : max (x:ℝ) z ≤ (x:ℝ) + E :=
      max_le (le_add_of_nonneg_right hn)
        (le_add_of_nonneg_of_le (NNReal.coe_nonneg x) hz)
    change (1-t)*E+t*max (x:ℝ) z ≤ E + a i
    linarith [mul_le_mul_of_nonneg_left hb ht]
  · simp only [Op, Function.update_of_ne hj, le_refl]

lemma Supported.compact_bound {s:ℝ} (hs:0 ≤ s)
    (hl:∀ ν : Laws n, Admissible ν → s ≤ online ν / prophet ν)
    (h:Supported μ B) (ha:∀ i, 0 ≤ a i) : s * cost μ a ≤ pay μ a := by
  suffices ∀ S : Finset (Fin n), ∀ (ν:Laws n) (b:Fin n → ℝ) (bnd:ℝ≥0),
      Supported ν bnd → (∀ j, 0 ≤ b j) → (∀ j ∉ S, b j = 0) →
      s * cost ν b ≤ pay ν b from
    this Finset.univ μ a B h ha (fun i hi => (hi (Finset.mem_univ _)).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ν b bnd hν hb hz
    have he : b = 0 := funext fun j => hz j (Finset.notMem_empty j)
    rw [he, cost, pay_zero]
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
    rcases (prophet_nonneg ν).eq_or_lt with he|he
    · rw [← he, mul_zero, ← pay_zero]
      exact game_ge_terminal (hν.moments.mono 0)
        (hν.moments.extensive (a := 0) fun _ => le_rfl) _ _
    · exact (le_div_iff₀ he).mp (hl ν ⟨hν.integrable,he⟩)
  | @insert i S hi ih =>
    intro ν b bnd hν hb hz
    apply le_of_forall_pos_le_add
    intro ε hε
    have hd := prophet_nonneg ν
    let t := min 1 (ε / (s * prophet ν + 1))
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := min_le_left _ _
    have htε : t*(s * prophet ν + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    let x := (b i / t).toNNReal
    have hx : t * (x:ℝ) = b i := by
      rw [show (x:ℝ) = b i / t from Real.coe_toNNReal _ (div_nonneg (hb i) ht.le)]
      exact mul_div_cancel₀ _ ht.ne'
    let ν' := Function.update ν i (mix (ν i) (atom x) t ht.le ht')
    let b' := Function.update b i 0
    have hν' := hν.update_mix i x ht.le ht'
    have hb' : ∀ j, 0 ≤ b' j := by
      intro j
      by_cases hj : j = i
      · simp [b', hj]
      · simpa only [b', Function.update_of_ne hj] using hb j
    have hz' : ∀ j ∉ S, b' j = 0 := by
      intro j hj
      by_cases hji : j = i
      · simp [b', hji]
      · simpa only [b', Function.update_of_ne hji] using
          hz j (by simp [hji, hj])
    have hcomp : s * cost ν' b' ≤ pay ν b :=
      (ih ν' b' _ hν' hb' hz').trans (hν.moments.pay_mix b i x ht.le ht' hx)
    have hd' : (1-t)*prophet ν + b i ≤ prophet ν' := by
      have hpr := hν.prophet_mix i x ht.le ht'
      rw [hx] at hpr
      exact hpr
    have hb'' : ∑ j, b' j = (∑ j, b j) - b i := by
      rw [show b' = Function.update b i 0 from rfl,
        Finset.sum_update_of_mem (Finset.mem_univ i), zero_add,
        Finset.sdiff_singleton_eq_erase, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    unfold cost at hcomp ⊢
    rw [hb''] at hcomp
    linarith only [hcomp, htε, ht, mul_le_mul_of_nonneg_left hd' hs]

end Mix

section Minimize

variable {n:ℕ} {μ:Laws n} {a:Fin n → ℝ} {S T:Finset (Fin n)}

lemma game_dummy (h:Moments μ) (ha:∀ j, 0 ≤ a j) {i:Fin n}
    (hi:i ∉ S) (hid:∀ x : ℝ, 0 ≤ x → Op μ a i x = x) :
    game (Op μ a) 0 (insert i S) = game (Op μ a) 0 S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    apply mul_left_cancel₀ (show (S.card : ℝ)+1 ≠ 0 by positivity)
    rw [game_mul_insert _ _ hi, hid _ (game_ge_terminal (h.mono a) (h.extensive ha) _ _),
      add_mul, one_mul, game_mul, add_comm _ (game _ _ _)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih _ (Finset.erase_ssubset hj) (fun he => hi (Finset.mem_of_mem_erase he))]

lemma remove_dummies (h:Moments μ) (ha:∀ j, 0 ≤ a j) (hst:S ⊆ T)
    (hid:∀ i ∉ S, ∀ x : ℝ, 0 ≤ x → Op μ a i x = x) :
    game (Op μ a) 0 T = game (Op μ a) 0 S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T ⊆ S
    · rw [Finset.Subset.antisymm hst ht]
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp ht
    have he := game_dummy h ha (Finset.notMem_erase i T) (hid i hi')
    rw [Finset.insert_erase hi] at he
    exact he.trans (ih _ (Finset.erase_ssubset hi) (Finset.subset_erase.mpr ⟨hst,hi'⟩))

lemma game_one (F:Fin n → ℝ → ℝ) (i:Fin n) (z:ℝ) :
    game F z {i} = F i z := by
  simp [game_eq F z (Finset.singleton_nonempty i)]

lemma game_two (F:Fin n → ℝ → ℝ) {i j:Fin n} (h:i ≠ j) (z:ℝ) :
    game F z {i,j} = (F i (F j z) + F j (F i z)) / 2 := by
  rw [game_eq F z (Finset.insert_nonempty _ _), Finset.sum_pair h,
    Finset.erase_insert (show i ∉ ({j} : Finset (Fin n)) by simpa using h),
    Finset.erase_insert_of_ne h, Finset.erase_singleton, Finset.card_pair h]
  simp [game_one]

lemma deterministic (x:Fin n → ℝ≥0) :
    prophet (fun i => atom (x i)) = maxValue x := by
  let ν : Laws n := fun i => atom (x i)
  have := joint_prob ν
  have he : ∀ᵐ y ∂jointLaw ν, y = x := by
    have he' : ∀ᵐ y ∂jointLaw ν, ∀ i, y i = x i := by
      rw [ae_all_iff]
      exact fun i => (joint_eval ν i).quasiMeasurePreserving.ae (atom_ae (x i))
    exact he'.mono fun _ hy => funext hy
  have hc : prophet ν = ∫ _ : (Fin n → ℝ≥0), maxValue x ∂jointLaw ν :=
    integral_congr_ae (he.mono fun _ hy => congrArg maxValue hy)
  simpa using hc

lemma atom_op (x:Fin n → ℝ≥0) (a:Fin n → ℝ) (i:Fin n) (t:ℝ) :
    Op (fun j => atom (x j)) a i t = max (x i:ℝ) t + a i := by
  rw [Op, show (atom (x i)).toMeasure = Measure.dirac (x i) from rfl, integral_dirac]

lemma constants_supported (x:Fin n → ℝ≥0) (hx:∀ i, x i ≤ 1) :
    Supported (fun i => atom (x i)) 1 :=
  fun i => (atom_ae (x i)).mono fun _ hy => hy.le.trans (hx i)

lemma example_two (i j:Fin n) (hij:i ≠ j) :
    ∃ (μ:Laws n) (a:Fin n → ℝ), Supported μ 1 ∧ (∀ l, 0 ≤ a l) ∧
    cost μ a = 1 ∧ 1 ≤ pay μ a + ∑ l, a l ∧ pay μ a ≤ 3/4 := by
  let x := fun k : Fin n => if k=i then (1/2:ℝ≥0) else 0
  let b := fun k : Fin n => if k=j then (1/2:ℝ) else 0
  let ν := fun k => atom (x k)
  have hx : ∀ k, x k ≤ 1 := by intro k; unfold x; split_ifs <;> norm_num
  have hν : Supported ν 1 := constants_supported _ hx
  have hb : ∀ k, 0 ≤ b k := by intro k; unfold b; split_ifs <;> norm_num
  have hs : ∑ k, b k = 1/2 := by simp [b]
  have hp : prophet ν = 1/2 := by
    rw [deterministic]
    apply le_antisymm
    · refine maxValue_le (by norm_num) (fun k => ?_)
      unfold x
      split_ifs <;> norm_num
    · simpa [x] using maxValue_ge x i
  have hv : pay ν b = 3/4 := by
    rw [pay, remove_dummies hν.moments hb (Finset.subset_univ {i,j}), game_two _ hij]
    · simp [ν, atom_op, b, x, hij, hij.symm]
      norm_num
    · intro k hk t ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [ν, atom_op, x, b, hk.1, hk.2, ht]
  exact ⟨ν,b,hν,hb,by rw [cost,hp,hs]; norm_num,by rw [hv,hs]; norm_num,hv.le⟩

lemma ordinary_exists (n:ℕ+) : ∃ μ : Laws n.val, Admissible μ := by
  let j : Fin n.val := ⟨0,n.pos⟩
  let x : Fin n.val → ℝ≥0 := fun _ => 1
  refine ⟨fun i => atom (x i), (constants_supported x (fun _ => le_rfl)).integrable, ?_⟩
  rw [deterministic]
  exact lt_of_lt_of_le (by simp [x]) (maxValue_ge x j)

lemma worstRatio_greatest (n:ℕ+) {s:ℝ}
    (hs:∀ μ : Laws n.val, Admissible μ → s ≤ online μ / prophet μ) :
    s ≤ worstRatio n := by
  obtain ⟨μ,h⟩ := ordinary_exists n
  exact le_csInf ⟨_, μ, h, rfl⟩ fun _ ⟨ν,hν,e⟩ => e ▸ hs ν hν

lemma ratio_nonneg (μ:Laws n) (hμ:Admissible μ) : 0 ≤ online μ / prophet μ := by
  refine div_nonneg ?_ hμ.2.le
  rw [← pay_zero, pay]
  have h := moments_of_max hμ.1
  exact game_ge_terminal (h.mono 0) (h.extensive (a := 0) fun _ => le_rfl) _ _

lemma ratio_optimal {k:ℕ+} (μ:Laws k.val) (h:Admissible μ) :
    worstRatio k ≤ online μ / prophet μ := by
  refine csInf_le ⟨0, ?_⟩ ⟨μ,h,rfl⟩
  rintro r ⟨ν,hν,rfl⟩
  exact ratio_nonneg ν hν

lemma Supported.lower {k:ℕ+} {μ:Laws k.val} {B:ℝ≥0} {a:Fin k.val → ℝ}
    (h:Supported μ B) (ha:∀ i, 0 ≤ a i) :
    worstRatio k * cost μ a ≤ pay μ a :=
  h.compact_bound (worstRatio_greatest k ratio_nonneg) ratio_optimal ha

/-- Attainment using only compactly supported ordinary marks and the
additional nonnegative payments. -/
lemma optimizer_large (k:ℕ+) (hk:2 ≤ k.val) :
    ∃ (μ:Laws k.val) (a:Fin k.val → ℝ), Supported μ 1 ∧
      (∀ i, 0 ≤ a i) ∧ 1/4 ≤ ∑ i, a i ∧
      cost μ a = 1 ∧ pay μ a = worstRatio k ∧ worstRatio k ≤ 3/4 := by
  let i : Fin k.val := ⟨0,by omega⟩
  let j : Fin k.val := ⟨1,by omega⟩
  obtain ⟨μ,a,hμ,ha,hD,hA,hV⟩ := example_two i j (by simp [i,j])
  let E := {p:Param k.val | cost (unbox p) (coins p) = 1 ∧
    1 ≤ pay (unbox p) (coins p) + ∑ l, coins p l}
  have hc : IsClosed E :=
    (isClosed_eq continuous_cost continuous_const).inter
      (isClosed_le continuous_const (continuous_pay.add
        (continuous_finsetSum _ (fun l _ => continuous_coin l))))
  obtain ⟨p,hp,hp'⟩ := box_surj hμ ha hD
  have hpE : p ∈ E := by
    change cost (unbox p) (coins p) = 1 ∧ 1 ≤ pay (unbox p) (coins p) + ∑ l, coins p l
    rw [hp,hp']
    exact ⟨hD,hA⟩
  obtain ⟨q,hqE,hq⟩ := hc.isCompact.exists_isMinOn ⟨p,hpE⟩ continuous_pay.continuousOn
  have hqD : cost (unbox q) (coins q) = 1 := hqE.1
  have hqA : 1 ≤ pay (unbox q) (coins q) + ∑ l, coins q l := hqE.2
  have hqV : pay (unbox q) (coins q) ≤ 3/4 := by
    have hh : pay (unbox q) (coins q) ≤ pay (unbox p) (coins p) := hq hpE
    rw [hp,hp'] at hh
    exact hh.trans hV
  have he : pay (unbox q) (coins q) = worstRatio k := by
    refine le_antisymm (worstRatio_greatest k ?_) ?_
    · intro ν hν
      rcases le_total (online ν) (prophet ν) with hν'|hν'
      · obtain ⟨ν',b,hb,hb',hc',hd',he'⟩ := normalize hν hν'
        obtain ⟨r,hr,hr'⟩ := box_surj hb hb' hc'
        have hrE : r ∈ E := by
          change cost (unbox r) (coins r) = 1 ∧ 1 ≤ pay (unbox r) (coins r) + ∑ l, coins r l
          rw [hr,hr']
          exact ⟨hc',hd'⟩
        have hmin : pay (unbox q) (coins q) ≤ pay (unbox r) (coins r) := hq hrE
        rw [hr,hr'] at hmin
        exact hmin.trans he'
      · exact (hqV.trans (by norm_num:(3:ℝ)/4 ≤ 1)).trans
          ((one_le_div hν.2).mpr hν')
    · have hlow := Supported.lower (k := k) (unbox_supported q) (coin_nn q)
      rwa [hqD,mul_one] at hlow
  exact ⟨unbox q,coins q,unbox_supported q,coin_nn q,by linarith,hqD,he,he ▸ hqV⟩

lemma one_ge_aux (μ:Laws 1) : prophet μ ≤ online μ := by
  have he : ∀ x : Fin 1 → ℝ≥0, maxValue x = (x 0:ℝ) := by
    intro x
    apply le_antisymm _ (maxValue_ge x 0)
    exact maxValue_le (NNReal.coe_nonneg _) (fun i => (congrArg
      (fun j => (x j:ℝ)) (Subsingleton.elim i 0)).le)
  have hc := integral_map (μ := jointLaw μ) (joint_eval μ 0).measurable.aemeasurable
    (f := fun x : ℝ≥0 => (x:ℝ)) NNReal.continuous_coe.aestronglyMeasurable
  rw [(joint_eval μ 0).map_eq] at hc
  rw [← pay_zero, pay,
    show (Finset.univ : Finset (Fin 1)) = {0} from
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun i _ => Subsingleton.elim i 0⟩,
    game_one, Op, Pi.zero_apply, add_zero, prophet]
  simp_rw [he, max_eq_left (NNReal.coe_nonneg _)]
  exact hc.symm.le

lemma worstRatio_one_ge : (1:ℝ) ≤ worstRatio 1 :=
  worstRatio_greatest 1 (fun μ hμ => (one_le_div hμ.2).mpr (one_ge_aux μ))

lemma scalar_one :
    ∃ (μ:Laws 1) (a:Fin 1 → ℝ), Supported μ 1 ∧ (∀ i, 0 ≤ a i) ∧
      1/4 ≤ ∑ i, a i ∧ cost μ a = 1 ∧ (∑ i, wt μ a i) ≤ 100 ∧ pay μ a ≤ worstRatio 1 := by
  let x : Fin 1 → ℝ≥0 := fun _ => 0
  let a : Fin 1 → ℝ := fun _ => 1
  let ν := fun i => atom (x i)
  have hs : Supported ν 1 := constants_supported _ (fun _ => zero_le_one)
  have hd : prophet ν = 0 := by
    rw [deterministic]
    exact le_antisymm (maxValue_le le_rfl (fun _ => le_rfl)) (NNReal.coe_nonneg _)
  have he : (Finset.univ : Finset (Fin 1)) = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun i _ => Subsingleton.elim i 0⟩
  refine ⟨ν,a,hs,fun _ => zero_le_one, ?_, ?_, ?_, ?_⟩
  · rw [he, Finset.sum_singleton]; norm_num [a]
  · rw [cost,hd,he,Finset.sum_singleton]; norm_num [a]
  · rw [he,Finset.sum_singleton,wt,show (ν 0).toMeasure = Measure.dirac 0 from rfl,
      integral_dirac]
    norm_num [a]
  · rw [pay,he,game_one,atom_op]
    exact le_trans (by norm_num [x,a]) worstRatio_one_ge

end Minimize

section Delete

/-- Spending z of a unit budget on average over the possible positions of
a distinguished item. The share u is spent immediately and t is the
remaining share. The quadratic inequality propagates the error budget. -/
lemma split_share (k z:ℝ) (hk:0 ≤ k) (hz:0 ≤ z) (hz':z ≤ 1) :
    ∃ t u : ℝ, z ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
      (k + 1) * z = k * t + u ∧ 2 * u ≤ (k + 1) * z^2 - (k - 1) * t^2 := by
  by_cases h : k ≤ (k+1)*z
  · refine ⟨1, (k+1)*z-k, hz', le_rfl, sub_nonneg.mpr h, ?_, by ring, ?_⟩
    · nlinarith
    · nlinarith [mul_nonneg (show 0 ≤ k + 1 by linarith) (sq_nonneg (1-z))]
  have hk' : 0 < k := lt_of_le_of_lt (by positivity) (not_le.mp h)
  let t := (k+1)*z/k
  have he : k*t = (k+1)*z := mul_div_cancel₀ _ hk'.ne'
  refine ⟨t, 0, ?_, (div_le_iff₀ hk').mpr (by linarith), le_rfl, zero_le_one,
    by linarith, ?_⟩
  · apply le_of_mul_le_mul_left _ hk'
    linarith
  · have h1 : (k + 1) * ((k + 1) * z ^ 2 - (k - 1) * t ^ 2) = t^2 := by
      calc
        _ = ((k+1)*z)^2 - (k+1)*(k-1)*t^2 := by ring
        _ = _ := by rw [← he]; ring
    rw [mul_zero]
    apply nonneg_of_mul_nonneg_right _ (show 0 < k + 1 by linarith)
    rw [h1]
    exact sq_nonneg _

lemma share_arith {k z t u d p L m D y:ℝ}
    (hu:0 ≤ u) (he:(k+1)*z = k*t+u)
    (hs:2*u ≤ (k+1)*z^2 - (k-1)*t^2)
    (hD:D ≤ d) (hp:0 ≤ p) (hL:0 ≤ L) (hm:0 ≤ m)
    (hy:d*L = p*y) :
    (k+1) * (D*(z*L-1) - p*d*z - m*(p*z^2/2)) ≤
      (-D + p*(y-d-m)*u) +
      (k*D*(t*L-1) - k*(p*d*t) - (k-1)*m*(p*t^2/2)) := by
  have h₁ := mul_le_mul_of_nonneg_right hD (mul_nonneg hL hu)
  have h₂ := mul_le_mul_of_nonneg_left hs (mul_nonneg hm hp)
  linarith only [h₁, h₂, congrArg (fun x => x * (D*L-p*d)) he,
    congrArg (fun x => x*u) hy]

variable {n:ℕ} {μ ν:Laws n} {a:Fin n → ℝ}

lemma Moments.op_growth (h:Moments μ) (a:Fin n → ℝ) (i:Fin n)
    {x y w v A B:ℝ} (hxy:x ≤ y) (hyw:y ≤ w)
    (hA:0 ≤ A) (hB:0 ≤ B)
    (hv:(y-x)*A - B ≤ v-w) :
    (Op μ a i y - Op μ a i x)*A - B ≤ Op μ a i v - Op μ a i w := by
  have hi : ∀ t : ℝ, Integrable (fun z:ℝ≥0 => max (z:ℝ) t) (μ i).toMeasure :=
    h.int_max i
  have hpt : ∀ z : ℝ≥0,
      (max (z:ℝ) y - max (z:ℝ) x)*A - B ≤ max (z:ℝ) v - max (z:ℝ) w := by
    intro z
    by_cases hz : (z:ℝ) ≤ y
    · rw [max_eq_right hz, max_eq_right (hz.trans hyw)]
      have hh := mul_le_mul_of_nonneg_right
        (sub_le_sub_left (le_max_right (z:ℝ) x) y) hA
      linarith [le_max_right (z:ℝ) v]
    · have hzy := (not_le.mp hz).le
      rw [max_eq_left hzy, max_eq_left (hxy.trans hzy), sub_self, zero_mul]
      have hpos := mul_nonneg (sub_nonneg.mpr hxy) hA
      rw [le_sub_iff_add_le]
      rcases le_total (z:ℝ) w with h'|h'
      · rw [max_eq_right h']
        linarith [le_max_right (z:ℝ) v]
      · rw [max_eq_left h']
        linarith [le_max_left (z:ℝ) v]
  have hq := integral_mono ((((hi y).sub (hi x)).mul_const A).sub (integrable_const B))
    ((hi v).sub (hi w)) hpt
  rw [integral_sub' (((hi y).sub (hi x)).mul_const A) (integrable_const B),
    integral_mul_const, integral_sub' (hi y) (hi x), integral_sub' (hi v) (hi w),
    integral_const, probReal_univ, one_smul] at hq
  unfold Op
  simpa only [add_sub_add_right_eq_sub] using hq

lemma game_agree {S:Finset (Fin n)} (a:Fin n → ℝ)
    (h:∀ j ∈ S, μ j = ν j) (z:ℝ) :
    game (Op μ a) z S = game (Op ν a) z S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · simp [hS]
    rw [game_eq _ _ hS, game_eq (Op ν a) _ hS]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := ih _ (Finset.erase_ssubset hj)
      (fun i hi => h i (Finset.mem_of_mem_erase hi))
    unfold Op at *
    rw [he, h j hj]

lemma Moments.game_terminal (h:Moments μ) (a:Fin n → ℝ)
    {d:ℝ} (hd:0 ≤ d) (S:Finset (Fin n)) :
    0 ≤ game (Op μ a) d S - game (Op μ a) 0 S ∧
    game (Op μ a) d S - game (Op μ a) 0 S ≤ d := by
  refine ⟨sub_nonneg.mpr (game_mono (fun j _ => h.mono a j) hd (fun _ _ _ => le_rfl)), ?_⟩
  rw [sub_le_iff_le_add']
  refine game_le_ind (fun T => game (Op μ a) 0 T + d) (by simp) ?_
    (fun j _ => h.mono a j)
  intro T _ _
  rw [mul_add, game_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [add_sub_cancel_left] using
    h.op_lip a j (le_add_of_nonneg_right hd:game (Op μ a) 0 (T.erase j) ≤ _)

lemma sum_mass_erase (S:Finset (Fin n)) (m:Fin n → ℝ) :
    (∑ j ∈ S, ∑ k ∈ S.erase j, m k) = (S.card - (1:ℝ)) * ∑ k ∈ S, m k := by
  calc
    _ = ∑ j ∈ S, ((∑ k ∈ S, m k) - m j) :=
      Finset.sum_congr rfl fun _ hj => Finset.sum_erase_eq_sub hj
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_mul, one_mul]

lemma deletion_induction {i:Fin n} {p d y L:ℝ}
    (h:Moments μ) (hν:Moments ν) (ha:∀ j, 0 ≤ a j)
    (heq:∀ j ≠ i, μ j = ν j)
    (hp:0 ≤ p) (hd:0 ≤ d) (hL:0 ≤ L) (hy:d*L = p*y)
    (hdel:∀ w u : ℝ, 0 ≤ w → 0 ≤ u → u ≤ 1 →
      p*(y-w)*u ≤ Op μ a i w - Op ν a i w)
    (S:Finset (Fin n)) (hi:i ∉ S)
    (z:ℝ) (hz:0 ≤ z) (hz':z ≤ 1) (hzL:1 ≤ z*L) :
    (game (Op ν a) d S - game (Op μ a) 0 S)*(z*L-1) - p*d*z -
      (∑ j ∈ S, mass μ a j) * (p*z^2/2) ≤
    game (Op μ a) 0 (insert i S) - game (Op ν a) d (insert i S) := by
  let v := game (Op μ a) 0
  let w := game (Op ν a) d
  let F := Op μ a
  let G := Op ν a
  let m := mass μ a
  have he : ∀ j ≠ i, F j = G j := by
    intro j hj
    funext x
    simp only [F,G,Op,heq j hj]
  have hw : ∀ T : Finset (Fin n), i ∉ T → w T = game (Op μ a) d T := by
    intro T ht
    exact game_agree a (fun j hj => (heq j (by rintro rfl; contradiction)).symm) d
  have hdif : ∀ T : Finset (Fin n), i ∉ T → 0 ≤ w T-v T ∧ w T-v T ≤ d := by
    intro T ht
    rw [hw T ht]
    exact h.game_terminal a hd T
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    have hk : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    obtain ⟨t,u,hzt,ht,hu,hu',hshare,hquad⟩ := split_share _ _ hk hz hz'
    have htL : 1 ≤ t*L := hzL.trans (mul_le_mul_of_nonneg_right hzt hL)
    have hM : 0 ≤ ∑ j ∈ S, m j := Finset.sum_nonneg fun j _ => mass_nonneg μ ha j
    have hwi : d ≤ w S := game_ge_terminal (hν.mono a) (hν.extensive ha) _ _
    have hwm : w S ≤ d + ∑ j ∈ S, m j := by
      rw [hw S hi]
      exact game_le_sum (h.mono a) m (mass_nonneg μ ha) (h.op_upper a) hd S
    have hfirst : -(w S-v S) + p*(y-d-(∑ j ∈ S, m j))*u ≤ F i (v S)-G i (w S) := by
      have hh := hdel (w S) u (hd.trans hwi) hu hu'
      have hli := h.op_lip a i (sub_nonneg.mp (hdif S hi).1)
      have hh' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show y-d-(∑ j ∈ S, m j) ≤ y-w S by linarith) hp) hu
      unfold F G
      linarith
    have hsum : ∀ j ∈ S,
        (G j (w (S.erase j)) - F j (v (S.erase j))) * (t*L-1) -
          (p*d*t+(∑ l ∈ S.erase j, m l)*(p*t^2/2)) ≤
        F j (v (insert i (S.erase j))) - G j (w (insert i (S.erase j))) := by
      intro j hj
      have hnot : i ∉ S.erase j := fun hmem => hi (Finset.mem_of_mem_erase hmem)
      have hi' := ih _ (Finset.erase_ssubset hj) hnot t (hz.trans hzt) ht htL
      have hge : w (S.erase j) ≤ w (insert i (S.erase j)) :=
        game_subset (hν.mono a) (hν.extensive ha) d (Finset.subset_insert _ _)
      rw [← he j (by rintro rfl; contradiction)]
      refine h.op_growth a j (sub_nonneg.mp (hdif _ hnot).1) hge
        (sub_nonneg.mpr htL) ?_ ?_
      · have hm' : 0 ≤ ∑ l ∈ S.erase j, m l :=
          Finset.sum_nonneg fun l _ => mass_nonneg μ ha l
        have ht' := hz.trans hzt
        positivity
      · rw [← sub_sub]
        exact hi'
    have hpays := Finset.sum_le_sum hsum
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      sum_mass_erase, Finset.sum_sub_distrib] at hpays
    change (w S - v S)*(z*L-1) - p*d*z - (∑ j ∈ S, m j)*(p*z^2/2) ≤
      game F 0 (insert i S) - game G d (insert i S)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card + 1 by positivity)
    rw [mul_sub _ (game _ _ _) (game _ _ _), game_mul_insert _ _ hi,
      game_mul_insert _ _ hi, add_sub_add_comm]
    refine (share_arith hu hshare hquad (hdif S hi).2 hp hL hM hy).trans
      (add_le_add hfirst ?_)
    rw [show (∑ j ∈ S, G j (w (S.erase j))) = (S.card:ℝ) * w S from
      (game_mul G d S).symm, show (∑ j ∈ S, F j (v (S.erase j))) = (S.card:ℝ) * v S from
      (game_mul F 0 S).symm] at hpays
    convert hpays using 1
    ring

lemma deletion_bound {i:Fin n} {p y K:ℝ} (h:Moments μ) (hν:Moments ν)
    (ha:∀ j, 0 ≤ a j) (heq:∀ j ≠ i, μ j = ν j)
    (hp:0 ≤ p) (hp':p ≤ 1) (hy:0 < y) (hy':y ≤ 1)
    (hK:1 ≤ K) (hm:∑ j, mass μ a j ≤ K)
    (hdel:∀ w u : ℝ, 0 ≤ w → 0 ≤ u → u ≤ 1 →
      p*(y-w)*u ≤ Op μ a i w - Op ν a i w) :
    let d := p*y^2/(12*K)
    (-(d/8)) ≤ pay μ a - game (Op ν a) d Finset.univ := by
  let d := p*y^2/(12*K)
  let L := 12*K/y
  let z := y/(12*K)
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hd : 0 ≤ d := by unfold d; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1/12 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hzL : z*L = 1 := by unfold z L; field_simp
  have hyd : d*L = p*y := by unfold d L; field_simp
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hh := deletion_induction h hν ha heq hp hd hL hyd hdel S
    (Finset.notMem_erase i _) z hz (by linarith) hzL.ge
  rw [hzL, sub_self, mul_zero, show insert i S = Finset.univ from
    Finset.insert_erase (Finset.mem_univ _)] at hh
  have hs : ∑ j ∈ S, mass μ a j ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => mass_nonneg μ ha j)).trans hm
  have ha₁ : p*d*z ≤ d/12 := by
    calc
      _ ≤ 1 * d * (1/12) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp' hd) hz' hz (by positivity)
      _ = _ := by ring
  have ha₂ : K * (p*z^2/2) = d/24 := by
    unfold z d
    field_simp
    ring
  refine le_trans ?_ hh
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ p*z^2/2 by positivity)]

end Delete

section Winner

variable {n:ℕ} {μ:Laws n} {B:ℝ≥0}

def strictWin (i:Fin n) : Set (Fin n → ℝ≥0) :=
  {x | ∀ j, j ≠ i → x j < x i}

def below (i:Fin n) (y:ℝ≥0) : Set (Fin n → ℝ≥0) :=
  Set.pi (↑(Finset.univ.erase i) : Set (Fin n)) (fun _ => Set.Iio y)

def winProb (μ:Laws n) (i:Fin n) (y:ℝ≥0) : ℝ :=
  (jointLaw μ).real (below i y)

lemma winProb_prod (μ:Laws n) (i:Fin n) (y:ℝ≥0) :
    winProb μ i y =
      ∏ j ∈ Finset.univ.erase i, (μ j).toMeasure.real (Set.Iio y) := by
  simp only [winProb, measureReal_def, jointLaw, ProbabilityMeasure.toMeasure_pi, below,
    Measure.pi_pi_finset, ENNReal.toReal_prod]

lemma winProb_nn (μ:Laws n) (i:Fin n) (y:ℝ≥0) : 0 ≤ winProb μ i y :=
  measureReal_nonneg

lemma winProb_le (μ:Laws n) (i:Fin n) (y:ℝ≥0) : winProb μ i y ≤ 1 := by
  have := joint_prob μ
  exact measureReal_le_one

lemma below_meas (i:Fin n) (y:ℝ≥0) : MeasurableSet (below i y) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Iio)

lemma winProb_meas (μ:Laws n) (i:Fin n) : Measurable (winProb μ i) := by
  have := joint_prob μ
  apply Monotone.measurable
  intro x y hxy
  exact measureReal_mono (Set.pi_mono (fun _ _ => Set.Iio_subset_Iio hxy))

lemma strictWin_meas (i:Fin n) : MeasurableSet (strictWin i) := by
  simp only [strictWin, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

def resample (i:Fin n) (z:ℝ≥0 × (Fin n → ℝ≥0)) : Fin n → ℝ≥0 :=
  Function.update z.2 i z.1

lemma resample_meas (i:Fin n) : Measurable (resample i) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j=i
  · simp only [resample, h, Function.update_self]
    exact measurable_fst
  · simp only [resample, Function.update_of_ne h]
    exact (measurable_pi_apply _).comp measurable_snd

lemma resample_law (μ:Laws n) (i:Fin n) :
    jointLaw μ = ((μ i).toMeasure.prod (jointLaw μ)).map (resample i) := by
  have := joint_prob μ
  unfold jointLaw
  simp only [ProbabilityMeasure.toMeasure_pi]
  apply Measure.pi_eq
  intro s hs
  have he : resample i ⁻¹' (Set.pi Set.univ s) =
      s i ×ˢ Set.pi (↑(Finset.univ.erase i) : Set (Fin n)) s := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_prod, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, resample]
    constructor
    · intro h
      exact ⟨by simpa using h i,fun j hj => by simpa [Function.update_of_ne hj] using h j⟩
    · rintro ⟨h,h'⟩ j
      by_cases hj : j=i
      · subst j; simpa using h
      · simpa [Function.update_of_ne hj] using h' j hj
  rw [Measure.map_apply (resample_meas i) (MeasurableSet.pi (Set.to_countable _) (fun j _ => hs j)),
    he, Measure.prod_prod, Measure.pi_pi_finset]
  exact Finset.mul_prod_erase _ (fun j => (μ j).toMeasure (s j)) (Finset.mem_univ i)

lemma resample_strict (i:Fin n) (y:ℝ≥0) (x:Fin n → ℝ≥0) :
    resample i (y,x) ∈ strictWin i ↔ x ∈ below i y := by
  simp only [resample,strictWin,below,Set.mem_ofPred,Set.mem_pi,Finset.mem_coe,Finset.mem_erase,
    Finset.mem_univ,and_true,Function.update_self,Set.mem_Iio]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [Function.update_of_ne hj]

lemma winning_integral (μ:Laws n) (i:Fin n) {f:ℝ≥0 → ℝ}
    (hf:Measurable f) (hi:Integrable f (μ i).toMeasure) :
    (∫ x, (strictWin i).indicator (fun z => f (z i)) x ∂jointLaw μ) =
    ∫ y, winProb μ i y * f y ∂(μ i).toMeasure := by
  have := joint_prob μ
  let g := (strictWin i).indicator (fun z => f (z i))
  have hg : Integrable g (jointLaw μ) :=
    (((joint_eval μ i).integrable_comp hf.aestronglyMeasurable).mpr hi).indicator
      (strictWin_meas i)
  have he := resample_law μ i
  have hg' := hg
  rw [he] at hg'
  have hu := (integrable_map_measure hg'.aestronglyMeasurable
    (resample_meas i).aemeasurable).mp hg'
  change (∫ x, g x ∂jointLaw μ) = _
  conv_lhs => rw [he, integral_map (resample_meas i).aemeasurable hg'.aestronglyMeasurable,
    integral_prod (fun z => g (resample i z)) hu]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have heq : (fun x => g (resample i (y,x))) = (below i y).indicator (fun _ => f y) := by
    funext x
    by_cases h : x ∈ below i y
    · unfold g
      rw [Set.indicator_of_mem ((resample_strict i y x).mpr h),
        Set.indicator_of_mem h]
      simp [resample]
    · exact (Set.indicator_of_notMem (mt (resample_strict i y x).mp h) _).trans
        (Set.indicator_of_notMem h _).symm
  change (∫ x, g (resample i (y,x)) ∂jointLaw μ) = winProb μ i y * f y
  rw [heq, integral_indicator_const _ (below_meas i y), smul_eq_mul, winProb]

def thin (μ:Laws n) : Laws n :=
  fun i => mix (μ i) (atom 0) (3/4) (by norm_num) (by norm_num)

lemma thin_prob (μ:Laws n) (i:Fin n) {y:ℝ≥0} (hy:0 < y) :
    (thin μ i).toMeasure.real (Set.Iio y) = (μ i).toMeasure.real (Set.Iio y) / 4 + 3/4 := by
  have he : (thin μ i).toMeasure =
      ENNReal.ofReal (1-3/4) • (μ i).toMeasure +
      ENNReal.ofReal (3/4) • Measure.dirac (0:ℝ≥0) := rfl
  rw [measureReal_def, he, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), Measure.dirac_apply_of_mem
      (show (0:ℝ≥0) ∈ Set.Iio y from hy), ENNReal.toReal_one, measureReal_def]
  ring

lemma fourth_linear {p:ℝ} (hp:0 ≤ p) :
    Real.sqrt (Real.sqrt p) ≤ p/4 + 3/4 := by
  have h₁ : 2*Real.sqrt p ≤ p+1 := by
    nlinarith [sq_nonneg (Real.sqrt p-1), Real.sq_sqrt hp]
  have h₂ : 2*Real.sqrt (Real.sqrt p) ≤ Real.sqrt p + 1 := by
    nlinarith [sq_nonneg (Real.sqrt (Real.sqrt p)-1),
      Real.sq_sqrt (Real.sqrt_nonneg p)]
  linarith

lemma thinning_bound (μ:Laws n) (i:Fin n) {y:ℝ≥0} (hy:0 < y) :
    Real.sqrt (Real.sqrt (winProb μ i y)) ≤ winProb (thin μ) i y := by
  rw [winProb_prod, winProb_prod, Real.sqrt_prod _ (fun _ _ => measureReal_nonneg),
    Real.sqrt_prod _ (fun _ _ => Real.sqrt_nonneg _)]
  refine Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun j _ => ?_)
  rw [thin_prob μ j hy]
  exact fourth_linear measureReal_nonneg

def winPos (μ:Laws n) (i:Fin n) (y:ℝ≥0) : ℝ :=
  winProb μ i y * (Set.Ioi 0).indicator (fun _ => (1:ℝ)) y

lemma winPos_bounds (μ:Laws n) (i:Fin n) (y:ℝ≥0) :
    0 ≤ winPos μ i y ∧ winPos μ i y ≤ 1 := by
  by_cases hy : y ∈ Set.Ioi (0:ℝ≥0)
  · simpa only [winPos, Set.indicator_of_mem hy, mul_one] using
      And.intro (winProb_nn μ i y) (winProb_le μ i y)
  simp [winPos, hy]

lemma winPos_int (μ:Laws n) (i:Fin n) (p:ProbabilityMeasure ℝ≥0) :
    Integrable (winPos μ i) p.toMeasure := by
  have hm : Measurable (winPos μ i) :=
    (winProb_meas μ i).mul (measurable_const.indicator measurableSet_Ioi)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (winPos_bounds μ i y).1]
  exact (winPos_bounds μ i y).2

lemma winPos_sum (μ:Laws n) : (∑ i, ∫ y, winPos μ i y ∂(μ i).toMeasure) ≤ 1 := by
  have := joint_prob μ
  let f : ℝ≥0 → ℝ := (Set.Ioi 0).indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  let g := fun i : Fin n => (strictWin i).indicator (fun z => f (z i))
  have hi : ∀ i, Integrable f (μ i).toMeasure :=
    fun _ => (integrable_const _).indicator measurableSet_Ioi
  have hg : ∀ i ∈ Finset.univ, Integrable (g i) (jointLaw μ) := fun i _ =>
    (((joint_eval μ i).integrable_comp hf.aestronglyMeasurable).mpr (hi i)).indicator
      (strictWin_meas i)
  have he : ∀ i, (∫ y, winPos μ i y ∂(μ i).toMeasure) =
      ∫ x, g i x ∂jointLaw μ := fun i => (winning_integral μ i hf (hi i)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ hg]
  have hb : ∀ x, ∑ i, g i x ≤ 1 := by
    intro x
    by_cases hw : ∃ i, x ∈ strictWin i
    · obtain ⟨i,hi'⟩ := hw
      rw [Finset.sum_eq_single i]
      · unfold g
        rw [Set.indicator_of_mem hi']
        by_cases hx : x i ∈ Set.Ioi (0:ℝ≥0)
        · exact (Set.indicator_of_mem hx _).le
        · simp [f,hx]
      · intro j _ hj
        have hne : x ∉ strictWin j := fun hj' => (hi' j hj).not_ge (hj' i hj.symm).le
        exact Set.indicator_of_notMem hne _
      · simp
    · push Not at hw
      rw [Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hw i) _)]
      norm_num
  have hle := integral_mono (integrable_finsetSum _ hg) (integrable_const 1) hb
  simpa using hle

lemma thin_win_sum (μ:Laws n) :
    (∑ i, ∫ y, winPos (thin μ) i y ∂(μ i).toMeasure) ≤ 4 := by
  have h := winPos_sum (thin μ)
  have he : ∀ i, (∫ y, winPos (thin μ) i y ∂(thin μ i).toMeasure) =
      (1/4) * ∫ y, winPos (thin μ) i y ∂(μ i).toMeasure := by
    intro i
    rw [show (thin μ i).toMeasure =
      ENNReal.ofReal (1-3/4) • (μ i).toMeasure +
      ENNReal.ofReal (3/4) • Measure.dirac (0:ℝ≥0) from rfl,
      mix_integral (by norm_num) (by norm_num) (winPos_int _ _ _)
        (integrable_dirac (by finiteness)), integral_dirac]
    have hz : winPos (thin μ) i 0 = 0 := by simp [winPos]
    rw [hz]
    ring
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  linarith

end Winner

section EraseLaw

variable {n:ℕ} {μ:Laws n} {a:Fin n → ℝ} {B:ℝ≥0}
    {i:Fin n} {A:Set ℝ≥0}

def kill (i:Fin n) (A:Set ℝ≥0) (j:Fin n) (x:ℝ≥0) : ℝ≥0 :=
  if j = i then Aᶜ.indicator id x else x

lemma kill_ne (A:Set ℝ≥0) {j:Fin n} (hj:j ≠ i) (x:ℝ≥0) :
    kill i A j x = x := if_neg hj

lemma kill_eq (i:Fin n) {x:ℝ≥0} (hx:x ∈ A) :
    kill i A i x = 0 := by simp [kill,hx]

lemma kill_same (i:Fin n) {x:ℝ≥0} (hx:x ∉ A) :
    kill i A i x = x := by simp [kill,hx]

lemma kill_meas (i:Fin n) (hA:MeasurableSet A) (j:Fin n) :
    Measurable (kill i A j) := by
  unfold kill
  by_cases hj : j = i
  · simp only [hj,if_true]; exact measurable_id.indicator hA.compl
  · simp only [hj,if_false]; exact measurable_id

def killed (μ:Laws n) (i:Fin n) (hA:MeasurableSet A) : Laws n :=
  push μ (kill i A) (kill_meas i hA)

lemma killed_ne (μ:Laws n) (hA:MeasurableSet A) {j:Fin n} (hj:j ≠ i) :
    killed μ i hA j = μ j := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [killed,push,ProbabilityMeasure.toMeasure_map,show kill i A j = id from funext (kill_ne A hj),
    Measure.map_id]

lemma Supported.killed (h:Supported μ B) (i:Fin n) (hA:MeasurableSet A) :
    Supported (PSLimit.killed μ i hA) B := by
  refine push_supported _ (fun j => ?_)
  filter_upwards [h j] with x hx
  by_cases hji : j = i
  · subst j
    by_cases hmem : x ∈ A
    · rw [kill_eq i hmem]; exact bot_le
    · rwa [kill_same i hmem]
  · rwa [kill_ne _ hji]

lemma kill_change (h:Supported μ B) (a:Fin n → ℝ)
    (i:Fin n) (hA:MeasurableSet A) {y:ℝ} (hA':∀ x ∈ A, y ≤ (x:ℝ))
    (w u:ℝ) (hw:0 ≤ w) (hu:0 ≤ u) (hu':u ≤ 1) :
    (μ i).toMeasure.real A * (y-w) * u ≤
      Op μ a i w - Op (killed μ i hA) a i w := by
  rw [killed, push_op, Op, add_sub_add_right_eq_sub]
  have hi : Integrable (fun x => max (kill i A i x:ℝ) w) (μ i).toMeasure := by
    have hh := (h.killed i hA).moments.int_max i w
    rw [killed,push,ProbabilityMeasure.toMeasure_map] at hh
    exact (integrable_map_measure (by fun_prop) (kill_meas i hA i).aemeasurable).mp hh
  rw [← integral_sub (h.moments.int_max i w) hi, mul_assoc,
    ← smul_eq_mul, ← integral_indicator_const _ hA]
  refine integral_mono ((integrable_const _).indicator hA)
    ((h.moments.int_max i w).sub hi) (fun x => ?_)
  change A.indicator (fun _ => (y-w)*u) x ≤ max (x:ℝ) w - max (kill i A i x:ℝ) w
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, kill_eq i hx, NNReal.coe_zero, max_eq_right hw]
    have hh : y-w ≤ max (x:ℝ) w - w :=
      sub_le_sub_right ((hA' x hx).trans (le_max_left _ _)) _
    exact (mul_le_mul_of_nonneg_right hh hu).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr (le_max_right _ _)) hu')
  · rw [Set.indicator_of_notMem hx, kill_same i hx, sub_self]

lemma kill_max_bound (i:Fin n) (A:Set ℝ≥0) (x:Fin n → ℝ≥0) :
    maxValue x ≤ maxValue (fun j => kill i A j (x j)) +
      (strictWin i).indicator (fun z => A.indicator (fun y:ℝ≥0 => (y:ℝ)) (z i)) x := by
  let v := fun j => kill i A j (x j)
  have hc : 0 ≤ (strictWin i).indicator
      (fun z => A.indicator (fun y:ℝ≥0 => (y:ℝ)) (z i)) x :=
    Set.indicator_nonneg (fun _ _ => Set.indicator_nonneg
      (fun y _ => NNReal.coe_nonneg y) _) _
  have hb : ∀ j ≠ i, (x j:ℝ) ≤ maxValue v := by
    intro j hj
    simpa [v, kill_ne A hj] using maxValue_ge v j
  refine maxValue_le (add_nonneg (NNReal.coe_nonneg _) hc) (fun j => ?_)
  by_cases hj : j = i
  · subst j
    by_cases hx : x i ∈ A
    · by_cases hw : x ∈ strictWin i
      · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hx]
        exact le_add_of_nonneg_left (NNReal.coe_nonneg _)
      · unfold strictWin at hw
        simp only [Set.mem_ofPred,not_forall,not_lt] at hw
        obtain ⟨j,hji,hxj⟩ := hw
        exact le_add_of_le_of_nonneg ((NNReal.coe_le_coe.mpr hxj).trans (hb j hji)) hc
    · have hp : (x i:ℝ) ≤ maxValue v := by
        simpa [v, kill_same i hx] using maxValue_ge v i
      exact le_add_of_le_of_nonneg hp hc
  · exact le_add_of_le_of_nonneg (hb j hj) hc

lemma loss_bound (h:Supported μ B) (i:Fin n) (hA:MeasurableSet A) :
    prophet μ ≤ prophet (killed μ i hA) +
      ∫ y in A, winProb μ i y * (y:ℝ) ∂(μ i).toMeasure := by
  let f := A.indicator (fun x:ℝ≥0 => (x:ℝ))
  have hf : Measurable f := NNReal.continuous_coe.measurable.indicator hA
  have hi : Integrable f (μ i).toMeasure := (h.moments i).indicator hA
  have he : (∫ y in A, winProb μ i y * (y:ℝ) ∂(μ i).toMeasure) =
      ∫ x, (strictWin i).indicator (fun z => f (z i)) x ∂jointLaw μ := by
    rw [winning_integral μ i hf hi, ← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ A <;> simp [f,hy]
  have hh := int_max_push _ (h.killed i hA).integrable
  have hg : Integrable ((strictWin i).indicator (fun z => f (z i))) (jointLaw μ) :=
    (((joint_eval μ i).integrable_comp hf.aestronglyMeasurable).mpr hi).indicator
      (strictWin_meas i)
  rw [he,killed,prophet_push,← integral_add hh hg]
  exact integral_mono h.integrable (hh.add hg) (kill_max_bound i A)

end EraseLaw

section Moment

variable {n:ℕ+} {μ:Laws n.val} {a:Fin n.val → ℝ} {K:ℝ}

lemma pointwise_test (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hD:cost μ a = 1) (hV:pay μ a = worstRatio n) (hR:worstRatio n ≤ 3/4)
    (hK:1 ≤ K) (hm:∑ j, mass μ a j ≤ K)
    (i:Fin n.val) {y:ℝ} (hy:0 < y) (hy':y ≤ 1) (A:Set ℝ≥0)
    (hA:MeasurableSet A) (hA':∀ x ∈ A, y ≤ (x:ℝ)) :
    (μ i).toMeasure.real A * y^2 ≤
      96*K * ∫ x in A, winProb μ i x * (x:ℝ) ∂(μ i).toMeasure := by
  let p := (μ i).toMeasure.real A
  let d := p*y^2/(12*K)
  let r := worstRatio n
  let ν := killed μ i hA
  let I := ∫ x in A, winProb μ i x * (x:ℝ) ∂(μ i).toMeasure
  have hp : 0 ≤ p := measureReal_nonneg
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 ≤ d := by unfold d; positivity
  have hν := h.killed i hA
  have hgain := deletion_bound h.moments hν.moments ha
    (fun j hj => (killed_ne μ hA hj).symm) hp measureReal_le_one hy hy' hK hm
    (kill_change h a i hA hA')
  change -(d/8) ≤ pay μ a - game (Op ν a) d Finset.univ at hgain
  have hlow : r * cost (shift ν d) a ≤ pay (shift ν d) a :=
    (hν.shifted hd).lower ha
  rw [pay, shift_game hν ha hd] at hlow
  have hoff : 1-I-d ≤ cost (shift ν d) a := by
    have h₁ : prophet μ ≤ prophet ν + I := loss_bound h i hA
    have h₂ : prophet ν ≤ prophet (shift ν d) + d := hν.shift_prophet hd
    unfold cost at hD ⊢
    linarith
  have hnn : 0 ≤ r := worstRatio_greatest n ratio_nonneg
  have hi : 0 ≤ I := integral_nonneg fun x =>
    mul_nonneg (winProb_nn μ i x) (NNReal.coe_nonneg x)
  have hr' : r ≤ 3/4 := hR
  change pay μ a = r at hV
  have hb : d/8 ≤ I := by
    linarith only [hgain, hlow, hV, mul_le_mul_of_nonneg_left hoff hnn,
      mul_le_mul_of_nonneg_right hr' hd, mul_le_mul_of_nonneg_right hr' hi, hi]
  have he : 96*K * (d/8) = p*y^2 := by unfold d; field_simp; ring
  exact he.ge.trans (mul_le_mul_of_nonneg_left hb (by positivity))

lemma pointwise_ae_lower (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hD:cost μ a = 1) (hV:pay μ a = worstRatio n) (hR:worstRatio n ≤ 3/4)
    (hK:1 ≤ K) (hm:∑ j, mass μ a j ≤ K)
    (i:Fin n.val) {y:ℝ} (hy:0 < y) (hy':y ≤ 1) :
    ∀ᵐ (x:ℝ≥0) ∂(μ i).toMeasure, y ≤ (x:ℝ) → y^2 ≤ 96*K * (winProb μ i x * (x:ℝ)) := by
  let U := {x:ℝ≥0 | y ≤ (x:ℝ)}
  have hU : MeasurableSet U := measurableSet_le measurable_const NNReal.continuous_coe.measurable
  have hi : Integrable (fun x:ℝ≥0 => winProb μ i x * (x:ℝ)) (μ i).toMeasure := by
    refine Integrable.of_bound ((winProb_meas μ i).mul
      NNReal.continuous_coe.measurable).aestronglyMeasurable 1 ?_
    filter_upwards [h i] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (winProb_nn μ i x) (NNReal.coe_nonneg x))]
    exact (mul_le_of_le_one_left (NNReal.coe_nonneg _) (winProb_le μ i x)).trans
      (by exact_mod_cast hx)
  apply (ae_restrict_iff' (μ := (μ i).toMeasure) (p := fun x =>
    y^2 ≤ 96*K * (winProb μ i x * (x:ℝ))) hU).mp
  refine ae_le_of_forall_setIntegral_le (integrable_const (y^2))
    ((hi.const_mul (96*K)).restrict) ?_
  intro A hA _
  rw [Measure.restrict_restrict hA, setIntegral_const, smul_eq_mul, integral_const_mul]
  exact pointwise_test h ha hD hV hR hK hm i hy hy' _ (hA.inter hU) (fun x hx => hx.2)

lemma pointwise_mark (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hD:cost μ a = 1) (hV:pay μ a = worstRatio n) (hR:worstRatio n ≤ 3/4)
    (hK:1 ≤ K) (hm:∑ j, mass μ a j ≤ K) (i:Fin n.val) :
    ∀ᵐ (x:ℝ≥0) ∂(μ i).toMeasure, (x:ℝ) ≤ 96*K * winProb μ i x := by
  have hq : ∀ᵐ (x:ℝ≥0) ∂(μ i).toMeasure, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) ≤ 1 →
      (q:ℝ) ≤ x → (q:ℝ)^2 ≤ 96*K * (winProb μ i x * (x:ℝ)) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < (q:ℝ) ∧ (q:ℝ) ≤ 1
    · exact (pointwise_ae_lower h ha hD hV hR hK hm i hq.1 hq.2).mono fun _ hh _ _ => hh
    · exact Eventually.of_forall fun _ h₁ h₂ => False.elim (hq ⟨h₁,h₂⟩)
  filter_upwards [h i,hq] with x hx hh
  have hx' : (x:ℝ) ≤ 1 := by exact_mod_cast hx
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hp := winProb_nn μ i x
  by_contra! hbad
  have hx0 : 0 < (x:ℝ) := lt_of_le_of_lt (by positivity) hbad
  let y := 96*K * (winProb μ i x * (x:ℝ))
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y < (x:ℝ)^2 := by
    unfold y; nlinarith only [mul_lt_mul_of_pos_right hbad hx0]
  have hroot := (Real.sqrt_lt' hx0).mpr hy'
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hroot
  have h₃ := (Real.sqrt_nonneg _).trans_lt h₁
  exact (not_le_of_gt ((Real.sqrt_lt' h₃).mp h₁)) (hh q h₃ (h₂.le.trans hx') h₂.le)

lemma qmoment_int (h:Supported μ 1) (i:Fin n.val) :
    Integrable (fun x:ℝ≥0 => Real.sqrt (Real.sqrt (x:ℝ))) (μ i).toMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [h i] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one, Real.sqrt_le_one]
  exact_mod_cast hx

lemma mass_le_weight (h:Supported μ 1) (a:Fin n.val → ℝ) (i:Fin n.val) :
    mass μ a i ≤ wt μ a i := by
  rw [mass,wt,add_comm]
  apply add_le_add_right
  refine integral_mono_ae (h.moments i) (qmoment_int h i) ?_
  filter_upwards [h i] with x hx
  have he : (x:ℝ) ≤ 1 := by exact_mod_cast hx
  exact (Real.le_sqrt_self_iff.mpr he).trans
    (Real.le_sqrt_self_iff.mpr (Real.sqrt_le_one.mpr he))

lemma mark_moment_bound (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hD:cost μ a = 1) (hV:pay μ a = worstRatio n) (hR:worstRatio n ≤ 3/4)
    (hK:1 ≤ K) (hm:∑ j, mass μ a j ≤ K) (i:Fin n.val) :
    wt μ a i ≤ a i + Real.sqrt (Real.sqrt (96*K)) *
      ∫ x, winPos (thin μ) i x ∂(μ i).toMeasure := by
  rw [wt,← integral_const_mul]
  apply add_le_add_right
  refine integral_mono_ae (qmoment_int h i)
    ((winPos_int _ _ _).const_mul _) ?_
  filter_upwards [pointwise_mark h ha hD hV hR hK hm i] with x hx
  change Real.sqrt (Real.sqrt (x:ℝ)) ≤
    Real.sqrt (Real.sqrt (96*K))*winPos (thin μ) i x
  rcases (show 0 ≤ x from bot_le).eq_or_lt with he|he
  · rw [← he,NNReal.coe_zero, Real.sqrt_zero,Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (winPos_bounds _ _ _).1
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)).trans ?_
  rw [Real.sqrt_mul (show 0 ≤ 96*K by positivity), Real.sqrt_mul (Real.sqrt_nonneg _),
    winPos, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ≥0) from he), mul_one]
  exact mul_le_mul_of_nonneg_left (thinning_bound μ i he) (Real.sqrt_nonneg _)

lemma weight_arith (S:ℝ) (hs:S ≤ 1 + Real.sqrt (Real.sqrt (96*(1+S))) * 4) :
    S ≤ 100 := by
  by_contra! h
  have hp : 0 < S := by linarith
  have hs' : S/8 ≤ Real.sqrt (Real.sqrt (96*(1+S))) := by linarith
  have hq := pow_le_pow_left₀ (by positivity) hs' 2
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at hq
  have hr := pow_le_pow_left₀ (by positivity) hq 2
  rw [Real.sq_sqrt (by positivity)] at hr
  have ht := pow_le_pow_left₀ (by norm_num) h.le 3
  linarith only [mul_le_mul_of_nonneg_right ht hp.le, hr, h]

lemma total_weight (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hD:cost μ a = 1) (hV:pay μ a = worstRatio n) (hR:worstRatio n ≤ 3/4) :
    ∑ i, wt μ a i ≤ 100 := by
  let S := ∑ i, wt μ a i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    add_nonneg (ha i) (integral_nonneg (fun _ => Real.sqrt_nonneg _))
  have hk : 1 ≤ 1 + S := le_add_of_nonneg_right hS
  have hm : ∑ i, mass μ a i ≤ 1+S :=
    (Finset.sum_le_sum fun i _ => mass_le_weight h a i).trans
      (le_add_of_nonneg_left zero_le_one)
  have hc : ∑ i, a i ≤ 1 := by
    unfold cost at hD
    linarith [prophet_nonneg μ]
  refine weight_arith S ?_
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mark_moment_bound h ha hD hV hR hk hm i)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add hc (mul_le_mul_of_nonneg_left (thin_win_sum μ) (Real.sqrt_nonneg _))

/-- The compactified optimizer and uniform quarter-moment estimate. -/
lemma optimizer (n:ℕ+) :
    ∃ (μ:Laws n.val) (a:Fin n.val → ℝ), Supported μ 1 ∧ (∀ i, 0 ≤ a i) ∧
      1/4 ≤ ∑ i, a i ∧ cost μ a = 1 ∧ (∑ i, wt μ a i) ≤ 100 ∧ pay μ a ≤ worstRatio n := by
  by_cases hn : 2 ≤ n.val
  · obtain ⟨μ,a,h,ha,hA,hD,hV,hR⟩ := optimizer_large n hn
    exact ⟨μ,a,h,ha,hA,hD,total_weight h ha hD hV hR,hV.le⟩
  have he : n = 1 := PNat.eq (by change n.val = 1; have := n.pos; omega)
  subst n
  exact scalar_one

end Moment

section Flow

/-- Affine shifts and upper envelopes of marks have slope in the unit interval. -/
structure UnitSlope (f:ℝ → ℝ) : Prop where
  mono : Monotone f
  lip : ∀ {s t:ℝ}, s ≤ t → f t ≤ f s + (t-s)

lemma UnitSlope.cont {f:ℝ → ℝ} (h:UnitSlope f) : Continuous f := by
  apply (LipschitzWith.continuous (K := 1))
  apply LipschitzWith.of_le_add_mul
  intro t s
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total t s with h'|h'
  · exact le_add_of_le_of_nonneg (h.mono h') (abs_nonneg _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    exact h.lip h'

lemma UnitSlope.comp {f g:ℝ → ℝ} (hf:UnitSlope f) (hg:UnitSlope g) :
    UnitSlope (f ∘ g) := by
  refine ⟨hf.mono.comp hg.mono, fun {s t} h => ?_⟩
  exact (hf.lip (hg.mono h)).trans
    (add_le_add_right (sub_le_iff_le_add'.mpr (hg.lip h)) _)

lemma Moments.slope_op {n:ℕ} {μ:Laws n} (h:Moments μ)
    (a:Fin n → ℝ) (i:Fin n) : UnitSlope (Op μ a i) :=
  ⟨h.mono a i, fun {_ _} hs => h.op_lip a i hs⟩

/-- Average with the unnormalized density for the first of k+1 labels. -/
def av (k:ℕ) (f:ℝ → ℝ) (t:ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u^k * f (u*t)

lemma av_const (k:ℕ) (b t:ℝ) :
    av k (fun _ => b) t = b / (k+1:ℝ) := by
  simp only [av, intervalIntegral.integral_mul_const, integral_pow, one_pow, zero_pow
    (Nat.succ_ne_zero _), sub_zero]
  ring

lemma av_zero (k:ℕ) (f:ℝ → ℝ) :
    av k f 0 = f 0 / (k+1:ℝ) := by
  simpa only [av, mul_zero] using av_const k (f 0) 0

lemma av_mono {f g:ℝ → ℝ} (k:ℕ) {s t:ℝ} (hf:Continuous f)
    (hg:Continuous g) (h:∀ u ∈ Set.Icc (0:ℝ) 1, f (u*s) ≤ g (u*t)) :
    av k f s ≤ av k g t := by
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  exact fun u hu => mul_le_mul_of_nonneg_left (h u hu) (pow_nonneg hu.1 _)

lemma UnitSlope.av_lip {f:ℝ → ℝ} (hf:UnitSlope f)
    (k:ℕ) {s t:ℝ} (hst:s ≤ t) :
    av k f t ≤ av k f s + (t-s)/(k+1+1:ℝ) := by
  have hc := hf.cont
  calc
    _ ≤ ∫ u in (0:ℝ)..1, u^k * f (u*s) + u^(k+1)*(t-s) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro u hu
      have hh := hf.lip (mul_le_mul_of_nonneg_left hst hu.1)
      refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hu.1 _)).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
        integral_pow]
      simp only [av, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.cast_succ]
      ring

lemma av_convex {f:ℝ → ℝ} (k:ℕ) (hf:Continuous f)
    (hcv:ConvexOn ℝ Set.univ f) : ConvexOn ℝ Set.univ (av k f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul, av]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  have hh := hcv.2 (Set.mem_univ (u*x)) (Set.mem_univ (u*y)) ha hb he
  simp only [smul_eq_mul] at hh
  rw [show u*(a*x+b*y) = a*(u*x)+b*(u*y) by ring]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hu.1 k)).trans_eq (by ring)

variable {ι:Type} [DecidableEq ι] {F:ι → ℝ → ℝ} {S:Finset ι}

def flowStep (F:ι → ℝ → ℝ) (v:Finset ι → ℝ → ℝ)
    (S:Finset ι) (t:ℝ) : ℝ :=
  t/(S.card+1:ℝ) + ∑ j ∈ S, av (S.card-1) (F j ∘ v (S.erase j)) t

def flow (F:ι → ℝ → ℝ) (S:Finset ι) : ℝ → ℝ :=
  (flowStep F)^[S.card] (fun _ => id) S

@[simp] theorem flow_empty (F:ι → ℝ → ℝ) (t:ℝ) : flow F ∅ t = t := by
  simp [flow]

lemma flow_eq (F:ι → ℝ → ℝ) (S:Finset ι) (t:ℝ) :
    flow F S t = t/(S.card+1:ℝ) +
    ∑ j ∈ S, av (S.card-1) (F j ∘ flow F (S.erase j)) t := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let k := S.card - 1
  have he : S.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr h)).symm
  unfold flow
  conv_lhs => rw [he, Function.iterate_succ_apply', flowStep]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.card_erase_of_mem hj]

lemma flow_zero (F:ι → ℝ → ℝ) (S:Finset ι) : flow F S 0 = game F 0 S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · simp [he]
    rw [flow_eq, zero_div, zero_add, game_eq _ _ he, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcard : ((S.card-1 : ℕ):ℝ)+1 = S.card := by
      rw [Nat.cast_sub (Finset.card_pos.mpr he), Nat.cast_one, sub_add_cancel]
    rw [av_zero, Function.comp_apply, ih _ (Finset.erase_ssubset hj), hcard]

lemma flow_slope (h:∀ j, UnitSlope (F j)) (S:Finset ι) :
    UnitSlope (flow F S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hrel : ∀ j ∈ S, UnitSlope (F j ∘ flow F (S.erase j)) :=
      fun j hj => (h j).comp (ih _ (Finset.erase_ssubset hj))
    constructor
    · intro s t hst
      rw [flow_eq F S s,flow_eq F S t]
      refine add_le_add (div_le_div_of_nonneg_right hst (by positivity))
        (Finset.sum_le_sum fun j hj => ?_)
      exact av_mono _ (hrel j hj).cont (hrel j hj).cont fun u hu =>
        (hrel j hj).mono (mul_le_mul_of_nonneg_left hst hu.1)
    intro s t hst
    rcases S.eq_empty_or_nonempty with hS|hS
    · simp [hS]
    have hcard : ((S.card-1 : ℕ):ℝ)+1 = S.card := by
      rw [Nat.cast_sub (Finset.card_pos.mpr hS), Nat.cast_one, sub_add_cancel]
    rw [flow_eq F S s,flow_eq F S t]
    have hb := Finset.sum_le_sum (s := S) fun j hj =>
      (hrel j hj).av_lip (S.card-1) hst
    rw [hcard, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb
    refine (add_le_add_right hb _).trans_eq ?_
    have hp : (S.card:ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma Moments.convex_op {n:ℕ} {μ:Laws n} (h:Moments μ)
    (a:Fin n → ℝ) (i:Fin n) : ConvexOn ℝ Set.univ (Op μ a i) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ b c hb hc hsum
  simp only [smul_eq_mul, Op]
  have hpt : ∀ z : ℝ≥0, max (z:ℝ) (b*x+c*y) ≤ b*max (z:ℝ) x+c*max (z:ℝ) y := by
    intro z
    apply max_le
    · calc
        (z:ℝ) = b*z+c*z := by rw [← add_mul, hsum, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)
  have he := integral_mono (h.int_max i (b*x+c*y))
    (((h.int_max i x).const_mul b).add ((h.int_max i y).const_mul c)) hpt
  rw [integral_add' ((h.int_max i x).const_mul b) ((h.int_max i y).const_mul c),
    integral_const_mul, integral_const_mul] at he
  linarith only [he, congrArg (fun t => t*a i) hsum]

lemma flow_convex (h:∀ j, UnitSlope (F j)) (hc:∀ j, ConvexOn ℝ Set.univ (F j))
    (S:Finset ι) : ConvexOn ℝ Set.univ (flow F S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb he
    simp only [smul_eq_mul]
    rw [flow_eq F S x, flow_eq F S y, flow_eq F S (a*x + b*y),
      mul_add, mul_add b, add_add_add_comm (a*_) (a*_) (b*_), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun j hj => ?_)
    have hcv : ConvexOn ℝ Set.univ (F j ∘ flow F (S.erase j)) := by
      refine ⟨convex_univ, ?_⟩
      intro u hu v hv c d hc' hd hed
      exact ((h j).mono ((ih _ (Finset.erase_ssubset hj)).2 hu hv hc' hd hed)).trans
        ((hc j).2 (Set.mem_univ _) (Set.mem_univ _) hc' hd hed)
    exact (av_convex _ ((h j).cont.comp (flow_slope h _).cont) hcv).2 hx hy ha hb he

lemma av_eq_int (k:ℕ) (f:ℝ → ℝ) {t:ℝ} (ht:0 < t) :
    av k f t = (∫ x in (0:ℝ)..t, x^k * f x) / t^(k+1) := by
  have he := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun x => x^k * f x) ht.ne'
  simp only [zero_mul, one_mul, smul_eq_mul, mul_pow] at he
  rw [show (∫ x in (0:ℝ)..1, x^k * t^k * f (x*t)) =
      t^k * av k f t by
    rw [av, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring] at he
  rw [eq_div_iff (by positivity), pow_succ]
  calc
    _ = t * (t^k * av k f t) := by ring
    _ = _ := by rw [he, mul_inv_cancel_left₀ ht.ne']

lemma av_deriv {f:ℝ → ℝ} (k:ℕ) (hf:Continuous f) {t:ℝ} (ht:0 < t) :
    HasDerivAt (av k f) ((f t - (k+1:ℝ) * av k f t)/t) t := by
  have hc : Continuous (fun x => x^k * f x) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0:ℝ) t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hq := hd.div ((hasDerivAt_id' t).pow (k+1)) (by simp [ht.ne'])
  refine HasDerivAt.congr_of_eventuallyEq (f := fun u =>
    (∫ x in (0:ℝ)..u, x^k * f x) / u^(k+1)) ?_ ?_
  · convert hq using 1
    all_goals try rfl
    simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
    rw [av_eq_int k f ht, pow_succ]
    field_simp
  filter_upwards [lt_mem_nhds ht] with s hs
  exact av_eq_int k f hs

lemma flow_deriv (h:∀ j, UnitSlope (F j)) (S:Finset ι) {t:ℝ} (ht:0 < t) :
    HasDerivAt (flow F S)
      (1 + ((∑ j ∈ S, F j (flow F (S.erase j) t)) - S.card * flow F S t) / t) t := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · simpa [hS, show flow F ∅ = fun x => x from funext (flow_empty F)] using hasDerivAt_id' t
  have hcard : ((S.card-1 : ℕ):ℝ)+1 = S.card := by
    rw [Nat.cast_sub (Finset.card_pos.mpr hS), Nat.cast_one, sub_add_cancel]
  have hs := HasDerivAt.fun_sum (u := S) fun j _ =>
    av_deriv (S.card-1) ((h j).cont.comp (flow_slope h (S.erase j)).cont) ht
  have hd := ((hasDerivAt_id' t).div_const (S.card+1:ℝ)).add hs
  convert hd using 1
  all_goals try rfl
  · exact funext (flow_eq F S)
  simp only [Function.comp_apply, hcard, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [flow_eq F S t]
  field_simp
  ring

lemma UnitSlope.deriv_le {f:ℝ → ℝ} (hf:UnitSlope f) {t v:ℝ}
    (hd:HasDerivAt f v t) : v ≤ 1 := by
  have hm : Monotone (fun u => u - f u) := fun _ _ hst => by
    dsimp
    linarith only [hf.lip hst]
  have hh := hm.deriv_nonneg (x := t)
  rw [((hasDerivAt_id' t).fun_sub hd).deriv] at hh
  exact sub_nonneg.mp hh

end Flow

section Insert

lemma increments_mono {f:ℝ → ℝ} (hf:ConvexOn ℝ Set.univ f)
    {x y d:ℝ} (h:x ≤ y) (hd:0 ≤ d) :
    f (x+d) - f x ≤ f (y+d) - f y := by
  rcases hd.eq_or_lt with he|he
  · simp [← he]
  have hl := hf.secant_mono (Set.mem_univ x) (Set.mem_univ (x+d))
    (Set.mem_univ (y+d)) (by linarith) (by linarith) (by linarith)
  have hr := hf.secant_mono (Set.mem_univ (y+d)) (Set.mem_univ x)
    (Set.mem_univ y) (by linarith) (by linarith) h
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (f y - _) _] at hr
  simp only [neg_sub] at hr
  have hh := hl.trans hr
  rw [add_sub_cancel_left, add_sub_cancel_left] at hh
  exact (div_le_div_iff_of_pos_right he).mp hh

lemma increments_le {f:ℝ → ℝ} (hu:UnitSlope f) (hf:ConvexOn ℝ Set.univ f)
    {x y X Y d:ℝ} (h:x ≤ y) (hx:x ≤ X) (hd:0 ≤ d)
    (hxy:X-x ≤ Y-y + d) : f X - f x ≤ f Y - f y + d := by
  have hh := increments_mono hf h (sub_nonneg.mpr hx)
  rw [add_sub_cancel] at hh
  have ha := hu.mono (show y+(X-x) ≤ Y+d by linarith only [hxy])
  have hb := hu.lip (show Y ≤ Y+d by exact le_add_of_nonneg_right hd)
  linarith only [hh, ha, hb]

lemma av_add_const (k:ℕ) {f:ℝ → ℝ} (hf:Continuous f) (b t:ℝ) :
    av k (fun x => f x + b) t = av k f t + b / (k+1:ℝ) := by
  rw [← av_const k b t]
  simp only [av, mul_add]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]

lemma av_diff_le {f g F G:ℝ → ℝ} (k:ℕ) {s t b:ℝ}
    (hf:Continuous f) (hg:Continuous g) (hF:Continuous F) (hG:Continuous G)
    (h:∀ u ∈ Set.Icc (0:ℝ) 1, F (u*s) - f (u*s) ≤ G (u*t) - g (u*t) + b) :
    av k F s - av k f s ≤ av k G t - av k g t + b / (k+1:ℝ) := by
  have hh := av_mono (f := fun x => F x - f x) (g := fun x => G x - g x + b) k
    (by fun_prop) (by fun_prop) h
  rw [av_add_const _ (show Continuous (fun x => G x - g x) by fun_prop)] at hh
  simp only [av, mul_sub] at hh
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)] at hh
  exact hh

lemma av_sum {ι:Type} {S:Finset ι} (k:ℕ) {f:ι → ℝ → ℝ} (hf:∀ i, Continuous (f i)) (t:ℝ) :
    av k (fun x => ∑ i ∈ S, f i x) t = ∑ i ∈ S, av k (f i) t := by
  simp only [av, Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum fun i _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)

variable {ι:Type} [DecidableEq ι] {F:ι → ℝ → ℝ} {S:Finset ι} {i:ι}

lemma flow_insert (F:ι → ℝ → ℝ) (hi:i ∉ S) (t:ℝ) :
    flow F (insert i S) t = t/((S.card:ℝ)+1+1) +
      (av S.card (F i ∘ flow F S) t +
      ∑ j ∈ S, av S.card (F j ∘ flow F (insert i (S.erase j))) t) := by
  rw [flow_eq, Finset.card_insert_of_notMem hi, Nat.cast_succ, Nat.add_sub_cancel,
    Finset.sum_insert hi, Finset.erase_insert hi]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by
    rw [Finset.erase_insert_of_ne (show i ≠ j from fun he => hi (he ▸ hj))]

lemma av_add (k:ℕ) {f g:ℝ → ℝ} (hf:Continuous f) (hg:Continuous g) (t:ℝ) :
    av k (fun x => f x + g x) t = av k f t + av k g t := by
  simp only [av, mul_add]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]


lemma av_id (k:ℕ) (t:ℝ) : av k id t = t/((k:ℝ)+1+1) := by
  rw [← Nat.cast_succ, ← av_const (k+1) t t]
  unfold av
  exact intervalIntegral.integral_congr fun x _ => by rw [id_eq, pow_succ, mul_assoc]

lemma av_by_deriv (k:ℕ) {g f:ℝ → ℝ} (hg:Continuous g) (hf:Continuous f)
    (hd:∀ x : ℝ, 0 < x → HasDerivAt g ((f x - (k+1:ℝ) * g x) / x) x)
    {t:ℝ} (ht:0 < t) : g t = av k f t := by
  have he : ∀ x ∈ Set.Ioo 0 t, HasDerivAt (fun y => y^(k+1)*g y) (x^k*f x) x := by
    intro x hx
    have hu := hx.1
    convert (((hasDerivAt_id' x).pow (k+1)).mul (hd x hu)) using 1
    all_goals try rfl
    simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
    rw [pow_succ]
    field_simp
    ring
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun x => x^k * f x) ht.le (by fun_prop) he
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [av_eq_int _ _ ht, ha, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero,
    mul_div_cancel_left₀ _ (by positivity)]

lemma flow_dummy (h:∀ j, UnitSlope (F j)) (S:Finset ι) {t:ℝ} (ht:0 ≤ t) :
    flow F S t = t/((S.card:ℝ)+1+1) + (av S.card (flow F S) t +
      ∑ j ∈ S, av S.card (F j ∘ flow F (S.erase j)) t) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simp only [zero_div, zero_add, av_zero, Function.comp_apply, flow_zero,
      ← Finset.sum_div, ← add_div, ← game_mul]
    field_simp
    ring
  let f := fun j => F j ∘ flow F (S.erase j)
  have hc : ∀ j, Continuous (f j) :=
    fun j => (h j).cont.comp (flow_slope h _).cont
  have hc' := (flow_slope h S).cont
  have hsum : Continuous (fun x => ∑ j ∈ S, f j x) := by fun_prop
  rw [← av_id, ← av_sum S.card hc, ← av_add _ hc' hsum,
    ← av_add _ continuous_id (g := fun x => flow F S x + ∑ j ∈ S, f j x) (hc'.add hsum)]
  refine av_by_deriv _ hc' (by fun_prop) ?_ he
  intro x hx
  convert flow_deriv h S hx using 1
  simp only [id_eq, f, Function.comp_apply]
  field_simp
  ring

lemma flow_insert_sub (h:∀ j, UnitSlope (F j)) (hi:i ∉ S) {t:ℝ} (ht:0 ≤ t) :
    flow F (insert i S) t - flow F S t =
    (av S.card (F i ∘ flow F S) t - av S.card (flow F S) t) +
    ∑ j ∈ S, (av S.card (F j ∘ flow F (insert i (S.erase j))) t -
      av S.card (F j ∘ flow F (S.erase j)) t) := by
  conv_lhs => rw [flow_insert F hi t]; rhs; rw [flow_dummy h S ht]
  rw [Finset.sum_sub_distrib]
  ring

lemma flow_insert_le (h:∀ j, UnitSlope (F j)) (he:∀ j x, x ≤ F j x)
    (hi:i ∉ S) {t:ℝ} (ht:0 ≤ t) :
    flow F S t ≤ flow F (insert i S) t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [← sub_nonneg, flow_insert_sub h hi ht]
    refine add_nonneg (sub_nonneg.mpr (av_mono _ (flow_slope h _).cont
      ((h i).cont.comp (flow_slope h _).cont) fun _ _ => he i _)) ?_
    refine Finset.sum_nonneg fun j hj => sub_nonneg.mpr ?_
    refine av_mono _ ((h j).cont.comp (flow_slope h _).cont)
      ((h j).cont.comp (flow_slope h _).cont) fun u hu => (h j).mono ?_
    exact ih _ (Finset.erase_ssubset hj) (Finset.notMem_mono (Finset.erase_subset _ _) hi)
      (mul_nonneg hu.1 ht)

lemma flow_lower (h:∀ j, UnitSlope (F j)) (he:∀ j x, x ≤ F j x)
    (S:Finset ι) {t:ℝ} (ht:0 ≤ t) : t ≤ flow F S t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => exact ih.trans (flow_insert_le h he hi ht)

lemma av_sub_le {g f:ℝ → ℝ} (k:ℕ) {t b:ℝ}
    (hf:Continuous f) (hg:Continuous g)
    (h:∀ u ∈ Set.Icc (0:ℝ) 1, f (u*t) ≤ g (u*t) + b) :
    av k f t - av k g t ≤ b / (k+1:ℝ) := by
  apply sub_le_iff_le_add'.mpr
  rw [← av_add_const _ hg]
  exact av_mono _ hf (by fun_prop) h

lemma flow_insert_upper (h:∀ j, UnitSlope (F j)) (he:∀ j x, x ≤ F j x)
    (hi:i ∉ S) {t b:ℝ} (ht:0 ≤ t)
    (hb:∀ x : ℝ, 0 ≤ x → F i x ≤ x + b) :
    flow F (insert i S) t - flow F S t ≤ b := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [flow_insert_sub h hi ht]
    have hc := (flow_slope h S).cont
    have hh := av_sub_le S.card ((h i).cont.comp hc) hc (t := t) (b := b) fun u hu =>
      hb _ ((mul_nonneg hu.1 ht).trans (flow_lower h he _ (mul_nonneg hu.1 ht)))
    refine (add_le_add hh (Finset.sum_le_sum (g := fun _ => b/(S.card+1:ℝ)) ?_)).trans_eq ?_
    · intro j hj
      refine av_sub_le _ ((h j).cont.comp (flow_slope h _).cont)
        ((h j).cont.comp (flow_slope h _).cont) fun u hu => ?_
      have hn := Finset.notMem_mono (Finset.erase_subset j S) hi
      have hu' := mul_nonneg hu.1 ht
      exact ((h j).lip (flow_insert_le h he hn hu')).trans
        (add_le_add_right (ih _ (Finset.erase_ssubset hj) hn hu') _)
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring

/-- A bound for the decrease of the excess of a label, uniform over
the possible remaining fractions of time. -/
def Drop (f:ℝ → ℝ) (s t d:ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ x y, u*s ≤ x → x ≤ y → y ≤ x+u*(t-s) →
    f x - x ≤ f y - y + d

lemma Drop.scale {f:ℝ → ℝ} {s t d u:ℝ} (h:Drop f s t d)
    (hu:u ∈ Set.Icc (0:ℝ) 1) : Drop f (u*s) (u*t) d := by
  intro v hv x y hx hy hh
  rw [← mul_assoc] at hx
  rw [← mul_sub, ← mul_assoc] at hh
  exact h (v*u) ⟨mul_nonneg hv.1 hu.1, mul_le_one₀ hv.2 hu.1 hu.2⟩ x y hx hy hh

lemma flow_drop (h:∀ j, UnitSlope (F j)) (he:∀ j x, x ≤ F j x)
    (hc:∀ j, ConvexOn ℝ Set.univ (F j)) (hi:i ∉ S)
    {s t d:ℝ} (hs:0 ≤ s) (hst:s ≤ t) (hd:0 ≤ d)
    (hb:Drop (F i) s t d) :
    flow F (insert i S) s - flow F S s ≤ flow F (insert i S) t - flow F S t + d := by
  induction S using Finset.strongInductionOn generalizing s t with
  | _ S ih =>
    rw [flow_insert_sub h hi hs, flow_insert_sub h hi (hs.trans hst)]
    have hl := flow_slope h S
    have H := av_diff_le S.card hl.cont hl.cont ((h i).cont.comp hl.cont)
      ((h i).cont.comp hl.cont) (s := s) (t := t) (b := d) fun u hu =>
      hb u hu _ _ (flow_lower h he _ (mul_nonneg hu.1 hs))
        (hl.mono (mul_le_mul_of_nonneg_left hst hu.1))
        (by rw [mul_sub]; exact hl.lip (mul_le_mul_of_nonneg_left hst hu.1))
    have hj : ∀ j ∈ S, av S.card (F j ∘ flow F (insert i (S.erase j))) s -
        av S.card (F j ∘ flow F (S.erase j)) s ≤
        (av S.card (F j ∘ flow F (insert i (S.erase j))) t -
        av S.card (F j ∘ flow F (S.erase j)) t) + d / (S.card+1:ℝ) := by
      intro j hj
      have hn := Finset.notMem_mono (Finset.erase_subset j S) hi
      apply av_diff_le
      all_goals try exact (h j).cont.comp (flow_slope h _).cont
      intro u hu
      have hu' := mul_nonneg hu.1 hs
      have hu'' := mul_le_mul_of_nonneg_left hst hu.1
      exact increments_le (h j) (hc j) ((flow_slope h _).mono hu'')
        (flow_insert_le h he hn hu') hd (ih _ (Finset.erase_ssubset hj) hn hu' hu'' (hb.scale hu))
    have hb' := Finset.sum_le_sum hj
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb'
    refine (add_le_add H hb').trans_eq ?_
    have hsum : d / (S.card+1:ℝ) + S.card * (d / (S.card+1:ℝ)) = d := by
      field_simp
      ring
    linarith only [hsum]

lemma flow_has_deriv (h:∀ j, UnitSlope (F j)) (S:Finset ι) {s:ℝ} (hs:0 < s) :
    HasDerivAt (flow F S) (deriv (flow F S) s) s :=
  (flow_deriv h S hs).differentiableAt.hasDerivAt

lemma slope_drop (h:∀ j, UnitSlope (F j)) (he:∀ j x, x ≤ F j x)
    (hc:∀ j, ConvexOn ℝ Set.univ (F j)) (hi:i ∉ S)
    {s b:ℝ} (hs:0 < s) (hb:0 ≤ b)
    (hdrop:∀ v, 0 < v → Drop (F i) s (s+v) (b*v)) :
    deriv (flow F S) s - deriv (flow F (insert i S)) s ≤ b := by
  have hh := (flow_has_deriv h S hs).fun_sub (flow_has_deriv h (insert i S) hs)
  apply le_of_tendsto hh.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with v hv
  change 0 < v at hv
  rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hv]
  have hel := flow_drop h he hc hi hs.le (le_add_of_nonneg_right hv.le)
    (mul_nonneg hb hv.le) (hdrop v hv)
  linarith only [hel]

end Insert

section Mark

/-- Analytic bounds for one offer with a budget for its quarter moment. -/
structure Mark (f:ℝ → ℝ) (r:ℝ) : Prop where
  slope : UnitSlope f
  cv : ConvexOn ℝ Set.univ f
  ext : ∀ x, x ≤ f x
  upper : ∀ x, 0 ≤ x → f x ≤ x + r
  tail : ∀ {x y:ℝ}, 0 ≤ x → x ≤ y →
    Real.sqrt (Real.sqrt x) * ((f x - x) - (f y - y)) ≤ r * (y-x)

lemma Mark.nn {f:ℝ → ℝ} {r:ℝ} (h:Mark f r) : 0 ≤ r := by
  simpa only [zero_add] using (h.ext 0).trans (h.upper 0 le_rfl)

lemma Mark.drop {f:ℝ → ℝ} {r:ℝ} (h:Mark f r)
    {s:ℝ} (hs:0 < s) (hs':s ≤ 1) {v:ℝ} (hv:0 < v) :
    Drop f s (s+v) (r / Real.sqrt s * v) := by
  intro u hu x y hx hy hh
  rw [add_sub_cancel_left] at hh
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hs)]
  rcases hu.1.eq_or_lt with he|he
  · have hy' : y = x := le_antisymm (by simpa [← he] using hh) hy
    rw [hy',sub_self,zero_mul]
    exact mul_nonneg h.nn hv.le
  have hx' : 0 ≤ x := (mul_nonneg he.le hs.le).trans hx
  have hd : 0 ≤ (f x - x) - (f y - y) := by linarith only [h.slope.lip hy]
  have he' : u * Real.sqrt s ≤ Real.sqrt (Real.sqrt x) := calc
    _ ≤ Real.sqrt u * Real.sqrt s := mul_le_mul_of_nonneg_right
      (Real.le_sqrt_self_iff.mpr hu.2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (u*s) := (Real.sqrt_mul he.le s).symm
    _ ≤ Real.sqrt (Real.sqrt (u*s)) := Real.le_sqrt_self_iff.mpr
      (Real.sqrt_le_one.mpr (mul_le_one₀ hu.2 hs.le hs'))
    _ ≤ _ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)
  apply le_of_mul_le_mul_left _ he
  rw [← mul_assoc, mul_comm u (_ - _), mul_assoc]
  refine (mul_le_mul_of_nonneg_left he' hd).trans ?_
  rw [mul_comm]
  exact (h.tail hx' hy).trans ((mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hh)
    h.nn).trans_eq (by ring))

variable {n:ℕ} {μ:Laws n} {a:Fin n → ℝ}

lemma Supported.quarter_int (h:Supported μ 1) (i:Fin n) :
    Integrable (fun x:ℝ≥0 => Real.sqrt (Real.sqrt (x:ℝ))) (μ i).toMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [h i] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one, Real.sqrt_le_one]
  exact_mod_cast hx

lemma Supported.mass_le_wt (h:Supported μ 1) (a:Fin n → ℝ) (i:Fin n) :
    mass μ a i ≤ wt μ a i := by
  rw [mass,wt,add_comm]
  apply add_le_add_right
  refine integral_mono_ae (h.moments i) (h.quarter_int i) ?_
  filter_upwards [h i] with x hx
  have he : (x:ℝ) ≤ 1 := by exact_mod_cast hx
  exact (Real.le_sqrt_self_iff.mpr he).trans
    (Real.le_sqrt_self_iff.mpr (Real.sqrt_le_one.mpr he))

lemma Supported.mark (h:Supported μ 1) (ha:∀ i, 0 ≤ a i) (i:Fin n) :
    Mark (Op μ a i) (wt μ a i) := by
  have hm := h.moments
  refine ⟨hm.slope_op a i, hm.convex_op a i, hm.extensive ha i,
    fun x hx => (hm.op_upper _ i x hx).trans (add_le_add_right (h.mass_le_wt a i) _), ?_⟩
  intro x y _ hxy
  have hp : ∀ z : ℝ≥0,
      Real.sqrt (Real.sqrt x) * ((max (z:ℝ) x - x) - (max (z:ℝ) y - y)) ≤
      Real.sqrt (Real.sqrt (z:ℝ)) * (y-x) := by
    intro z
    rcases le_total (z:ℝ) x with he|he
    · rw [max_eq_right he, max_eq_right (he.trans hxy), sub_self, sub_self, sub_self,
        mul_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hxy)
    refine (mul_le_mul_of_nonneg_left (show (max (z:ℝ) x - x) - (max (z:ℝ) y - y) ≤ y-x
      by linarith only [max_le_max (le_refl (z:ℝ)) hxy]) (Real.sqrt_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he))
      (sub_nonneg.mpr hxy)
  have hh := integral_mono ((((hm.int_max i x).sub (integrable_const x)).sub
    ((hm.int_max i y).sub (integrable_const y))).const_mul (Real.sqrt (Real.sqrt x)))
    ((h.quarter_int i).mul_const (y-x)) hp
  rw [integral_const_mul, integral_mul_const, integral_sub'
      ((hm.int_max i x).sub (integrable_const x)) ((hm.int_max i y).sub (integrable_const y)),
      integral_sub' (hm.int_max i x) (integrable_const x),
      integral_sub' (hm.int_max i y) (integrable_const y)] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  rw [Op, Op, wt, add_mul]
  linarith only [hh, mul_nonneg (ha i) (sub_nonneg.mpr hxy)]

variable {ι:Type} [DecidableEq ι] {F:ι → ℝ → ℝ} {r:ι → ℝ}
  {S:Finset ι} {i:ι}

lemma flow_deriv_erase (h:∀ j, Mark (F j) (r j)) (hi:i ∈ S)
    {t:ℝ} (ht:0 < t) (ht':t ≤ 1) :
    deriv (flow F (S.erase i)) t - deriv (flow F S) t ≤ r i / Real.sqrt t := by
  have hh := slope_drop (fun j => (h j).slope) (fun j => (h j).ext) (fun j => (h j).cv)
    (Finset.notMem_erase i S) ht
    (div_nonneg (h i).nn (Real.sqrt_nonneg _)) (fun _ hv => (h i).drop ht ht' hv)
  rwa [Finset.insert_erase hi] at hh

lemma flow_ode (h:∀ j, UnitSlope (F j)) (S:Finset ι)
    {t:ℝ} (ht:0 < t) :
    ∑ j ∈ S, F j (flow F (S.erase j) t) =
       S.card * flow F S t + t*(deriv (flow F S) t - 1) := by
  rw [(flow_deriv h _ ht).deriv, add_sub_cancel_left, mul_div_cancel₀ _ ht.ne']
  ring

lemma flow_sum_erase (h:∀ j, Mark (F j) (r j)) (S:Finset ι)
    {t:ℝ} (ht:0 < t) (ht':t ≤ 1) :
    (∑ j ∈ S, deriv (flow F (S.erase j)) t) ≤
      S.card * deriv (flow F S) t + (∑ j ∈ S, r j) / Real.sqrt t := by
  have he := Finset.sum_le_sum (s := S) fun _ hj => flow_deriv_erase h hj ht ht'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at he
  exact sub_le_iff_le_add'.mp he

end Mark

section Round

variable {ι:Type} [DecidableEq ι] {F G:ι → ℝ → ℝ}

lemma flow_order (h:∀ i, UnitSlope (F i)) (g:∀ i, UnitSlope (G i))
    (he:∀ i x, F i x ≤ G i x) (S:Finset ι) (t:ℝ) :
    flow F S t ≤ flow G S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [flow_eq,flow_eq G]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
    exact av_mono _ ((h j).cont.comp (flow_slope h _).cont)
      ((g j).cont.comp (flow_slope g _).cont) fun u _ =>
        (he j _).trans ((g j).mono (ih _ (Finset.erase_ssubset hj) (u*t)))

lemma round_down {ε:ℝ} (hε:0 < ε) :
    ∃ (f:ℝ≥0 → ℝ≥0) (X:Finset ℝ≥0), Measurable f ∧ (∀ x, f x ≤ x) ∧
      (∀ x : ℝ≥0, (x:ℝ) ≤ (f x:ℝ) + ε) ∧ (∀ x, x ≤ 1 → f x ∈ X) ∧ (∀ x ∈ X, x ≤ 1) := by
  let k := fun x : ℝ≥0 => ⌊(x:ℝ) / ε⌋₊
  let g := fun m : ℕ => ((m:ℝ)*ε).toNNReal
  let X := (Finset.Iic (k 1)).image g
  have he : ∀ m, (g m:ℝ) = (m:ℝ)*ε :=
    fun m => Real.coe_toNNReal _ (by positivity)
  have hl : ∀ x, g (k x) ≤ x := by
    intro x
    apply NNReal.coe_le_coe.mp
    rw [he]
    exact (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg _) hε.le))
  refine ⟨g ∘ k, X, ?_, hl, ?_, ?_, ?_⟩
  · have hm : Measurable k := (NNReal.continuous_coe.measurable.div_const ε).nat_floor
    exact (measurable_of_countable g).comp hm
  · intro x
    rw [Function.comp_apply,he]
    have hp := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one ((x:ℝ)/ε))
    dsimp [k]
    linarith
  · intro x hx
    refine Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr ?_)
    exact Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hx) hε.le)
  intro x hx
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
  refine le_trans ?_ (hl 1)
  apply NNReal.coe_le_coe.mp
  rw [he, he]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Iic.mp hm)) hε.le

variable {n:ℕ} {μ ν:Laws n} {a:Fin n → ℝ}

lemma Supported.push_bounds (h:Supported μ 1) (g:Supported ν 1)
    {f:Fin n → ℝ≥0 → ℝ≥0} (hf:∀ i, Measurable (f i)) (he:ν = push μ f hf)
    (hl:∀ i x, f i x ≤ x) {ε:ℝ} (hε:0 < ε)
    (hu:∀ i (x:ℝ≥0), (x:ℝ) ≤ (f i x:ℝ) + ε) :
    prophet ν ≤ prophet μ ∧ prophet μ ≤ prophet ν + ε := by
  subst ν
  have := joint_prob μ
  have hint := int_max_push hf g.integrable
  rw [prophet_push hf,prophet]
  constructor
  · refine integral_mono hint h.integrable fun x => ?_
    exact maxValue_le (NNReal.coe_nonneg _) fun i =>
      (NNReal.coe_le_coe.mpr (hl i _)).trans (maxValue_ge x i)
  have hh := integral_mono h.integrable (hint.add (integrable_const ε)) (fun x =>
    maxValue_le (add_nonneg (NNReal.coe_nonneg _) hε.le) (fun i =>
      (hu i _).trans (add_le_add_left (maxValue_ge (fun j => f j (x j)) i) ε)))
  rw [integral_add' hint (integrable_const ε)] at hh
  simpa using hh

lemma round_laws (h:Supported μ 1) (a:Fin n → ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ (X:Finset ℝ≥0) (ν:Laws n), (∀ x ∈ X, x ≤ 1) ∧
       (∀ i, ∀ᵐ x ∂(ν i).toMeasure, x ∈ X) ∧ Supported ν 1 ∧
       (∀ i, wt ν a i ≤ wt μ a i) ∧ (∀ t, flow (Op ν a) Finset.univ t ≤
         flow (Op μ a) Finset.univ t) ∧ prophet ν ≤ prophet μ ∧ prophet μ ≤ prophet ν + ε := by
  obtain ⟨f,X,hf,hl,hu,hX,hx⟩ := round_down hε
  let g := fun _ : Fin n => f
  have hm : ∀ i, Measurable (g i) := fun _ => hf
  let ν := push μ g hm
  have hs : Supported ν 1 := push_supported hm fun i => by
    filter_upwards [h i] with x hx
    exact (hl _).trans hx
  refine ⟨X,ν,hx,?_,hs,?_,?_,h.push_bounds hs hm rfl (fun _ => hl) hε (fun _ => hu)⟩
  · intro i
    rw [show (ν i).toMeasure = (μ i).toMeasure.map f by
      exact ProbabilityMeasure.toMeasure_map _ _, ae_map_iff hf.aemeasurable
      (show MeasurableSet {x:ℝ≥0 | x ∈ X} from X.measurableSet)]
    filter_upwards [h i] with x hxi
    exact hX x hxi
  · intro i
    unfold wt ν
    rw [push_int hm i (fun x:ℝ≥0 => Real.sqrt (Real.sqrt (x:ℝ))) (by fun_prop)]
    apply add_le_add_right
    have hh := h.quarter_int i
    have hb : ∀ x : ℝ≥0, Real.sqrt (Real.sqrt (g i x:ℝ)) ≤ Real.sqrt (Real.sqrt (x:ℝ)) :=
      fun x => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hl x)))
    refine integral_mono (hh.mono ?_ ?_) hh hb
    · exact (Real.continuous_sqrt.measurable.comp (Real.continuous_sqrt.measurable.comp
        (NNReal.continuous_coe.measurable.comp (hm i)))).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hb x
  intro t
  apply flow_order (hs.moments.slope_op _) (h.moments.slope_op _)
  intro i y
  unfold ν
  rw [push_op hm,Op]
  apply add_le_add_left
  have hgn : Integrable (fun x => (g i x:ℝ)) (μ i).toMeasure := by
    refine (h.moments i).mono (NNReal.continuous_coe.measurable.comp (hm i)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (NNReal.coe_nonneg _)] using NNReal.coe_le_coe.mpr (hl x)
  exact integral_mono (hgn.sup (integrable_const y)) (h.moments.int_max i y)
    fun x => max_le_max (NNReal.coe_le_coe.mpr (hl x)) le_rfl

end Round

section Pure

variable {ι:Type} [DecidableEq ι] {F:ι → ℝ → ℝ} {S T:Finset ι}
    {r:ι → ℝ}

lemma flow_tangent (h:∀ j, UnitSlope (F j)) (he:∀ j, ConvexOn ℝ Set.univ (F j))
    (S:Finset ι) {x y:ℝ} (hxy:x ≤ y) :
    flow F S x + (y-x) * deriv (flow F S) x ≤ flow F S y := by
  by_cases hd : DifferentiableAt ℝ (flow F S) x
  · rcases hxy.eq_or_lt with heq|hl
    · simp [heq]
    have hb := (flow_convex h he S).deriv_le_slope (Set.mem_univ _)
      (Set.mem_univ _) hl hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hl)] at hb
    linarith only [hb]
  rw [deriv_zero_of_not_differentiableAt hd, mul_zero, add_zero]
  exact (flow_slope h S).mono hxy

lemma flow_tangent_back (h:∀ j, UnitSlope (F j)) (he:∀ j, ConvexOn ℝ Set.univ (F j))
    (S:Finset ι) {x y:ℝ} (hxy:x ≤ y) (hy:0 < y) :
    flow F S y - (y-x) * deriv (flow F S) y ≤ flow F S x := by
  rcases hxy.eq_or_lt with heq|hl
  · simp [heq]
  have hb := (flow_convex h he S).slope_le_deriv (Set.mem_univ _)
    (Set.mem_univ _) hl (flow_has_deriv h _ hy).differentiableAt
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hl)] at hb
  linarith only [hb]

lemma game_union (F:ι → ℝ → ℝ) (hd:Disjoint S T) :
    ((S.card:ℝ) + T.card) * game F 0 (S∪T) =
      (∑ j ∈ S, F j (game F 0 (S.erase j ∪ T))) +
      ∑ i ∈ T, F i (game F 0 (S ∪ T.erase i)) := by
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hd, game_mul, Finset.sum_union hd]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
        (Finset.disjoint_left.mp hd hj)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
      (Finset.disjoint_right.mp hd hi)]

/-- Budget per unit of weight when k copies remain. -/
def fee (h k:ℝ) : ℝ := 2 * Real.sqrt (k*h) / (k+1)

lemma fee_nn (h:ℝ) {k:ℝ} (hk:0 ≤ k) : 0 ≤ fee h k := by
  unfold fee
  positivity

lemma fee_step {h k:ℝ} (hh:0 < h) (hk:1 ≤ k) :
    h / Real.sqrt (k*h) + k * fee h (k-1) ≤ (k+1) * fee h k := by
  have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hp := mul_pos hk' hh
  have hp' := mul_nonneg (sub_nonneg.mpr hk) hh.le
  rw [fee,fee,sub_add_cancel,mul_div_cancel₀ _ hk'.ne',
    mul_div_cancel₀ _ (show (k+1) ≠ 0 by positivity), ← le_sub_iff_add_le,
    div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  nlinarith only [Real.sq_sqrt hp.le,Real.sq_sqrt hp',
    sq_nonneg (Real.sqrt (k*h) - Real.sqrt ((k-1)*h))]

def envelope (F:ι → ℝ → ℝ) (r:ι → ℝ) (h k:ℝ) (S:Finset ι) : ℝ :=
  flow F S (k*h) + h * deriv (flow F S) (k*h) + fee h k * ∑ j ∈ S, r j

lemma flow_le_envelope (H:∀ j, Mark (F j) (r j)) {h k:ℝ} (hh:0 ≤ h)
    (hk:0 ≤ k) (S:Finset ι) : flow F S (k*h) ≤ envelope F r h k S :=
  le_trans (le_add_of_nonneg_right (mul_nonneg hh
    (flow_slope (fun j => (H j).slope) S).mono.deriv_nonneg))
    (le_add_of_nonneg_right (mul_nonneg (fee_nn _ hk)
      (Finset.sum_nonneg fun j _ => (H j).nn)))

lemma envelope_labels (H:∀ j, Mark (F j) (r j)) {h k:ℝ} (hh:0 < h)
    (hk:0 < k) (ht:k*h ≤ 1) (S:Finset ι) :
    (∑ j ∈ S, F j (envelope F r h k (S.erase j))) ≤
      S.card * envelope F r h k S + k*h*(deriv (flow F S) (k*h) - 1) +
        (h / Real.sqrt (k*h) - fee h k) * ∑ j ∈ S, r j := by
  have hp := mul_pos hk hh
  have hs : ∀ j ∈ S, F j (envelope F r h k (S.erase j)) ≤
      F j (flow F (S.erase j) (k*h)) + h * deriv (flow F (S.erase j)) (k*h) +
        fee h k * ((∑ i ∈ S, r i) - r j) := by
    intro j hj
    refine ((H j).slope.lip (flow_le_envelope H hh.le hk.le _)).trans_eq ?_
    rw [envelope, Finset.sum_erase_eq_sub hj]
    ring
  have hl := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, flow_ode (fun j => (H j).slope) S hp,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hl
  have hu := mul_le_mul_of_nonneg_left (flow_sum_erase H S hp ht) hh.le
  refine hl.trans ((add_le_add_left (add_le_add_right hu _) _).trans_eq ?_)
  rw [envelope]
  ring

lemma envelope_step (H:∀ j, Mark (F j) (r j)) {h k:ℝ} (hh:0 < h)
    (hk:1 ≤ k) (ht:k*h ≤ 1) (S:Finset ι) :
    (∑ j ∈ S, F j (envelope F r h k (S.erase j))) +
      k * (envelope F r h (k-1) S + h) ≤
      ((S.card:ℝ) + k) * envelope F r h k S := by
  have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have he := flow_tangent (fun j => (H j).slope) (fun j => (H j).cv) S
    (show (k-1)*h ≤ k*h by nlinarith)
  rw [show k*h-(k-1)*h = h by ring] at he
  have hsum : 0 ≤ ∑ j ∈ S, r j := Finset.sum_nonneg fun j _ => (H j).nn
  have hf := mul_le_mul_of_nonneg_right (fee_step hh hk) hsum
  refine (add_le_add_left (envelope_labels H hh hk' ht S) _).trans ?_
  unfold envelope
  linarith only [hf, mul_le_mul_of_nonneg_left he hk'.le]

lemma game_le_envelope (H:∀ j, Mark (F j) (r j))
    (hd:Disjoint S T) {h:ℝ} (hh:0 < h) (ht:T.card * h ≤ 1)
    (hp:∀ i ∈ T, ∀ x : ℝ, 0 ≤ x → F i x = x + h) :
    game F 0 (S ∪ T) ≤ envelope F r h T.card S := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T iT =>
    induction S using Finset.strongInductionOn with
    | _ S iS =>
      rcases T.eq_empty_or_nonempty with hT|hT
      · simpa [hT, flow_zero] using flow_le_envelope H hh.le (le_refl 0) S
      have hk : (1:ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr hT
      have hT' : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card + (T.card:ℝ) by positivity)
      rw [game_union _ hd]
      refine le_trans (add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_)
        (envelope_step H hh hk ht S)
      · exact (H j).slope.mono (iS (S.erase j) (Finset.erase_ssubset hj)
          (Disjoint.mono_left (Finset.erase_subset _ _) hd))
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hp i hi _ (game_ge_terminal (fun j => (H j).slope.mono) (fun j => (H j).ext) _ _)]
      have hn := Finset.erase_subset i T
      have hh' : (T.erase i).card * h ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hn)) hh.le).trans ht
      have hl := iT (T.erase i) (Finset.erase_ssubset hi) (Disjoint.mono_right hn hd)
        hh' (fun j hj => hp j (hn hj))
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr hT), Nat.cast_one] at hl
      exact add_le_add_left hl _

/-- At most (c + 2 M sqrt(c))/L loss with L equal scalar labels of total c. -/
lemma discretize (H:∀ j, Mark (F j) (r j))
    (hd:Disjoint S T) {c:ℝ} (hc:0 < c) (hc':c ≤ 1) (hT:T.Nonempty)
    (hp:∀ i ∈ T, ∀ x : ℝ, 0 ≤ x → F i x = x + c/T.card) :
    game F 0 (S ∪ T) ≤ flow F S c +
      (c + 2 * Real.sqrt c * ∑ j ∈ S, r j) / T.card := by
  have hk : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  have hm := mul_div_cancel₀ c hk.ne'
  refine (game_le_envelope H hd (div_pos hc hk) (hm.le.trans hc') hp).trans ?_
  rw [envelope, fee, hm]
  have hs : ∀ j, UnitSlope (F j) := fun j => (H j).slope
  have hl := (flow_slope hs S).deriv_le (flow_has_deriv hs S hc)
  have he := mul_le_mul_of_nonneg_left hl (div_pos hc hk).le
  have hsum : 0 ≤ ∑ j ∈ S, r j := Finset.sum_nonneg fun j _ => (H j).nn
  have hfee := div_le_div_of_nonneg_left (show 0 ≤ 2 * Real.sqrt c by positivity)
    hk (show (T.card : ℝ) ≤ T.card + 1 by linarith)
  refine (add_le_add (add_le_add_right he _) (mul_le_mul_of_nonneg_right hfee hsum)).trans_eq ?_
  ring

end Pure

section Reserve

/-- Comparison at a regular singular point. No sign hypothesis at zero is needed. -/
lemma ode_sign (k:ℕ) {f:ℝ → ℝ} (hc:Continuous f)
    (hd:∀ t : ℝ, 0 < t → ∃ d : ℝ, HasDerivAt f d t ∧
      0 ≤ t * d + ((k:ℝ)+1) * f t) {s:ℝ} (hs:0 ≤ s) : 0 ≤ f s := by
  let g := fun t => t^(k+1) * f t
  have hh : ∀ t ∈ interior (Set.Ici (0:ℝ)), DifferentiableAt ℝ g t ∧ 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    change 0 < t at ht
    obtain ⟨d,hder,hpos⟩ := hd t ht
    have hg : HasDerivAt g (t^k * (t*d + (k+1:ℝ)*f t)) t := by
      convert (((hasDerivAt_id' t).pow (k+1)).mul hder) using 1
      all_goals try rfl
      simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
      rw [pow_succ]
      ring
    exact ⟨hg.differentiableAt, hg.deriv.symm ▸ mul_nonneg (pow_nonneg ht.le _) hpos⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (show ContinuousOn g _ by unfold g; fun_prop)
    (fun x hx => (hh x hx).1.differentiableWithinAt) fun x hx => (hh x hx).2
  have hp : ∀ t : ℝ, 0 < t → 0 ≤ f t := by
    intro t ht
    have he := hm (Set.mem_Ici.mpr le_rfl) ht.le ht.le
    simp only [g, zero_pow (Nat.succ_ne_zero _), zero_mul] at he
    exact nonneg_of_mul_nonneg_right he (pow_pos ht _)
  rcases hs.eq_or_lt with he|he
  · subst s
    exact ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0))
      (eventually_mem_nhdsWithin.mono hp)
  exact hp _ he

variable {ι:Type} [DecidableEq ι] {F G:ι → ℝ → ℝ} {S:Finset ι} {i:ι}

lemma flow_congr (hf:∀ j ∈ S, F j = G j) : flow F S = flow G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    funext t
    rw [flow_eq,flow_eq G]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf j hj, ih _ (Finset.erase_ssubset hj) (fun k hk =>
      hf k (Finset.mem_of_mem_erase hk))]

lemma flow_ode_insert (h:∀ j, UnitSlope (F j)) (hi:i ∉ S)
    {t:ℝ} (ht:0 < t) :
    F i (flow F S t) + ∑ j ∈ S, F j (flow F (insert i (S.erase j)) t) =
       ((S.card:ℝ)+1) * flow F (insert i S) t +
       t*(deriv (flow F (insert i S)) t - 1) := by
  have hh := flow_ode h (insert i S) ht
  rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, Finset.sum_insert hi,
    Finset.erase_insert hi] at hh
  rw [← hh]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Finset.erase_insert_of_ne (show i ≠ j from fun he => hi (he ▸ hj))]

lemma flow_shift_deriv (h:∀ j, UnitSlope (F j)) (S:Finset ι) {t a:ℝ}
    (ht:0 < t) (ha:0 ≤ a) :
    HasDerivAt (fun x => flow F S (x+a)) (deriv (flow F S) (t+a)) t := by
  simpa only [mul_one] using!
    (flow_has_deriv h S (add_pos_of_pos_of_nonneg ht ha)).comp t
      ((hasDerivAt_id' t).add_const a)

/-- The extra scalar paid at a label is worth at least the extra flow
in the game without that label. -/
lemma reward_diff (h:∀ j, UnitSlope (F j)) (hg:∀ j, UnitSlope (G j))
    (he:∀ j x, x ≤ F j x) (hc:∀ j, ConvexOn ℝ Set.univ (F j)) (hi:i ∉ S)
    (hs:∀ j ∈ S, G j = F j) {a:ℝ} (ha:0 ≤ a)
    (hr:∀ x, G i x = F i x + a) {s:ℝ} (hu:0 ≤ s) :
    flow F S (s+a) - flow F S s ≤ flow G (insert i S) s - flow F (insert i S) s := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    rw [← sub_nonneg]
    have hfc := fun T => (flow_slope h T).cont
    have hgc := fun T => (flow_slope hg T).cont
    refine ode_sign S.card (f := fun t => (flow G (insert i S) t - flow F (insert i S) t)
      - (flow F S (t+a) - flow F S t)) (by fun_prop) ?_ hu
    intro t ht
    refine ⟨_, ((flow_has_deriv hg (insert i S) ht).fun_sub
      (flow_has_deriv h _ ht)).fun_sub
      ((flow_shift_deriv h S ht ha).fun_sub (flow_has_deriv h _ ht)), ?_⟩
    have ht' := add_pos_of_pos_of_nonneg ht ha
    have ha' := le_add_of_nonneg_right (a := t) ha
    have hill := flow_tangent_back h hc S ha' ht'
    rw [add_sub_cancel_left] at hill
    have hv := flow_ode_insert hg hi ht
    rw [flow_congr hs, hr] at hv
    have hj : ∀ j ∈ S,
        F j (flow F (S.erase j) (t+a)) - F j (flow F (S.erase j) t) ≤
        G j (flow G (insert i (S.erase j)) t) - F j (flow F (insert i (S.erase j)) t) := by
      intro j hj
      have hn := Finset.notMem_mono (Finset.erase_subset j S) hi
      have hp := ih _ (Finset.erase_ssubset hj) hn (fun k hk =>
        hs k (Finset.mem_of_mem_erase hk)) ht.le
      rw [hs j hj]
      conv_rhs => rw [← add_zero (_ - F j _)]
      refine increments_le (h j) (hc j) (flow_insert_le h he hn ht.le)
        ((flow_slope h _).mono ha') le_rfl ?_
      rwa [add_zero]
    have hs' := Finset.sum_le_sum hj
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, flow_ode h S ht',
      flow_ode h S ht] at hs'
    linarith only [hill, hv, hs',flow_ode_insert h hi ht]

lemma reward_flow (h:∀ j, UnitSlope (F j)) (hg:∀ j, UnitSlope (G j))
    (he:∀ j x, x ≤ F j x) (hc:∀ j, ConvexOn ℝ Set.univ (F j)) (hi:i ∉ S)
    (hs:∀ j ∈ S, G j = F j) {a:ℝ} (ha:0 ≤ a)
    (hr:∀ x, G i x = F i x + a) {s:ℝ} (hu:0 ≤ s) :
    flow F (insert i S) (s+a) ≤ flow G (insert i S) s := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    rw [← sub_nonneg]
    have hfc := fun T => (flow_slope h T).cont
    have hgc := fun T => (flow_slope hg T).cont
    refine ode_sign (S.card+1) (f := fun t => flow G (insert i S) t - flow F (insert i S) (t+a))
      (by fun_prop) ?_ hu
    intro t ht
    refine ⟨_, (flow_has_deriv hg (insert i S) ht).fun_sub
      (flow_shift_deriv h _ ht ha), ?_⟩
    have ht' := add_pos_of_pos_of_nonneg ht ha
    have ha' := le_add_of_nonneg_right (a := t) ha
    have hill := flow_tangent_back h hc (insert i S) ha' ht'
    rw [add_sub_cancel_left] at hill
    have hv := flow_ode_insert hg hi ht
    rw [flow_congr hs, hr] at hv
    have hj : ∀ j ∈ S, F j (flow F (insert i (S.erase j)) (t+a)) ≤
        G j (flow G (insert i (S.erase j)) t) := by
      intro j hj
      rw [hs j hj]
      exact (h j).mono (ih _ (Finset.erase_ssubset hj)
        (Finset.notMem_mono (Finset.erase_subset _ _) hi)
        (fun k hk => hs k (Finset.mem_of_mem_erase hk)) ht.le)
    rw [Nat.cast_succ]
    linarith only [hill, hv, Finset.sum_le_sum hj, flow_ode_insert h hi ht',
      reward_diff h hg he hc hi hs ha hr ht.le, (h i).lip ((flow_slope h S).mono ha')]

def raiseOp (F:ι → ℝ → ℝ) (a:ι → ℝ) (T:Finset ι) (i:ι) (x:ℝ) :=
  F i x + if i ∈ T then a i else 0

lemma raise_slope (h:∀ j, UnitSlope (F j))
    (a:ι → ℝ) (T:Finset ι) (i:ι) : UnitSlope (raiseOp F a T i) := by
  constructor
  · exact fun _ _ hxy => add_le_add_left ((h i).mono hxy) _
  intro x y hxy
  unfold raiseOp
  linarith only [(h i).lip hxy]

lemma raise_ext (he:∀ j x, x ≤ F j x) {a:ι → ℝ} (ha:∀ i, 0 ≤ a i)
    (T:Finset ι) (i:ι) (x:ℝ) : x ≤ raiseOp F a T i x :=
  le_add_of_le_of_nonneg (he i x) (by split_ifs; exact ha i; exact le_rfl)

lemma raise_cv (hc:∀ j, ConvexOn ℝ Set.univ (F j))
    (a:ι → ℝ) (T:Finset ι) (i:ι) : ConvexOn ℝ Set.univ (raiseOp F a T i) :=
  (hc i).add (convexOn_const _ convex_univ)

lemma reserve_flow (h:∀ j, UnitSlope (F j)) (he:∀ j x, x ≤ F j x)
    (hc:∀ j, ConvexOn ℝ Set.univ (F j)) {T:Finset ι} (hT:T ⊆ S)
    {a:ι → ℝ} (ha:∀ i, 0 ≤ a i) {s:ℝ} (hu:0 ≤ s) :
    flow F S (s + ∑ i ∈ T, a i) ≤ flow (raiseOp F a T) S s := by
  induction T using Finset.induction_on generalizing s with
  | empty =>
    rw [Finset.sum_empty, add_zero, show raiseOp F a ∅ = F by ext; simp [raiseOp]]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc]
    have hm := Finset.insert_subset_iff.mp hT
    refine le_trans (ih hm.2 (add_nonneg hu (ha i))) ?_
    have hj : ∀ j ∈ S.erase i, raiseOp F a (insert i T) j = raiseOp F a T j := by
      intro j hj
      ext
      simp [raiseOp, (Finset.mem_erase.mp hj).1]
    have hd := reward_flow (raise_slope h a T) (raise_slope h a (insert i T))
      (raise_ext he ha T) (raise_cv hc a T) (Finset.notMem_erase i S) hj (ha i)
      (fun x => by simp [raiseOp, hi]) hu
    rwa [Finset.insert_erase hm.1] at hd

lemma reserve_pay {n:ℕ} {μ:Laws n} {a b:Fin n → ℝ} (hm:Moments μ)
    (hb:∀ i, 0 ≤ b i) (ha:∀ i, b i ≤ a i) :
    flow (Op μ (a-b)) Finset.univ (∑ i, b i) ≤ pay μ a := by
  have hc : ∀ i, 0 ≤ (a-b) i := fun i => sub_nonneg.mpr (ha i)
  have he := reserve_flow (hm.slope_op (a-b)) (hm.extensive hc) (hm.convex_op (a-b))
    (Finset.Subset.refl Finset.univ) hb (le_refl 0)
  rw [zero_add, flow_zero, show raiseOp (Op μ (a-b)) b Finset.univ = Op μ a by
    ext
    simp [raiseOp, Op, add_assoc]] at he
  exact he

end Reserve

section Output

variable {n m:ℕ} {μ:Laws n} {ν:Laws m} {a:Fin n → ℝ} {b:Fin m → ℝ}

def lowerProb (p:ProbabilityMeasure ℝ≥0) (t:ℝ) : ℝ :=
  p.toMeasure.real {x:ℝ≥0 | (x:ℝ) < t}

lemma prob_below (μ:Laws n) (t:ℝ) (ht:0 < t) :
    (jointLaw μ).real {x | t ≤ maxValue x} = 1 - ∏ i, lowerProb (μ i) t := by
  let s := Set.univ.pi fun _ : Fin n => {x:ℝ≥0 | (x:ℝ) < t}
  have he : s = {x | maxValue x < t} := by
    ext x
    constructor
    · intro hx
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h|h
      · simp only [Set.mem_ofPred, maxValue, h, Finset.sup_empty]
        exact ht
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ h x
      simp only [Set.mem_ofPred, maxValue, hi]
      exact hx i (Set.mem_univ _)
    · exact fun hx i _ => lt_of_le_of_lt (maxValue_ge x i) hx
  have he' : {x | t ≤ maxValue x} = sᶜ := by rw [he]; ext; simp
  have hm : MeasurableSet s := by
    rw [he]
    exact measurableSet_lt maxValue_cont.measurable measurable_const
  have := joint_prob μ
  rw [he', probReal_compl_eq_one_sub hm, Measure.real_def]
  change 1 - ((Measure.pi fun i => (μ i).toMeasure) s).toReal = _
  simp only [s,Measure.pi_pi,ENNReal.toReal_prod, lowerProb, Measure.real_def]

lemma Supported.layer (h:Supported μ 1) :
    prophet μ = ∫ t in Set.Ioc (0:ℝ) 1, (1 - ∏ i, lowerProb (μ i) t) := by
  have hnn : 0 ≤ᵐ[jointLaw μ] maxValue :=
    Eventually.of_forall fun _ => NNReal.coe_nonneg _
  have hb : maxValue ≤ᵐ[jointLaw μ] fun _ => (1:ℝ) := by
    filter_upwards [h.joint] with x hx
    exact maxValue_le zero_le_one fun i => by exact_mod_cast hx i
  rw [prophet, h.integrable.integral_eq_integral_Ioc_meas_le hnn hb]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => prob_below μ t ht.1

lemma lowerProb_zero {t:ℝ} (ht:0 < t) : lowerProb (atom 0) t = 1 := by
  simp [lowerProb, atom, Measure.real_def, Measure.dirac_apply', Set.indicator_of_mem
    (show (0:ℝ≥0) ∈ {x:ℝ≥0 | (x:ℝ) < t} from ht),
    measurableSet_lt NNReal.continuous_coe.measurable measurable_const]

lemma flow_map {ι κ:Type} [DecidableEq ι] [DecidableEq κ]
    {F:ι → ℝ → ℝ} {G:κ → ℝ → ℝ} (e:ι ↪ κ) (he:∀ i, G (e i) = F i)
    (S:Finset ι) : flow G (S.map e) = flow F S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    funext t
    rw [flow_eq,flow_eq F,Finset.card_map, Finset.sum_map]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [he j, ← Finset.map_erase, ih _ (Finset.erase_ssubset hj)]

lemma tot_map (e:Fin n ↪ Fin m) (h:Supported μ 1) (g:Supported ν 1)
    (he:∀ i, ν (e i) = μ i) (hz:∀ j ∉ Finset.univ.map e, ν j = atom 0) :
    prophet ν = prophet μ := by
  rw [h.layer,g.layer]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hd := Finset.disjoint_sdiff (s := Finset.univ.map e) (t := Finset.univ)
  have heq : Finset.univ.map e ∪ (Finset.univ \ Finset.univ.map e) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hu := Finset.prod_union (f := fun i => lowerProb (ν i) t) hd
  rw [heq,Finset.prod_map,Finset.prod_eq_one (s := Finset.univ \ Finset.univ.map e)
    (fun j hj => by rw [hz j (Finset.mem_sdiff.mp hj).2, lowerProb_zero ht.1]), mul_one] at hu
  simp only [hu, he]

lemma extend_labels (h:Supported μ 1) (ha:∀ i, 0 ≤ a i) (e:Fin n ↪ Fin m)
    {t:ℝ} (ht:0 ≤ t) :
    ∃ (ν:Laws m) (b:Fin m → ℝ), Supported ν 1 ∧ (∀ j, 0 ≤ b j) ∧
      (∀ i, ν (e i) = μ i) ∧ (∀ i, b (e i) = a i) ∧
      (∀ j ∉ Finset.univ.map e, ν j = atom 0) ∧ (∀ j ∉ Finset.univ.map e, b j = t) := by
  let ν : Laws m := Function.extend e μ (fun _ => atom 0)
  let b := Function.extend e a (fun _ => t)
  have he : ∀ i, ν (e i) = μ i := e.injective.extend_apply _ _
  have hb : ∀ i, b (e i) = a i := e.injective.extend_apply _ _
  have hn : ∀ j ∉ Finset.univ.map e, ¬∃ i, e i = j :=
    fun j hj ⟨i,hi⟩ => hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _,hi⟩)
  have hz : ∀ j ∉ Finset.univ.map e, ν j = atom 0 := fun j hj =>
    Function.extend_apply' _ _ _ (hn j hj)
  have ht' : ∀ j ∉ Finset.univ.map e, b j = t := fun j hj =>
    Function.extend_apply' _ _ _ (hn j hj)
  refine ⟨ν,b,?_,?_,he,hb,hz,ht'⟩
  · intro j
    by_cases hj : j ∈ Finset.univ.map e
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      rw [he]
      exact h i
    rw [hz j hj]
    filter_upwards [atom_ae 0] with x hx
    simp [hx]
  intro j
  by_cases hj : j ∈ Finset.univ.map e
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [hb]
    exact ha i
  rwa [ht' j hj]

lemma discretize_laws (h:Supported μ 1) (ha:∀ i, 0 ≤ a i) (hm:n < m)
    {c:ℝ} (hc:0 < c) (hc':c ≤ 1) :
    ∃ (ν:Laws m) (b:Fin m → ℝ), Supported ν 1 ∧ (∀ j, 0 ≤ b j) ∧
      cost ν b = cost μ a + c ∧
      pay ν b ≤ flow (Op μ a) Finset.univ c +
        (c + 2 * Real.sqrt c * ∑ i, wt μ a i) / ((m:ℝ)-n) := by
  let e := Fin.castLEEmb hm.le
  let S := Finset.univ.map e
  let T := Finset.univ \ S
  have hd : Disjoint S T := Finset.disjoint_sdiff
  have heq : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcard : T.card = m-n := by
    simp [T,S,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hT : T.Nonempty := Finset.card_pos.mp (hcard ▸ (by omega:0 < m-n))
  have hk : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  obtain ⟨ν,b,g,hb,he,he',hz,hz'⟩ := extend_labels h ha e (div_pos hc hk).le
  refine ⟨ν,b,g,hb,?_,?_⟩
  · have hs : ∑ i ∈ S, b i = ∑ i, a i := by simp [S,Finset.sum_map,he']
    have ht : ∑ i ∈ T, b i = c := by
      rw [Finset.sum_congr (g := fun _ => c/T.card) rfl (fun j hj => hz' j (Finset.mem_sdiff.mp hj).2), Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hk.ne']
    rw [cost, cost, tot_map e h g he hz, ← heq, Finset.sum_union hd, hs,ht,add_assoc]
  have hp : ∀ i ∈ T, ∀ x : ℝ, 0 ≤ x → Op ν b i x = x + c/T.card := by
    intro i hi x hx
    have hn := (Finset.mem_sdiff.mp hi).2
    rw [Op,hz _ hn,hz' _ hn]
    simp [atom,hx]
  have H := discretize (g.mark hb) hd hc hc' hT hp
  have hv : ∀ i, Op ν b (e i) = Op μ a i := fun i => by funext x; simp [Op,he,he']
  have hs : ∑ i ∈ S, wt ν b i = ∑ i, wt μ a i := by simp [S,Finset.sum_map,wt,he,he']
  rw [heq,hs,show flow (Op ν b) S = flow (Op μ a) Finset.univ from
    flow_map e hv Finset.univ,hcard,Nat.cast_sub hm.le] at H
  exact H

lemma ordinary_output (h:Supported μ 1) (ha:∀ i, 0 ≤ a i) (hm:n < m)
    {c:ℝ} (hc:0 < c) (hc':c ≤ 1) {M:ℝ} (hM:∑ i, wt μ a i ≤ M)
    {ε:ℝ} (hε:0 < ε) :
    ∃ ν : Laws m, Admissible ν ∧
      online ν / prophet ν * (cost μ a + c) ≤ flow (Op μ a) Finset.univ c +
        (c + 2 * Real.sqrt c * M) / ((m:ℝ)-n) + ε := by
  obtain ⟨ν,b,hν,hb,he,hv⟩ := discretize_laws h ha hm hc hc'
  have hn : (0:ℝ) < m-n := sub_pos.mpr (by exact_mod_cast hm)
  have he' := div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hM (show 0 ≤ 2 * Real.sqrt c by positivity)) c) hn.le
  have hp := hv.trans (add_le_add_right he' _)
  have hd : 0 < cost μ a + c := add_pos_of_nonneg_of_pos
    (add_nonneg (prophet_nonneg μ) (Finset.sum_nonneg fun i _ => ha i)) hc
  by_contra! hcon
  have hv' : 0 ≤ pay ν b :=
    game_ge_terminal (hν.moments.mono _) (hν.moments.extensive hb) _ _
  have hn' := div_nonneg (add_nonneg (hv'.trans hp) hε.le) hd.le
  have hlt : ∀ τ : Laws m, Admissible τ → _ ≤ online τ / prophet τ :=
    fun τ hτ => (div_le_iff₀ hd).mpr (hcon τ hτ).le
  have hlow := Supported.compact_bound hn' hlt hν hb
  rw [he, div_mul_cancel₀ _ hd.ne'] at hlow
  exact (not_lt_of_ge hlow) (lt_add_of_le_of_pos hp hε)

lemma flow_bound {s:ℝ} (hl:∀ (k:ℕ+) (ν:Laws k.val), Admissible ν →
      s ≤ online ν / prophet ν) (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    {c:ℝ} (hc:0 < c) (hc':c ≤ 1) :
    s * (cost μ a + c) ≤ flow (Op μ a) Finset.univ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let A := c + 2 * Real.sqrt c * ∑ i, wt μ a i
  obtain ⟨m,hm⟩ := exists_nat_gt (max (n:ℝ) (A / (ε/2) + n))
  have hm' : n < m := by exact_mod_cast (max_lt_iff.mp hm).1
  obtain ⟨ν,hν,hv⟩ := ordinary_output h ha hm' hc hc' le_rfl (half_pos hε)
  have he := hl ⟨m, by omega⟩ ν hν
  have hd : 0 < cost μ a + c := add_pos_of_nonneg_of_pos
    (add_nonneg (prophet_nonneg μ) (Finset.sum_nonneg fun i _ => ha i)) hc
  have hb : A / ((m:ℝ)-n) ≤ ε/2 := by
    apply (div_le_iff₀ (sub_pos.mpr (max_lt_iff.mp hm).1)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ (half_pos hε)).mp (le_sub_iff_add_le.mpr (max_lt_iff.mp hm).2.le)
  exact (mul_le_mul_of_nonneg_right he hd.le).trans (hv.trans (by
    dsimp [A] at hb; linarith only [hb]))

lemma reserve_fraction (h:Supported μ 1) (ha:∀ i, 0 ≤ a i)
    (hs:1/4 ≤ ∑ i, a i) {c:ℝ} (hc:0 < c) (hc':c ≤ 1/4) :
    ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ wt μ b i ≤ wt μ a i) ∧
      cost μ b + c = cost μ a ∧ flow (Op μ b) Finset.univ c ≤ pay μ a := by
  let A := ∑ i, a i
  have hA := hc.trans_le (hc'.trans hs)
  let d := fun i => c/A * a i
  have hn : ∀ i, 0 ≤ d i := fun i => mul_nonneg (div_nonneg hc.le hA.le) (ha i)
  have hl : ∀ i, d i ≤ a i := fun i =>
    mul_le_of_le_one_left (ha i) ((div_le_one hA).mpr (hc'.trans hs))
  have he : ∑ i, d i = c := by
    dsimp only [d]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hA.ne'
  refine ⟨a-d,fun i => ⟨sub_nonneg.mpr (hl i), ?_⟩, ?_, ?_⟩
  · exact add_le_add_left (sub_le_self _ (hn i)) _
  · rw [cost, cost, Pi.sub_def, Finset.sum_sub_distrib, he]
    ring
  simpa only [he] using reserve_pay h.moments hn hl

end Output

section FiniteInput

lemma scale_charges {n:ℕ} {u r:Fin n → ℝ} {C Δ b:ℝ}
    (hu:∀ i, 0 ≤ u i ∧ u i ≤ C * r i)
    (h:(∑ i, u i^2) ≤ Δ + b) (hd:0 ≤ Δ) (hb:0 ≤ b) :
    ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ C * r i) ∧ (∑ i, v i^2) ≤ Δ ∧
      (∑ i, u i)^2 ≤ (∑ i, v i)^2 + n*b := by
  by_cases hh : (∑ i, u i^2) ≤ Δ
  · exact ⟨u,hu,hh,le_add_of_nonneg_right (by positivity)⟩
  let A := ∑ i, u i^2
  have ha : Δ < A := lt_of_not_ge hh
  have hp := hd.trans_lt ha
  let t := Real.sqrt (Δ / A)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hp).mpr ha.le)
  have he : t^2*A = Δ := by
    rw [show t = Real.sqrt (Δ/A) from rfl,Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  refine ⟨fun i => t * u i,fun i => ⟨mul_nonneg ht (hu i).1,
    (mul_le_of_le_one_left (hu i).1 ht').trans (hu i).2⟩, ?_, ?_⟩
  · simp only [mul_pow,← Finset.mul_sum]
    exact he.le
  have hh' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) u
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    Fintype.card_fin] at hh'
  have hg : (1-t^2)*A ≤ b := by
    change A ≤ Δ + b at h
    linarith only [he,h]
  rw [← Finset.mul_sum, mul_pow, ← sub_le_iff_le_add', ← one_sub_mul]
  have hnn : 0 ≤ 1-t^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left hh' hnn).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)

def val {n:ℕ} (μ:Laws n) (a:Fin n → ℝ) (c:ℝ) : ℝ :=
  flow (Op μ a) Finset.univ c

def loss {n:ℕ} (s c:ℝ) (μ:Laws n) (a:Fin n → ℝ) : ℝ :=
  val μ a c - s * (cost μ a + c)

def lights {n:ℕ} (k:ℕ) (T:ℝ) (r:Fin n → ℝ) : ℝ :=
  ∑ i, if (k:ℝ) * r i ≤ T then r i^2 else 0

def FiniteTransfer (s M c e T C:ℝ) (k:ℕ) : Prop :=
  ∀ (n:ℕ) (X:Finset ℝ≥0) (μ:Laws n) (a r:Fin n → ℝ),
    (∀ x ∈ X, x ≤ 1) → (∀ i, ∀ᵐ x ∂(μ i).toMeasure, x ∈ X) → (∀ i, 0 ≤ a i) →
    (∀ i, wt μ a i ≤ r i) → (∑ i, r i) ≤ M →
    ∃ (u:Fin n → ℝ) (ν:Laws k) (b:Fin k → ℝ),
      (∀ i, 0 ≤ u i ∧ u i ≤ C * r i) ∧ (∑ i, u i^2) ≤ loss s c μ a ∧
      Supported ν 1 ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, wt ν b j) ≤ M ∧ cost μ a - e ≤ cost ν b ∧
      (k:ℝ) * loss s c ν b ≤ (∑ i, u i)^2 + e +
        C * ((k:ℝ) * loss s c μ a + (k:ℝ) * lights k T r)

def Transfer (s M c e T C:ℝ) (k:ℕ) : Prop :=
  ∀ (n:ℕ) (μ:Laws n) (a r:Fin n → ℝ),
    Supported μ 1 → (∀ i, 0 ≤ a i) → cost μ a + c = 1 →
    (∀ i, wt μ a i ≤ r i) → (∑ i, r i) ≤ M →
    ∃ (u:Fin n → ℝ) (ν:Laws k) (b:Fin k → ℝ),
      (∀ i, 0 ≤ u i ∧ u i ≤ C * r i) ∧ (∑ i, u i^2) ≤ val μ a c - s ∧
      Supported ν 1 ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, wt ν b j) ≤ M ∧ 1-e ≤ cost ν b + c ∧
      (k:ℝ) * loss s c ν b ≤ (∑ i, u i)^2 + e +
        C * ((k:ℝ) * (val μ a c - s) + (k:ℝ) * lights k T r)

lemma of_finite_transfer {s M c e T C:ℝ} {k:ℕ}
    (hs:0 ≤ s) (hl:∀ (k:ℕ+) (ν:Laws k.val), Admissible ν → s ≤ online ν / prophet ν)
    (hc:0 < c) (hc':c ≤ 1) (he:0 < e) (hC:0 < C)
    (htr:FiniteTransfer s M c (e/2) T C k) : Transfer s M c e T C k := by
  intro n μ a r h ha hD hr hM
  let A := 1 + ((n:ℝ)+C*k)*s
  have hp : 0 < A := by dsimp [A]; positivity
  let δ := (e/2)/A
  have hδ : 0 < δ := div_pos (half_pos he) hp
  have hδ' : δ*A = e/2 := div_mul_cancel₀ _ hp.ne'
  have hu : δ ≤ e/2 := by
    refine le_trans (le_mul_of_one_le_right hδ.le ?_) hδ'.le
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨X,ρ,hX,hρ,_,hw,hv,_,hd⟩ := round_laws h a hδ
  obtain ⟨u,ν,b,h₁,h₂,hν,hb,hw',hd',ho⟩ :=
    htr n X ρ a r hX hρ ha (fun i => (hw i).trans (hr i)) hM
  have hfit : loss s c ρ a ≤ val μ a c - s + s*δ := by
    have hh : 1 ≤ cost ρ a + c + δ := by
      unfold cost at hD ⊢
      linarith only [hD,hd]
    unfold loss val
    linarith only [hv c,mul_le_mul_of_nonneg_left hh hs]
  have hg := flow_bound hl h ha hc hc'
  rw [hD,mul_one] at hg
  obtain ⟨v,hv',hq,hsum⟩ := scale_charges h₁ (h₂.trans hfit)
    (sub_nonneg.mpr hg) (mul_nonneg hs hδ.le)
  refine ⟨v,ν,b,hv',hq,hν,hb,hw',?_,ho.trans ?_⟩
  · unfold cost at hd' hD ⊢
    linarith only [hd',hD,hd,hu]
  dsimp only [A] at hδ'
  have hcost := mul_le_mul_of_nonneg_left hfit (show 0 ≤ C*k by positivity)
  linarith only [hcost,hsum,hδ',hδ]

end FiniteInput

section Grid

/-- A scalar and a vector of masses on a common finite grid. -/
abbrev Chip (α:Type) := ℝ × (α → ℝ)

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {z:Chip α}

def total (z:Chip α) : ℝ := ∑ j, z.2 j

def Legal (z:Chip α) : Prop := 0 ≤ z ∧ total z ≤ 1

def weight (X:α → ℝ≥0) (z:Chip α) : ℝ :=
  z.1 + ∑ j, z.2 j * Real.sqrt (Real.sqrt (X j:ℝ))

def bonus (X:α → ℝ≥0) (z:Chip α) (t:ℝ) : ℝ :=
  z.1 + ∑ j, z.2 j * max ((X j:ℝ)-t) 0

def actOf (X:α → ℝ≥0) (z:Chip α) (t:ℝ) : ℝ :=
  t + bonus X z t

def upperTail (X:α → ℝ≥0) (z:Chip α) (t:ℝ) : ℝ :=
  ∑ j, z.2 j * (if t ≤ (X j:ℝ) then 1 else 0)

def chipMeasure (X:α → ℝ≥0) (z:Chip α) : Measure ℝ≥0 :=
  ENNReal.ofReal (1-total z) • Measure.dirac 0 +
    ∑ j, ENNReal.ofReal (z.2 j) • Measure.dirac (X j)

lemma chip_prob (X:α → ℝ≥0) (hz:Legal z) : IsProbabilityMeasure (chipMeasure X z) := by
  constructor
  simp only [chipMeasure,Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hz.1.2 j),
    ← ENNReal.ofReal_add (sub_nonneg.mpr hz.2)
      (Finset.sum_nonneg fun j _ => hz.1.2 j)]
  simp [total]

def realize (X:α → ℝ≥0) (z:Chip α) (hz:Legal z) : ProbabilityMeasure ℝ≥0 :=
  ⟨chipMeasure X z, chip_prob _ hz⟩

lemma chip_ae (h:∀ j, X j ≤ 1) (hz:Legal z) :
    ∀ᵐ x ∂(realize X z hz).toMeasure, x ≤ 1 := by
  change ∀ᵐ x ∂chipMeasure X z, x ≤ 1
  rw [ae_iff]
  simp only [chipMeasure, Measure.add_apply, Measure.finsetSum_apply,
    Measure.smul_apply, smul_eq_mul]
  have hw : ∀ x : ℝ≥0, x ≤ 1 → Measure.dirac x {y | ¬y ≤ 1} = 0 := by
    intro x hx
    rw [Measure.dirac_apply' _ (show MeasurableSet {y:ℝ≥0 | ¬y ≤ 1} from measurableSet_Iic.compl)]
    exact Set.indicator_of_notMem (by exact not_not.mpr hx) _
  rw [hw 0 zero_le_one,mul_zero,zero_add]
  exact Finset.sum_eq_zero fun j _ => by rw [hw _ (h j),mul_zero]

lemma realize_int (X:α → ℝ≥0) (hz:Legal z) (f:ℝ≥0 → ℝ) :
    (∫ x, f x ∂(realize X z hz).toMeasure) =
      (1-total z) * f 0 + ∑ j, z.2 j * f (X j) := by
  have hh : ∀ (x:ℝ≥0) (b:ℝ), Integrable f (ENNReal.ofReal b • Measure.dirac x) :=
    fun x _ => (integrable_dirac (f := f) (a := x) (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂chipMeasure X z) = _
  rw [chipMeasure, integral_add_measure (hh _ _) (integrable_finsetSum_measure.mpr
      fun _ _ => hh _ _), integral_finsetSum_measure (fun _ _ => hh _ _),
      integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2),
      integral_dirac, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hz.1.2 j),integral_dirac,smul_eq_mul]

def Encodes (X:α → ℝ≥0) (p:ProbabilityMeasure ℝ≥0) (z:Chip α) : Prop :=
  ∀ f : ℝ≥0 → ℝ, (∫ x, f x ∂p.toMeasure) =
    (1-total z) * f 0 + ∑ j, z.2 j * f (X j)

def encode (A:Finset ℝ≥0) (p:ProbabilityMeasure ℝ≥0) (a:ℝ) :
    Chip ↥A := (a,fun j => p.toMeasure.real {j.val})

lemma encode_int {A:Finset ℝ≥0} {p:ProbabilityMeasure ℝ≥0}
    (h:∀ᵐ x ∂p.toMeasure, x ∈ A) (f:ℝ≥0 → ℝ) :
    (∫ x, f x ∂p.toMeasure) = ∑ j : ↥A, p.toMeasure.real {j.val} * f j := by
  have hh := setIntegral_finset (μ := p.toMeasure) (f := f) A
    (IntegrableOn.of_finite A.finite_toSet)
  rw [Measure.restrict_eq_self_of_ae_mem h] at hh
  simpa only [smul_eq_mul,Finset.sum_coe_sort A (fun x => p.toMeasure.real {x} * f x)] using hh

lemma encode_total {A:Finset ℝ≥0} {p:ProbabilityMeasure ℝ≥0}
    (h:∀ᵐ x ∂p.toMeasure, x ∈ A) (a:ℝ) : total (encode A p a) = 1 := by
  simpa only [total,encode,integral_const,probReal_univ,one_smul,mul_one] using
    (encode_int h (fun _ => 1)).symm

lemma encode_legal {A:Finset ℝ≥0} {p:ProbabilityMeasure ℝ≥0}
    (h:∀ᵐ x ∂p.toMeasure, x ∈ A) {a:ℝ} (ha:0 ≤ a) : Legal (encode A p a) :=
  ⟨⟨ha,fun _ => measureReal_nonneg⟩,(encode_total h a).le⟩

lemma encode_encodes {A:Finset ℝ≥0} {p:ProbabilityMeasure ℝ≥0}
    (h:∀ᵐ x ∂p.toMeasure, x ∈ A) (a:ℝ) :
    Encodes (fun j:↥A => j.val) p (encode A p a) := by
  intro f
  rw [encode_total h, sub_self, zero_mul, zero_add]
  exact encode_int h f

lemma Encodes.below {p:ProbabilityMeasure ℝ≥0} (he:Encodes X p z) {t:ℝ}
    (ht:0 < t) : lowerProb p t = 1 - upperTail X z t := by
  let s := {x:ℝ≥0 | t ≤ (x:ℝ)}
  have hm : MeasurableSet s := measurableSet_le measurable_const NNReal.continuous_coe.measurable
  have heq : {x:ℝ≥0 | (x:ℝ) < t} = sᶜ := by ext; simp [s]
  rw [lowerProb,heq,probReal_compl_eq_one_sub hm,← integral_indicator_one hm,he,
    Set.indicator_of_notMem (show (0:ℝ≥0) ∉ s from not_le.mpr ht),mul_zero,zero_add]
  simp only [upperTail,s,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]

lemma Encodes.op {p:ProbabilityMeasure ℝ≥0} (he:Encodes X p z) {t:ℝ}
    (ht:0 ≤ t) :
    (∫ x, max (x:ℝ) t ∂p.toMeasure) + z.1 = actOf X z t := by
  rw [he,NNReal.coe_zero,max_eq_right ht,actOf,bonus]
  have hh : ∀ x : ℝ, max x t = max (x-t) 0 + t :=
    fun x => by rw [← max_add_add_right,sub_add_cancel,zero_add]
  have he' : (∑ j, z.2 j * max (X j:ℝ) t) =
      (∑ j, z.2 j * max ((X j:ℝ)-t) 0) + total z * t := by
    simp only [hh,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,total]
  rw [he']
  ring

variable {n:ℕ} {μ:Laws n} {a:Fin n → ℝ} {Z:Fin n → Chip α}

lemma wt_grid (he:∀ i, Encodes X (μ i) (Z i)) (i:Fin n) :
    wt μ (fun j => (Z j).1) i = weight X (Z i) := by
  rw [wt, he i, weight]
  simp

lemma flow_grid (h:Supported μ 1) (ha:∀ i, 0 ≤ (Z i).1)
    (he:∀ i, Encodes X (μ i) (Z i)) (S:Finset (Fin n)) {t:ℝ} (ht:0 ≤ t) :
    flow (Op μ (fun i => (Z i).1)) S t = flow (fun i => actOf X (Z i)) S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [flow_eq,flow_eq (fun i => actOf X (Z i))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold av
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu' := mul_nonneg hu.1 ht
    have hl := flow_lower (h.moments.slope_op _) (h.moments.extensive ha) (S.erase j) hu'
    simp only [Function.comp_apply, Op, ← ih (S.erase j) (Finset.erase_ssubset hj) hu']
    exact congrArg (fun z => u^(S.card-1)*z) ((he j).op (hu'.trans hl))

variable {ι:Type} [DecidableEq ι]

def gridV (X:α → ℝ≥0) (c:ℝ) (Z:ι → Chip α) (S:Finset ι) : ℝ :=
  flow (fun i => actOf X (Z i)) S c

def gridD (X:α → ℝ≥0) (Z:ι → Chip α) (S:Finset ι) : ℝ :=
  (∫ t in Set.Ioc (0:ℝ) 1, (1 - ∏ i ∈ S, (1 - upperTail X (Z i) t))) +
    ∑ i ∈ S, (Z i).1

def gridLoss (X:α → ℝ≥0) (s c:ℝ) (Z:ι → Chip α) (S:Finset ι) : ℝ :=
  gridV X c Z S - s * (gridD X Z S + c)

lemma cost_grid (h:Supported μ 1) (he:∀ i, Encodes X (μ i) (Z i)) :
    cost μ (fun j => (Z j).1) = gridD X Z Finset.univ := by
  rw [cost,h.layer,gridD]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [fun i => (he i).below ht.1]

lemma loss_grid (h:Supported μ 1) (ha:∀ i, 0 ≤ (Z i).1)
    (he:∀ i, Encodes X (μ i) (Z i)) (s:ℝ) {c:ℝ} (hc:0 ≤ c) :
    loss s c μ (fun j => (Z j).1) = gridLoss X s c Z Finset.univ := by
  rw [loss,val,gridLoss,gridV,flow_grid h ha he _ hc,cost_grid h he]

lemma grid_nn {s c:ℝ} (hl:∀ (k:ℕ+) (ν:Laws k.val), Admissible ν →
      s ≤ online ν / prophet ν) (hc:0 < c) (hc':c ≤ 1) (hx:∀ j, X j ≤ 1)
    (hz:∀ i, Legal (Z i)) : 0 ≤ gridLoss X s c Z Finset.univ := by
  let ν := fun i => realize X (Z i) (hz i)
  have he : ∀ i, Encodes X (ν i) (Z i) := fun i => realize_int X (hz i)
  have h : Supported ν 1 := fun i => chip_ae hx (hz i)
  have ha : ∀ i, 0 ≤ (Z i).1 := fun i => (hz i).1.1
  rw [← loss_grid h ha he s hc.le]
  exact sub_nonneg.mpr (flow_bound hl h ha hc hc')

def GridTransfer (s M c e T C:ℝ) (k:ℕ) : Prop :=
  ∀ (α:Type) [Fintype α] (X:α → ℝ≥0),
    (∀ x, X x ≤ 1) → ∀ (n:ℕ) (Z:Fin n → Chip α) (r:Fin n → ℝ),
      (∀ i, Legal (Z i)) → (∀ i, weight X (Z i) ≤ r i) → (∑ i, r i) ≤ M →
    ∃ (u:Fin n → ℝ) (Y:Fin k → Chip α),
      (∀ i, 0 ≤ u i ∧ u i ≤ C * r i) ∧ (∑ i, u i^2) ≤ gridLoss X s c Z Finset.univ ∧
      (∀ i, Legal (Y i)) ∧ (∑ i, weight X (Y i)) ≤ M ∧
      gridD X Z Finset.univ - e ≤ gridD X Y Finset.univ ∧
      (k:ℝ) * gridLoss X s c Y Finset.univ ≤ (∑ i, u i)^2 + e +
        C * ((k:ℝ) * gridLoss X s c Z Finset.univ + (k:ℝ) * lights k T r)

lemma of_grid_transfer {s M c e T C:ℝ} {k:ℕ} (hc:0 ≤ c)
    (htr:GridTransfer s M c e T C k) : FiniteTransfer s M c e T C k := by
  intro n A μ a r hx h ha hr hM
  let Z := fun i => encode A (μ i) (a i)
  let X := fun j : ↥A => j.val
  have he : ∀ i, Encodes X (μ i) (Z i) := fun i => encode_encodes (h i) _
  have hx' : ∀ j, X j ≤ 1 := fun j => hx _ j.property
  have hg : Supported μ 1 := fun i => (h i).mono fun _ hm => hx _ hm
  obtain ⟨u,Y,hu,hq,hy,hw,hd,hout⟩ :=
    htr ↥A X hx' n Z r (fun i => encode_legal (h i) (ha i))
      (fun i => (wt_grid he i).symm.le.trans (hr i)) hM
  let ν := fun i => realize X (Y i) (hy i)
  have he' : ∀ i, Encodes X (ν i) (Y i) := fun i => realize_int X (hy i)
  have hν : Supported ν 1 := fun i => chip_ae hx' (hy i)
  have hb : ∀ i, 0 ≤ (Y i).1 := fun i => (hy i).1.1
  have hin : loss s c μ a = gridLoss X s c Z Finset.univ := loss_grid hg ha he s hc
  refine ⟨u,ν,(fun i => (Y i).1),hu,hq.trans_eq hin.symm,hν,hb,?_,?_,?_⟩
  · exact (Finset.sum_congr rfl fun i _ => wt_grid he' i).trans_le hw
  · rw [show cost μ a = _ from cost_grid hg he, cost_grid hν he']
    exact hd
  rw [loss_grid hν hb he' s hc, hin]
  exact hout

end Grid

section Deck

open scoped Classical

variable {ι α:Type}

def pile {β:Type} (Z:ι → β) (S:Finset ι) : Multiset β :=
  S.val.map Z

lemma pile_enum {β:Type} (R:Multiset β) (n:ℕ) (hn:R.card = n) :
    ∃ Z : Fin n → β, pile Z Finset.univ = R := by
  let l := R.toList
  have he : l.length = n := by simp [l,hn]
  rw [← he]
  exact ⟨l.get, by rw [pile,Fin.univ_def]; simp only [Multiset.map_coe,← List.ofFn_eq_map,
    List.ofFn_get, l, Multiset.coe_toList]⟩

lemma pile_sum {β γ:Type} [AddCommMonoid γ] (Z:ι → β) (S:Finset ι) (f:β → γ) :
    ((pile Z S).map f).sum = ∑ i ∈ S, f (Z i) := by
  rw [pile,Multiset.map_map]
  rfl

lemma pile_prod {β γ:Type} [CommMonoid γ] (Z:ι → β) (S:Finset ι) (f:β → γ) :
    ((pile Z S).map f).prod = ∏ i ∈ S, f (Z i) := by
  rw [pile,Multiset.map_map]
  rfl

lemma pile_mem {β:Type} {Z:ι → β} {S:Finset ι} {z:β} :
    z ∈ pile Z S ↔ ∃ i ∈ S, Z i = z := by
  simp [pile]

lemma pile_union [DecidableEq ι] {β:Type} (Z:ι → β) {S T:Finset ι}
    (hd:Disjoint S T) : pile Z (S∪T) = pile Z S + pile Z T := by
  rw [← Finset.disjUnion_eq_union _ _ hd]
  exact Multiset.map_add _ _ _

lemma pile_insert [DecidableEq ι] {β:Type} (Z:ι → β) {S:Finset ι} {i:ι}
    (hi:i ∉ S) : pile Z (insert i S) = Z i ::ₘ pile Z S := by
  rw [← Finset.cons_eq_insert i S hi]
  exact Multiset.map_cons _ _ _

lemma pile_card {β:Type} (Z:ι → β) (S:Finset ι) : (pile Z S).card = S.card :=
  Multiset.card_map _ _

abbrev Deck (α:Type) := Multiset (Chip α)

variable [Fintype α] {X:α → ℝ≥0} {z:Chip α}

def deckStep (X:α → ℝ≥0) (v:Deck α → ℝ → ℝ)
    (R:Deck α) (t:ℝ) : ℝ :=
  t/(R.card+1:ℝ) + (R.map fun z =>
    av (R.card-1) (actOf X z ∘ v (R.erase z)) t).sum

def deckV (X:α → ℝ≥0) (R:Deck α) : ℝ → ℝ :=
  (deckStep X)^[R.card] (fun _ => id) R

def deckD (X:α → ℝ≥0) (R:Deck α) : ℝ :=
  (∫ t in Set.Ioc (0:ℝ) 1, (1 - (R.map (fun z => 1 - upperTail X z t)).prod)) +
    (R.map Prod.fst).sum

def deckLoss (X:α → ℝ≥0) (s c:ℝ) (R:Deck α) : ℝ :=
  deckV X R c - s * (deckD X R + c)

lemma deckV_pile [DecidableEq ι] (X:α → ℝ≥0) (Z:ι → Chip α) (S:Finset ι) :
    deckV X (pile Z S) = flow (fun i => actOf X (Z i)) S := by
  have he : ∀ (k:ℕ) (T:Finset ι),
      (deckStep X)^[k] (fun _ => id) (pile Z T) =
      (flowStep (fun i => actOf X (Z i)))^[k] (fun _ => id) T := by
    intro k
    induction k with
    | zero => intro T; rfl
    | succ k ih =>
      intro T
      funext t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',deckStep,flowStep,
        pile_card,pile_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hh : (pile Z T).erase (Z j) = pile Z (T.erase j) := by
        rw [pile,pile,Finset.erase_val,Multiset.map_erase_of_mem Z _ hj]
      rw [hh,ih]
  rw [deckV,pile_card,he,flow]

lemma deckD_pile [DecidableEq ι] (X:α → ℝ≥0) (Z:ι → Chip α) (S:Finset ι) :
    deckD X (pile Z S) = gridD X Z S := by
  simp only [deckD,gridD,pile_sum,pile_prod]

lemma deckLoss_pile [DecidableEq ι] (X:α → ℝ≥0) (s c:ℝ)
    (Z:ι → Chip α) (S:Finset ι) :
    deckLoss X s c (pile Z S) = gridLoss X s c Z S := by
  rw [deckLoss,deckV_pile,deckD_pile,gridLoss,gridV]

def Valid (R:Deck α) : Prop := ∀ z ∈ R, Legal z

lemma Valid.pile_of {Z:ι → Chip α} {S:Finset ι}
    (h:∀ i ∈ S, Legal (Z i)) : Valid (pile Z S) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := pile_mem.mp hz
  exact h i hi

lemma Valid.of_pile {Z:ι → Chip α} {S:Finset ι}
    (h:Valid (pile Z S)) {i:ι} (hi:i ∈ S) : Legal (Z i) :=
  h _ (pile_mem.mpr ⟨i,hi,rfl⟩)

lemma Valid.add {R S:Deck α} (h:Valid R) (g:Valid S) : Valid (R+S) := by
  intro z hz
  exact (Multiset.mem_add.mp hz).elim (h z) (g z)

lemma valid_empty : Valid (0:Deck α) := by simp [Valid]

lemma valid_cons {R:Deck α} : Valid (z ::ₘ R) ↔ Legal z ∧ Valid R := by
  simp [Valid]

lemma deck_nn {s c:ℝ} (hl:∀ (k:ℕ+) (ν:Laws k.val), Admissible ν →
      s ≤ online ν / prophet ν) (hc:0 < c) (hc':c ≤ 1) (hx:∀ j, X j ≤ 1)
    {R:Deck α} (hz:Valid R) : 0 ≤ deckLoss X s c R := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  rw [← hZ] at hz ⊢
  rw [deckLoss_pile]
  exact grid_nn hl hc hc' hx fun i => hz.of_pile (Finset.mem_univ _)

lemma weight_nn (X:α → ℝ≥0) (hz:0 ≤ z) : 0 ≤ weight X z :=
  add_nonneg hz.1 (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hz.2 j) (Real.sqrt_nonneg _))

lemma total_nn (hz:0 ≤ z) : 0 ≤ total z := Finset.sum_nonneg fun j _ => hz.2 j

@[simp] theorem weight_zero (X:α → ℝ≥0) : weight X 0 = 0 := by simp [weight]

@[simp] theorem legal_zero : Legal (0:Chip α) := by simp [Legal,total]

lemma total_add (z y:Chip α) : total (z+y) = total z + total y := by
  simp [total,Finset.sum_add_distrib]

lemma weight_add (X:α → ℝ≥0) (z y:Chip α) :
    weight X (z+y) = weight X z + weight X y := by
  simp only [weight, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,Finset.sum_add_distrib]
  ring

lemma total_smul (t:ℝ) (z:Chip α) : total (t • z) = t * total z := by
  exact (Finset.mul_sum _ _ _).symm

lemma weight_smul (X:α → ℝ≥0) (t:ℝ) (z:Chip α) :
    weight X (t • z) = t * weight X z := by
  rw [weight,weight,mul_add,Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  exact mul_assoc t (z.2 j) _

lemma weight_mono (X:α → ℝ≥0) {z y:Chip α} (h:z ≤ y) :
    weight X z ≤ weight X y :=
  add_le_add h.1 (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (h.2 j) (Real.sqrt_nonneg _))

lemma total_mono {z y:Chip α} (h:z ≤ y) : total z ≤ total y :=
  Finset.sum_le_sum fun j _ => h.2 j

lemma weight_sum {β:Type} (X:α → ℝ≥0) (S:Finset β) (Z:β → Chip α) :
    weight X (∑ i ∈ S, Z i) = ∑ i ∈ S, weight X (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,weight_add,ih]

lemma weight_deck (X:α → ℝ≥0) (R:Deck α) :
    weight X R.sum = (R.map (weight X)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons z R ih => simp only [Multiset.sum_cons, Multiset.map_cons, weight_add,ih]

end Deck

section Merge

variable {α:Type} {X:α → ℝ≥0} {z y:Chip α}
    {d K:ℝ} {A B R:Deck α}

section
variable [Fintype α]

def Small (X:α → ℝ≥0) (d:ℝ) (A:Deck α) : Prop :=
  ∀ z ∈ A, Legal z ∧ weight X z ≤ d

lemma Small.valid (h:Small X d A) : Valid A := fun _ hz => (h _ hz).1

lemma Small.nonneg (h:Small X d A) : 0 ≤ A.sum :=
  Multiset.sum_nonneg fun _ hz => (h _ hz).1.1

lemma Small.add (h:Small X d A) (g:Small X d B) : Small X d (A+B) := by
  intro z hz
  exact (Multiset.mem_add.mp hz).elim (h z) (g z)

lemma Small.left (h:Small X d (A+B)) : Small X d A :=
  fun z hz => h z (Multiset.mem_add.mpr (Or.inl hz))

lemma Small.right (h:Small X d (A+B)) : Small X d B :=
  fun z hz => h z (Multiset.mem_add.mpr (Or.inr hz))

@[simp] theorem small_empty (X:α → ℝ≥0) (d:ℝ) : Small X d 0 := by simp [Small]

lemma small_cons : Small X d (z ::ₘ A) ↔ (Legal z ∧ weight X z ≤ d) ∧ Small X d A := by
  simp [Small]

def squares (X:α → ℝ≥0) (A:Deck α) : ℝ :=
  (A.map fun z => weight X z ^ 2).sum

@[simp] theorem sq_empty (X:α → ℝ≥0) : squares X 0 = 0 := by simp [squares]

@[simp] theorem sq_add (X:α → ℝ≥0) (A B:Deck α) :
    squares X (A+B) = squares X A + squares X B := by simp [squares]

@[simp] theorem sq_cons (X:α → ℝ≥0) (z:Chip α) (A:Deck α) :
    squares X (z ::ₘ A) = weight X z ^ 2 + squares X A := by simp [squares]

lemma squares_nn (X:α → ℝ≥0) (A:Deck α) : 0 ≤ squares X A := by
  refine Multiset.sum_nonneg ?_
  intro r hr
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hr
  exact sq_nonneg _

lemma squares_small (h:Small X d A) : squares X A ≤ d * weight X A.sum := by
  rw [squares,weight_deck,← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h z hz).2 (weight_nn X (h z hz).1.1)

end

/-- Joining only pieces in the given class. The relation is closed under
adding a fixed background and under composition. -/
inductive Join (P:Chip α → Prop) : Deck α → Deck α → Prop where
  | refl (B:Deck α) : Join P B B
  | pair {x y:Chip α} (hx:0 ≤ x) (hy:0 ≤ y) (hx':P x) (hy':P y) :
      Join P (x ::ₘ y ::ₘ 0) ((x+y) ::ₘ 0)
  | trans {A B C:Deck α} : Join P A B → Join P B C → Join P A C
  | keep {A B:Deck α} (h:Join P A B) (R:Deck α) : Join P (A+R) (B+R)

variable {P:Chip α → Prop}

lemma Join.sum (h:Join P A B) : A.sum = B.sum := by
  induction h with
  | refl => rfl
  | pair => simp
  | trans _ _ h g => exact h.trans g
  | keep _ _ ih => simp [ih]

lemma Join.add {C D:Deck α} (h:Join P A B) (g:Join P C D) :
    Join P (A+C) (B+D) := by
  refine (h.keep C).trans ?_
  rw [add_comm B, add_comm B]
  exact g.keep B

section
variable [Fintype α]

lemma Join.small (h:Join P A B) (hb:Small X d B) : Small X d A := by
  induction h with
  | refl => exact hb
  | @pair x y hx hy _ _ =>
    have hh := (small_cons.mp hb).1
    have hl := le_add_of_nonneg_right (a := x) hy
    have hr := le_add_of_nonneg_left (a := y) hx
    refine small_cons.mpr ⟨⟨⟨hx,(total_mono hl).trans hh.1.2⟩,(weight_mono X hl).trans hh.2⟩,
      small_cons.mpr ⟨⟨⟨hy,(total_mono hr).trans hh.1.2⟩,(weight_mono X hr).trans hh.2⟩,
        small_empty _ _⟩⟩
  | trans _ _ h g => exact h (g hb)
  | keep _ _ ih => exact (ih hb.left).add hb.right

/-- Upper bound on the increase for a single merge, in every context
of the prescribed size and aggregate. -/
def MergeLe (X:α → ℝ≥0) (d:ℝ) (W:Chip α) (P:Chip α → Prop)
    (J:Deck α → ℝ) (K:ℝ) : Prop :=
  ∀ (x y:Chip α) (B:Deck α), 0 ≤ x → 0 ≤ y → P x → P y →
    Small X d ((x+y) ::ₘ B) → (x+y) + B.sum = W →
    J ((x+y) ::ₘ B) - J (x ::ₘ y ::ₘ B) ≤ 2*K*weight X x*weight X y

variable {W:Chip α} {J:Deck α → ℝ}

lemma Join.control (h:Join P A B) (hf:MergeLe X d W P J K)
    (hb:Small X d (B+R)) (hw:(B+R).sum = W) :
    J (B+R) - J (A+R) ≤ K * (squares X B - squares X A) := by
  induction h generalizing R with
  | refl => simp
  | @pair x y hx hy hx' hy' =>
    simp only [Multiset.cons_add,zero_add] at hb ⊢
    simp only [Multiset.cons_add,zero_add,Multiset.sum_cons] at hw
    refine (hf x y R hx hy hx' hy' hb hw).trans_eq ?_
    simp only [sq_cons,weight_add]
    ring
  | @trans A B C h g ih ig =>
    have he : (B+R).sum = W := by rw [Multiset.sum_add,g.sum,← Multiset.sum_add,hw]
    have h₁ := ih ((g.keep R).small hb) he
    have h₂ := ig hb hw
    linarith only [h₁,h₂]
  | keep _ C ih =>
    rw [add_assoc] at hb hw
    rw [add_assoc,add_assoc _ C,sq_add,sq_add,add_sub_add_right_eq_sub]
    exact ih hb hw

lemma MergeLe.weaken {Q:Chip α → Prop} (h:MergeLe X d W P J K)
    (hp:∀ z, Q z → P z) : MergeLe X d W Q J K :=
  fun x y A hx hy hx' hy' => h x y A hx hy (hp x hx') (hp y hy')

/-- A class of pieces closed under addition and multiplication by
a nonnegative scalar. -/
structure ClosedMix (P:Chip α → Prop) : Prop where
  zero : P 0
  add : ∀ {x y}, P x → P y → P (x+y)
  scale : ∀ {x} {b:ℝ}, 0 ≤ b → P x → P (b • x)

end

lemma Join.repeat_add (h:Join P A B) (k:ℕ) : Join P (k • A) (k • B) := by
  induction k with
  | zero => simp; exact .refl _
  | succ k ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

lemma ClosedMix.sum (hp:ClosedMix P) (h:∀ z ∈ A, P z) : P A.sum := by
  induction A using Multiset.induction_on with
  | empty => simpa using hp.zero
  | cons z A ih =>
    rw [Multiset.sum_cons]
    exact hp.add (h _ (Multiset.mem_cons_self _ _))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

lemma Join.to_single (hp:ClosedMix P) (h:∀ z ∈ A, 0 ≤ z ∧ P z)
    (hne:A ≠ 0) : Join P A {A.sum} := by
  induction A using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons z A ih =>
    by_cases hz : A = 0
    · subst A
      rw [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      exact .refl _
    have ha := h z (Multiset.mem_cons_self _ _)
    have hg := fun y (hy:y ∈ A) => h y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.sum_cons, ← Multiset.singleton_add]
    refine ((Join.refl {z}).add (ih hg hz)).trans ?_
    rw [Multiset.singleton_add]
    exact Join.pair ha.1 (Multiset.sum_nonneg fun y hy => (hg y hy).1)
      ha.2 (hp.sum fun y hy => (hg y hy).2)

def piece (k:ℕ) (z:Chip α) : Chip α := (k:ℝ)⁻¹ • z

def copies (k:ℕ) (z:Chip α) : Deck α :=
  Multiset.replicate k (piece k z)

def balanced (k:ℕ) (A:Deck α) : Deck α :=
  if A.card = 0 then 0 else copies k A.sum

lemma piece_nn (k:ℕ) {z:Chip α} (hz:0 ≤ z) : 0 ≤ piece k z :=
  smul_nonneg (by positivity:0 ≤ (k:ℝ)⁻¹) hz

lemma copies_sum {k:ℕ} (hk:0 < k) (z:Chip α) : (copies k z).sum = z := by
  rw [copies,Multiset.sum_replicate,piece,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by positivity:(k:ℝ) ≠ 0),one_smul]

lemma Join.copies_single (hp:ClosedMix P) {k:ℕ} (hk:0 < k)
    {z:Chip α} (hz:0 ≤ z) (hpz:P z) : Join P (copies k z) {z} := by
  conv_rhs => rw [← copies_sum hk z]
  apply Join.to_single hp
  · intro y hy
    rw [copies,Multiset.mem_replicate] at hy
    rw [hy.2]
    exact ⟨piece_nn k hz, hp.scale (by positivity:0 ≤ (k:ℝ)⁻¹) hpz⟩
  intro he
  have hh := congrArg Multiset.card he
  simp [copies,hk.ne'] at hh

lemma Join.rows (hp:ClosedMix P) {k:ℕ} (hk:0 < k) (h:∀ z ∈ A, 0 ≤ z ∧ P z) :
    Join P (k • (A.map (piece k))) A := by
  induction A using Multiset.induction_on with
  | empty => simp; exact .refl _
  | cons z A ih =>
    rw [Multiset.map_cons, Multiset.nsmul_cons,Multiset.nsmul_singleton,← Multiset.singleton_add]
    have hz := h z (Multiset.mem_cons_self _ _)
    exact (Join.copies_single hp hk hz.1 hz.2).add
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

lemma Join.columns (hp:ClosedMix P) (k:ℕ) (h:∀ z ∈ A, 0 ≤ z ∧ P z) :
    Join P (k • (A.map (piece k))) (balanced k A) := by
  rw [balanced]
  split_ifs with he
  · rw [Multiset.card_eq_zero.mp he]
    simp
    exact .refl _
  have hn : A.map (piece k) ≠ 0 := fun hh => he (Multiset.card_eq_zero.mpr
    (Multiset.map_eq_zero.mp hh))
  have hs : (A.map (piece k)).sum = piece k A.sum := by
    clear h he hn
    induction A using Multiset.induction_on with
    | empty => simp [piece]
    | cons z A ih =>
      rw [Multiset.map_cons, Multiset.sum_cons,ih,Multiset.sum_cons]
      exact (smul_add _ _ _).symm
  rw [copies,← hs,← Multiset.nsmul_singleton]
  refine (Join.to_single hp ?_ hn).repeat_add k
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
  exact ⟨piece_nn k (h y hy).1,hp.scale (by positivity:0 ≤ (k:ℝ)⁻¹) (h y hy).2⟩

lemma balanced_sum {k:ℕ} (hk:0 < k) (A:Deck α) : (balanced k A).sum = A.sum := by
  rw [balanced]
  split_ifs with he
  · rw [Multiset.card_eq_zero.mp he]
  exact copies_sum hk _

lemma balanced_card (k:ℕ) (A:Deck α) : (balanced k A).card ≤ k := by
  rw [balanced]
  split_ifs <;> simp [copies]

variable [Fintype α] {X:α → ℝ≥0} {z:Chip α} {k:ℕ} {d:ℝ}

lemma piece_weight (X:α → ℝ≥0) (k:ℕ) (z:Chip α) :
    weight X (piece k z) = weight X z / k := by
  rw [piece,weight_smul,div_eq_inv_mul]

lemma piece_total (k:ℕ) (z:Chip α) : total (piece k z) = total z / k := by
  rw [piece,total_smul,div_eq_inv_mul]

lemma copies_squares (X:α → ℝ≥0) (hk:0 < k) (z:Chip α) :
    squares X (copies k z) = (weight X z)^2 / k := by
  rw [squares, copies,Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul,piece_weight]
  field_simp

lemma balanced_squares (X:α → ℝ≥0) (hk:0 < k) (A:Deck α) :
    squares X (balanced k A) = (weight X A.sum)^2 / k := by
  rw [balanced]
  split_ifs with he
  · rw [Multiset.card_eq_zero.mp he]
    simp
  exact copies_squares X hk _

lemma balanced_small (hz:0 ≤ A.sum) (hk:0 < k)
    (ht:total A.sum ≤ k) (hw:weight X A.sum ≤ d*k) :
    Small X d (balanced k A) := by
  rw [balanced]
  split_ifs
  · exact small_empty _ _
  intro y hy
  rw [copies,Multiset.mem_replicate] at hy
  rw [hy.2,piece_weight]
  refine ⟨⟨piece_nn _ hz,?_⟩,(div_le_iff₀ (by positivity)).mpr hw⟩
  rw [piece_total]
  exact (div_le_one (by positivity)).mpr ht

lemma rebalance {W:Chip α} {J:Deck α → ℝ} {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
    (hp:ClosedMix P) (h:∀ z ∈ A, P z) (hk:0 < k)
    (hA:Small X d (A+B)) (hC:Small X d (balanced k A)) (hw:(A+B).sum = W)
    (hup:MergeLe X d W P J a) (hlo:MergeLe X d W P (fun R => -J R) b) :
    J (balanced k A + B) - J (A+B) ≤
      a * ((weight X A.sum)^2/k) + b * squares X A := by
  have hc : ∀ z ∈ A, 0 ≤ z ∧ P z := fun z hz => ⟨(hA.left z hz).1.1,h z hz⟩
  have hrow := Join.rows hp hk hc
  have hcol := Join.columns hp k hc
  have hem : (balanced k A + B).sum = W := by
    rw [Multiset.sum_add, ← hcol.sum,hrow.sum,← Multiset.sum_add,hw]
  have hl := hrow.control hlo hA hw
  have hu := hcol.control hup (hC.add hA.right) hem
  rw [balanced_squares X hk] at hu
  have hs := squares_nn X (k • A.map (piece k))
  linarith only [hl,hu,mul_nonneg ha hs,mul_nonneg hb hs]

lemma rebalance_many {ι:Type} (f:ι → Deck α) (L:ι → ℕ) (T:Finset ι)
    {W:Chip α} {J:Deck α → ℝ} {a:ι → ℝ} {b:ℝ} {P:ι → Chip α → Prop}
    (ha:∀ i, 0 ≤ a i) (hb:0 ≤ b)
    (hp:∀ i, ClosedMix (P i)) (h:∀ i, ∀ z ∈ f i, P i z) (hk:∀ i, 0 < L i)
    (hA:Small X d ((∑ i ∈ T, f i)+B)) (hC:∀ i, Small X d (balanced (L i) (f i)))
    (hw:((∑ i ∈ T, f i)+B).sum = W)
    (hup:∀ i, MergeLe X d W (P i) J (a i))
    (hlo:MergeLe X d W (fun _ => True) (fun R => -J R) b) :
    J ((∑ i ∈ T, balanced (L i) (f i))+B) - J ((∑ i ∈ T, f i)+B) ≤
      (∑ i ∈ T, a i * ((weight X (f i).sum)^2/L i)) + b * squares X (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on generalizing B with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi] at hA hw
    rw [add_assoc] at hA hw
    have hu := rebalance (ha i) hb (hp i) (h i) (hk i) hA (hC i) hw (hup i)
      (hlo.weaken fun _ _ => trivial)
    have hnew := (hC i).add hA.right
    have hwe : (balanced (L i) (f i) + ((∑ j ∈ T, f j)+B)).sum = W := by
      rw [Multiset.sum_add,balanced_sum (hk i),← Multiset.sum_add,hw]
    rw [add_left_comm (balanced _ _)] at hnew hwe hu
    have hh := ih hnew hwe
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,sq_add,
      add_assoc (balanced _ _), add_left_comm (balanced _ _),add_assoc (f i)]
    linarith only [hu,hh]

end Merge

section Allocation

/-- Proportional allocation with a lower quota independent of price. -/
lemma allocate {b k:ℕ} (p:Fin b → ℝ) (hp:∀ i, 0 ≤ p i)
    (hb:0 < b) (hk:0 < k) {δ:ℝ} (hd:0 < δ) (hd':δ ≤ 1/4) :
    ∃ L : Fin b → ℕ, (∀ i, 0 < L i ∧ δ * k / b ≤ L i) ∧
      (∑ i, (L i:ℝ)) ≤ (1-δ)*k+b ∧
      (k:ℝ) * (∑ i, p i ^ 2 / L i) ≤ (∑ i, p i)^2/(1-2*δ) := by
  let U := ∑ i, p i
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hp i
  have ha : 0 < 1-2*δ := by linarith
  let f := fun i => (1-2*δ)*k*p i/U + δ*k/b
  have hf : ∀ i, 0 ≤ f i := fun i => by have := hp i; unfold f; positivity
  let L := fun i => ⌊f i⌋₊+1
  have hL : ∀ i, f i < (L i:ℝ) := fun i => by simpa [L] using Nat.lt_floor_add_one (f i)
  have hl : ∀ i, (1-2*δ)*k*p i/U ≤ (L i:ℝ) := fun i =>
    (le_add_of_nonneg_right (by positivity)).trans (hL i).le
  have hcap : ∑ i, ((1-2*δ)*k*p i/U) ≤ (1-2*δ)*k := by
    rw [← Finset.sum_div,← Finset.mul_sum]
    change (1-2*δ)*k*U/U ≤ _
    rcases hU.eq_or_lt with he|he
    · rw [← he,div_zero]; positivity
    rw [mul_div_cancel_right₀ _ he.ne']
  refine ⟨L,fun i => ⟨Nat.succ_pos _, ?_⟩, ?_, ?_⟩
  · have := hp i
    exact (le_add_of_nonneg_left (by positivity)).trans (hL i).le
  · have hh : ∀ i, (L i:ℝ) ≤ f i + 1 := fun i => by
      rw [show (L i:ℝ) = (⌊f i⌋₊:ℝ)+1 by simp [L]]
      exact add_le_add_left (Nat.floor_le (hf i)) 1
    have hw := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
    simp only [f,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,mul_div_cancel₀ _ (by positivity:(b:ℝ) ≠ 0)] at hw
    linarith only [hw,hcap]
  have hdiv : ∀ i, (1-2*δ)*k*p i ≤ L i * U := by
    intro i
    rcases hU.eq_or_lt with he|he
    · have hhi : p i ≤ U := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ _)
      rw [← he, le_antisymm (hhi.trans he.ge) (hp i),mul_zero,mul_zero]
    exact (div_le_iff₀ he).mp (hl i)
  rw [Finset.mul_sum]
  have hterm : ∀ i, (k:ℝ) * (p i ^ 2 / L i) ≤ p i * U / (1-2*δ) := by
    intro i
    have hLi : 0 < (L i:ℝ) := by exact_mod_cast (show 0 < L i by unfold L; omega)
    rw [← mul_div_assoc,div_le_div_iff₀ hLi ha]
    linarith only [mul_le_mul_of_nonneg_right (hdiv i) (hp i)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i).trans_eq ?_
  rw [← Finset.sum_div, ← Finset.sum_mul,sq]

lemma allocation_cap {b k:ℕ} (L:Fin b → ℕ) {M δ:ℝ} (hd:0 < δ)
    (hl:∀ i, 0 < L i ∧ δ * k / b ≤ L i) {w:Fin b → ℝ} (hw:∀ i, 0 ≤ w i)
    (hM:∑ i, w i ≤ M) :
    (k:ℝ) * (∑ i, w i ^ 2 / L i) ≤ b * M^2 / δ := by
  have hn := (Finset.sum_nonneg fun i _ => hw i).trans hM
  have ht : ∀ i, (k:ℝ) * (w i^2 / L i) ≤ (w i) * (b*M/δ) := by
    intro i
    have hwi := (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans hM
    have hLi : 0 < (L i:ℝ) := by exact_mod_cast (hl i).1
    have hbi : (0:ℝ) < b := by exact_mod_cast (show 0 < b from i.pos)
    have hstep := (div_le_iff₀ hbi).mp (hl i).2
    rw [sq,← mul_div_assoc, mul_left_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [div_le_div_iff₀ hLi hd]
    linarith only [mul_le_mul (show δ*k ≤ L i * (b:ℝ) from hstep) hwi (hw i)
      (by positivity)]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq (by ring)

lemma choose_share {M K e:ℝ} (hM:0 ≤ M) (hK:0 ≤ K) (he:0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ K*M →
      0 ≤ v → v ≤ u+δ*M → v^2/(1-2*δ) ≤ u^2 + e/2 := by
  let B := 2*(K*M)^2+2*(K*M)*M+M^2+e
  have hp : 0 < B := by unfold B; positivity
  let δ := min (1/4:ℝ) (e/2/B)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1/4 := min_le_left _ _
  have hb : δ*B ≤ e/2 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨δ,hd,hd',?_⟩
  intro u v hu hu' hv hv'
  apply (div_le_iff₀ (by linarith:0 < 1-2*δ)).mpr
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 2) hd.le
  have h₂ := mul_le_mul_of_nonneg_right hu' (mul_nonneg hd.le hM)
  have h₃ := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) (sq_nonneg M)
  unfold B at hb
  linarith only [hb,h₁,h₂,h₃,pow_le_pow_left₀ hv hv' 2]

lemma large_enough (s K T M U R:ℝ) (b:ℕ) {δ d e:ℝ}
    (hd:0 < d) (he:0 < e) (hδ:0 < δ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 2 * (b:ℝ) ≤ δ*k ∧
      T/k ≤ d ∧ R/k ≤ d ∧
      (k:ℝ) * (s * (R/k)^4) ≤ e/2 ∧
      (R/k)^4 + K*((T/k)*M) + K*(U/k) ≤ e := by
  have ht := tendsto_const_nhds (x := T) |>.div_atTop tendsto_natCast_atTop_atTop
  have hr := tendsto_const_nhds (x := R) |>.div_atTop tendsto_natCast_atTop_atTop
  have hu := tendsto_const_nhds (x := U) |>.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun k:ℕ => s*R*(R/k)^3) atTop (𝓝 0) := by
    simpa using (hr.pow 3).const_mul (s*R)
  have h₂ : Tendsto (fun k:ℕ => (R/k)^4 + K*((T/k)*M) + K*(U/k)) atTop (𝓝 0) := by
    simpa using ((hr.pow 4).add ((ht.mul_const M).const_mul K)).add (hu.const_mul K)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*b/δ)),
    ht.eventually (gt_mem_nhds hd),hr.eventually (gt_mem_nhds hd),
    h₁.eventually (gt_mem_nhds (half_pos he)),h₂.eventually (gt_mem_nhds he)]
    with k hk hb hT hR hp hc
  change 2*(b:ℝ)/δ ≤ k at hb
  refine ⟨hk, ?_, le_of_lt hT, le_of_lt hR, ?_, le_of_lt hc⟩
  · rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp hb
  change s*R*(R/k)^3 < e/2 at hp
  refine le_trans (le_of_eq ?_) hp.le
  field_simp

lemma split_indices {n k b:ℕ} (r:Fin n → ℝ) (hr:∀ i, 0 ≤ r i)
    {M δ:ℝ} (hM:1 ≤ M) (hs:∑ i, r i ≤ M) (hd:0 < δ)
    (hk:0 < k) (hb:2*(b:ℝ) ≤ δ*k) :
    ∃ S T : Finset (Fin n), Disjoint T S ∧ T ∪ S = Finset.univ ∧
      (∀ i ∈ S, r i ≤ (2*M/δ)/k) ∧ (∑ i ∈ S, r i^2) = lights k (2*M/δ) r ∧
      (T.card:ℝ) + ((1-δ)*k+b) ≤ k := by
  let S := Finset.univ.filter fun i => (k:ℝ)*r i ≤ 2*M/δ
  let T := Finset.univ \ S
  have ht : ∀ i ∈ T, (2*M/δ) ≤ (k:ℝ)*r i := by
    intro i hi
    have hh := (Finset.mem_sdiff.mp hi).2
    exact (lt_of_not_ge (fun h => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).le
  have hcnt := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hcnt
  have hs' := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun i _ _ => hr i)).trans hs
  have he := hcnt.trans (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _))
  rw [← mul_div_assoc,div_le_iff₀ hd] at he
  have hh : 2*(T.card:ℝ) ≤ δ*k := by
    apply le_of_mul_le_mul_right _ (show 0 < M by linarith)
    linarith only [he]
  refine ⟨S,T,Finset.disjoint_sdiff.symm,Finset.sdiff_union_of_subset
    (Finset.subset_univ _),?_,?_,by linarith only [hh,hb]⟩
  · intro i hi
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (Finset.mem_filter.mp hi).2
  exact Finset.sum_filter _ _

end Allocation

section Trim

variable {α:Type} {X:α → ℝ≥0} {z y:Chip α}
    {d γ:ℝ} {A H:Deck α}

def cut (X:α → ℝ≥0) (γ:ℝ) (z:Chip α) : Chip α :=
  (z.1, fun j => if γ ≤ Real.sqrt (Real.sqrt (X j:ℝ)) then z.2 j else 0)

lemma cut_nn (X:α → ℝ≥0) (γ:ℝ) (hz:0 ≤ z) : 0 ≤ cut X γ z :=
  ⟨hz.1, fun j => by
    change 0 ≤ if γ ≤ _ then z.2 j else 0
    split_ifs; exact hz.2 j; exact le_rfl⟩

lemma cut_le (X:α → ℝ≥0) (γ:ℝ) (hz:0 ≤ z) : cut X γ z ≤ z :=
  ⟨le_rfl,fun j => by
    change (if γ ≤ _ then z.2 j else 0) ≤ z.2 j
    split_ifs; exact le_rfl; exact hz.2 j⟩

lemma cut_add (X:α → ℝ≥0) (γ:ℝ) (z y:Chip α) :
    cut X γ (z+y) = cut X γ z + cut X γ y := by
  ext j <;> simp only [cut,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  split_ifs <;> simp

lemma cut_sum (X:α → ℝ≥0) (γ:ℝ) (A:Deck α) :
    (A.map (cut X γ)).sum = cut X γ A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [cut]; rfl
  | cons z A ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,ih,cut_add]

variable [Fintype α]

lemma Legal.cut_of (X:α → ℝ≥0) (γ:ℝ) (hz:Legal z) : Legal (cut X γ z) :=
  ⟨cut_nn X γ hz.1,(total_mono (cut_le X γ hz.1)).trans hz.2⟩

lemma Small.cut_of (γ:ℝ) (h:Small X d A) : Small X d (A.map (cut X γ)) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
  exact ⟨(h z hz).1.cut_of _ _,(weight_mono X (cut_le _ _ (h z hz).1.1)).trans (h z hz).2⟩

lemma cut_total (X:α → ℝ≥0) (γ:ℝ) (hz:0 ≤ z) :
    γ * total (cut X γ z) ≤ weight X (cut X γ z) := by
  rw [total,Finset.mul_sum,weight]
  refine le_add_of_nonneg_of_le hz.1 (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_comm]
  simp only [cut]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (hz.2 j)
  simp

lemma cut_tail (X:α → ℝ≥0) (z:Chip α) {γ t:ℝ} (ht:γ^4 < t) :
    upperTail X (cut X γ z) t = upperTail X z t := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cut]
  by_cases hx : t ≤ (X j:ℝ)
  · have hh : γ ≤ Real.sqrt (Real.sqrt (X j:ℝ)) :=
      Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by
        rw [← pow_mul]; exact ht.le.trans hx))
    rw [if_pos hh]
  rw [if_neg hx,mul_zero,mul_zero]

lemma bonus_mono (X:α → ℝ≥0) (h:y ≤ z) (t:ℝ) :
    bonus X y t ≤ bonus X z t :=
  add_le_add h.1 (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h.2 j) (le_max_right _ _))

lemma bonus_nn (X:α → ℝ≥0) (hz:0 ≤ z) (t:ℝ) : 0 ≤ bonus X z t :=
  add_nonneg hz.1 (Finset.sum_nonneg fun j _ => mul_nonneg (hz.2 j) (le_max_right _ _))

lemma bonus_anti (X:α → ℝ≥0) (hz:0 ≤ z) : Antitone (bonus X z) :=
  fun _ _ h => add_le_add_right (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left h _) le_rfl) (hz.2 j)) _

lemma act_slope (X:α → ℝ≥0) (hz:Legal z) : UnitSlope (actOf X z) := by
  constructor
  · intro s t hst
    have hh : ∀ j, z.2 j * max ((X j:ℝ)-s) 0 ≤
        z.2 j * max ((X j:ℝ)-t) 0 + z.2 j * (t-s) := by
      intro j
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hz.1.2 j)
      apply max_le
      · linarith only [le_max_left ((X j:ℝ)-t) 0]
      exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr hst)
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h
    have hl := mul_le_of_le_one_left (sub_nonneg.mpr hst) hz.2
    unfold actOf bonus
    unfold total at hl
    linarith only [hl,h]
  intro s t hst
  unfold actOf
  linarith only [bonus_anti X hz.1 hst]

lemma deckV_order (X:α → ℝ≥0) (c:ℝ) (P:Multiset (Chip α × Chip α))
    (h:∀ p ∈ P, Legal p.1 ∧ Legal p.2 ∧ p.1 ≤ p.2) :
    deckV X (P.map Prod.fst) c ≤ deckV X (P.map Prod.snd) c := by
  obtain ⟨Z,hZ⟩ := pile_enum P _ rfl
  have hh : ∀ i, Legal (Z i).1 ∧ Legal (Z i).2 ∧ (Z i).1 ≤ (Z i).2 :=
    fun i => h _ (by rw [← hZ]; exact pile_mem.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have he {β:Type} (f:Chip α × Chip α → β) :
      P.map f = pile (f ∘ Z) Finset.univ := by
    conv_lhs => rw [← hZ,pile,Multiset.map_map]
    rfl
  rw [he,he Prod.snd,deckV_pile,deckV_pile]
  refine flow_order (fun i => act_slope _ (hh i).1) (fun i => act_slope _ (hh i).2.1) ?_ _ _
  exact fun i x => add_le_add_right (bonus_mono _ (hh i).2.2 x) _

lemma deckV_cut (X:α → ℝ≥0) (c γ:ℝ) (hh:Valid H) (ha:Valid A) :
    deckV X (H + A.map (cut X γ)) c ≤ deckV X (H+A) c := by
  let P := H.map (fun x => (x,x)) + A.map (fun y => (cut X γ y,y))
  have hp : ∀ p ∈ P, Legal p.1 ∧ Legal p.2 ∧ p.1 ≤ p.2 := by
    intro p hp
    rcases Multiset.mem_add.mp hp with hi|hi
    · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hi
      exact ⟨hh x hx, hh x hx, le_rfl⟩
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hi
    exact ⟨(ha x hx).cut_of _ _, ha x hx, cut_le _ _ (ha x hx).1⟩
  simpa [P,Function.comp_def,Multiset.map_id'] using deckV_order X c P hp

lemma tail_nn (X:α → ℝ≥0) (hz:0 ≤ z) (t:ℝ) : 0 ≤ upperTail X z t :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hz.2 j) (by split_ifs <;> simp)

lemma tail_le (X:α → ℝ≥0) (hz:0 ≤ z) (t:ℝ) : upperTail X z t ≤ total z :=
  Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hz.2 j) (by split_ifs <;> simp)

def survive (X:α → ℝ≥0) (A:Deck α) (t:ℝ) : ℝ :=
  (A.map (fun z => 1 - upperTail X z t)).prod

lemma survive_range (X:α → ℝ≥0) (t:ℝ) (ha:Valid A) :
    0 ≤ survive X A t ∧ survive X A t ≤ 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [survive]
  | cons z A ih =>
    obtain ⟨hz,hA⟩ := valid_cons.mp ha
    rw [survive,Multiset.map_cons, Multiset.prod_cons]
    have hn := sub_nonneg.mpr ((tail_le X hz.1 t).trans hz.2)
    exact ⟨mul_nonneg hn (ih hA).1,mul_le_one₀ (sub_le_self _ (tail_nn X hz.1 t))
      (ih hA).1 (ih hA).2⟩

lemma tail_measurable (X:α → ℝ≥0) (z:Chip α) : Measurable (upperTail X z) := by
  unfold upperTail
  refine Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma survive_measurable (X:α → ℝ≥0) (A:Deck α) : Measurable (survive X A) := by
  unfold survive
  induction A using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.prod_zero]; exact measurable_const
  | cons z A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (measurable_const.sub (tail_measurable X z)).mul ih

lemma prob_int (X:α → ℝ≥0) (ha:Valid A) :
    IntegrableOn (fun t => 1 - survive X A t) (Set.Ioc 0 1) := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioc])
    (measurable_const.sub (survive_measurable X A)).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun t => ?_
  have hh := survive_range X t ha
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hh.2)]
  exact sub_le_self _ hh.1

lemma survive_cut (X:α → ℝ≥0) (H A:Deck α) {γ t:ℝ} (ht:γ^4 < t) :
    survive X (H + A.map (cut X γ)) t = survive X (H+A) t := by
  simp only [survive,Multiset.map_add,Multiset.map_map,Function.comp_def,fun z => cut_tail X z ht]

lemma deckD_cut (X:α → ℝ≥0) (γ:ℝ) (hh:Valid H) (ha:Valid A) :
    deckD X (H+A) - deckD X (H + A.map (cut X γ)) ≤ γ^4 := by
  have hc : Valid (A.map (cut X γ)) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact (ha z hz).cut_of _ _
  have hs : ((H+A.map (cut X γ)).map Prod.fst).sum = ((H+A).map Prod.fst).sum := by
    simp only [Multiset.map_add,Multiset.map_map]; rfl
  rw [deckD,deckD,hs, add_sub_add_right_eq_sub]
  change (∫ t in Set.Ioc (0:ℝ) 1, 1-survive X (H+A) t) -
    (∫ t in Set.Ioc (0:ℝ) 1, 1-survive X (H+A.map (cut X γ)) t) ≤ _
  rw [← integral_sub (prob_int X (hh.add ha)) (prob_int X (hh.add hc))]
  let f := (Set.Ioc 0 (γ^4)).indicator (fun _ => (1:ℝ))
  have hi : IntegrableOn f (Set.Ioc 0 1) := by
    exact (integrableOn_const (by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
  refine le_trans (setIntegral_mono_on ((prob_int X (hh.add ha)).sub (prob_int X (hh.add hc)))
    hi measurableSet_Ioc ?_) ?_
  · intro t ht
    dsimp only [f]
    rcases le_or_gt t (γ^4) with h|h
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (γ^4) from ⟨ht.1,h⟩)]
      linarith only [(survive_range X t (hh.add ha)).1,(survive_range X t (hh.add hc)).2]
    rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 (γ^4) from fun he => h.not_ge he.2),
      survive_cut X H A h,sub_self]
  dsimp only [f]
  rw [setIntegral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one]
  refine (measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ioc])).trans ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]

lemma deckLoss_cut (X:α → ℝ≥0) (c γ:ℝ) {s:ℝ} (hs:0 ≤ s)
    (hh:Valid H) (ha:Valid A) :
    deckLoss X s c (H + A.map (cut X γ)) ≤ deckLoss X s c (H+A) + s*γ^4 := by
  unfold deckLoss
  linarith only [deckV_cut X c γ hh ha,mul_le_mul_of_nonneg_left (deckD_cut X γ hh ha) hs]

@[simp] theorem actOf_zero (X:α → ℝ≥0) : actOf X 0 = id := by
  funext t
  simp [actOf,bonus]

lemma flow_dummy_insert {ι:Type} [DecidableEq ι] {F:ι → ℝ → ℝ}
    (h:∀ i, UnitSlope (F i)) {i:ι} (he:F i = id) {S:Finset ι}
    (hi:i ∉ S) {t:ℝ} (ht:0 ≤ t) :
    flow F (insert i S) t = flow F S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [flow_insert _ hi,he,Function.id_comp]
    conv_rhs => rw [flow_dummy h S ht]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold av
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [Function.comp_apply,ih _ (Finset.erase_ssubset hj)
      (Finset.notMem_mono (Finset.erase_subset _ _) hi) (mul_nonneg hu.1 ht)]

lemma deck_zero_label (X:α → ℝ≥0) (ha:Valid A) {c:ℝ} (hc:0 ≤ c) :
    deckV X (0 ::ₘ A) c = deckV X A c := by
  obtain ⟨Z,hZ⟩ := pile_enum (0 ::ₘ A) _ rfl
  have hh : Valid (pile Z Finset.univ) := hZ.symm ▸ valid_cons.mpr ⟨legal_zero,ha⟩
  have he : (0:Chip α) ∈ pile Z Finset.univ := by rw [hZ]; simp
  obtain ⟨i,hi,hz⟩ := pile_mem.mp he
  let S := Finset.univ.erase i
  have hm : pile Z (insert i S) = 0 ::ₘ A := by rw [Finset.insert_erase hi]; exact hZ
  have hs := hm
  rw [pile_insert _ (Finset.notMem_erase i _), hz] at hs
  have hs' : pile Z S = A := by simpa [S] using hs
  rw [← hm]
  conv_rhs => rw [← hs']
  rw [deckV_pile,deckV_pile]
  exact flow_dummy_insert (fun j => act_slope _ (hh.of_pile (Finset.mem_univ _)))
    (by rw [hz,actOf_zero]) (Finset.notMem_erase _ _) hc

@[simp] theorem deckD_zero_label (X:α → ℝ≥0) (A:Deck α) :
    deckD X (0 ::ₘ A) = deckD X A := by
  simp [deckD,upperTail]

lemma pad_deck (X:α → ℝ≥0) (s:ℝ) {c:ℝ} (hc:0 ≤ c) (ha:Valid A)
    {k:ℕ} (hk:A.card ≤ k) :
    ∃ B : Deck α, B.card = k ∧ Valid B ∧ B.sum = A.sum ∧
      deckD X B = deckD X A ∧ deckLoss X s c B = deckLoss X s c A := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨A,rfl,ha,rfl,rfl,rfl⟩
  | succ k _ ih =>
    obtain ⟨B,hB,hv,hs,hd,hl⟩ := ih
    refine ⟨0 ::ₘ B, by simp [hB],valid_cons.mpr ⟨legal_zero,hv⟩,by simp [hs],by simp [hd],?_⟩
    rw [← hl,deckLoss,deckLoss,deckD_zero_label,deck_zero_label X hv hc]

end Trim

section Twins

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {z x W:Chip α}
    {d K k C:ℝ} {A B R:Deck α} {P:Chip α → Prop} {J:Deck α → ℝ}

/-- The sharp estimate only needs a binary split into equal halves. -/
def TwinLe (X:α → ℝ≥0) (d:ℝ) (W:Chip α) (P:Chip α → Prop)
    (J:Deck α → ℝ) (K:ℝ) : Prop :=
  ∀ (x:Chip α) (B:Deck α), 0 ≤ x → P x →
    Small X d ((x+x) ::ₘ B) → (x+x) + B.sum = W →
    J ((x+x) ::ₘ B) - J (x ::ₘ x ::ₘ B) ≤ 2*K*weight X x*weight X x

lemma TwinLe.repeated (h:TwinLe X d W P J K) (hx:0 ≤ x) (hP:P x)
    (n:ℕ) (hA:Small X d (Multiset.replicate n (x+x)+B))
    (hw:(Multiset.replicate n (x+x)+B).sum = W) :
    J (Multiset.replicate n (x+x)+B) - J (Multiset.replicate (2*n) x+B) ≤
      (n:ℝ)*(2*K*weight X x*weight X x) := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ,Multiset.cons_add] at hA hw ⊢
    rw [Multiset.sum_cons] at hw
    have hh := h x _ hx hP hA hw
    have he := (small_cons.mp hA).1
    have hl := le_add_of_nonneg_right (a := x) hx
    have hs : Legal x ∧ weight X x ≤ d :=
      ⟨⟨hx,(total_mono hl).trans he.1.2⟩,(weight_mono X hl).trans he.2⟩
    have hc : Small X d (Multiset.replicate n (x+x)+(x ::ₘ x ::ₘ B)) := by
      rw [Multiset.add_cons,Multiset.add_cons]
      exact small_cons.mpr ⟨hs,small_cons.mpr ⟨hs,(small_cons.mp hA).2⟩⟩
    have hw' : (Multiset.replicate n (x+x)+(x ::ₘ x ::ₘ B)).sum = W := by
      rw [Multiset.add_cons,Multiset.add_cons,Multiset.sum_cons,Multiset.sum_cons,← add_assoc,hw]
    have hi := ih hc hw'
    simp only [Multiset.add_cons] at hi
    rw [Nat.mul_succ,Multiset.replicate_succ,Multiset.replicate_succ,Multiset.cons_add,
      Multiset.cons_add,Nat.cast_succ]
    linarith only [hh,hi]

omit [Fintype α] in
lemma piece_double (n:ℕ) (z:Chip α) :
    piece (2*n) z + piece (2*n) z = piece n z := by
  rw [piece,piece,← add_smul,Nat.cast_mul,Nat.cast_ofNat,mul_inv]
  congr 1
  ring

lemma TwinLe.refine (h:TwinLe X d W P J K) (hp:ClosedMix P)
    (hz:0 ≤ z) (hpz:P z) {n:ℕ} (hn:0 < n)
    (hA:Small X d (copies n z+B)) (hw:(copies n z+B).sum = W) :
    Small X d (copies (2*n) z+B) ∧
    J (copies n z+B) - J (copies (2*n) z+B) ≤
      K*((weight X z)^2/n - (weight X z)^2/(2*n:ℝ)) := by
  have hh := h.repeated (B := B) (piece_nn (2*n) hz)
    (hp.scale (by positivity:0 ≤ (↑(2*n : ℕ):ℝ)⁻¹) hpz) n
  rw [piece_double] at hh
  have hh' := hh hA hw
  rw [piece_weight,Nat.cast_mul,Nat.cast_ofNat] at hh'
  refine ⟨?_,hh'.trans_eq (by field_simp; ring)⟩
  refine Small.add ?_ hA.right
  intro y hy
  rw [copies,Multiset.mem_replicate] at hy
  have he := hA.left (piece n z) (Multiset.mem_replicate.mpr ⟨hn.ne',rfl⟩)
  have hl := le_add_of_nonneg_right (a := piece (2*n) z) (piece_nn (2*n) hz)
  rw [piece_double] at hl
  rw [hy.2]
  exact ⟨⟨piece_nn _ hz,(total_mono hl).trans he.1.2⟩,(weight_mono X hl).trans he.2⟩

lemma TwinLe.many (h:TwinLe X d W P J K) (hp:ClosedMix P)
    (hz:0 ≤ z) (hpz:P z) {n:ℕ} (hn:0 < n)
    (hA:Small X d (copies n z+B)) (hw:(copies n z+B).sum = W) (m:ℕ) :
    ∃ k : ℕ, m < k ∧ Small X d (copies k z+B) ∧
      J (copies n z+B) - J (copies k z+B) ≤ K*((weight X z)^2/n - (weight X z)^2/k) := by
  induction m with
  | zero => exact ⟨n,hn,hA,by simp⟩
  | succ m ih =>
    obtain ⟨k,hk,hS,hj⟩ := ih
    have hk' : 0 < k := by omega
    have hw' : (copies k z+B).sum = W := by
      rw [Multiset.sum_add,copies_sum hn] at hw
      rw [Multiset.sum_add,copies_sum hk',hw]
    obtain ⟨hs,hh⟩ := h.refine hp hz hpz hk' hS hw'
    refine ⟨2*k,by omega,hs,?_⟩
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hj,hh]

omit [Fintype α] in
lemma ClosedMix.any : ClosedMix (fun _:Chip α => True) := ⟨trivial,by simp,by simp⟩

omit [Fintype α] in
lemma enough_copies (a w:ℝ) {e:ℝ} (he:0 < e) :
    ∃ m : ℕ, ∀ k : ℕ, m < k → a*(w^2/k) < e := by
  obtain ⟨m,hm⟩ := exists_nat_gt (a*w^2/e)
  refine ⟨m,fun k hk => ?_⟩
  have hh : 0 < k := by omega
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm e]
  exact (div_lt_iff₀ he).mp (hm.trans (by exact_mod_cast hk))

lemma twin_rebalance {a b:ℝ} {n:ℕ} (ha:0 ≤ a) (hb:0 ≤ b)
    (hp:ClosedMix P) (h:∀ z ∈ A, P z) (hn:0 < n)
    (hA:Small X d (A+B)) (hC:Small X d (balanced n A)) (hw:(A+B).sum = W)
    (hup:TwinLe X d W P J a) (habs:MergeLe X d W (fun _ => True) J b)
    (hlo:MergeLe X d W (fun _ => True) (fun R => -J R) b) :
    J (balanced n A + B) - J (A+B) ≤
      a * ((weight X A.sum)^2/n) + b * squares X A := by
  by_cases hem : A.card = 0
  · rw [Multiset.card_eq_zero.mp hem]
    simp [balanced]
  have hw' : (balanced n A + B).sum = W := by
    rw [Multiset.sum_add,balanced_sum hn,← Multiset.sum_add,hw]
  rw [balanced,if_neg hem] at hw' hC ⊢
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨m,hm⟩ := enough_copies b (weight X A.sum) he
  obtain ⟨k,hk,hs,hj⟩ := hup.many hp hA.left.nonneg (hp.sum h) hn (hC.add hA.right) hw' m
  have hk' : 0 < k := by omega
  have hc : Small X d (balanced k A) := by rw [balanced,if_neg hem]; exact hs.left
  have hh := rebalance hb hb ClosedMix.any (fun _ _ => trivial) hk' hA hc hw habs hlo
  rw [balanced,if_neg hem] at hh
  have ht : 0 ≤ a*((weight X A.sum)^2/k) := by positivity
  linarith only [ht,hj,hh,hm k hk]

/-- Positive local costs can all be charged to the starting loss.
Labels whose costs may be negative are left untouched. -/
lemma twin_charge_selected {W:Chip α} {J:Deck α → ℝ} {a:Chip α → ℝ}
    (hn:∀ R, Small X d R → R.sum = W → 0 ≤ J R)
    (hA:Small X d (A+B)) (hw:(A+B).sum = W)
    (hh:∀ z ∈ A, a z = 0 ∨ ∃ P : Chip α → Prop, ClosedMix P ∧ P z ∧
       TwinLe X d W P (fun R => -J R) (-(a z)^2)) :
    (A.map (fun z => (a z * weight X z)^2)).sum ≤ J (A+B) := by
  induction A using Multiset.induction_on generalizing B with
  | empty => simpa only [Multiset.map_zero,Multiset.sum_zero] using hn _ hA hw
  | cons z A ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have hz := hh _ (Multiset.mem_cons_self _ _)
    have ih' := fun {R} (h:Small X d (A+R)) (he:(A+R).sum = W) =>
      ih h he (fun y hy => hh _ (Multiset.mem_cons_of_mem hy))
    rw [Multiset.cons_add] at hA hw ⊢
    rcases hz with hz|⟨P,hp,hz,hf⟩
    · rw [hz,zero_mul,zero_pow (by decide:2 ≠ 0),zero_add,
        ← Multiset.add_cons]
      rw [← Multiset.add_cons] at hA hw
      exact ih' hA hw
    apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨m,hm⟩ := enough_copies ((a z)^2) (weight X z) he
    have hc : copies 1 z = {z} := by simp [copies,piece]
    have hnz := (small_cons.mp hA).1.1.1
    rw [← Multiset.singleton_add,← hc] at hA hw ⊢
    obtain ⟨k,hk,hnew,hl⟩ := hf.many hp hnz hz (by decide:0 < 1) hA hw m
    have hk' : 0 < k := by omega
    have heq : copies k z + (A+B) = A+(copies k z+B) := add_left_comm _ _ _
    have hwe : (copies k z + (A+B)).sum = W := by
      rw [Multiset.sum_add,copies_sum hk']
      rwa [Multiset.sum_add,copies_sum (by decide:0 < 1)] at hw
    rw [heq] at hnew hwe hl
    have hi := ih' hnew hwe
    rw [Nat.cast_one,div_one] at hl
    linarith only [hl,hi,hm k hk]

lemma twin_rebalance_many {ι:Type} (f:ι → Deck α) (L:ι → ℕ) (T:Finset ι)
    {W:Chip α} {J:Deck α → ℝ} {a:ι → ℝ} {b:ℝ} {P:ι → Chip α → Prop}
    (ha:∀ i, 0 ≤ a i) (hb:0 ≤ b)
    (hp:∀ i, ClosedMix (P i)) (h:∀ i, ∀ z ∈ f i, P i z) (hk:∀ i, 0 < L i)
    (hA:Small X d ((∑ i ∈ T, f i)+B)) (hC:∀ i, Small X d (balanced (L i) (f i)))
    (hw:((∑ i ∈ T, f i)+B).sum = W)
    (hup:∀ i, TwinLe X d W (P i) J (a i))
    (habs:MergeLe X d W (fun _ => True) J b)
    (hlo:MergeLe X d W (fun _ => True) (fun R => -J R) b) :
    J ((∑ i ∈ T, balanced (L i) (f i))+B) - J ((∑ i ∈ T, f i)+B) ≤
      (∑ i ∈ T, a i * ((weight X (f i).sum)^2/L i)) + b * squares X (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on generalizing B with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi] at hA hw
    rw [add_assoc] at hA hw
    have hu := twin_rebalance (ha i) hb (hp i) (h i) (hk i) hA (hC i) hw (hup i) habs hlo
    have hnew := (hC i).add hA.right
    have hwe : (balanced (L i) (f i) + ((∑ j ∈ T, f j)+B)).sum = W := by
      rw [Multiset.sum_add,balanced_sum (hk i),← Multiset.sum_add,hw]
    rw [add_left_comm (balanced _ _)] at hnew hwe hu
    have hh := ih hnew hwe
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,sq_add,
      add_assoc (balanced _ _), add_left_comm (balanced _ _),add_assoc (f i)]
    linarith only [hu,hh]

end Twins

section Rates

variable {α:Type} {X:α → ℝ≥0}
  {W:Chip α} {A H:Deck α} {s c K δ d γ M:ℝ} {b k:ℕ}

section
variable [Fintype α]

/-- Information needed about a *single* merger. The class of a label is
fixed before any of the mergers. Prices are square roots of costs. -/
structure Rates (X:α → ℝ≥0) (H:Deck α) (W:Chip α)
    (s c K δ d γ:ℝ) (b:ℕ) where
  group : Chip α → Fin b
  test : Fin b → Chip α → Prop
  closed : ∀ i, ClosedMix (test i)
  price : Fin b → ℝ
  price_nn : ∀ i, 0 ≤ price i
  earn : Chip α → ℝ
  earn_nn : ∀ z, 0 ≤ earn z
  earn_le : ∀ z, earn z ≤ K
  relate : ∀ z, Legal z →
    price (group z) * weight X (cut X γ z) ≤ (earn z + δ) * weight X z
  trim : ∀ z, Legal z → test (group z) (cut X γ z)
  credit : ∀ z, Legal z → earn z ≠ 0 → ∃ P : Chip α → Prop, ClosedMix P ∧ P z ∧
    TwinLe X d W P (fun R => -deckLoss X s c (H+R)) (-(earn z)^2)
  debit : ∀ i, TwinLe X d (cut X γ W) (test i)
    (fun R => deckLoss X s c (H+R)) ((price i)^2)
  forward : MergeLe X d (cut X γ W) (fun _ => True) (fun R => deckLoss X s c (H+R)) K
  reverse : MergeLe X d (cut X γ W) (fun _ => True) (fun R => -deckLoss X s c (H+R)) K
  dpos : MergeLe X d (cut X γ W) (fun _ => True) (fun R => deckD X (H+R)) K
  dneg : MergeLe X d (cut X γ W) (fun _ => True) (fun R => -deckD X (H+R)) K

def LocalEstimate (s M c:ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
  ∃ (d:ℝ) (b:ℕ), 0 < d ∧ 0 < b ∧
  ∀ (α:Type) [Fintype α] (X:α → ℝ≥0), (∀ j, X j ≤ 1) →
  ∀ (H:Deck α) (W:Chip α) (γ:ℝ), Valid H → 0 ≤ W →
    weight X H.sum + weight X W ≤ M → 0 < γ → γ ≤ d →
    Nonempty (Rates X H W s c K δ d γ b)

def charge (p:Rates X H W s c K δ d γ b) (z:Chip α) : ℝ :=
  p.earn z * weight X z

lemma Rates.charge_le (p:Rates X H W s c K δ d γ b) (z:Chip α) (hz:0 ≤ z) :
    0 ≤ charge p z ∧ charge p z ≤ K * weight X z :=
  ⟨mul_nonneg (p.earn_nn _) (weight_nn X hz),
   mul_le_mul_of_nonneg_right (p.earn_le _) (weight_nn X hz)⟩

lemma Rates.charge_sq (p:Rates X H A.sum s c K δ d γ b)
    (hn:∀ R : Deck α, Valid R → 0 ≤ deckLoss X s c R)
    (hH:Valid H) (hA:Small X d A) :
    (A.map (fun z => (charge p z)^2)).sum ≤ deckLoss X s c (H+A) := by
  have hc : ∀ z ∈ A, p.earn z = 0 ∨
      ∃ P : Chip α → Prop, ClosedMix P ∧ P z ∧
        TwinLe X d A.sum P (fun R => -deckLoss X s c (H+R)) (-(p.earn z)^2) := by
    intro z hz
    by_cases h : p.earn z = 0
    · exact Or.inl h
    exact Or.inr (p.credit z (hA.valid _ hz) h)
  have he := twin_charge_selected (a := fun z => p.earn z)
    (J := fun R => deckLoss X s c (H+R)) (X := X) (W := A.sum) (d := d)
    (fun _ hh _ => hn _ (hH.add hh.valid)) (A := A) (B := 0)
    (by simpa) (by simp) hc
  simpa only [add_zero,charge] using he

end

def bucket (X:α → ℝ≥0) (γ:ℝ) (group:Chip α → Fin b)
    (A:Deck α) (i:Fin b) : Deck α :=
  (A.filter fun z => group z = i).map (cut X γ)

lemma bucket_sum (X:α → ℝ≥0) (γ:ℝ) (g:Chip α → Fin b) (A:Deck α) :
    (∑ i, bucket X γ g A i) = A.map (cut X γ) := by
  induction A using Multiset.induction_on with
  | empty => simp [bucket]
  | cons z A ih =>
    have hh : ∀ i, bucket X γ g (z ::ₘ A) i =
        (if g z = i then {cut X γ z} else 0) + bucket X γ g A i := by
      intro i
      simp only [bucket,Multiset.filter_cons,Multiset.map_add]
      split_ifs <;> simp
    simp only [hh, Finset.sum_add_distrib,ih,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Multiset.map_cons, Multiset.singleton_add]

lemma sum_decks {ι:Type} (T:Finset ι) (f:ι → Deck α) :
    (∑ i ∈ T, f i).sum = ∑ i ∈ T, (f i).sum := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,Multiset.sum_add,ih]

variable [Fintype α]

lemma bucket_weight (X:α → ℝ≥0) (γ:ℝ) (g:Chip α → Fin b)
    (a:Fin b → ℝ) (A:Deck α) :
    (∑ i, a i * weight X (bucket X γ g A i).sum) =
      (A.map (fun z => a (g z) * weight X (cut X γ z))).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [bucket]
  | cons z A ih =>
    have hh : ∀ i, a i * weight X (bucket X γ g (z ::ₘ A) i).sum =
        (if g z = i then a i * weight X (cut X γ z) else 0) +
          a i * weight X (bucket X γ g A i).sum := by
      intro i
      simp only [bucket,Multiset.filter_cons,Multiset.map_add,Multiset.sum_add,weight_add,mul_add]
      split_ifs <;> simp
    simp only [hh,Finset.sum_add_distrib,ih,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Multiset.sum_cons, Multiset.map_cons]

lemma Rates.bucket_charge (p:Rates X H A.sum s c K δ d γ b)
    (hd:0 ≤ δ) (hA:Small X d A) (hM:weight X A.sum ≤ M) :
    (∑ i, (p.price i) * weight X (bucket X γ p.group A i).sum) ≤
       (A.map (charge p)).sum + δ*M := by
  rw [bucket_weight X γ p.group (fun i => p.price i)]
  refine le_trans (Multiset.sum_map_le_sum_map _
    (fun z => charge p z + δ * weight X z) ?_) ?_
  · intro z hz
    simpa only [add_mul,charge] using p.relate z (hA.valid z hz)
  rw [Multiset.sum_map_add, Multiset.sum_map_mul_left,← weight_deck]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hM hd) _

lemma Rates.bucket_tests (p:Rates X H A.sum s c K δ d γ b)
    (hA:Small X d A) (i:Fin b) (z:Chip α) (hz:z ∈ bucket X γ p.group A i) :
    p.test i z ∧ 0 ≤ z := by
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨hy,hi⟩ := Multiset.mem_filter.mp hy
  rw [← hi]
  exact ⟨p.trim _ (hA.valid y hy),cut_nn X γ (hA.valid y hy).1⟩

lemma Rates.bucket_cap (p:Rates X H A.sum s c K δ d γ b)
    (hA:Small X d A) (hM:weight X A.sum ≤ M) :
    (∑ i, weight X (bucket X γ p.group A i).sum) ≤ M := by
  rw [← weight_sum, ← sum_decks, bucket_sum, cut_sum]
  exact (weight_mono X (cut_le X γ hA.nonneg)).trans hM

lemma Rates.rebuilt_small (p:Rates X H A.sum s c K δ d γ b)
    (hA:Small X d A) (hM:weight X A.sum ≤ M)
    {L:Fin b → ℕ} (hL:∀ i, 0 < L i ∧ M ≤ γ * L i) (hγ:0 < γ) (hγ':γ ≤ d)
    (i:Fin b) : Small X d (balanced (L i) (bucket X γ p.group A i)) := by
  have hh : ∀ j, 0 ≤ (bucket X γ p.group A j).sum := fun j =>
    Multiset.sum_nonneg fun z hz => (p.bucket_tests hA j z hz).2
  have hu := (Finset.single_le_sum (f := fun j => weight X (bucket X γ p.group A j).sum)
    (fun j _ => weight_nn X (hh j)) (Finset.mem_univ i)).trans (p.bucket_cap hA hM)
  refine balanced_small (hh i) (hL i).1 ?_ (hu.trans ((hL i).2.trans
    (mul_le_mul_of_nonneg_right hγ' (Nat.cast_nonneg _))))
  apply le_of_mul_le_mul_left _ hγ
  refine le_trans ?_ (hu.trans (hL i).2)
  rw [bucket,cut_sum]
  exact cut_total _ _ (Multiset.sum_nonneg fun z hz =>
    (hA.valid z (Multiset.mem_filter.mp hz).1).1)

lemma weight_charge (p:Rates X H A.sum s c K δ d γ b) (hA:Small X d A)
    (hM:weight X A.sum ≤ M) (hK:0 ≤ K) :
    0 ≤ (A.map (charge p)).sum ∧ (A.map (charge p)).sum ≤ K*M := by
  constructor
  · refine Multiset.sum_nonneg ?_
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact (p.charge_le y (hA.valid y hy).1).1
  refine le_trans (Multiset.sum_map_le_sum_map _ (fun z => K * weight X z)
    (fun z hz => (p.charge_le z (hA.valid z hz).1).2)) ?_
  rw [Multiset.sum_map_mul_left,← weight_deck]
  exact mul_le_mul_of_nonneg_left hM hK

lemma cut_squares (X:α → ℝ≥0) (γ:ℝ) (ha:Valid A) :
    squares X (A.map (cut X γ)) ≤ squares X A := by
  rw [squares,Multiset.map_map]
  exact Multiset.sum_map_le_sum_map _ _ fun z hz =>
    pow_le_pow_left₀ (weight_nn X (cut_nn X γ (ha z hz).1))
      (weight_mono X (cut_le X γ (ha z hz).1)) _

lemma Rates.rebuilt_loss (p:Rates X H A.sum s c K δ d γ b)
    (hK:0 ≤ K) (hs:0 ≤ s) (hH:Valid H) (hA:Small X d A)
    {L:Fin b → ℕ} (hL:∀ i, 0 < L i)
    (ht:∀ i, Small X d (balanced (L i) (bucket X γ p.group A i))) :
    deckLoss X s c (H+∑ i, balanced (L i) (bucket X γ p.group A i)) ≤
      deckLoss X s c (H+A) + s*γ^4 +
      (∑ i, ((p.price i) * weight X (bucket X γ p.group A i).sum)^2/L i) +
      K * squares X A := by
  let f := bucket X γ p.group A
  have hh : Small X d ((∑ i, f i)+(0:Deck α)) := by
    rw [add_zero,show (∑ i, f i) = _ from bucket_sum X γ p.group A]
    exact hA.cut_of γ
  have hw : ((∑ i, f i)+(0:Deck α)).sum = cut X γ A.sum := by
    rw [add_zero,show (∑ i, f i) = _ from bucket_sum X γ p.group A,cut_sum]
  have hl := twin_rebalance_many f L Finset.univ (J := fun R => deckLoss X s c (H+R))
    (a := fun i => (p.price i)^2) (fun i => sq_nonneg _) hK p.closed
    (fun i z hz => (p.bucket_tests hA i z hz).1) hL hh ht hw p.debit p.forward p.reverse
  simp only [f,add_zero,bucket_sum,← mul_div_assoc,← mul_pow] at hl
  have hc := mul_le_mul_of_nonneg_left (cut_squares X γ hA.valid) hK
  linarith only [hl,hc,deckLoss_cut X c γ hs hH hA.valid]

lemma Rates.rebuilt_cost (p:Rates X H A.sum s c K δ d γ b)
    (hK:0 ≤ K) (hH:Valid H) (hA:Small X d A)
    {L:Fin b → ℕ} (hL:∀ i, 0 < L i)
    (ht:∀ i, Small X d (balanced (L i) (bucket X γ p.group A i))) :
    deckD X (H+A) - deckD X (H+∑ i, balanced (L i) (bucket X γ p.group A i)) ≤
      γ^4 + K * squares X A +
      K * (∑ i, (weight X (bucket X γ p.group A i).sum)^2/L i) := by
  let f := bucket X γ p.group A
  have hh : Small X d ((∑ i, f i)+(0:Deck α)) := by
    rw [add_zero,show (∑ i, f i) = _ from bucket_sum X γ p.group A]
    exact hA.cut_of γ
  have hw : ((∑ i, f i)+(0:Deck α)).sum = cut X γ A.sum := by
    rw [add_zero,show (∑ i, f i) = _ from bucket_sum X γ p.group A,cut_sum]
  have hpos : MergeLe X d (cut X γ A.sum) (fun _ => True) (fun R => - -deckD X (H+R)) K :=
    by simpa only [neg_neg] using p.dpos
  have hl := rebalance_many f L Finset.univ (J := fun R => -deckD X (H+R))
    (a := fun _ => K) (fun _ => hK) hK p.closed
    (fun i z hz => (p.bucket_tests hA i z hz).1) hL hh ht hw
    (fun _ => p.dneg.weaken fun _ _ => trivial) hpos
  simp only [f,add_zero,bucket_sum,← Finset.mul_sum] at hl
  have hc := mul_le_mul_of_nonneg_left (cut_squares X γ hA.valid) hK
  linarith only [hl,hc,deckD_cut X γ hH hA.valid]

end Rates

section Regroup

variable {α:Type} [Fintype α] {X:α → ℝ≥0}
  {A H:Deck α} {s c K δ d γ M T e:ℝ} {b k:ℕ}

lemma Rates.rebuilt_size (p:Rates X H A.sum s c K δ d γ b)
    (hA:Small X d A) (L:Fin b → ℕ) (hL:∀ i, 0 < L i) :
    weight X (H + ∑ i, balanced (L i) (bucket X γ p.group A i)).sum ≤
      weight X H.sum + weight X A.sum := by
  rw [Multiset.sum_add,weight_add,sum_decks]
  rw [Finset.sum_congr rfl (fun i _ => balanced_sum (hL i) (bucket X γ p.group A i))]
  rw [← sum_decks,bucket_sum,cut_sum]
  exact add_le_add_right (weight_mono X (cut_le X γ hA.nonneg)) _

lemma Rates.construct (p:Rates X H A.sum s c K δ d γ b)
    (hs:0 ≤ s) (hK:1 ≤ K) (hH:Valid H) (hA:Small X d A)
    (hM:weight X H.sum + weight X A.sum ≤ M)
    (hcap:squares X A ≤ T/k*M)
    (hn:0 ≤ deckLoss X s c (H+A))
    (hk:0 < k) (hb:0 < b) (hd:0 < δ) (hd':δ ≤ 1/4) (hγ:0 < γ) (hγ':γ ≤ d)
    (he:γ*(δ*k/b) = M)
    (hcard:(H.card:ℝ) + ((1-δ)*k+b) ≤ k)
    (hsum:∀ u v : ℝ, 0 ≤ u → u ≤ K*M →
      0 ≤ v → v ≤ u+δ*M → v^2/(1-2*δ) ≤ u^2 + e/2)
    (hsmall:(k:ℝ)*(s*γ^4) ≤ e/2)
    (hfee:γ^4 + K*((T/k)*M) + K*((b*M^2/δ)/k) ≤ e) :
    ∃ B : Deck α, B.card ≤ k ∧ Valid B ∧ weight X B.sum ≤ M ∧
      deckD X (H+A) - e ≤ deckD X B ∧
      (k:ℝ) * deckLoss X s c B ≤ (A.map (charge p)).sum ^ 2 + e +
        K * (k * deckLoss X s c (H+A) + k * squares X A) := by
  let f := bucket X γ p.group A
  let w := fun i => weight X (f i).sum
  let r := fun i => p.price i * w i
  have hK' := zero_le_one.trans hK
  have hwm : weight X A.sum ≤ M := (le_add_of_nonneg_left
    (weight_nn X (Multiset.sum_nonneg fun z hz => (hH z hz).1))).trans hM
  have hw : ∀ i, 0 ≤ w i := fun i => weight_nn X (Multiset.sum_nonneg
    fun z hz => (p.bucket_tests hA i z hz).2)
  have hr : ∀ i, 0 ≤ r i := fun i => mul_nonneg (p.price_nn _) (hw i)
  obtain ⟨L,hL,hcost,halloc⟩ := allocate r hr hb hk hd hd'
  have hL' := fun i => (hL i).1
  have ht := p.rebuilt_small hA hwm (L := L) (fun i => ⟨hL' i,
    he.symm.trans_le (mul_le_mul_of_nonneg_left (hL i).2 hγ.le)⟩) hγ hγ'
  let B := H + ∑ i, balanced (L i) (f i)
  have hne := weight_charge p hA hwm hK'
  have hup := halloc.trans (hsum _ _ hne.1 hne.2 (Finset.sum_nonneg fun i _ => hr i)
    (p.bucket_charge hd.le hA hwm))
  refine ⟨B,?_,hH.add ?_,(p.rebuilt_size hA L hL').trans hM,?_,?_⟩
  · have hc : (B.card:ℝ) ≤ k := by
      unfold B
      rw [Multiset.card_add,Multiset.card_sum,Nat.cast_add,Nat.cast_sum]
      exact (add_le_add_right ((Finset.sum_le_sum fun i _ =>
        Nat.cast_le.mpr (balanced_card (L i) (f i))).trans hcost) _).trans hcard
    exact_mod_cast hc
  · intro z hz
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hz
    exact (ht i).valid z hi
  · have hh := p.rebuilt_cost hK' hH hA hL' ht
    have hu := allocation_cap L hd hL hw (p.bucket_cap hA hwm)
    have hkl : (0:ℝ) < k := by exact_mod_cast hk
    have hb' : (∑ i, w i ^ 2 / L i) ≤ b * M^2 / δ / k :=
      (le_div_iff₀ hkl).mpr (by rw [mul_comm]; exact hu)
    apply sub_le_comm.mpr
    exact hh.trans ((add_le_add (add_le_add_right
      (mul_le_mul_of_nonneg_left hcap hK') _) (mul_le_mul_of_nonneg_left hb' hK')).trans hfee)
  have hl := p.rebuilt_loss hK' hs hH hA hL' ht
  have hk' : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hbase := le_mul_of_one_le_left (mul_nonneg hk' hn) hK
  change (k:ℝ) * (∑ i, (p.price i * weight X (bucket X γ p.group A i).sum)^2/L i)
    ≤ _ at hup
  unfold B f
  linarith only [mul_le_mul_of_nonneg_left hl hk', hbase, hup, hsmall]

lemma Rates.embed {n:ℕ} (Z:Fin n → Chip α) (r:Fin n → ℝ)
    {I:Finset (Fin n)} (p:Rates X H (pile Z I).sum s c K δ d γ b)
    (hK:0 ≤ K) (hr:∀ i, weight X (Z i) ≤ r i)
    (hz:∀ i, Legal (Z i)) (hH:Valid H) (hA:Small X d (pile Z I))
    (hn:∀ R : Deck α, Valid R → 0 ≤ deckLoss X s c R) :
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ K * r i) ∧
      (∑ i, u i^2) ≤ deckLoss X s c (H+pile Z I) ∧
      ∑ i, u i = ((pile Z I).map (charge p)).sum := by
  let u := fun i => if i ∈ I then charge p (Z i) else 0
  refine ⟨u,?_,?_,?_⟩
  · intro i
    have hh := p.charge_le _ (hz i).1
    have hc := hh.2.trans (mul_le_mul_of_nonneg_left (hr i) hK)
    unfold u
    split_ifs
    · exact ⟨hh.1,hc⟩
    exact ⟨le_rfl,hh.1.trans hc⟩
  · refine le_trans (le_of_eq ?_) (p.charge_sq hn hH hA)
    rw [pile_sum]
    exact Finset.sum_subset (Finset.subset_univ I) (f := fun i => (u i)^2)
      (fun i _ hi => by simp [u,hi]) |>.symm.trans
      (Finset.sum_congr rfl fun i hi => by simp [u,hi])
  rw [pile_sum]
  exact (Finset.sum_subset (Finset.subset_univ I) (f := u)
    (fun i _ hi => by simp [u,hi])).symm.trans (Finset.sum_congr rfl fun i hi => by simp [u,hi])

lemma global_of_local {s M c:ℝ} (hs:0 ≤ s)
    (hl:∀ (k:ℕ+) (ν:Laws k.val), Admissible ν → s ≤ online ν / prophet ν)
    (hM:1 ≤ M) (hc:0 < c) (hc':c ≤ 1) (h:LocalEstimate s M c) {e:ℝ} (he:0 < e) :
    ∃ T K : ℝ, 0 ≤ T ∧ 0 < K ∧ ∀ᶠ k : ℕ in atTop, GridTransfer s M c e T K k := by
  obtain ⟨K,hK,hsizes⟩ := h
  have hK' := zero_lt_one.trans_le hK
  have hM' := zero_lt_one.trans_le hM
  obtain ⟨δ,hd,hd',hshare⟩ := choose_share hM'.le hK'.le he
  obtain ⟨d,b,hscale,hb,hrate⟩ := hsizes δ hd hd'
  let T := 2*M/δ
  let R := b*M/δ
  have hT : 0 < T := by dsimp [T]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨T,K,hT.le,hK',?_⟩
  filter_upwards [large_enough s K T M (b*M^2/δ) R b hscale he hd]
    with k hkc
  obtain ⟨hk,hb',hsmall,hγ',hcost,hfee⟩ := hkc
  let γ := R/k
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγM : γ*(δ*k/b) = M := by
    unfold γ R
    field_simp
  intro α _ X hx n Z r hZ hr htot
  have hnn : ∀ i, 0 ≤ r i := fun i => (weight_nn X (hZ i).1).trans (hr i)
  obtain ⟨I,J,hij,hun,hlight,hls,hcnt⟩ := split_indices r hnn hM htot hd hk hb'
  let H := pile Z J
  let A := pile Z I
  have heq : H+A = pile Z Finset.univ := by rw [← hun,pile_union Z hij]
  have hw : weight X H.sum + weight X A.sum ≤ M := by
    rw [← weight_add, ← Multiset.sum_add, heq, weight_deck, pile_sum]
    exact (Finset.sum_le_sum fun i _ => hr i).trans htot
  have hH : Valid H := Valid.pile_of (fun i _ => hZ i)
  have hA' : Small X (T/k) A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := pile_mem.mp hz
    exact ⟨hZ i,(hr i).trans (hlight i hi)⟩
  have hA : Small X d A := fun z hz => ⟨(hA' z hz).1, (hA' z hz).2.trans hsmall⟩
  have hcap : squares X A ≤ T/k*M := (squares_small hA').trans
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (weight_nn X
      (Multiset.sum_nonneg fun z hz => (hH z hz).1))).trans hw) (by positivity))
  have hsqr : squares X A ≤ lights k T r := by
    rw [squares,show A = pile Z I from rfl, pile_sum, show lights k T r = _ from hls.symm]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (weight_nn X (hZ i).1) (hr i) _
  have hn := fun (Q:Deck α) (hq:Valid Q) => deck_nn hl hc hc' hx hq
  obtain ⟨p⟩ := hrate α X hx H A.sum γ hH hA.nonneg hw hγ hγ'
  obtain ⟨u,hu,hq,hsum⟩ := Rates.embed Z r p hK'.le hr hZ hH hA hn
  have hcnt' : (H.card:ℝ) + ((1-δ)*k+b) ≤ k := by rw [pile_card]; exact hcnt
  obtain ⟨B,hB,hv,hwb,hdb,hout⟩ := p.construct hs hK hH hA hw hcap
    (hn _ (hH.add hA.valid)) hk hb hd hd' hγ hγ' hγM hcnt' hshare hcost hfee
  obtain ⟨Y,hy,hvy,hwY,hdY,hlY⟩ := pad_deck X s hc.le hv hB
  obtain ⟨Z',hZ'⟩ := pile_enum Y k hy
  rw [← hZ'] at hvy hwY hdY hlY
  refine ⟨u,Z',hu,?_,fun i => hvy.of_pile (Finset.mem_univ _),?_,?_,?_⟩
  · rw [← deckLoss_pile, ← heq]
    exact hq
  · rw [← pile_sum Z' Finset.univ (weight X),← weight_deck,hwY]
    exact hwb
  · rw [← deckD_pile,← deckD_pile X Z',hdY,← heq]
    exact hdb
  rw [← deckLoss_pile,← deckLoss_pile X s c Z,hlY,← heq,hsum]
  exact hout.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hsqr (Nat.cast_nonneg _)) _) hK'.le) _)

end Regroup

section Finish

lemma optimizer_bound : PSFinite.H1 := by
  refine ⟨100, by norm_num, ?_⟩
  intro n
  obtain ⟨μ,a,h,ha,hs,hD,hm,hV⟩ := PSLimit.optimizer n
  exact ⟨μ,a,h,ha,hs,hD,hm,(PSLimit.pay_eq μ a).symm.le.trans hV⟩

lemma flow_bridge : PSRegular.H1 := by
  unfold PSRegular.H1
  intro V w D val n μ a h ha
  have hm : Supported μ 1 := h
  have he : ∀ {k:ℕ} (ν:Laws k) (b:Fin k → ℝ),
      V ν b = flow (Op ν b) Finset.univ := by
    intro k ν b
    rw [flow,Finset.card_univ,Fintype.card_fin]
    rfl
  refine ⟨fun i => (hm.mark ha i).nn, ?_, ?_⟩
  · intro c hc hc' hs
    obtain ⟨b,hb,hD,hV⟩ := reserve_fraction hm ha hs hc hc'
    exact ⟨b,hb,hD,(he μ b ▸ hV : V μ b c ≤ pay μ a).trans (pay_eq μ a).le⟩
  intro m c M e hkm hc hc' hw he'
  rw [he]
  exact ordinary_output hm ha hkm hc hc' hw he'

lemma fixed_flow_comparison (h:∀ s M c : ℝ, 0 ≤ s → 1 ≤ M → 0 < c →
    c ≤ 1/4 → LocalEstimate s M c) : PSRegular.H2 := by
  unfold PSRegular.H2
  intro V w D s hs' hl M c e hM hc hc' he
  have hc1 : c ≤ 1 := by linarith
  obtain ⟨T,K,hT,hK,hh⟩ := global_of_local hs' hl hM hc hc1
    (h s M c hs' hM hc hc') (half_pos he)
  have heq : ∀ {k:ℕ} (ν:Laws k) (b:Fin k → ℝ), V ν b c = val ν b c := by
    intro k ν b
    rw [val,flow,Finset.card_univ,Fintype.card_fin]
    rfl
  refine ⟨T,K,hT,hK,?_⟩
  filter_upwards [hh] with k hk
  intro n μ a r hμ ha hD hr hw
  obtain ⟨u,ν,b,hu,hq,hν,hb,hm,hd,hout⟩ :=
    of_finite_transfer hs' hl hc hc1 he hK (of_grid_transfer hc.le hk) n μ a r hμ ha hD hr hw
  refine ⟨u,ν,b,hu,?_,hν,hb,hm,hd,?_⟩
  · rw [heq]
    exact hq
  rw [heq,heq]
  exact hout

lemma limit_of_local (h:∀ s M c : ℝ, 0 ≤ s → 1 ≤ M → 0 < c →
    c ≤ 1/4 → LocalEstimate s M c) :
    ∃ L : ℝ, Tendsto (fun n:ℕ+ => (n.val : ℝ) * (worstRatio n - limitingRatio))
      atTop (𝓝 L) :=
  PSFinite.main optimizer_bound
    (PSRegular.main flow_bridge (fixed_flow_comparison h))

end Finish

section Velocity

def fourth (x:ℝ) : ℝ := Real.sqrt (Real.sqrt x)

lemma fourth_nn (x:ℝ) : 0 ≤ fourth x := Real.sqrt_nonneg _

lemma fourth_pos {x:ℝ} (hx:0 < x) : 0 < fourth x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

lemma fourth_mono : Monotone fourth :=
  fun _ _ h => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma fourth_mul {x:ℝ} (hx:0 ≤ x) (y:ℝ) :
    fourth (x*y) = fourth x * fourth y := by
  simp only [fourth,Real.sqrt_mul hx,Real.sqrt_mul (Real.sqrt_nonneg _)]

lemma fourth_sq (x:ℝ) : fourth x ^ 2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma fourth_pow {x:ℝ} (hx:0 ≤ x) : fourth x ^ 4 = x := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul,fourth_sq,Real.sq_sqrt hx]

lemma fourth_unit {x:ℝ} (hx:x ≤ 1) : x ≤ fourth x ∧ fourth x ≤ 1 := by
  have hh := Real.sqrt_le_one.mpr hx
  exact ⟨(Real.le_sqrt_self_iff.mpr hx).trans (Real.le_sqrt_self_iff.mpr hh),
    Real.sqrt_le_one.mpr hh⟩

lemma fourth_scale {u:ℝ} (hu:u ∈ Set.Icc (0:ℝ) 1) (x:ℝ) :
    u * fourth x ≤ fourth (u*x) := by
  rw [fourth_mul hu.1]
  exact mul_le_mul_of_nonneg_right (fourth_unit hu.2).1 (fourth_nn _)

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {z:Chip α}

lemma act_convex (X:α → ℝ≥0) (hz:0 ≤ z) : ConvexOn ℝ Set.univ (actOf X z) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [actOf,bonus,smul_eq_mul]
  have hh : ∀ j, z.2 j * max ((X j:ℝ)-(a*x+b*y)) 0 ≤
      a*(z.2 j * max ((X j:ℝ)-x) 0) + b*(z.2 j * max ((X j:ℝ)-y) 0) := by
    intro j
    rw [mul_left_comm a,mul_left_comm b,← mul_add]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (hz.2 j)
    · have hq := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ((X j:ℝ)-x) 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left ((X j:ℝ)-y) 0) hb)
      linarith only [hq,congrArg (fun u => u*(X j:ℝ)) he]
    exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  linarith only [hs,congrArg (fun u => u*z.1) he]

lemma act_mark (hx:∀ i, X i ≤ 1) (hz:Legal z) : Mark (actOf X z) (weight X z) := by
  refine ⟨act_slope _ hz, act_convex X hz.1,
    fun x => le_add_of_nonneg_right (bonus_nn X hz.1 x), ?_, ?_⟩
  · intro x hx'
    refine add_le_add_right (add_le_add_right (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (hz.1.2 j)) _) _
    exact (max_le (sub_le_self _ hx') (NNReal.coe_nonneg _)).trans
      (fourth_unit (by exact_mod_cast hx j)).1
  intro x y _ hxy
  have hh : ∀ j, fourth x *
      (z.2 j * max ((X j:ℝ)-x) 0 - z.2 j * max ((X j:ℝ)-y) 0) ≤
      z.2 j * fourth (X j:ℝ) * (y-x) := by
    intro j
    rw [← mul_sub,mul_left_comm,mul_assoc (z.2 j)]
    apply mul_le_mul_of_nonneg_left _ (hz.1.2 j)
    rcases le_total (X j:ℝ) x with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (h.trans hxy)),
        sub_self,mul_zero]
      exact mul_nonneg (fourth_nn _) (sub_nonneg.mpr hxy)
    rw [max_eq_left (sub_nonneg.mpr h)]
    have he := le_max_left ((X j:ℝ)-y) 0
    exact (mul_le_mul_of_nonneg_left (by linarith only [he] :
      (X j:ℝ)-x - max ((X j:ℝ)-y) 0 ≤ y-x) (fourth_nn x)).trans
      (mul_le_mul_of_nonneg_right (fourth_mono h) (sub_nonneg.mpr hxy))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul] at hs
  simp only [actOf,add_sub_cancel_left,bonus,add_sub_add_left_eq_sub,weight,add_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg hz.1.1 (sub_nonneg.mpr hxy)) hs

lemma Mark.growth {f:ℝ → ℝ} {r:ℝ} (hf:Mark f r)
    {s x y B h:ℝ} (hs:0 ≤ s) (hx:s ≤ x) (hxy:x ≤ y) (hb:0 ≤ B)
    (hh:0 ≤ h) (he:fourth s * h ≤ B * (y-x)) :
    (fourth s-r)*h ≤ B * (f y - f x) := by
  rcases le_or_gt (fourth s) r with h0|h0
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h0) hh).trans
      (mul_nonneg hb (sub_nonneg.mpr (hf.slope.mono hxy)))
  have hh' : 0 ≤ f x - x - (f y - y) := by linarith only [hf.slope.lip hxy]
  have ht := (mul_le_mul_of_nonneg_right (fourth_mono hx) hh').trans
    (hf.tail (hs.trans hx) hxy)
  apply le_of_mul_le_mul_left _ (hf.nn.trans_lt h0)
  linarith only [mul_le_mul_of_nonneg_left ht hb,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h0.le)]

lemma av_growth {k:ℕ} {f:ℝ → ℝ} (hf:Continuous f)
    {s t B A r:ℝ}
    (h:∀ u ∈ Set.Icc (0:ℝ) 1, (u*A-r)*(u*(t-s)) ≤ B*(f (u*t)-f (u*s))) :
    A*(t-s)/(k+1+1+1:ℝ) - r*(t-s)/(k+1+1:ℝ) ≤
      B * (av k f t - av k f s) := by
  rw [← Nat.cast_succ,← Nat.cast_succ,← av_const _ (A*(t-s)) t,Nat.cast_succ (Nat.succ k),← av_const _ (r*(t-s)) t]
  unfold av
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  rw [pow_succ, pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (h u hu) (pow_nonneg hu.1 k)]

lemma growth_arith {n U L M t:ℝ} (hn:0 ≤ n) (hu':U ≤ 1)
    (hl:L ≤ M) (ht:0 ≤ t) :
    U*t ≤ (M+2)*(t/(n+1)) + (n*(U*t/(n+1+1)) - L*t/(n+1)) := by
  have hh : U/(n+1+1) ≤ 1/(n+1) :=
    div_le_div₀ zero_le_one hu' (by positivity) (by linarith)
  have he : U - n*(U/(n+1+1)) = 2*(U/(n+1+1)) := by field_simp; ring
  have hb : L/(n+1) ≤ M/(n+1) := div_le_div_of_nonneg_right hl (by positivity)
  have hk : U ≤ (M+2)/(n+1) + n*(U/(n+1+1)) - L/(n+1) := by
    simp only [div_eq_mul_inv] at he hh hb ⊢
    linarith only [he,hh,hb]
  exact (mul_le_mul_of_nonneg_right hk ht).trans_eq (by ring)

variable {ι:Type} [DecidableEq ι] {F:ι → ℝ → ℝ} {r:ι → ℝ}
  {S:Finset ι} {M s t:ℝ}

lemma flow_growth (h:∀ i, Mark (F i) (r i)) (hM:∑ i ∈ S, r i ≤ M)
    (hs:0 ≤ s) (hs':s ≤ 1) (hst:s ≤ t) :
    fourth s * (t-s) ≤ (M+2)*(flow F S t - flow F S s) := by
  induction S using Finset.strongInductionOn generalizing s t with
  | _ S ih =>
    have hm := (Finset.sum_nonneg fun i _ => (h i).nn).trans hM
    have hu := (fourth_unit hs').2
    have ht := sub_nonneg.mpr hst
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,flow_empty,flow_empty]
      exact mul_le_mul_of_nonneg_right (by linarith) ht
    have hh := fun i => (h i).slope
    have hv : ∀ j ∈ S,
        fourth s*(t-s)/((↑(S.card-1:ℕ):ℝ)+1+1+1) - r j*(t-s)/((↑(S.card-1:ℕ):ℝ)+1+1) ≤
          (M+2)*(av (S.card-1) (F j ∘ flow F (S.erase j)) t -
            av (S.card-1) (F j ∘ flow F (S.erase j)) s) := by
      intro j hj
      refine av_growth ((hh j).cont.comp (flow_slope hh _).cont) ?_
      intro u hu
      have ha := mul_nonneg hu.1 hs
      have hb := mul_le_mul_of_nonneg_left hst hu.1
      have hc := mul_nonneg hu.1 ht
      have hw : (∑ i ∈ S.erase j, r i) ≤ M :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => (h i).nn)).trans hM
      have hi := ih _ (Finset.erase_ssubset hj) hw ha (mul_le_one₀ hu.2 hs hs') hb
      rw [← mul_sub] at hi
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (fourth_scale hu s) (r j)) hc).trans
        ((h j).growth ha (flow_lower hh (fun i => (h i).ext) _ ha)
          ((flow_slope hh _).mono hb) (by positivity) hc hi)
    have hcard : ((S.card-1 : ℕ):ℝ)+1 = S.card := by
      rw [Nat.cast_sub (Finset.card_pos.mpr he), Nat.cast_one,sub_add_cancel]
    have hall := Finset.sum_le_sum hv
    rw [hcard,Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,← Finset.sum_div,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib] at hall
    refine (growth_arith (Nat.cast_nonneg S.card) hu hM ht).trans ?_
    rw [flow_eq,flow_eq F S s]
    exact (add_le_add_right hall _).trans_eq (by ring)

lemma flow_positive_drift (h:∀ i, Mark (F i) (r i)) (hM:∑ i ∈ S, r i ≤ M)
    (ht:0 < t) (ht':t ≤ 1) : fourth t ≤ (M+2) * deriv (flow F S) t := by
  have hh := flow_has_deriv (fun i => (h i).slope) S ht
  apply ge_of_tendsto (hh.tendsto_slope_zero_right.const_mul (M+2))
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [smul_eq_mul,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ hu]
  simpa only [add_sub_cancel_left] using flow_growth h hM ht.le ht' (le_add_of_nonneg_right hu.le)

lemma flow_erase_time (h:∀ i, Mark (F i) (r i)) {j:ι} (hj:j ∈ S)
    (hs:0 < s) (hs':s ≤ 1) (hst:s ≤ t) :
    F j (flow F (S.erase j) t) - F j (flow F (S.erase j) s) ≤
      flow F S t - flow F S s + r j / Real.sqrt s * (t-s) := by
  rcases hst.eq_or_lt with he|he
  · simp [he]
  have hh := fun i => (h i).slope
  have hb := (h j).drop hs hs' (sub_pos.mpr he)
  rw [add_sub_cancel] at hb
  have ha := flow_drop hh (fun i => (h i).ext) (fun i => (h i).cv)
    (Finset.notMem_erase j S) hs.le hst
    (mul_nonneg (div_nonneg (h j).nn (Real.sqrt_nonneg _)) (sub_nonneg.mpr hst)) hb
  rw [Finset.insert_erase hj] at ha
  linarith only [ha,(hh j).lip ((flow_slope hh (S.erase j)).mono hst)]

lemma flow_drift_lip (h:∀ i, Mark (F i) (r i)) (hM:∑ i ∈ S, r i ≤ M)
    (hs:0 < s) (hs':s ≤ 1) (hst:s ≤ t) :
    t*(deriv (flow F S) t - deriv (flow F S) s) ≤ (1+M / Real.sqrt s)*(t-s) := by
  have hh := fun i => (h i).slope
  have hu := Finset.sum_le_sum (s := S) fun _ hj => flow_erase_time h hj hs hs' hst
  rw [Finset.sum_sub_distrib,flow_ode hh S (hs.trans_le hst),flow_ode hh S hs,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,← Finset.sum_mul,
      ← Finset.sum_div] at hu
  have hv := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hM (Real.sqrt_nonneg s)) (sub_nonneg.mpr hst)
  have he := mul_nonneg (sub_nonneg.mpr hst) ((flow_slope hh S).mono.deriv_nonneg (x := s))
  linarith only [hu,hv,he]

end Velocity

section Tagged

open scoped Classical

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0}
  {R:Deck α} {x y:Chip α} {s t M:ℝ} {S B:Finset ι} {Z:ι → Chip α}

lemma Valid.slope (h:Valid R) (X:α → ℝ≥0) : UnitSlope (deckV X R) := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  rw [← hZ] at h ⊢
  rw [deckV_pile]
  exact flow_slope (fun i => act_slope _ (h.of_pile (Finset.mem_univ _))) _

lemma Valid.cont (h:Valid R) (X:α → ℝ≥0) : Continuous (deckV X R) := (h.slope X).cont

lemma Valid.has_deriv (h:Valid R) (X:α → ℝ≥0) (ht:0 < t) :
    HasDerivAt (deckV X R) (deriv (deckV X R) t) t := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  rw [← hZ] at h ⊢
  rw [deckV_pile]
  exact flow_has_deriv (fun i => act_slope _ (h.of_pile (Finset.mem_univ _))) _ ht

lemma Valid.lower (h:Valid R) (X:α → ℝ≥0) (ht:0 ≤ t) :
    t ≤ deckV X R t := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  rw [← hZ] at h ⊢
  rw [deckV_pile]
  refine flow_lower (fun i => act_slope _ (h.of_pile (Finset.mem_univ _))) ?_ _ ht
  exact fun i u => le_add_of_nonneg_right (bonus_nn X (h.of_pile (Finset.mem_univ i)).1 u)

lemma Valid.ode (h:Valid R) (X:α → ℝ≥0) (ht:0 < t) :
    (R.map fun z => actOf X z (deckV X (R.erase z) t)).sum =
      R.card * deckV X R t + t*(deriv (deckV X R) t - 1) := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  rw [← hZ] at h ⊢
  rw [pile_sum,pile_card,deckV_pile,← flow_ode (fun i => act_slope _
    (h.of_pile (Finset.mem_univ i))) _ ht]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : (pile Z Finset.univ).erase (Z j) = pile Z (Finset.univ.erase j) := by
    rw [pile,pile,Finset.erase_val, Multiset.map_erase_of_mem Z _ hj]
  rw [he,deckV_pile]

lemma Valid.cons (h:Valid R) (hx:Legal x) : Valid (x ::ₘ R) := valid_cons.mpr ⟨hx,h⟩

/-- Gain from adding a named label. -/
def gain (X:α → ℝ≥0) (x:Chip α) (R:Deck α) (t:ℝ) : ℝ :=
  deckV X (x ::ₘ R) t - deckV X R t

lemma gain_der (X:α → ℝ≥0) (h:Valid R) (hx:Legal x) (ht:0 < t) :
    HasDerivAt (gain X x R)
      (deriv (deckV X (x ::ₘ R)) t - deriv (deckV X R) t) t :=
  ((h.cons hx).has_deriv X ht).fun_sub (h.has_deriv X ht)

lemma gain_cont (X:α → ℝ≥0) (h:Valid R) (hx:Legal x) : Continuous (gain X x R) :=
  ((h.cons hx).cont X).sub (h.cont X)

lemma gain_bound (hX:∀ i, X i ≤ 1) (h:Valid R) (hx:Legal x) (ht:0 ≤ t) :
    0 ≤ gain X x R t ∧ gain X x R t ≤ weight X x := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  rw [← hZ] at h ⊢
  let Y : Option (Fin R.card) → Chip α := (Option.elim · x Z)
  let T := Finset.univ.map (Function.Embedding.some : Fin R.card ↪ Option (Fin R.card))
  have hi : none ∉ T := by simp [T]
  have he : pile Z Finset.univ = pile Y T := by
    rw [pile,pile,show T.val = Finset.univ.val.map (Function.Embedding.some : Fin R.card ↪ Option (Fin R.card)) from rfl,
      Multiset.map_map]
    rfl
  have hh : ∀ i, Mark (actOf X (Y i)) (weight X (Y i)) := by
    intro i
    apply act_mark hX
    cases i with
    | none => exact hx
    | some j => exact h.of_pile (Finset.mem_univ j)
  rw [gain,he,show x ::ₘ pile Y T = pile Y (insert none T) from (pile_insert Y hi).symm,
    deckV_pile,deckV_pile]
  exact ⟨sub_nonneg.mpr (flow_insert_le (fun i => (hh i).slope) (fun i => (hh i).ext) hi ht),
    flow_insert_upper (fun i => (hh i).slope) (fun i => (hh i).ext) hi ht (hh none).upper⟩

/-- Finite background indexed by distinct names. -/
structure Panel (X:α → ℝ≥0) (Z:ι → Chip α) (B:Finset ι) (M:ℝ) : Prop where
  grid : ∀ i, X i ≤ 1
  legal : ∀ j, Legal (Z j)
  cap : ∑ j ∈ B, weight X (Z j) ≤ M

lemma Panel.nn (h:Panel X Z B M) : 0 ≤ M :=
  (Finset.sum_nonneg fun j _ => weight_nn X (h.legal j).1).trans h.cap

lemma Panel.sub (h:Panel X Z B M) (hS:S ⊆ B) : Panel X Z S M :=
  ⟨h.grid,h.legal,(Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun j _ _ => weight_nn X (h.legal j).1)).trans h.cap⟩

lemma Panel.marks (h:Panel X Z B M) (j:ι) :
    Mark (actOf X (Z j)) (weight X (Z j)) := act_mark h.grid (h.legal j)

lemma Panel.valid (h:Panel X Z B M) (S:Finset ι) : Valid (pile Z S) :=
  Valid.pile_of (fun i _ => h.legal i)

lemma Panel.budget (h:Panel X Z B M) :
    weight X (pile Z B).sum ≤ M := by rw [weight_deck,pile_sum]; exact h.cap

lemma Panel.drift (h:Panel X Z B M) (ht:0 < t) (ht':t ≤ 1) :
    fourth t ≤ (M+2) * deriv (deckV X (pile Z B)) t := by
  rw [deckV_pile]
  exact flow_positive_drift h.marks h.cap ht ht'

variable [DecidableEq ι]

lemma pile_erase {i:ι} (hi:i ∈ S) (Z:ι → Chip α) :
    (pile Z S).erase (Z i) = pile Z (S.erase i) := by
  rw [pile,pile,Finset.erase_val,Multiset.map_erase_of_mem Z _ hi]

lemma Panel.ode (h:Panel X Z B M) (S:Finset ι) (ht:0 < t) (hR:Valid R) :
    t*deriv (deckV X (R+pile Z S)) t + (S.card+R.card:ℝ)*deckV X (R+pile Z S) t =
      t + (R.map fun z => actOf X z (deckV X (R.erase z + pile Z S) t)).sum +
        ∑ j ∈ S, actOf X (Z j) (deckV X (R+pile Z (S.erase j)) t) := by
  have he := (hR.add (h.valid S)).ode X ht
  rw [Multiset.map_add, Multiset.sum_add, Multiset.card_add, Nat.cast_add,pile_card,
    pile_sum] at he
  rw [Multiset.map_congr (s := R) (t := R) (g := fun z => actOf X z
      (deckV X (R.erase z + pile Z S) t)) rfl (fun z hz => by
        rw [Multiset.erase_add_left_pos _ hz]),
    Finset.sum_congr (s₂ := S) (g := fun j => actOf X (Z j)
      (deckV X (R+pile Z (S.erase j)) t)) rfl (fun j hj => by
        rw [Multiset.erase_add_right_pos R (pile_mem.mpr ⟨j,hj,rfl⟩),pile_erase hj])] at he
  linarith only [he]

lemma Panel.ode0 (h:Panel X Z B M) (S:Finset ι) (ht:0 < t) :
    t*deriv (deckV X (pile Z S)) t + (S.card:ℝ)*deckV X (pile Z S) t =
      t + ∑ j ∈ S, actOf X (Z j) (deckV X (pile Z (S.erase j)) t) := by
  simpa using h.ode S ht valid_empty

lemma Panel.ode1 (h:Panel X Z B M) (S:Finset ι) (ht:0 < t) (hx:Legal x) :
    t*deriv (deckV X (x ::ₘ pile Z S)) t + (S.card+1:ℝ)*deckV X (x ::ₘ pile Z S) t =
      t + actOf X x (deckV X (pile Z S) t) +
        ∑ j ∈ S, actOf X (Z j) (deckV X (x ::ₘ pile Z (S.erase j)) t) := by
  simpa using h.ode S ht (valid_empty.cons hx)

lemma Panel.ode2 (h:Panel X Z B M) (S:Finset ι) (ht:0 < t)
    (hx:Legal x) (hy:Legal y) :
    t*deriv (deckV X (x ::ₘ y ::ₘ pile Z S)) t +
      (S.card+2:ℝ)*deckV X (x ::ₘ y ::ₘ pile Z S) t =
      t + (actOf X x (deckV X (y ::ₘ pile Z S) t) +
        actOf X y (deckV X (x ::ₘ pile Z S) t)) +
        ∑ j ∈ S, actOf X (Z j) (deckV X (x ::ₘ y ::ₘ pile Z (S.erase j)) t) := by
  have he := h.ode S ht ((valid_empty.cons hy).cons hx)
  rw [Multiset.map_cons,Multiset.map_cons,Multiset.erase_cons_head,
      Multiset.erase_cons_tail_of_mem (Multiset.mem_cons_self _ _),
      Multiset.erase_cons_head] at he
  simpa [show (1:ℝ)+1 = 2 from by norm_num] using he

lemma Panel.gain_ode (h:Panel X Z B M) (S:Finset ι) (ht:0 < t) (hx:Legal x) :
    t*deriv (gain X x (pile Z S)) t + (S.card+1:ℝ)*gain X x (pile Z S) t =
      bonus X x (deckV X (pile Z S) t) +
        ∑ j ∈ S, (actOf X (Z j) (deckV X (x ::ₘ pile Z (S.erase j)) t) -
          actOf X (Z j) (deckV X (pile Z (S.erase j)) t)) := by
  rw [(gain_der X (h.valid S) hx ht).deriv,gain,Finset.sum_sub_distrib]
  have he := h.ode1 S ht hx
  rw [show actOf X x (deckV X (pile Z S) t) =
    deckV X (pile Z S) t + bonus X x (deckV X (pile Z S) t) from rfl] at he
  linarith only [he,h.ode0 S ht]

end Tagged

section Bern

variable {ι:Type} {B S:Finset ι} {u:ℝ} {f g:Finset ι → ℝ}

/-- Weight of one particular subset under independent thinning. -/
def bin (B S:Finset ι) (u:ℝ) : ℝ :=
  u^S.card * (1-u)^(B.card-S.card)

def avg (B:Finset ι) (u:ℝ) (f:Finset ι → ℝ) : ℝ :=
  ∑ S ∈ B.powerset, bin B S u * f S

lemma avg_congr (u:ℝ) (h:∀ S ⊆ B, f S = g S) : avg B u f = avg B u g :=
  Finset.sum_congr rfl fun _ hS => congrArg (_ * ·) (h _ (Finset.mem_powerset.mp hS))

lemma avg_mono (hu:u ∈ Set.Icc (0:ℝ) 1) (h:∀ S ⊆ B, f S ≤ g S) :
    avg B u f ≤ avg B u g :=
  Finset.sum_le_sum fun _ hS => mul_le_mul_of_nonneg_left (h _ (Finset.mem_powerset.mp hS))
    (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))

lemma avg_add (B:Finset ι) (u:ℝ) (f g:Finset ι → ℝ) :
    avg B u (fun S => f S + g S) = avg B u f + avg B u g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma avg_sub (B:Finset ι) (u:ℝ) (f g:Finset ι → ℝ) :
    avg B u (fun S => f S - g S) = avg B u f - avg B u g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

lemma avg_mul (B:Finset ι) (u a:ℝ) (f:Finset ι → ℝ) :
    avg B u (fun S => a * f S) = a * avg B u f := by
  simp only [avg,Finset.mul_sum,mul_left_comm a]

lemma avg_sum {β:Type} (B:Finset ι) (u:ℝ) (T:Finset β) (f:β → Finset ι → ℝ) :
    avg B u (fun S => ∑ i ∈ T, f i S) = ∑ i ∈ T, avg B u (f i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

lemma avg_cont {F:Finset ι → ℝ → ℝ} (h:∀ S ⊆ B, Continuous (F S))
    {a:ℝ → ℝ} (ha:Continuous a) :
    Continuous (fun t => avg B (a t) (fun S => F S t)) := by
  unfold avg bin
  refine continuous_finsetSum _ fun S hS => ?_
  exact Continuous.mul (by fun_prop) (h S (Finset.mem_powerset.mp hS))

lemma avg_insert [DecidableEq ι] {i:ι} (hi:i ∉ B) (u:ℝ) (f:Finset ι → ℝ) :
    avg (insert i B) u f = (1-u)*avg B u f + u*avg B u (fun S => f (insert i S)) := by
  rw [avg,Finset.sum_powerset_insert hi,avg,avg,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hw := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [bin,bin,Finset.card_insert_of_notMem hi,
      show B.card+1-S.card = B.card-S.card+1 by omega, pow_succ]
    ring
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [bin,bin,Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem
    (Finset.notMem_mono (Finset.mem_powerset.mp hS) hi),Nat.add_sub_add_right,pow_succ]
  ring

@[simp] theorem avg_empty (u:ℝ) (f:Finset ι → ℝ) : avg ∅ u f = f ∅ := by
  simp [avg,bin]

@[simp] theorem avg_const (B:Finset ι) (u z:ℝ) : avg B u (fun _ => z) = z := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih => rw [avg_insert hi,ih]; ring

@[simp] theorem avg_zero (B:Finset ι) (f:Finset ι → ℝ) : avg B 0 f = f ∅ := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih => simp [avg_insert hi,ih]

@[simp] theorem avg_one (B:Finset ι) (f:Finset ι → ℝ) : avg B 1 f = f B := by
  classical
  induction B using Finset.induction_on generalizing f with
  | empty => simp
  | insert i B hi ih => simp [avg_insert hi,ih]

lemma avg_nonneg (hu:u ∈ Set.Icc (0:ℝ) 1) (h:∀ S ⊆ B, 0 ≤ f S) : 0 ≤ avg B u f :=
  (avg_const B u 0).symm.trans_le (avg_mono hu h)

lemma avg_le (hu:u ∈ Set.Icc (0:ℝ) 1) {r:ℝ} (h:∀ S ⊆ B, f S ≤ r) :
    avg B u f ≤ r :=
  (avg_mono (f := f) (g := fun _ => r) hu h).trans_eq (avg_const B u r)

section
variable [DecidableEq ι] {i:ι}

lemma avg_site (hi:i ∈ B) (u:ℝ) (f:Finset ι → ℝ) :
    avg B u f = (1-u)*avg (B.erase i) u f +
      u*avg (B.erase i) u (fun S => f (insert i S)) := by
  conv_lhs => rw [← Finset.insert_erase hi]
  exact avg_insert (Finset.notMem_erase i B) u f

lemma avg_present (hi:i ∈ B) (u:ℝ) (f:Finset ι → ℝ) :
    avg B u (fun S => if i ∈ S then f S else 0) =
      u * avg (B.erase i) u (fun S => f (insert i S)) := by
  rw [avg_site hi]
  have he : avg (B.erase i) u (fun S => if i ∈ S then f S else 0) = 0 := by
    refine (avg_congr (g := fun _ => 0) u ?_).trans (avg_const _ _ _)
    intro S hS
    exact if_neg (Finset.notMem_mono hS (Finset.notMem_erase i B))
  simp [he]

lemma avg_absent (hi:i ∈ B) (u:ℝ) (f:Finset ι → ℝ) :
    avg B u (fun S => if i ∉ S then f S else 0) =
      (1-u) * avg (B.erase i) u f := by
  rw [avg_site hi]
  have he : avg (B.erase i) u (fun S => if i ∉ S then f S else 0) = avg (B.erase i) u f :=
    avg_congr u fun _ hS => if_pos (Finset.notMem_mono hS (Finset.notMem_erase i B))
  rw [he]
  simp

lemma avg_hits (B:Finset ι) (u:ℝ) (f:ι → Finset ι → ℝ) :
    avg B u (fun S => ∑ j ∈ S, f j S) =
      u * ∑ j ∈ B, avg (B.erase j) u (fun S => f j (insert j S)) := by
  have he : avg B u (fun S => ∑ j ∈ S, f j S) =
      avg B u (fun S => ∑ j ∈ B, if j ∈ S then f j S else 0) := by
    refine avg_congr u fun S hS => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [he,avg_sum B u B (fun j S => if j ∈ S then f j S else 0),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => avg_present hj _ _

lemma avg_erase (B:Finset ι) (u:ℝ) (f:ι → Finset ι → ℝ) :
    avg B u (fun S => ∑ j ∈ S, f j (S.erase j)) =
      u * ∑ j ∈ B, avg (B.erase j) u (f j) := by
  rw [avg_hits B u (fun j S => f j (S.erase j))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => avg_congr u fun S hS => ?_
  rw [Finset.erase_insert (Finset.notMem_mono hS (Finset.notMem_erase _ _))]

lemma avg_out (B:Finset ι) (u:ℝ) (f:ι → Finset ι → ℝ) :
    avg B u (fun S => ∑ j ∈ B \ S, f j S) =
      (1-u) * ∑ j ∈ B, avg (B.erase j) u (f j) := by
  have he : ∀ S : Finset ι, B \ S = B.filter fun j => j ∉ S := by intro S; ext; simp
  simp only [he,Finset.sum_filter]
  rw [avg_sum B u B (fun j S => if j ∉ S then f j S else 0),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => avg_absent hj u (f j)

lemma avg_in_out (B:Finset ι) (u:ℝ) (f:ι → Finset ι → ℝ) :
    (1-u) * avg B u (fun S => ∑ j ∈ S, f j (S.erase j)) =
      u * avg B u (fun S => ∑ j ∈ B \ S, f j S) := by
  rw [avg_erase, avg_out,mul_left_comm]

lemma avg_out_in (B:Finset ι) (u:ℝ) (f:ι → Finset ι → ℝ) :
    u * avg B u (fun S => ∑ j ∈ B \ S, f j (insert j S)) =
      (1-u) * avg B u (fun S => ∑ j ∈ S, f j S) := by
  rw [avg_out B u (fun j S => f j (insert j S)),avg_hits,mul_left_comm]


end

variable {c t:ℝ}

lemma bin_deriv (hS:S ⊆ B) (ht:0 < t) (htc:t < c) :
    HasDerivAt (fun x => bin B S (x/c))
      (bin B S (t/c) * ((S.card:ℝ)/t - ((B.card:ℝ)-S.card)/(c-t))) t := by
  have hc := ht.trans htc
  have hd := (hasDerivAt_id' t).div_const c
  have hp := (hd.pow S.card).mul ((hd.const_sub 1).pow (B.card-S.card))
  have he {a:ℝ} (ha:0 < a) (n:ℕ) :
      (n:ℝ) * a^(n-1) = a^n * n/a := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have hm : 0 < 1-t/c := sub_pos.mpr ((div_lt_one hc).mpr htc)
  convert hp using 1
  all_goals try rfl
  simp only [bin, Pi.pow_apply,he (div_pos ht hc),he hm]
  rw [Nat.cast_sub (Finset.card_le_card hS)]
  rw [show 1-t/c = (c-t)/c by field_simp]
  have hct := sub_pos.mpr htc
  field_simp
  ring

lemma avg_deriv {F:Finset ι → ℝ → ℝ} {D:Finset ι → ℝ}
    (ht:0 < t) (htc:t < c) (hd:∀ S ⊆ B, HasDerivAt (F S) (D S) t) :
    HasDerivAt (fun x => avg B (x/c) (fun S => F S x))
      (avg B (t/c) (fun S => D S + ((S.card:ℝ)/t - ((B.card:ℝ)-S.card)/(c-t)) * F S t)) t := by
  have hh := HasDerivAt.fun_sum (u := B.powerset) fun S hS =>
    (bin_deriv (Finset.mem_powerset.mp hS) ht htc).mul (hd S (Finset.mem_powerset.mp hS))
  convert hh using 1
  all_goals try rfl
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

variable [DecidableEq ι]

lemma avg_in_gen (B:Finset ι) (ht:0 < t) (htc:t < c) (f:Finset ι → ℝ) :
    avg B (t/c) (fun S => ((S.card:ℝ)/t - ((B.card:ℝ)-S.card)/(c-t))*f S) =
      avg B (t/c) (fun S => (1/t) * ((S.card:ℝ)*f S - ∑ j ∈ S, f (S.erase j))) := by
  have hc := ht.trans htc
  have hct := sub_pos.mpr htc
  have hu := avg_in_out B (t/c) (fun _ S => f S)
  have he : avg B (t/c) (fun S => ∑ _j ∈ B \ S, f S) =
      avg B (t/c) (fun S => ((B.card:ℝ)-S.card) * f S) := by
    refine avg_congr _ fun S hS => ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hS,
      Nat.cast_sub (Finset.card_le_card hS)]
  rw [he,show 1-t/c = (c-t)/c by field_simp] at hu
  have hm := (avg_congr (B := B) (f := fun S =>
    ((S.card:ℝ)/t - ((B.card:ℝ)-S.card)/(c-t))*f S)
    (g := fun S => 1/t*((S.card:ℝ)*f S) - 1/(c-t)*(((B.card:ℝ)-S.card)*f S))
    (t/c) fun _ _ => by ring)
  rw [hm, avg_sub,avg_mul,avg_mul,avg_mul,avg_sub,mul_sub]
  congr 1
  field_simp at hu ⊢
  linarith

lemma avg_out_gen (B:Finset ι) (ht:0 < t) (htc:t < c) (f:Finset ι → ℝ) :
    avg B (t/c) (fun S => ((S.card:ℝ)/t - ((B.card:ℝ)-S.card)/(c-t))*f S) =
      avg B (t/c) (fun S => (1/(c-t)) * (∑ j ∈ B \ S, (f (insert j S) - f S))) := by
  have hc := ht.trans htc
  have hct := sub_pos.mpr htc
  have hu := avg_out_in B (t/c) (fun _ S => f S)
  simp only [Finset.sum_const,nsmul_eq_mul] at hu
  rw [show 1-t/c = (c-t)/c by field_simp] at hu
  have hm := (avg_congr (B := B) (f := fun S =>
    ((S.card:ℝ)/t - ((B.card:ℝ)-S.card)/(c-t))*f S)
    (g := fun S => 1/t*((S.card:ℝ)*f S) - 1/(c-t)*(∑ _j ∈ B \ S, f S))
    (t/c) fun S hS => by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hS,
        Nat.cast_sub (Finset.card_le_card hS)]
      ring)
  simp only [Finset.sum_sub_distrib]
  rw [hm,avg_sub,avg_mul,avg_mul,avg_mul,avg_sub,mul_sub]
  congr 1
  field_simp at hu ⊢
  linarith

lemma avg_drift {F:Finset ι → ℝ → ℝ} {D:Finset ι → ℝ}
    (ht:0 < t) (htc:t < c) (hd:∀ S ⊆ B, HasDerivAt (F S) (D S) t) :
    HasDerivAt (fun x => avg B (x/c) (fun S => F S x))
      (avg B (t/c) (fun S => D S + (1/t)*((S.card:ℝ)*F S t - ∑ j ∈ S, F (S.erase j) t))) t := by
  have h := avg_deriv ht htc hd
  rw [avg_add,avg_in_gen B ht htc (fun S => F S t),← avg_add] at h
  exact h

lemma avg_drift_out {F:Finset ι → ℝ → ℝ} {D:Finset ι → ℝ}
    (ht:0 < t) (htc:t < c) (hd:∀ S ⊆ B, HasDerivAt (F S) (D S) t) :
    HasDerivAt (fun x => avg B (x/c) (fun S => F S x))
      (avg B (t/c) (fun S => D S + (1/(c-t))*(∑ j ∈ B \ S, (F (insert j S) t - F S t)))) t := by
  have h := avg_deriv ht htc hd
  rw [avg_add,avg_out_gen B ht htc (fun S => F S t),← avg_add] at h
  exact h

end Bern

section Kernel

/-- Overlap of two successive changes in a positive part, and its
primitive. The primitive has total increase equal to the rectangle area. -/
def tent (a b z:ℝ) : ℝ :=
  max (z-a-b) 0 - max (z-a) 0 - max (z-b) 0 + max z 0

def area (a b z:ℝ) : ℝ :=
  (max (z-a-b) 0 ^ 2 - max (z-a) 0 ^ 2 - max (z-b) 0 ^ 2 + max z 0 ^ 2) / 2

lemma pos_sq_der (x:ℝ) : HasDerivAt (fun z:ℝ => max z 0 ^ 2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t:ℝ => t⁻¹ • (max (0+t) 0^2 - max (0:ℝ) 0^2)) =
        fun t => max t 0 := by
      funext t
      simp only [zero_add,max_self,zero_pow (by decide:2 ≠ 0),sub_zero,smul_eq_mul]
      rcases le_or_gt t 0 with h|h
      · simp [max_eq_right h]
      rw [max_eq_left h.le,sq,inv_mul_cancel_left₀ h.ne']
    rw [he,max_self,mul_zero]
    simpa only [max_self] using (show ContinuousWithinAt (fun t:ℝ => max t 0) {0}ᶜ 0 from
      (continuous_id.max continuous_const).continuousWithinAt).tendsto
  rw [max_eq_left hx.le]
  have h : HasDerivAt (fun z => z^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [max_eq_left (le_of_lt hy)]

lemma area_der (a b x:ℝ) : HasDerivAt (area a b) (tent a b x) x := by
  have ha := (hasDerivAt_id' x).sub_const a
  have hb := (hasDerivAt_id' x).sub_const b
  have h := ((((pos_sq_der _).comp x (ha.sub_const b)).sub
    ((pos_sq_der _).comp x ha)).sub ((pos_sq_der _).comp x hb)).add (pos_sq_der x)
  convert h.div_const 2 using 1
  all_goals try rfl
  unfold tent
  ring

variable {a b x y z u v:ℝ}

lemma tent_sym (a b z:ℝ) : tent a b z = tent b a z := by
  rw [tent,tent,sub_right_comm z a b]
  ring

lemma tent_left (hb:0 ≤ b) (h:a ≤ u) (z:ℝ) :
    tent a b z ≤ tent u b z := by
  unfold tent
  rcases le_total (z-a-b) 0 with h'|h'
  · rw [max_eq_right h',max_eq_right (show z-u-b ≤ 0 by linarith)]
    linarith only [max_le_max_left (0:ℝ) (show z-u ≤ z-a by linarith),
      max_le_max_right (0:ℝ) (show z-u ≤ z-a by linarith)]
  rw [max_eq_left h',max_eq_left (show 0 ≤ z-a by linarith)]
  have he : max (z-u) 0 ≤ max (z-u-b) 0 + b := by
    exact max_le (by linarith only [le_max_left (z-u-b) 0])
      (add_nonneg (le_max_right _ _) hb)
  linarith only [he]

lemma tent_mono (ha:0 ≤ a) (hb:0 ≤ b) (hu:a ≤ u) (hv:b ≤ v) (z:ℝ) :
    tent a b z ≤ tent u v z := by
  rw [tent_sym u, tent_sym a]
  exact (tent_left ha hv z).trans (by rw [tent_sym v,tent_sym v]; exact tent_left (hb.trans hv) hu z)

lemma tent_nn (ha:0 ≤ a) (hb:0 ≤ b) (z:ℝ) : 0 ≤ tent a b z := by
  simpa [tent] using tent_left hb ha z

lemma tent_zero (ha:0 ≤ a) (hb:0 ≤ b) (hz:z ≤ 0) :
    tent a b z = 0 := by
  simp [tent,max_eq_right hz,max_eq_right (show z-a ≤ 0 by linarith),
    max_eq_right (show z-b ≤ 0 by linarith),max_eq_right (show z-a-b ≤ 0 by linarith)]

lemma tent_full (ha:0 ≤ a) (hb:0 ≤ b) (hz:a+b ≤ z) :
    tent a b z = 0 := by
  rw [tent,max_eq_left (show 0 ≤ z-a-b by linarith), max_eq_left (show 0 ≤ z-a by linarith),
    max_eq_left (show 0 ≤ z-b by linarith), max_eq_left (show 0 ≤ z by linarith)]
  ring

lemma area_zero (ha:0 ≤ a) (hb:0 ≤ b) (hz:z ≤ 0) :
    area a b z = 0 := by
  simp [area,max_eq_right hz,max_eq_right (show z-a ≤ 0 by linarith),
    max_eq_right (show z-b ≤ 0 by linarith),max_eq_right (show z-a-b ≤ 0 by linarith)]

lemma area_full (ha:0 ≤ a) (hb:0 ≤ b) (hz:a+b ≤ z) :
    area a b z = a*b := by
  rw [area,max_eq_left (show 0 ≤ z-a-b by linarith), max_eq_left (show 0 ≤ z-a by linarith),
    max_eq_left (show 0 ≤ z-b by linarith), max_eq_left (show 0 ≤ z by linarith)]
  ring

lemma area_mono (ha:0 ≤ a) (hb:0 ≤ b) : Monotone (area a b) :=
  monotone_of_hasDerivAt_nonneg (area_der a b) (tent_nn ha hb)

lemma area_range (ha:0 ≤ a) (hb:0 ≤ b) (z:ℝ) :
    0 ≤ area a b z ∧ area a b z ≤ a*b :=
  ⟨(area_zero ha hb (min_le_right z 0)).symm.trans_le (area_mono ha hb (min_le_left _ _)),
   (area_mono ha hb (le_max_left _ _)).trans_eq (area_full ha hb (le_max_right z (a+b)))⟩

end Kernel

section Bounds

variable {ι:Type} {a b c t u:ℝ} {B:Finset ι}

lemma prob_scale (hc:0 < c) (ht:0 ≤ t) (ht':t ≤ c) :
    t/c ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg ht hc.le,(div_le_one hc).mpr ht'⟩

lemma end_le {f:ℝ → ℝ} (hab:a ≤ b) (hf:ContinuousOn f (Set.Icc a b))
    (h:∀ t, a < t → t < b → ∃ d, HasDerivAt f d t ∧ d ≤ 0) : f b ≤ f a := by
  have hh : ∀ t ∈ interior (Set.Icc a b), DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,hd,hd'⟩ := h t ht.1 ht.2
    exact ⟨hd.differentiableAt,hd.deriv.trans_le hd'⟩
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun x hx => (hh x hx).1.differentiableWithinAt) (fun x hx => (hh x hx).2)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma compare_end {f g:ℝ → ℝ} (hab:a ≤ b) (hf:Continuous f) (hg:Continuous g)
    (h:∀ t, a < t → t < b → ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ d ≤ e) :
    f b - f a ≤ g b - g a := by
  have he : f b - g b ≤ f a - g a := by
    apply end_le (f := fun t => f t - g t) hab (hf.sub hg).continuousOn
    intro t ht ht'
    obtain ⟨d,e,hd,he,hde⟩ := h t ht ht'
    exact ⟨_,hd.fun_sub he,sub_nonpos.mpr hde⟩
  linarith only [he]

/-- A nonnegative upper approximation to the positive part, with a
continuous derivative in the unit interval. -/
def smooth (u x:ℝ) : ℝ :=
  (max x 0 ^ 2 - max (x-u) 0 ^ 2)/(2*u)

def tilt (u x:ℝ) : ℝ := (max x 0 - max (x-u) 0)/u

lemma smooth_der (u x:ℝ) : HasDerivAt (smooth u) (tilt u x) x := by
  have hh := ((pos_sq_der x).sub
    ((pos_sq_der _).comp x ((hasDerivAt_id' x).sub_const u))).div_const (2*u)
  convert hh using 1
  all_goals try rfl
  unfold tilt
  ring

lemma smooth_cont (u:ℝ) : Continuous (smooth u) :=
  continuous_iff_continuousAt.mpr fun x => (smooth_der u x).continuousAt

@[simp] theorem smooth_zero (hu:0 < u) : smooth u 0 = 0 := by
  simp [smooth,max_eq_right (neg_nonpos.mpr hu.le)]

lemma tilt_le (hu:0 < u) (x:ℝ) : tilt u x ∈ Set.Icc (0:ℝ) 1 := by
  unfold tilt
  refine ⟨div_nonneg (sub_nonneg.mpr (max_le_max_right _ (sub_le_self x hu.le))) hu.le, ?_⟩
  rw [div_le_one hu,sub_le_iff_le_add']
  exact max_le (by linarith only [le_max_left (x-u) 0]) (add_nonneg (le_max_right _ _) hu.le)

lemma tilt_mono (hu:0 < u) : Monotone (tilt u) := by
  intro x y h
  rcases le_total x 0 with hx|hx
  · have h' : tilt u x = 0 := by
      rw [tilt,max_eq_right hx,max_eq_right (by linarith:x-u ≤ 0),sub_self,zero_div]
    exact h'.trans_le (tilt_le hu y).1
  rcases le_total u y with hy|hy
  · have h' : tilt u y = 1 := by
      rw [tilt,max_eq_left (hu.le.trans hy),max_eq_left (sub_nonneg.mpr hy),
        sub_sub_cancel,div_self hu.ne']
    exact (tilt_le hu x).2.trans_eq h'.symm
  rw [tilt,tilt,max_eq_left hx,max_eq_left (hx.trans h),max_eq_right (sub_nonpos.mpr hy),
    max_eq_right (sub_nonpos.mpr (h.trans hy))]
  exact div_le_div_of_nonneg_right (by linarith) hu.le

lemma smooth_tangent (hu:0 < u) (x y:ℝ) :
    tilt u x * (y-x) ≤ smooth u y - smooth u x := by
  rcases le_total x y with h|h
  · have he := compare_end h (f := fun t => tilt u x * t) (by fun_prop)
      (smooth_cont u) (fun t ht _ => ⟨_,_,(hasDerivAt_id' t).const_mul _,smooth_der u t,
        by simpa using tilt_mono hu ht.le⟩)
    linarith only [he]
  have he := compare_end h (smooth_cont u) (g := fun t => tilt u x * t) (by fun_prop)
    (fun t _ ht => ⟨_,_,smooth_der u t,(hasDerivAt_id' t).const_mul _,
      by simpa using tilt_mono hu ht.le⟩)
  linarith only [he]

lemma smooth_near (hu:0 < u) (x:ℝ) : x ≤ smooth u x + u := by
  have hh := smooth_tangent hu u x
  rw [show tilt u u = 1 by simp [tilt,max_eq_left hu.le,hu.ne']] at hh
  have h0 := smooth_tangent hu 0 u
  rw [smooth_zero hu, show tilt u 0 = 0 by simp [tilt,max_eq_right (neg_nonpos.mpr hu.le)]] at h0
  linarith only [hh,h0]

lemma smooth_contr (hu:0 < u) (x y z:ℝ) (hz:z ≤ max y 0) :
    tilt u x * (z-x) ≤ smooth u y - smooth u x := by
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hz x) (tilt_le hu x).1).trans ?_
  rcases le_total 0 y with hy|hy
  · rw [max_eq_left hy]; exact smooth_tangent hu _ _
  rw [max_eq_right hy,show smooth u y = 0 by
    rw [smooth,max_eq_right hy,max_eq_right (show y-u ≤ 0 by linarith)]; simp]
  simpa only [smooth_zero hu] using smooth_tangent hu x 0

variable [DecidableEq ι] {F G:Finset ι → ℝ → ℝ}

lemma smooth_source (hu:0 < u) (ht:0 < t) (S:Finset ι) {d:ℝ}
    (h:t*d + S.card*F S t ≤ (∑ j ∈ S, max (F (S.erase j) t) 0) + t*G S t)
    (hg:0 ≤ G S t) :
    tilt u (F S t)*d + (1/t)*(S.card*smooth u (F S t) -
      ∑ j ∈ S, smooth u (F (S.erase j) t)) ≤ G S t := by
  have he := Finset.sum_le_sum (s := S) fun j _ =>
    smooth_contr hu (F S t) (F (S.erase j) t) _ le_rfl
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  have hh := mul_le_mul_of_nonneg_left h (tilt_le hu (F S t)).1
  have hc := mul_le_mul_of_nonneg_right (tilt_le hu (F S t)).2 (mul_nonneg ht.le hg)
  rw [← le_sub_iff_add_le',one_div,← div_eq_inv_mul,div_le_iff₀ ht]
  linarith only [he,hh,hc]

/-- Comparison for a generator with any collection of nonexpansive
order-preserving transition maps fixing the origin. -/
lemma avg_barrier (hc:0 < c) (hf:∀ S ⊆ B, Continuous (F S)) (h0:F ∅ 0 = 0)
    (h:∀ t, 0 < t → t < c → ∀ S ⊆ B,
      0 ≤ G S t ∧ DifferentiableAt ℝ (F S) t ∧
      t*deriv (F S) t + S.card*F S t ≤ (∑ j ∈ S, max (F (S.erase j) t) 0) + t*G S t)
    {g:ℝ → ℝ} (hg:Continuous g) (hd:∀ t, 0 < t → t < c →
      ∃ d, HasDerivAt g d t ∧ avg B (t/c) (fun S => G S t) ≤ d) :
    F B c ≤ g c - g 0 := by
  apply le_of_forall_pos_le_add
  intro u hu
  let H := fun S t => smooth u (F S t)
  have he : Continuous (fun t => avg B (t/c) (fun S => H S t)) :=
    avg_cont (F := H) (fun S hS => (smooth_cont _).comp (hf S hS)) (by fun_prop)
  have hh := compare_end hc.le he hg (by
    intro t ht ht'
    have hD : ∀ S ⊆ B, HasDerivAt (H S) (tilt u (F S t)*deriv (F S) t) t := fun S hS =>
      (smooth_der u _).comp t (h t ht ht' S hS).2.1.hasDerivAt
    obtain ⟨d,hde,hd'⟩ := hd t ht ht'
    refine ⟨_,_,avg_drift ht ht' hD,hde,le_trans ?_ hd'⟩
    exact avg_mono (prob_scale hc ht.le ht'.le) fun S hS =>
      smooth_source hu ht S (F := F) (G := G) (h t ht ht' S hS).2.2 (h t ht ht' S hS).1)
  simp only [div_self hc.ne',avg_one,zero_div,avg_zero,H,h0,smooth_zero hu,sub_zero] at hh
  exact (smooth_near hu _).trans (add_le_add_left hh _)

end Bounds

section Occupation

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {z:Chip α}
  {R:Deck α} {M a b c t u v:ℝ} {S B:Finset ι} {Z:ι → Chip α}

/-- Second difference of a label operator evaluated at a threshold. -/
def turn (X:α → ℝ≥0) (z:Chip α) (a b v:ℝ) : ℝ :=
  ∑ i, z.2 i * tent a b ((X i:ℝ)-v)

lemma turn_eq (X:α → ℝ≥0) (z:Chip α) (a b v:ℝ) :
    turn X z a b v = actOf X z (v+a+b) - actOf X z (v+a) - actOf X z (v+b) + actOf X z v := by
  simp only [turn,tent,actOf,bonus,← sub_sub, mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

lemma turn_nn (X:α → ℝ≥0) (hz:0 ≤ z) (ha:0 ≤ a) (hb:0 ≤ b) (v:ℝ) :
    0 ≤ turn X z a b v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hz.2 i) (tent_nn ha hb _)

lemma turn_mono (X:α → ℝ≥0) (hz:0 ≤ z) (ha:0 ≤ a) (hb:0 ≤ b)
    (hu:a ≤ u) (hv:b ≤ v) (x:ℝ) :
    turn X z a b x ≤ turn X z u v x :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tent_mono ha hb hu hv _) (hz.2 i)

/-- Cumulative occupation charged to the quarter moment of a label. -/
def reach (X:α → ℝ≥0) (z:Chip α) (a b:ℝ) (R:Deck α) (t:ℝ) : ℝ :=
  ∑ i, z.2 i * fourth (X i:ℝ) * (a*b - area a b ((X i:ℝ) - deckV X R t))

lemma reach_range (X:α → ℝ≥0) (hz:0 ≤ z) (ha:0 ≤ a) (hb:0 ≤ b) (R:Deck α)
    (t:ℝ) : 0 ≤ reach X z a b R t ∧ reach X z a b R t ≤ weight X z * (a*b) := by
  have hw : ∀ i, 0 ≤ z.2 i * fourth (X i:ℝ) := fun i => mul_nonneg (hz.2 i) (fourth_nn _)
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i)
    (sub_nonneg.mpr (area_range ha hb _).2)),?_⟩
  rw [weight,add_mul,Finset.sum_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg hz.1 (mul_nonneg ha hb))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (area_range ha hb _).1) (hw i))

lemma reach_cont (X:α → ℝ≥0) (z:Chip α) (a b:ℝ) (hR:Valid R) :
    Continuous (reach X z a b R) := by
  have hv := hR.cont X
  unfold reach area
  fun_prop

lemma reach_mono (X:α → ℝ≥0) (hz:0 ≤ z) (ha:0 ≤ a) (hb:0 ≤ b)
    {T:Deck α} (hv:deckV X R t ≤ deckV X T t) :
    reach X z a b R t ≤ reach X z a b T t :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (area_mono ha hb (sub_le_sub_left hv _)) _)
      (mul_nonneg (hz.2 i) (fourth_nn _))

lemma reach_der (X:α → ℝ≥0) (z:Chip α) (a b:ℝ) (hR:Valid R)
    (ht:0 < t) :
    HasDerivAt (reach X z a b R)
      (∑ i, z.2 i * fourth (X i:ℝ) * (tent a b ((X i:ℝ)-deckV X R t) *
        deriv (deckV X R) t)) t := by
  refine HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t =>
    z.2 i * fourth (X i:ℝ) * (a*b-area a b ((X i:ℝ)-deckV X R t))) fun i _ => ?_
  have h := (area_der a b _).comp t ((hR.has_deriv X ht).const_sub (X i:ℝ))
  simpa only [mul_neg,neg_neg,Function.comp_def] using
    (h.const_sub (a*b)).const_mul (z.2 i * fourth (X i:ℝ))

lemma drift_factor (hm:0 ≤ M) (ht:0 < t) (ht':t ≤ c) {d x:ℝ} (hx:t ≤ x)
    (hd:fourth t ≤ (M+2)*d) :
    t ≤ (M+2)*Real.sqrt c * (fourth x*d) := by
  have hq := fourth_nn t
  have hd' : 0 ≤ d := nonneg_of_mul_nonneg_right (hq.trans hd) (by positivity)
  have he : t = fourth t * fourth t * Real.sqrt t := by
    rw [← sq,fourth_sq,← sq,Real.sq_sqrt ht.le]
  calc
    t = _ := he
    _ ≤ fourth x * ((M+2)*d) * Real.sqrt c :=
      mul_le_mul (mul_le_mul (fourth_mono hx) hd hq (fourth_nn _))
        (Real.sqrt_le_sqrt ht') (Real.sqrt_nonneg _) (by have := fourth_nn x; positivity)
    _ = _ := by ring

lemma Panel.reach_rate (h:Panel X Z S M) (hz:0 ≤ z)
    (ha:0 ≤ a) (hb:0 ≤ b) (ht:0 < t) (ht':t ≤ c) (hc:c ≤ 1) :
    t * turn X z a b (deckV X (pile Z S) t) ≤
      (M+2)*Real.sqrt c * deriv (reach X z a b (pile Z S)) t := by
  rw [(reach_der X z a b (h.valid S) ht).deriv,turn,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_total (X i:ℝ) (deckV X (pile Z S) t) with hx|hx
  · simp [tent_zero ha hb (sub_nonpos.mpr hx)]
  have he := drift_factor h.nn ht ht' (((h.valid S).lower X ht.le).trans hx)
    (h.drift ht (ht'.trans hc))
  exact (mul_le_mul_of_nonneg_right he
    (mul_nonneg (hz.2 i) (tent_nn ha hb ((X i:ℝ)-deckV X (pile Z S) t)))).trans_eq (by ring)

variable [DecidableEq ι]

lemma avg_increasing {F:Finset ι → ℝ → ℝ} (ht:0 < t) (ht':t < c)
    (hd:∀ S ⊆ B, DifferentiableAt ℝ (F S) t)
    (hm:∀ S ⊆ B, ∀ j ∈ B \ S, F S t ≤ F (insert j S) t) :
    DifferentiableAt ℝ (fun x => avg B (x/c) (fun S => F S x)) t ∧
    avg B (t/c) (fun S => deriv (F S) t) ≤
      deriv (fun x => avg B (x/c) (fun S => F S x)) t := by
  have he := avg_drift_out ht ht' (fun S hS => (hd S hS).hasDerivAt)
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv]
  exact avg_mono (prob_scale (ht.trans ht') ht.le ht'.le) fun S hS => le_add_of_nonneg_right
    (mul_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr ht'.le))
      (Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hm S hS j hj)))

def watch (X:α → ℝ≥0) (Z:ι → Chip α) (B:Finset ι)
    (z:Chip α) (a b c t:ℝ) : ℝ :=
  avg B (t/c) (fun S => reach X z a b (pile Z S) t)

lemma Panel.watch_der (h:Panel X Z B M) (hz:0 ≤ z)
    (ha:0 ≤ a) (hb:0 ≤ b) (ht:0 < t) (ht':t < c) (hc:c ≤ 1) :
    DifferentiableAt ℝ (watch X Z B z a b c) t ∧
    t * avg B (t/c) (fun S => turn X z a b (deckV X (pile Z S) t)) ≤
      (M+2)*Real.sqrt c * deriv (watch X Z B z a b c) t := by
  have hm := h.nn
  have hw := avg_increasing (B := B) (F := fun S => reach X z a b (pile Z S)) ht ht'
    (fun S _ => (reach_der X z a b (h.valid S) ht).differentiableAt) (by
      intro S _ j hj
      rw [pile_insert Z (Finset.mem_sdiff.mp hj).2]
      exact reach_mono X hz ha hb (sub_nonneg.mp
        (gain_bound h.grid (h.valid S) (h.legal j) ht.le).1))
  refine ⟨hw.1, le_trans ?_ (mul_le_mul_of_nonneg_left hw.2 (by positivity))⟩
  rw [← avg_mul,← avg_mul]
  exact avg_mono (prob_scale (ht.trans ht') ht.le ht'.le) fun S hS =>
    (h.sub hS).reach_rate hz ha hb ht ht'.le hc

def counter (X:α → ℝ≥0) (Z:ι → Chip α) (B:Finset ι)
    (a b c t:ℝ) : ℝ :=
  ∑ j ∈ B, watch X Z (B.erase j) (Z j) a b c t

def shocks (X:α → ℝ≥0) (Z:ι → Chip α) (a b:ℝ)
    (S:Finset ι) (t:ℝ) : ℝ :=
  ∑ j ∈ S, turn X (Z j) a b (deckV X (pile Z (S.erase j)) t)

lemma Panel.shocks_nn (h:Panel X Z B M) (ha:0 ≤ a) (hb:0 ≤ b)
    (S:Finset ι) (t:ℝ) : 0 ≤ shocks X Z a b S t :=
  Finset.sum_nonneg fun j _ => turn_nn X (h.legal j).1 ha hb _

lemma Panel.counter_cont (h:Panel X Z B M) (a b c:ℝ) :
    Continuous (counter X Z B a b c) :=
  continuous_finsetSum _ fun j _ => avg_cont (F := fun S => reach X (Z j) a b (pile Z S))
    (fun S _ => reach_cont X _ _ _ (h.valid S)) (by fun_prop)

lemma Panel.counter_range (h:Panel X Z B M) (ha:0 ≤ a) (hb:0 ≤ b)
    (hc:0 < c) (ht:0 ≤ t) (ht':t ≤ c) :
    0 ≤ counter X Z B a b c t ∧ counter X Z B a b c t ≤ M * (a*b) := by
  have hu := prob_scale hc ht ht'
  refine ⟨Finset.sum_nonneg fun j _ => avg_nonneg hu (fun _ _ =>
    (reach_range X (h.legal j).1 ha hb _ _).1),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.cap (mul_nonneg ha hb))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => avg_le hu
    (fun _ _ => (reach_range X (h.legal j).1 ha hb _ _).2)

lemma Panel.counter_der (h:Panel X Z B M) (ha:0 ≤ a) (hb:0 ≤ b)
    (ht:0 < t) (ht':t < c) (hc:c ≤ 1) :
    DifferentiableAt ℝ (counter X Z B a b c) t ∧
    avg B (t/c) (fun S => shocks X Z a b S t) ≤
      ((M+2)*Real.sqrt c/c) * deriv (counter X Z B a b c) t := by
  have he := fun j => (h.sub (Finset.erase_subset j B)).watch_der
    (h.legal j).1 ha hb ht ht' hc
  have hd := HasDerivAt.fun_sum (u := B) fun j _ => (he j).1.hasDerivAt
  have hh := Finset.sum_le_sum (s := B) fun j _ => (he j).2
  rw [← Finset.mul_sum,← Finset.mul_sum] at hh
  refine ⟨hd.differentiableAt,?_⟩
  unfold counter shocks
  rw [hd.deriv,avg_erase B (t/c) (fun j S => turn X (Z j) a b (deckV X (pile Z S) t)),
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (ht.trans ht').le

def crest (M c:ℝ) : ℝ := ((M+2)*Real.sqrt c/c)*M + 2*c

lemma Panel.force_bound (h:Panel X Z B M) (ha:0 ≤ a) (hb:0 ≤ b)
    (hc:0 < c) (hc':c ≤ 1) {F:Finset ι → ℝ → ℝ}
    (hf:∀ S ⊆ B, Continuous (F S)) (h0:F ∅ 0 = 0)
    (hd:∀ t, 0 < t → t < c → ∀ S ⊆ B, DifferentiableAt ℝ (F S) t ∧
      t*deriv (F S) t + S.card*F S t ≤ (∑ j ∈ S, max (F (S.erase j) t) 0) +
        t*(shocks X Z a b S t + 2*(a*b))) :
    F B c ≤ crest M c * (a*b) := by
  have hm := h.nn
  let k := (M+2)*Real.sqrt c/c
  have hk : 0 ≤ k := by unfold k; positivity
  let g := fun t => k * counter X Z B a b c t + 2*(a*b)*t
  have he := h.counter_cont a b c
  have hg : Continuous g := (continuous_const.mul he).add (continuous_const.mul continuous_id)
  refine (avg_barrier hc hf h0 (G := fun S t => shocks X Z a b S t + 2*(a*b))
    (fun t ht ht' S hS => ⟨add_nonneg (h.shocks_nn ha hb _ _) (by positivity),
      hd t ht ht' S hS⟩) hg ?_).trans ?_
  · intro t ht ht'
    have hw := h.counter_der ha hb ht ht' hc'
    refine ⟨_,(hw.1.hasDerivAt.const_mul k).fun_add
      ((hasDerivAt_id' t).const_mul (2*(a*b))),?_⟩
    rw [avg_add,avg_const,mul_one]
    exact add_le_add_left hw.2 _
  have hu := (h.counter_range ha hb hc hc.le le_rfl).2
  have hl := (h.counter_range ha hb hc le_rfl hc.le).1
  unfold g crest
  change _ ≤ (k*M+2*c)*(a*b)
  linarith only [mul_le_mul_of_nonneg_left hu hk,mul_nonneg hk hl]

end Occupation

section Interaction

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M a b c t u v:ℝ} {S B:Finset ι} {Z:ι → Chip α} {p:Bool}

lemma bonus_add (X:α → ℝ≥0) (x y:Chip α) (v:ℝ) :
    bonus X (x+y) v = bonus X x v + bonus X y v := by
  simp only [bonus, Prod.fst_add,Prod.snd_add, Pi.add_apply, add_mul,Finset.sum_add_distrib]
  ring

lemma bonus_smul (X:α → ℝ≥0) (a:ℝ) (x:Chip α) (v:ℝ) :
    bonus X (a • x) v = a * bonus X x v := by
  rw [bonus,bonus,mul_add,Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  exact mul_assoc a (x.2 j) _

/-- Two versions of the same additional data, as separate or merged labels. -/
def branch (p:Bool) (x y:Chip α) (R:Deck α) : Deck α :=
  if p then x ::ₘ y ::ₘ R else (x+y) ::ₘ R

def hits (p:Bool) : ℕ := if p then 2 else 1

structure Probes (x y:Chip α) (p:Bool) : Prop where
  left : Legal x
  right : Legal y
  single : p = false → Legal (x+y)

lemma Probes.valid (h:Probes x y p) (hR:Valid R) : Valid (branch p x y R) := by
  cases p
  · exact hR.cons (h.single rfl)
  · exact (hR.cons h.right).cons h.left

def gap (X:α → ℝ≥0) (x y:Chip α) (p:Bool) (R:Deck α) (t:ℝ) : ℝ :=
  deckV X (branch p x y R) t - deckV X (x ::ₘ R) t - deckV X (y ::ₘ R) t + deckV X R t

def delay (X:α → ℝ≥0) (x y:Chip α) (R:Deck α) (t:ℝ) : ℝ :=
  bonus X x (deckV X R t) - bonus X x (deckV X (y ::ₘ R) t) +
  (bonus X y (deckV X R t) - bonus X y (deckV X (x ::ₘ R) t))

def change (X:α → ℝ≥0) (x y:Chip α) (p:Bool) (z:Chip α)
    (R:Deck α) (t:ℝ) : ℝ :=
  actOf X z (deckV X (branch p x y R) t) -
    actOf X z (deckV X R t + gain X x R t + gain X y R t)

lemma gap_cont (X:α → ℝ≥0) (h:Probes x y p) (hR:Valid R) :
    Continuous (gap X x y p R) :=
  ((((h.valid hR).cont X).sub ((hR.cons h.left).cont X)).sub
    ((hR.cons h.right).cont X)).add (hR.cont X)

lemma gap_der (X:α → ℝ≥0) (h:Probes x y p) (hR:Valid R) (ht:0 < t) :
    HasDerivAt (gap X x y p R)
      (deriv (deckV X (branch p x y R)) t - deriv (deckV X (x ::ₘ R)) t -
      deriv (deckV X (y ::ₘ R)) t + deriv (deckV X R) t) t :=
  ((((h.valid hR).has_deriv X ht).fun_sub ((hR.cons h.left).has_deriv X ht)).fun_sub
    ((hR.cons h.right).has_deriv X ht)).fun_add (hR.has_deriv X ht)

lemma change_eq (X:α → ℝ≥0) (x y:Chip α) (p:Bool) (z:Chip α)
    (R:Deck α) (t:ℝ) :
    change X x y p z R t + turn X z (gain X x R t) (gain X y R t) (deckV X R t) =
      actOf X z (deckV X (branch p x y R) t) - actOf X z (deckV X (x ::ₘ R) t) -
        actOf X z (deckV X (y ::ₘ R) t) + actOf X z (deckV X R t) := by
  rw [change,turn_eq,gain,gain,add_sub_cancel,add_sub_cancel]
  ring

lemma delay_piece (hX:∀ i, X i ≤ 1) (hx:Legal x) (hy:Legal y)
    (hR:Valid R) (ht:0 < t) (ht':t ≤ 1) :
    0 ≤ bonus X x (deckV X R t) - bonus X x (deckV X (y ::ₘ R) t) ∧
    t * (bonus X x (deckV X R t) - bonus X x (deckV X (y ::ₘ R) t)) ≤
      weight X x * weight X y := by
  have hh := gain_bound hX hR hy ht.le
  have hv := sub_nonneg.mp hh.1
  have hn := sub_nonneg.mpr (bonus_anti X hx.1 hv)
  have he := (act_mark hX hx).tail (ht.le.trans (hR.lower X ht.le)) hv
  simp only [actOf,add_sub_cancel_left] at he
  exact ⟨hn,(mul_le_mul_of_nonneg_right ((fourth_unit ht').1.trans (fourth_mono
    (hR.lower X ht.le))) hn).trans (he.trans (mul_le_mul_of_nonneg_left hh.2 (weight_nn X hx.1)))⟩

lemma delay_size (hX:∀ i, X i ≤ 1) (hx:Legal x) (hy:Legal y)
    (hR:Valid R) (ht:0 < t) (ht':t ≤ 1) :
    0 ≤ delay X x y R t ∧ t * delay X x y R t ≤ 2*(weight X x * weight X y) := by
  have h := delay_piece hX hx hy hR ht ht'
  have k := delay_piece hX hy hx hR ht ht'
  exact ⟨add_nonneg h.1 k.1,by unfold delay; linarith only [h.2,k.2]⟩

variable [DecidableEq ι]

lemma Panel.gap_ode (h:Panel X Z B M) (S:Finset ι) (ht:0 < t)
    (hp:Probes x y p) :
    t*deriv (gap X x y p (pile Z S)) t + (S.card+(hits p:ℝ))*gap X x y p (pile Z S) t =
      (∑ j ∈ S, (change X x y p (Z j) (pile Z (S.erase j)) t +
        turn X (Z j) (gain X x (pile Z (S.erase j)) t)
          (gain X y (pile Z (S.erase j)) t) (deckV X (pile Z (S.erase j)) t))) -
      (if p then delay X x y (pile Z S) t else 0) := by
  rw [(gap_der X hp (h.valid S) ht).deriv,gap]
  simp only [change_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hx := h.ode1 S ht hp.left
  have hy := h.ode1 S ht hp.right
  have hv := h.ode0 S ht
  have ha (z:Chip α) (R:Deck α) : actOf X z (deckV X R t) =
      deckV X R t + bonus X z (deckV X R t) := rfl
  rw [ha] at hx hy
  cases p
  · have hm := h.ode1 S ht (hp.single rfl)
    rw [ha,bonus_add] at hm
    simp only [branch,hits,Bool.false_eq_true,if_false,Nat.cast_one]
    linarith only [hm,hv,hx,hy]
  have hm := h.ode2 S ht hp.left hp.right
  rw [ha x,ha y] at hm
  simp only [branch,hits,if_true,Nat.cast_ofNat,delay]
  linarith only [hm,hv,hx,hy]

lemma UnitSlope.scaled {f:ℝ → ℝ} (h:UnitSlope f) (s x y:ℝ) :
    s*(f x - f y) ≤ max (s*(x-y)) 0 := by
  rcases le_total 0 s with hs|hs <;> rcases le_total x y with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr
      (h.mono hx))).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (h.lip hx)) hs).trans
      (le_max_left _ _)
  · exact (mul_le_mul_of_nonpos_left (show x-y ≤ f x-f y by linarith only [h.lip hx]) hs).trans
      (le_max_left _ _)
  exact (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr (h.mono hx))).trans (le_max_right _ _)

lemma change_bound (X:α → ℝ≥0) (x y:Chip α) (p:Bool) (hz:Legal z)
    (R:Deck α) (t s:ℝ) :
    s * change X x y p z R t ≤ max (s * gap X x y p R t) 0 := by
  rw [change,show gap X x y p R t =
    deckV X (branch p x y R) t - (deckV X R t + gain X x R t + gain X y R t) by
      unfold gap gain; ring]
  exact (act_slope X hz).scaled s _ _

lemma hits_pos (p:Bool) : 0 < hits p := by cases p <;> decide

lemma hits_le (p:Bool) (ht:0 ≤ t) (ht':t ≤ 1) : t ^ hits p ≤ t := by
  cases p
  · simp [hits]
  simpa [hits,sq] using mul_le_of_le_one_right ht ht'

lemma power_balance {ε:ℝ} {f:ℝ → ℝ} (n:ℝ) (k:ℕ) (hk:0 < k)
    (hf:DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (fun t => ε*t^k*f t) t ∧
    t*deriv (fun t => ε*t^k*f t) t + n*(ε*t^k*f t) =
      ε*t^k*(t*deriv f t + (n+k)*f t) := by
  have hh := (((hasDerivAt_id' t).fun_pow k).const_mul ε).fun_mul hf.hasDerivAt
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

lemma Panel.gap_balance (h:Panel X Z B M) (S:Finset ι) (ht:0 < t)
    (ht':t ≤ 1) (hp:Probes x y p) {ε:ℝ} (hε:-1 ≤ ε) (hε':ε ≤ 1) :
    let F := fun S t => ε*t^hits p*gap X x y p (pile Z S) t
    DifferentiableAt ℝ (F S) t ∧
      t*deriv (F S) t + S.card*F S t ≤
        (∑ j ∈ S, max (F (S.erase j) t) 0) +
        t*(shocks X Z (weight X x) (weight X y) S t + 2*(weight X x*weight X y)) := by
  have he := power_balance (ε := ε) S.card _ (hits_pos p)
    (gap_der X hp (h.valid S) ht).differentiableAt
  refine ⟨he.1,?_⟩
  rw [he.2,h.gap_ode S ht hp,mul_sub,sub_eq_add_neg,shocks,mul_add t,← add_assoc,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · rw [mul_add]
    refine add_le_add (change_bound X x y p (h.legal j) _ _ _) ?_
    have ha := gain_bound h.grid (h.valid (S.erase j)) hp.left ht.le
    have hb := gain_bound h.grid (h.valid (S.erase j)) hp.right ht.le
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (pow_nonneg ht.le (hits p)) hε').trans (hits_le _ ht.le ht'))
      (turn_nn X (h.legal j).1 ha.1 hb.1 _)).trans (mul_le_mul_of_nonneg_left
        (turn_mono X (h.legal j).1 ha.1 hb.1 ha.2 hb.2 _) ht.le)
  have ha := weight_nn X hp.left.1
  have hb := weight_nn X hp.right.1
  cases p
  · simp only [Bool.false_eq_true,if_false,mul_zero,neg_zero]
    positivity
  have hw := delay_size h.grid hp.left hp.right (h.valid S) ht ht'
  simp only [if_true,hits]
  linarith only [mul_le_mul_of_nonneg_right hε
    (mul_nonneg (sq_nonneg t) hw.1),mul_le_mul_of_nonneg_left hw.2 ht.le]

lemma Panel.gap_bound (h:Panel X Z B M) (hc:0 < c) (hc':c ≤ 1)
    (hp:Probes x y p) :
    c^hits p * |gap X x y p (pile Z B) c| ≤ crest M c * (weight X x*weight X y) := by
  have he (ε:ℝ) (hε:-1 ≤ ε) (hε':ε ≤ 1) :=
    h.force_bound (weight_nn X hp.left.1) (weight_nn X hp.right.1) hc hc'
      (F := fun S t => ε*t^hits p*gap X x y p (pile Z S) t)
      (fun S _ => (continuous_const.mul (continuous_id.pow _)).mul
        (gap_cont X hp (h.valid S))) (by simp [zero_pow (hits_pos p).ne'])
      (fun _ ht ht' S _ => h.gap_balance S ht (ht'.le.trans hc') hp hε hε')
  rw [← abs_of_nonneg (pow_nonneg hc.le (hits p)),← abs_mul,abs_le]
  exact ⟨by linarith only [he (-1) le_rfl (by norm_num)],
    by simpa only [one_mul] using he 1 (by norm_num) le_rfl⟩

structure Room (X:α → ℝ≥0) (R:Deck α) (M:ℝ) : Prop where
  grid : ∀ i, X i ≤ 1
  valid : Valid R
  cap : weight X R.sum ≤ M

omit [DecidableEq ι] in
lemma Panel.room (h:Panel X Z B M) : Room X (pile Z B) M :=
  ⟨h.grid,h.valid _,h.budget⟩

lemma Valid.sum_nn (h:Valid R) : 0 ≤ R.sum :=
  Multiset.sum_nonneg fun _ hz => (h _ hz).1

lemma Room.nn (h:Room X R M) : 0 ≤ M := (weight_nn X h.valid.sum_nn).trans h.cap

lemma Room.gap_bound (h:Room X R M) (hc:0 < c) (hc':c ≤ 1)
    (hp:Probes x y p) :
    c^hits p * |gap X x y p R c| ≤ crest M c * (weight X x*weight X y) := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  have hh : Panel X Z Finset.univ M := by
    refine ⟨h.grid,fun j => Valid.of_pile (by rw [hZ]; exact h.valid) (Finset.mem_univ j),?_⟩
    rw [← pile_sum Z _ (weight X),← weight_deck,hZ]
    exact h.cap
  rw [← hZ]
  exact hh.gap_bound hc hc' hp

/-- Uniform local bound on an interval bounded away from zero. -/
def bulk (M a:ℝ) : ℝ := ((M+2)*M+2)/a^3

lemma bulk_pos (hM:0 ≤ M) (ha:0 < a) : 0 < bulk M a := by
  unfold bulk; positivity

lemma crest_nn (hM:0 ≤ M) (hc:0 < c) : 0 ≤ crest M c := by
  unfold crest; positivity

lemma crest_le (hm:0 ≤ M) (ha:0 < a) (hc:a ≤ c) (hc':c ≤ 1) (p:Bool) :
    crest M c ≤ c^hits p * bulk M a := by
  have ht := ha.trans_le hc
  have he : c^2 ≤ c^hits p := by
    cases p
    · simpa [hits,sq] using mul_le_of_le_one_right ht.le hc'
    · simp [hits]
  have hw : c*crest M c ≤ (M+2)*M+2 := by
    rw [crest,mul_add,← mul_assoc, mul_div_cancel₀ _ ht.ne']
    linarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hc')
      (show 0 ≤ (M+2)*M by positivity),mul_le_of_le_one_right ht.le hc', hc']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (bulk_pos hm ha).le)
  rw [bulk,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hc 3) (crest_nn hm ht)
  linarith only [he',mul_le_mul_of_nonneg_left hw (sq_nonneg c)]

lemma Room.gap_le (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hp:Probes x y p) :
    |gap X x y p R t| ≤ bulk M a * (weight X x*weight X y) := by
  have hc := ha.trans_le ht
  apply le_of_mul_le_mul_left _ (pow_pos hc (hits p))
  rw [← mul_assoc]
  exact (h.gap_bound hc ht' hp).trans (mul_le_mul_of_nonneg_right
    (crest_le h.nn ha ht ht' p) (mul_nonneg (weight_nn X hp.left.1) (weight_nn X hp.right.1)))

lemma Room.gain_change (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) (hy:Legal y) :
    |gain X x (y ::ₘ R) t - gain X x R t| ≤ bulk M a * (weight X x*weight X y) := by
  rw [show gain X x (y ::ₘ R) t - gain X x R t = gap X x y true R t by
    simp only [gap,branch,if_true,gain]; ring]
  exact h.gap_le ha ht ht' ⟨hx,hy,by simp⟩

lemma Room.join_change (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) (hy:Legal y) (hxy:Legal (x+y)) :
    |deckV X ((x+y) ::ₘ R) t - deckV X (x ::ₘ y ::ₘ R) t| ≤
      2 * bulk M a * weight X x * weight X y := by
  have h₁ := h.gap_le ha ht ht' (p := false) (x := x) (y := y) ⟨hx,hy,fun _ => hxy⟩
  have h₂ := h.gap_le ha ht ht' (p := true) (x := x) (y := y) ⟨hx,hy,by simp⟩
  rw [show deckV X ((x+y) ::ₘ R) t - deckV X (x ::ₘ y ::ₘ R) t =
    gap X x y false R t - gap X x y true R t by
      simp only [gap,branch,Bool.false_eq_true,if_false,if_true]; ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Interaction

section Dual

lemma av_cont {f:ℝ → ℝ} (k:ℕ) (hf:Continuous f) : Continuous (av k f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t u => u^k * f (u*t)) (by unfold Function.uncurry; fun_prop) _ _

variable {ι:Type} [DecidableEq ι] {S T B:Finset ι}
    {m:ι → Finset ι → ℝ → ℝ} {a c t u K L:ℝ} {r:ι → ℝ}

structure Gates (m:ι → Finset ι → ℝ → ℝ) : Prop where
  cont : ∀ i S, Continuous (m i S)
  unit : ∀ i S u, m i S u ∈ Set.Icc (0:ℝ) 1

/-- Adjoint in the time variable measured backwards from the terminal point. -/
def backStep (m:ι → Finset ι → ℝ → ℝ) (w:Finset ι → Finset ι → ℝ → ℝ)
    (T S:Finset ι) (u:ℝ) : ℝ :=
  ∑ j ∈ T, av (T.card-1) (fun v => m j S v * w (T.erase j) (insert j S) v) u

def back (m:ι → Finset ι → ℝ → ℝ) (T S:Finset ι) : ℝ → ℝ :=
  (backStep m)^[T.card] (fun _ _ _ => 1) T S

@[simp] theorem back_empty (m:ι → Finset ι → ℝ → ℝ) (S:Finset ι) (u:ℝ) :
    back m ∅ S u = 1 := rfl

lemma back_eq (m:ι → Finset ι → ℝ → ℝ) (hT:T.Nonempty) (S:Finset ι) (u:ℝ) :
    back m T S u = ∑ j ∈ T, av (T.card-1)
      (fun v => m j S v * back m (T.erase j) (insert j S) v) u := by
  rw [back,show T.card = (T.card-1)+1 by have := Finset.card_pos.mpr hT; omega,
    Function.iterate_succ_apply',backStep]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [back, Finset.card_erase_of_mem hj,Nat.add_sub_cancel]

lemma Gates.back_cont (h:Gates m) (T S:Finset ι) : Continuous (back m T S) := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|he
    · subst T; exact continuous_const
    rw [funext (back_eq m he S)]
    exact continuous_finsetSum _ fun j hj => av_cont _ ((h.cont j S).mul
      (ih _ (Finset.erase_ssubset hj) _))

lemma Gates.back_range (h:Gates m) (T S:Finset ι) (u:ℝ) :
    back m T S u ∈ Set.Icc (0:ℝ) 1 := by
  induction T using Finset.strongInductionOn generalizing S u with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|he
    · simp [he]
    rw [back_eq m he]
    have hn := Finset.card_pos.mpr he
    have hc : ((T.card-1 : ℕ):ℝ)+1 = T.card := by
      rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
    constructor
    · refine Finset.sum_nonneg fun j hj => ?_
      rw [← zero_div ((T.card-1:ℕ)+1:ℝ),← av_const _ _ u]
      exact av_mono _ continuous_const ((h.cont j S).mul (h.back_cont _ _)) fun v _ =>
        mul_nonneg (h.unit _ _ _).1 (ih _ (Finset.erase_ssubset hj) _ _).1
    have hh : (∑ _j ∈ T, 1/((T.card-1:ℕ)+1:ℝ)) = 1 := by
      rw [hc,Finset.sum_const,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
    refine (Finset.sum_le_sum ?_).trans_eq hh
    intro j hj
    rw [← av_const _ _ u]
    exact av_mono _ ((h.cont j S).mul (h.back_cont _ _)) continuous_const fun v _ =>
      mul_le_one₀ (h.unit _ _ _).2 (ih _ (Finset.erase_ssubset hj) _ _).1
        (ih _ (Finset.erase_ssubset hj) _ _).2

lemma Gates.back_der (h:Gates m) (T S:Finset ι) (hu:0 < u) :
    HasDerivAt (back m T S)
      (((∑ j ∈ T, m j S u * back m (T.erase j) (insert j S) u) -
        T.card*back m T S u)/u) u := by
  rcases T.eq_empty_or_nonempty with he|he
  · subst T
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,sub_self,zero_div]
    exact hasDerivAt_const _ _
  have hn := Finset.card_pos.mpr he
  have hc : ((T.card-1 : ℕ):ℝ)+1 = T.card := by
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  have hd := HasDerivAt.fun_sum (u := T) fun j _ =>
    av_deriv (T.card-1) ((h.cont j S).mul (h.back_cont (T.erase j) (insert j S))) hu
  rw [funext (back_eq m he S)]
  simp only [hc,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum] at hd
  exact hd

lemma Gates.dummy (h:Gates m) (T S:Finset ι) (hu:0 ≤ u) :
    back m T S u = av T.card (back m T S) u + ∑ j ∈ T, av T.card
      (fun v => m j S v * back m (T.erase j) (insert j S) v) u := by
  rcases hu.eq_or_lt with he|hu
  · subst u
    rcases T.eq_empty_or_nonempty with hT|hT
    · simp [hT,av_zero]
    have hn := Finset.card_pos.mpr hT
    have hc : ((T.card-1 : ℕ):ℝ)+1 = T.card := by
      rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
    simp only [av_zero,← Finset.sum_div,← add_div]
    have he := back_eq m hT S 0
    simp only [av_zero,hc,← Finset.sum_div] at he
    rw [eq_div_iff (by positivity)] at he ⊢
    linarith only [he]
  let f := fun j v => m j S v * back m (T.erase j) (insert j S) v
  have hc : ∀ j, Continuous (f j) := fun j => (h.cont _ _).mul (h.back_cont _ _)
  have he : Continuous (fun t => ∑ j ∈ T, f j t) := continuous_finsetSum _ fun j _ => hc j
  rw [← av_sum T.card hc,← av_add _ (h.back_cont _ _) he]
  refine av_by_deriv _ (h.back_cont _ _) ((h.back_cont _ _).add he) ?_ hu
  intro t ht
  convert h.back_der T S ht using 1
  simp only [f,Pi.add_apply]
  ring

lemma av_abs_bound {f g:ℝ → ℝ} (k:ℕ) (hf:Continuous f) (hg:Continuous g)
    (h:∀ v ∈ Set.Icc (0:ℝ) 1, |f (v*u) - g (v*u)| ≤ K) :
    |av k f u - av k g u| ≤ K / (k+1:ℝ) := by
  rw [abs_sub_le_iff]
  exact ⟨av_sub_le k hf hg (fun v hv => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h v hv)).1),
    av_sub_le k hg hf (fun v hv => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h v hv)).2)⟩

lemma prod_unit_diff {x y z w:ℝ} (hx:x ∈ Set.Icc (0:ℝ) 1)
    (hw:w ∈ Set.Icc (0:ℝ) 1) :
    |x*y-z*w| ≤ |x-z| + |y-w| := by
  rw [show x*y-z*w = (x-z)*w+x*(y-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg hx.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hw.2)
    (mul_le_of_le_one_left (abs_nonneg _) hx.2)

structure StableGates (m:ι → Finset ι → ℝ → ℝ) (r:ι → ℝ) (u K L:ℝ) : Prop
    extends Gates m where
  nn : ∀ i, 0 ≤ r i
  kp : 0 ≤ K
  lp : 0 ≤ L
  bound : ∀ i S, ∀ v ∈ Set.Icc (0:ℝ) u, |m i S v - 1| ≤ K * r i
  jump : ∀ i j S, ∀ v ∈ Set.Icc (0:ℝ) u,
    |m j S v - m j (insert i S) v| ≤ L * r j * r i

lemma back_insert (m:ι → Finset ι → ℝ → ℝ) {i:ι} (hi:i ∉ T) (S:Finset ι) (u:ℝ) :
    back m (insert i T) S u =
      av T.card (fun v => m i S v * back m T (insert i S) v) u +
      ∑ j ∈ T, av T.card
        (fun v => m j S v * back m (insert i (T.erase j)) (insert j S) v) u := by
  rw [back_eq m (Finset.insert_nonempty _ _),Finset.card_insert_of_notMem hi,
    Nat.add_sub_cancel,Finset.sum_insert hi,Finset.erase_insert hi]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.erase_insert_of_ne (show i ≠ j from fun he => hi (he ▸ hj))]

lemma StableGates.back_jump (h:StableGates m r a K L) {i:ι} (hi:i ∉ T) (S:Finset ι)
    (hu:u ∈ Set.Icc (0:ℝ) a) :
    |back m (insert i T) S u - back m T (insert i S) u| ≤
      (K + L*(∑ j ∈ T, r j))*r i := by
  induction T using Finset.strongInductionOn generalizing S u with
  | _ T ih =>
    let C := (K + L*(∑ j ∈ T, r j))*r i
    have hu' : ∀ v ∈ Set.Icc (0:ℝ) 1, v*u ∈ Set.Icc (0:ℝ) a :=
      fun v hv => ⟨mul_nonneg hv.1 hu.1,(mul_le_of_le_one_left hu.1 hv.2).trans hu.2⟩
    have hc : K*r i ≤ C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg h.lp (Finset.sum_nonneg fun j _ => h.nn j))) (h.nn i)
    rw [back_insert m hi, h.toGates.dummy T (insert i S) hu.1,add_sub_add_comm,
      ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ((add_le_add (b := C/(T.card+1:ℝ)) ?_
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ => C/(T.card+1:ℝ))
        ?_))).trans_eq ?_)
    · refine av_abs_bound _ ((h.cont _ _).mul (h.back_cont _ _)) (h.back_cont _ _) ?_
      intro v hv
      have hh := h.back_range T (insert i S) (v*u)
      rw [← sub_one_mul, abs_mul, abs_of_nonneg hh.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans
        ((h.bound _ _ _ (hu' v hv)).trans hc)
    · intro j hj
      refine av_abs_bound _ ((h.cont _ _).mul (h.back_cont _ _))
        ((h.cont _ _).mul (h.back_cont _ _)) ?_
      intro v hv
      have hh := ih _ (Finset.erase_ssubset hj)
        (Finset.notMem_mono (Finset.erase_subset _ _) hi) (insert j S) (hu' v hv)
      rw [Finset.insert_comm i j] at hh
      refine (prod_unit_diff (h.unit _ _ _) (h.back_range _ _ _)).trans
        ((add_le_add (h.jump i j S _ (hu' v hv)) hh).trans_eq ?_)
      unfold C
      conv_rhs => rw [← Finset.add_sum_erase T r hj]
      ring
    rw [Finset.sum_const,nsmul_eq_mul,show (K+_)*r i = C from rfl]
    field_simp
    ring

def dual (B:Finset ι) (m:ι → Finset ι → ℝ → ℝ) (c:ℝ)
    (S:Finset ι) (t:ℝ) : ℝ := back m (B \ S) S (c-t)

lemma Gates.dual_cont (h:Gates m) (B:Finset ι) (c:ℝ) (S:Finset ι) :
    Continuous (dual B m c S) := (h.back_cont _ _).comp (continuous_const.sub continuous_id)

@[simp] theorem dual_full (B:Finset ι) (m:ι → Finset ι → ℝ → ℝ) (c t:ℝ) :
    dual B m c B t = 1 := by simp [dual]

lemma Gates.dual_range (h:Gates m) (B:Finset ι) (c:ℝ) (S:Finset ι) (t:ℝ) :
    dual B m c S t ∈ Set.Icc (0:ℝ) 1 := h.back_range _ _ _

lemma Gates.dual_der (h:Gates m) (B:Finset ι) (S:Finset ι) (ht:t < c) :
    HasDerivAt (dual B m c S) ((1/(c-t))*∑ j ∈ B \ S,
      (dual B m c S t - m j S (c-t) * dual B m c (insert j S) t)) t := by
  convert (h.back_der (B \ S) S (sub_pos.mpr ht)).comp t ((hasDerivAt_id' t).const_sub c) using 1
  all_goals try rfl
  simp only [dual,Finset.sdiff_insert,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

lemma StableGates.dual_jump (h:StableGates m r a K L) {i:ι} (hi:i ∈ B)
    (S:Finset ι) (ht:c-t ∈ Set.Icc (0:ℝ) a) :
    |dual B m c S t - dual B m c (insert i S) t| ≤
      (K + L*(∑ j ∈ B, r j))*r i := by
  have hc : K*r i ≤ (K + L*∑ j ∈ B, r j)*r i :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg h.lp (Finset.sum_nonneg fun j _ => h.nn j))) (h.nn i)
  by_cases hh : i ∈ S
  · rw [Finset.insert_eq_of_mem hh,sub_self,abs_zero]
    exact (abs_nonneg _).trans ((h.bound i S _ ht).trans hc)
  have he := h.back_jump (Finset.notMem_erase i (B \ S)) S ht
  rw [Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hi,hh⟩)] at he
  rw [dual,dual,Finset.sdiff_insert]
  refine he.trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ h.lp) _) (h.nn i))
  exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans
    Finset.sdiff_subset) (fun j _ _ => h.nn j)

lemma StableGates.dual_speed (h:StableGates m r a K L) (S:Finset ι)
    (ht:c-t ∈ Set.Icc (0:ℝ) a) (ht':t < c) {M:ℝ} (hm:∑ j ∈ B, r j ≤ M) :
    |deriv (dual B m c S) t| ≤ (1/(c-t)) * ((2*K+L*M)*M) := by
  have hp := sub_pos.mpr ht'
  have hu : ∀ i ∈ B \ S,
      |dual B m c S t - m i S (c-t) * dual B m c (insert i S) t| ≤
      (2*K+L*M)*r i := by
    intro i hi
    have hh := h.dual_jump (Finset.mem_sdiff.mp hi).1 S ht
    have hw := (h.bound i S _ ht)
    refine (abs_sub_le _ (dual B m c (insert i S) t) _).trans ?_
    have hr := h.dual_range B c (insert i S) t
    rw [abs_sub_comm (dual B m c (insert i S) t),← sub_one_mul,abs_mul,abs_of_nonneg hr.1]
    refine (add_le_add hh ((mul_le_of_le_one_right (abs_nonneg _) hr.2).trans hw)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm h.lp) (h.nn i)]
  rw [(h.dual_der B S ht').deriv,abs_mul,abs_of_pos (by positivity:0 < 1/(c-t))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hu).trans ?_)) (by positivity)
  have hM := (Finset.sum_nonneg fun j _ => h.nn j).trans hm
  have hk := h.kp
  have hl := h.lp
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun j _ _ => h.nn j)).trans hm) (by positivity)

lemma avg_flux (B:Finset ι) (ht:0 < t) (ht':t < c) (f:ι → Finset ι → ℝ) :
    avg B (t/c) (fun S => 1/(c-t)*(∑ j ∈ B \ S, f j S)) =
      avg B (t/c) (fun S => 1/t*(∑ j ∈ S, f j (S.erase j))) := by
  have hc := ht.trans ht'
  have hp := sub_pos.mpr ht'
  have hh := avg_in_out B (t/c) f
  rw [show 1-t/c = (c-t)/c by field_simp] at hh
  rw [avg_mul,avg_mul]
  field_simp at hh ⊢
  linarith only [hh]

lemma Gates.adjoint (h:Gates m) (ht:0 < t) (ht':t < c)
    {F:Finset ι → ℝ → ℝ} (hd:∀ S ⊆ B, DifferentiableAt ℝ (F S) t) :
    HasDerivAt (fun x => avg B (x/c) (fun S => dual B m c S x * F S x))
      (avg B (t/c) (fun S => dual B m c S t * (deriv (F S) t +
        (1/t)*(S.card*F S t - ∑ j ∈ S, m j (S.erase j) (c-t) * F (S.erase j) t)))) t := by
  let W := fun S => dual B m c S t
  let g := fun j S => W (insert j S) * (F (insert j S) t - m j S (c-t)*F S t)
  have he := avg_drift_out ht ht' (F := fun S x => dual B m c S x * F S x)
    (fun S hS => (h.dual_der B S ht').fun_mul (hd S hS).hasDerivAt)
  convert he using 1
  calc
    _ = avg B (t/c) (fun S => W S * deriv (F S) t + (1/t)*(∑ j ∈ S, g j (S.erase j))) := by
      refine avg_congr _ fun S _ => ?_
      have hw : (∑ j ∈ S, g j (S.erase j)) =
          W S * (S.card*F S t - ∑ j ∈ S, m j (S.erase j) (c-t) * F (S.erase j) t) := by
        conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by simp only [g,Finset.insert_erase hj]
      rw [hw]
      unfold W
      ring
    _ = _ := by
      rw [avg_add,← avg_flux B ht ht' g,← avg_add]
      refine avg_congr _ fun S _ => ?_
      have hw : (∑ j ∈ B \ S, g j S) =
          (∑ j ∈ B \ S, (W S - m j S (c-t)*W (insert j S)))*F S t +
            ∑ j ∈ B \ S, (W (insert j S) * F (insert j S) t - W S * F S t) := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        unfold g
        ring
      rw [hw]
      unfold W
      ring

end Dual

section Secant

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M a b c t u v w:ℝ} {S B:Finset ι} {Z:ι → Chip α}

lemma bonus_cap (hg:∀ i, X i ≤ 1) (hz:Legal z) (hv:0 ≤ v) :
    bonus X z v ≤ weight X z := le_of_add_le_add_left ((act_mark hg hz).upper v hv)

lemma bonus_lip (hg:∀ i, X i ≤ 1) (hz:Legal z) (ha:0 < a) (ha':a ≤ 1)
    (hv:a ≤ v) (hw:v ≤ w) :
    bonus X z v - bonus X z w ≤ (1/a)*weight X z*(w-v) := by
  have he := (act_mark hg hz).tail (ha.le.trans hv) hw
  simp only [actOf,add_sub_cancel_left] at he
  rw [mul_assoc,one_div,← div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
  exact (mul_le_mul_of_nonneg_right ((fourth_unit ha').1.trans (fourth_mono hv))
    (sub_nonneg.mpr (bonus_anti X hz.1 hw))).trans he

def slide (X:α → ℝ≥0) (z:Chip α) (u v:ℝ) : ℝ :=
  (bonus X z v - bonus X z (v+u))/u

lemma slide_range (X:α → ℝ≥0) (hz:Legal z) (hu:0 < u) (v:ℝ) :
    slide X z u v ∈ Set.Icc (0:ℝ) 1 := by
  have hh := le_add_of_nonneg_right (a := v) hu.le
  refine ⟨div_nonneg (sub_nonneg.mpr (bonus_anti X hz.1 hh)) hu.le,?_⟩
  have he := (act_slope X hz).mono hh
  unfold actOf at he
  exact (div_le_one hu).mpr (by linarith only [he])

lemma slide_le (hg:∀ i, X i ≤ 1) (hz:Legal z) (ha:0 < a) (ha':a ≤ 1)
    (hu:0 < u) (hv:a ≤ v) :
    slide X z u v ≤ (1/a)*weight X z := by
  apply (div_le_iff₀ hu).mpr
  simpa only [add_sub_cancel_left] using bonus_lip hg hz ha ha' hv
    (le_add_of_nonneg_right (a := v) hu.le)

lemma slide_lip (hg:∀ i, X i ≤ 1) (hz:Legal z) (ha:0 < a) (ha':a ≤ 1)
    (hu:0 < u) (hv:a ≤ v) (hw:v ≤ w) :
    |slide X z u v - slide X z u w| ≤ (1/a/u)*weight X z*(w-v) := by
  rw [slide,slide,← sub_div,abs_div,abs_of_pos hu,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hu]
  have h₁ := bonus_lip hg hz ha ha' hv hw
  have h₂ := bonus_lip hg hz ha ha' (hv.trans (le_add_of_nonneg_right hu.le))
    (add_le_add_left hw u)
  have h₃ := bonus_anti X hz.1 hw
  have h₄ := bonus_anti X hz.1 (add_le_add_left hw u)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def gate (X:α → ℝ≥0) (Z:ι → Chip α) (c u:ℝ) (i:ι)
    (S:Finset ι) (v:ℝ) : ℝ :=
  1 - slide X (Z i) u (deckV X (pile Z S) (c-v))

lemma Panel.gates (h:Panel X Z B M) (c:ℝ) (hu:0 < u) :
    Gates (gate X Z c u) := by
  constructor
  · intro j S
    have hc := (h.valid S).cont X
    unfold gate slide bonus
    fun_prop
  intro j S v
  have he := slide_range X (h.legal j) hu (deckV X (pile Z S) (c-v))
  exact ⟨sub_nonneg.mpr he.2,sub_le_self _ he.1⟩

variable [DecidableEq ι]

lemma Panel.stable (h:Panel X Z B M) (c:ℝ) (ha:0 < a) (ha':a ≤ 1) (hu:0 < u) :
    StableGates (gate X Z c u) (fun i => weight X (Z i)) (c-a) (1/a) (1/a/u) := by
  refine ⟨h.gates c hu,fun _ => weight_nn X (h.legal _).1,by positivity,by positivity,?_,?_⟩
  · intro i S v hv
    have ht : a ≤ c-v := by linarith only [hv.2]
    have hw := ht.trans ((h.valid S).lower X (ha.le.trans ht))
    rw [gate,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg (slide_range X (h.legal i) hu _).1]
    exact slide_le h.grid (h.legal i) ha ha' hu hw
  intro i j S v hv
  have ht : a ≤ c-v := by linarith only [hv.2]
  have hw := ht.trans ((h.valid S).lower X (ha.le.trans ht))
  by_cases hi : i ∈ S
  · rw [Finset.insert_eq_of_mem hi,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (weight_nn X (h.legal _).1))
      (weight_nn X (h.legal _).1)
  have he := gain_bound h.grid (h.valid S) (h.legal i) (ha.le.trans ht)
  rw [gate,gate,pile_insert _ hi,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (slide_lip h.grid (h.legal j) ha ha' hu hw (sub_nonneg.mp he.1)).trans
    (mul_le_mul_of_nonneg_left he.2 (mul_nonneg (by positivity) (weight_nn X (h.legal j).1)))

def speed (M a:ℝ) : ℝ := (2+(bulk M a+1/a)*M)/a

lemma speed_pos (hm:0 ≤ M) (ha:0 < a) : 0 < speed M a := by
  have := bulk_pos hm ha
  unfold speed
  positivity

lemma Room.gain_diff (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) (hy:Legal y) :
    |actOf X y (deckV X (x ::ₘ R) t) - actOf X y (deckV X R t) -
      gain X x (y ::ₘ R) t| ≤ (bulk M a+1/a)*weight X x*weight X y := by
  have hb := h.gain_change ha ht ht' hx hy
  have he := gain_bound h.grid h.valid hx (ha.le.trans ht)
  have hv := sub_nonneg.mp he.1
  have hw := (bonus_lip h.grid hy ha (ht.trans ht') (ht.trans (h.valid.lower X
    (ha.le.trans ht))) hv).trans (mul_le_mul_of_nonneg_left he.2
      (mul_nonneg (by positivity) (weight_nn X hy.1)))
  have hz := bonus_anti X hy.1 hv
  rw [abs_sub_le_iff] at hb
  unfold gain at hb
  rw [abs_le]
  unfold gain actOf
  have nn := mul_nonneg (mul_nonneg (by positivity:0 ≤ 1/a) (weight_nn X hx.1)) (weight_nn X hy.1)
  constructor <;> linarith only [hb.1,hb.2,hw,hz,nn]

lemma Panel.gain_speed (h:Panel X Z B M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) :
    |deriv (gain X x (pile Z B)) t| ≤ speed M a * weight X x := by
  let f := fun j => actOf X (Z j) (deckV X (x ::ₘ pile Z (B.erase j)) t) -
    actOf X (Z j) (deckV X (pile Z (B.erase j)) t) - gain X x (pile Z B) t
  have ht0 := ha.trans_le ht
  have hg := gain_bound h.grid (h.valid B) hx ht0.le
  have he : t * deriv (gain X x (pile Z B)) t =
      bonus X x (deckV X (pile Z B) t) - gain X x (pile Z B) t + ∑ j ∈ B, f j := by
    unfold f
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith only [h.gain_ode B ht0 hx]
  have hw : ∀ j ∈ B, |f j| ≤ (bulk M a+1/a)*weight X x*weight X (Z j) := by
    intro j hj
    have hh := (h.sub (Finset.erase_subset j B)).room.gain_diff ha ht ht' hx (h.legal j)
    rw [← pile_insert Z (Finset.notMem_erase j B), Finset.insert_erase hj] at hh
    exact hh
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hw)
  rw [← Finset.mul_sum] at hh
  have hm := bulk_pos h.nn ha
  have hn := weight_nn X hx.1
  have hs := hh.trans (mul_le_mul_of_nonneg_left h.cap (by positivity))
  have hl := bonus_nn X hx.1 (deckV X (pile Z B) t)
  have hu := bonus_cap h.grid hx (ht0.le.trans ((h.valid B).lower X ht0.le))
  rw [speed,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  refine (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ?_
  rw [← abs_of_pos ht0,← abs_mul,abs_of_pos ht0,he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hs).trans ?_)
  rw [abs_of_nonneg hl,abs_of_nonneg hg.1]
  linarith only [hu,hg.2]

omit [DecidableEq ι] in
lemma Room.gain_speed (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) :
    |deriv (gain X x R) t| ≤ speed M a * weight X x := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  have hh : Panel X Z Finset.univ M := by
    refine ⟨h.grid,fun j => Valid.of_pile (by rw [hZ]; exact h.valid) (Finset.mem_univ j),?_⟩
    rw [← pile_sum Z _ (weight X),← weight_deck,hZ]
    exact h.cap
  rw [← hZ]
  exact hh.gain_speed ha ht ht' hx

end Secant

section Fields

variable {ι:Type} [DecidableEq ι] {B:Finset ι} {r:ι → ℝ}
  {F G:Finset ι → ℝ → ℝ} {a b k l t:ℝ}

/-- Uniform estimates on a function of time and the set of arrivals, at
one time. Time and an individual arrival are measured on different scales. -/
structure FieldAt (r:ι → ℝ) (B:Finset ι) (F:Finset ι → ℝ → ℝ) (t K:ℝ) : Prop where
  nn : 0 ≤ K
  value : ∀ S ⊆ B, |F S t| ≤ K
  diff : ∀ S ⊆ B, DifferentiableAt ℝ (F S) t
  rate : ∀ S ⊆ B, |deriv (F S) t| ≤ K
  site : ∀ S ⊆ B, ∀ i ∈ B \ S, |F (insert i S) t - F S t| ≤ K*r i

lemma FieldAt.mul (h:FieldAt r B F t k) (g:FieldAt r B G t l) :
    FieldAt r B (fun S u => F S u * G S u) t (2*k*l) := by
  have hk := h.nn
  have hl := g.nn
  refine ⟨by positivity,?_,fun S hS => (h.diff S hS).mul (g.diff S hS),?_,?_⟩
  · intro S hS
    rw [abs_mul]
    exact (mul_le_mul (h.value S hS) (g.value S hS) (abs_nonneg _) hk).trans
      (by nlinarith only [hk,hl])
  · intro S hS
    rw [((h.diff S hS).hasDerivAt.fun_mul (g.diff S hS).hasDerivAt).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (h.rate S hS) (g.value S hS) (abs_nonneg _) hk)
      (mul_le_mul (h.value S hS) (g.rate S hS) (abs_nonneg _) hk)).trans_eq (by ring)
  intro S hS i hi
  have hi' := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 hS
  have he := h.site S hS i hi
  have hg := g.site S hS i hi
  rw [show F (insert i S) t * G (insert i S) t - F S t * G S t =
    (F (insert i S) t - F S t)*G (insert i S) t + F S t*(G (insert i S) t - G S t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul he (g.value _ hi') (abs_nonneg _) ((abs_nonneg _).trans he))
    (mul_le_mul (h.value S hS) hg (abs_nonneg _) hk)).trans_eq (by ring)

lemma FieldAt.add (h:FieldAt r B F t k) (g:FieldAt r B G t l) :
    FieldAt r B (fun S u => F S u + G S u) t (k+l) := by
  refine ⟨add_nonneg h.nn g.nn,fun S hS => (abs_add_le _ _).trans
    (add_le_add (h.value S hS) (g.value S hS)), fun S hS =>
      (h.diff S hS).add (g.diff S hS), ?_,?_⟩
  · intro S hS
    rw [((h.diff S hS).hasDerivAt.fun_add (g.diff S hS).hasDerivAt).deriv]
    exact (abs_add_le _ _).trans (add_le_add (h.rate S hS) (g.rate S hS))
  intro S hS i hi
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.site S hS i hi) (g.site S hS i hi))

def invLimit (k a:ℝ) : ℝ := 1/a + k/a^2

lemma FieldAt.inv (h:FieldAt r B F t k) (hr:∀ i, 0 ≤ r i)
    (ha:0 < a) (hv:∀ S ⊆ B, a ≤ F S t) :
    FieldAt r B (fun S u => (F S u)⁻¹) t (invLimit k a) := by
  have hk := h.nn
  have hp := fun S hS => ha.trans_le (hv S hS)
  unfold invLimit
  refine ⟨by positivity,?_,fun S hS => (h.diff S hS).inv (hp S hS).ne',?_,?_⟩
  · intro S hS
    rw [abs_inv,abs_of_pos (hp S hS)]
    rw [← one_div]
    exact le_add_of_le_of_nonneg (one_div_le_one_div_of_le ha (hv _ hS)) (by positivity)
  · intro S hS
    change |deriv (F S)⁻¹ t| ≤ _
    rw [((h.diff S hS).hasDerivAt.inv (hp S hS).ne').deriv,abs_div,abs_neg,
      abs_of_pos (pow_pos (hp S hS) 2)]
    exact le_add_of_nonneg_of_le (by positivity)
      (div_le_div₀ hk (h.rate _ hS) (by positivity) (pow_le_pow_left₀ ha.le (hv _ hS) 2))
  intro S hS i hi
  have hi' := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 hS
  have hh := hp _ hi'
  have hg := hp _ hS
  rw [inv_sub_inv hh.ne' hg.ne', abs_div,abs_sub_comm,abs_of_pos (mul_pos hh hg),add_mul]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hr i)) ?_
  rw [div_mul_eq_mul_div,sq]
  exact div_le_div₀ (mul_nonneg hk (hr _)) (h.site S hS i hi) (by positivity)
    (mul_le_mul (hv _ hi') (hv _ hS) ha.le hh.le)

lemma FieldAt.raise (h:FieldAt r B F t k) (hr:∀ i, 0 ≤ r i)
    (hl:k ≤ l) : FieldAt r B F t l :=
  ⟨h.nn.trans hl,fun S hS => (h.value S hS).trans hl,h.diff,
    fun S hS => (h.rate S hS).trans hl,
    fun S hS i hi => (h.site S hS i hi).trans (mul_le_mul_of_nonneg_right hl (hr i))⟩

lemma FieldAt.shift {j:ι} (h:FieldAt r B F t k) (hj:j ∈ B) :
    FieldAt r (B.erase j) (fun S => F (insert j S)) t k := by
  have he : ∀ S ⊆ B.erase j, insert j S ⊆ B := fun _ hS =>
    Finset.insert_subset hj (hS.trans (Finset.erase_subset _ _))
  refine ⟨h.nn,fun S hS => h.value _ (he S hS),fun S hS => h.diff _ (he S hS),
    fun S hS => h.rate _ (he S hS),?_⟩
  intro S hS i hi
  rw [Finset.insert_comm j i]
  obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
  have hi'' := Finset.mem_erase.mp hi
  exact h.site _ (he S hS) i (Finset.mem_sdiff.mpr ⟨hi''.2,by simp [hi'',hi']⟩)

lemma field_left (r:ι → ℝ) (B:Finset ι) (hr:∀ i, 0 ≤ r i)
    (ht:a-t ∈ Set.Icc (0:ℝ) 1) :
    FieldAt r B (fun _ x => a-x) t 1 := by
  refine ⟨zero_le_one,fun _ _ => (abs_of_nonneg ht.1).trans_le ht.2,
    fun _ _ => by fun_prop, fun _ _ => ?_,fun _ _ i _ => ?_⟩
  · rw [((hasDerivAt_id' t).const_sub a).deriv]; norm_num
  simp [hr i]

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x:Chip α}
  {M c u s:ℝ} {S:Finset ι} {Z:ι → Chip α}

def amp (X:α → ℝ≥0) (Z:ι → Chip α) (x:Chip α) (s:ℝ)
    (S:Finset ι) (t:ℝ) : ℝ := gain X x (pile Z S) t/s

omit [DecidableEq ι] in
lemma Panel.amp_range (h:Panel X Z B M) (hx:Legal x) (hs:0 < s)
    (hw:weight X x ≤ s) (S:Finset ι) (ht:0 ≤ t) :
    amp X Z x s S t ∈ Set.Icc (0:ℝ) 1 := by
  have hv := gain_bound h.grid (h.valid S) hx ht
  exact ⟨div_nonneg hv.1 hs.le, (div_le_one hs).mpr (hv.2.trans hw)⟩

def ampLimit (M a:ℝ) : ℝ := 1 + speed M a + bulk M a

omit [DecidableEq ι] in
lemma Panel.weight_nn (h:Panel X Z B M) (i:ι) : 0 ≤ weight X (Z i) :=
  PSLimit.weight_nn X (h.legal i).1

lemma Panel.amp_field (h:Panel X Z B M) (hx:Legal x) (hs:0 < s)
    (hw:weight X x ≤ s) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) :
    FieldAt (fun i => weight X (Z i)) B (amp X Z x s) t (ampLimit M a) := by
  have hd := fun S => gain_der X (h.valid S) hx (ha.trans_le ht)
  have hk := speed_pos h.nn ha
  have hl := bulk_pos h.nn ha
  unfold ampLimit
  refine ⟨by positivity,?_,fun S _ => (hd S).differentiableAt.div_const _,?_,?_⟩
  · intro S _
    have he := h.amp_range hx hs hw S (ha.le.trans ht)
    rw [abs_of_nonneg he.1]
    linarith only [hk,hl,he.2]
  · intro S hS
    unfold amp
    rw [((hd S).differentiableAt.hasDerivAt.div_const s).deriv,abs_div,abs_of_pos hs]
    refine ((div_le_iff₀ hs).mpr (((h.sub hS).gain_speed ha ht ht' hx).trans
      (mul_le_mul_of_nonneg_left hw hk.le))).trans ?_
    linarith only [hl]
  intro S hS i hi
  have he := (h.sub hS).room.gain_change ha ht ht' hx (h.legal i)
  rw [amp,amp,pile_insert _ (Finset.mem_sdiff.mp hi).2,← sub_div,abs_div,abs_of_pos hs,
    div_le_iff₀ hs]
  refine he.trans ?_
  rw [← mul_assoc, mul_right_comm _ (weight X (Z i))]
  have hn := h.weight_nn i
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hk]) hw
    (PSLimit.weight_nn X hx.1) (by positivity)) hn

def dualLimit (M a u:ℝ) : ℝ :=
  1 + (1/a+1/a/u*M) + (1/a)*((2*(1/a)+1/a/u*M)*M)

lemma Panel.dual_field (h:Panel X Z B M) (hu:0 < u) (ha:0 < a)
    (ht:a ≤ t) (ht':a ≤ c-t) (hc:c ≤ 1) :
    FieldAt (fun i => weight X (Z i)) B (dual B (gate X Z c u) c) t (dualLimit M a u) := by
  have ht0 := ha.trans_le ht'
  have ht1 := sub_pos.mp ht0
  have hg := h.stable c ha ((ht.trans ht1.le).trans hc) hu
  have hM := h.nn
  have hw : c-t ∈ Set.Icc (0:ℝ) (c-a) := ⟨ht0.le,sub_le_sub_left ht _⟩
  have hK : 0 ≤ 1/a+1/a/u*M := by positivity
  have hL : 0 ≤ (2*(1/a)+1/a/u*M)*M := by positivity
  unfold dualLimit
  refine ⟨by positivity,?_,fun S _ => (hg.dual_der _ S ht1).differentiableAt,?_,?_⟩
  · intro S _
    have hl := hg.dual_range B c S t
    rw [abs_of_nonneg hl.1]
    linarith only [hl.2,hK,mul_nonneg (by positivity:0 ≤ 1/a) hL]
  · intro S _
    refine (hg.dual_speed S hw ht1 h.cap).trans ?_
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha ht') hL)
  intro S _ j hj
  rw [abs_sub_comm]
  refine (hg.dual_jump (Finset.mem_sdiff.mp hj).1 S hw).trans
    (mul_le_mul_of_nonneg_right ?_ (h.weight_nn _))
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h.cap (by positivity:0 ≤ 1/a/u)) _).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))

end Fields

section Shift

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x:Chip α}
  {R:Deck α} {M a b c t u s:ℝ} {S T B:Finset ι} {Z:ι → Chip α}

/-- A differentiable approximation to the time derivative of the value. -/
def rise (X:α → ℝ≥0) (R:Deck α) (u t:ℝ) : ℝ :=
  (deckV X R (t+u) - deckV X R t)/u

def accel (M a:ℝ) : ℝ := (1+M/Real.sqrt a)/a

lemma accel_pos (hm:0 ≤ M) (ha:0 < a) : 0 < accel M a := by
  unfold accel
  positivity

lemma Room.rise_clip (h:Room X R M) (ht:0 < t) (hu:0 < u) :
    deriv (deckV X R) t ≤ rise X R u t ∧ rise X R u t ≤ deriv (deckV X R) (t+u) := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  have hh : ∀ i, Mark (actOf X (Z i)) (weight X (Z i)) := fun i =>
    act_mark h.grid (Valid.of_pile (by rw [hZ]; exact h.valid) (Finset.mem_univ _))
  have hc : ConvexOn ℝ Set.univ (deckV X R) := by
    rw [← hZ,deckV_pile]
    exact flow_convex (fun i => (hh i).slope) (fun i => (hh i).cv) _
  have ht' := lt_add_of_pos_right t hu
  rw [rise,← show slope (deckV X R) t (t+u) = (deckV X R (t+u) - deckV X R t)/u by
    rw [slope_def_field,add_sub_cancel_left]]
  exact ⟨hc.le_slope_of_hasDerivAt trivial trivial ht' (h.valid.has_deriv X ht),
    hc.slope_le_of_hasDerivAt trivial trivial ht' (h.valid.has_deriv X (ht.trans ht'))⟩

lemma Room.rise_der (h:Room X R M) (ht:0 < t) (hu:0 < u) :
    HasDerivAt (rise X R u)
      ((deriv (deckV X R) (t+u) - deriv (deckV X R) t)/u) t := by
  exact (((h.valid.has_deriv X (add_pos ht hu)).comp t ((hasDerivAt_id' t).add_const u)).fun_sub
    (h.valid.has_deriv X ht) |>.div_const u) |>.congr_deriv (by rw [mul_one])

lemma Room.accel_bound (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) (hu:0 < u) :
    deriv (deckV X R) (t+u) - deriv (deckV X R) t ≤ accel M a*u := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  have hh : Panel X Z Finset.univ M := by
    refine ⟨h.grid,fun j => Valid.of_pile (by rw [hZ]; exact h.valid) (Finset.mem_univ j),?_⟩
    rw [← pile_sum Z _ (weight X),← weight_deck,hZ]
    exact h.cap
  have he := flow_drift_lip hh.marks hh.cap (ha.trans_le ht) ht' (le_add_of_nonneg_right hu.le)
  rw [add_sub_cancel_left] at he
  rw [← hZ,deckV_pile,accel,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  have hw := h.rise_clip (ha.trans_le ht) hu
  have hl := sub_nonneg.mpr (hw.1.trans hw.2)
  rw [← hZ,deckV_pile] at hl
  refine (mul_le_mul_of_nonneg_right (ht.trans (le_add_of_nonneg_right hu.le)) hl).trans
    (he.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) hu.le))
  exact div_le_div_of_nonneg_left h.nn (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt ht)

lemma Room.rise_err (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) (hu:0 < u) :
    |rise X R u t - deriv (deckV X R) t| ≤ accel M a*u ∧
    |deriv (rise X R u) t| ≤ accel M a := by
  have ht0 := ha.trans_le ht
  have hw := h.rise_clip ht0 hu
  have he := h.accel_bound ha ht ht' hu
  rw [(h.rise_der ht0 hu).deriv,abs_of_nonneg (sub_nonneg.mpr hw.1),abs_div,
    abs_of_pos hu,abs_of_nonneg (sub_nonneg.mpr (hw.1.trans hw.2))]
  exact ⟨(sub_le_sub_right hw.2 _).trans he,(div_le_iff₀ hu).mpr he⟩

lemma Room.rise_jump (h:Room X R M) (hx:Legal x) (ha:0 < a) (ht:a ≤ t)
    (hu:0 < u) (ht':t+u ≤ 1) :
    |rise X (x ::ₘ R) u t - rise X R u t| ≤ speed M a * weight X x := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (gain X x R) (deriv (gain X x R))
    (lt_add_of_pos_right t hu) (gain_cont X h.valid hx).continuousOn
    (fun s hs => (gain_der X h.valid hx ((ha.trans_le ht).trans hs.1)).differentiableAt.hasDerivAt)
  rw [add_sub_cancel_left] at he
  have hh := h.gain_speed ha (ht.trans hv.1.le) (hv.2.le.trans ht') hx
  rw [he] at hh
  rwa [show rise X (x ::ₘ R) u t - rise X R u t =
    (gain X x R (t+u) - gain X x R t)/u by unfold rise gain; ring]

variable [DecidableEq ι]

lemma Panel.rise_field (h:Panel X Z B M) (ha:0 < a) (ht:a ≤ t)
    (hu:0 < u) (ht':t+u ≤ 1) :
    FieldAt (fun i => weight X (Z i)) B (fun S => rise X (pile Z S) u) t
      (1+accel M a+speed M a) := by
  have ht0 := ha.trans_le ht
  have hm := accel_pos h.nn ha
  have hk := speed_pos h.nn ha
  refine ⟨by positivity,?_,fun S hS => ((h.sub hS).room.rise_der ht0 hu).differentiableAt,?_,?_⟩
  · intro S hS
    have hh := (h.sub hS).room.rise_clip ht0 hu
    have hn := (h.valid S).slope X
    have hl := hn.mono.deriv_nonneg (x := t)
    have he := hn.deriv_le ((h.valid S).has_deriv X (add_pos ht0 hu))
    rw [abs_of_nonneg (hl.trans hh.1)]
    exact (hh.2.trans he).trans (by linarith)
  · intro S hS
    exact ((h.sub hS).room.rise_err ha ht ((le_add_of_nonneg_right hu.le).trans ht') hu).2.trans
      (by linarith)
  intro S hS i hi
  rw [pile_insert _ (Finset.mem_sdiff.mp hi).2]
  exact ((h.sub hS).room.rise_jump (h.legal i) ha ht hu ht').trans
    (mul_le_mul_of_nonneg_right (by linarith) (h.weight_nn _))

/-- The expected first-order increase caused by the unobserved part of
a selected set of labels. -/
def wind (X:α → ℝ≥0) (Z:ι → Chip α) (T S:Finset ι) (t:ℝ) :=
  ∑ j ∈ T \ S, gain X (Z j) (pile Z S) t

lemma Panel.wind_jump (h:Panel X Z B M) (hT:T ⊆ B) (hS:S ⊆ B)
    (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) {i:ι} (hi:i ∉ S) :
    |wind X Z T (insert i S) t - wind X Z T S t| ≤ (1+bulk M a*M)*weight X (Z i) := by
  let U := (T \ S).erase i
  have hs : ∑ j ∈ U, weight X (Z j) ≤ M :=
    (h.sub ((Finset.erase_subset _ _).trans (Finset.sdiff_subset.trans hT))).cap
  have hh := Finset.sum_le_sum (s := U) fun j _ =>
    (h.sub hS).room.gain_change ha ht ht' (h.legal j) (h.legal i)
  have he := (Finset.abs_sum_le_sum_abs _ _).trans hh
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,← mul_assoc] at he
  have hl := bulk_pos h.nn ha
  have he' := he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl.le)
    (h.weight_nn i))
  rw [wind,wind,Finset.sdiff_insert,pile_insert _ hi]
  refine (abs_sub_le _ (∑ j ∈ U, gain X (Z j) (pile Z S) t) _).trans
    ((add_le_add he' (d := weight X (Z i)) ?_).trans_eq (by ring))
  by_cases hu : i ∈ T \ S
  · have hb := gain_bound h.grid (h.valid S) (h.legal i) (ha.le.trans ht)
    conv_lhs => rhs; rhs; rw [← Finset.add_sum_erase (T \ S) _ hu]
    simp only [U,sub_add_cancel_right,abs_neg]
    simpa [abs_of_nonneg hb.1] using hb.2
  rw [show U = T \ S from Finset.erase_eq_of_notMem hu,sub_self,abs_zero]
  exact h.weight_nn i

lemma Panel.wind_nonneg (h:Panel X Z B M) (T S:Finset ι) (ht:0 ≤ t) :
    0 ≤ wind X Z T S t := Finset.sum_nonneg fun j _ =>
  (gain_bound h.grid (h.valid S) (h.legal j) ht).1

lemma Panel.wind_field (h:Panel X Z B M) (hT:T ⊆ B) (ha:0 < a)
    (ht:a ≤ t) (ht':t ≤ 1) :
    FieldAt (fun i => weight X (Z i)) B (wind X Z T) t
      (1+M+speed M a*M+bulk M a*M) := by
  have ht0 := ha.trans_le ht
  have hm := h.nn
  have hk := speed_pos hm ha
  have hl := bulk_pos hm ha
  have hd := fun (S:Finset ι) => HasDerivAt.fun_sum (u := T \ S)
    (fun j _ => (gain_der X (h.valid S) (h.legal j) ht0).differentiableAt.hasDerivAt)
  refine ⟨by positivity,?_,fun S _ => (hd S).differentiableAt,?_,?_⟩
  · intro S hS
    rw [abs_of_nonneg (h.wind_nonneg T S ht0.le)]
    refine (Finset.sum_le_sum fun j _ => (gain_bound h.grid (h.valid S)
      (h.legal j) ht0.le).2).trans ?_
    exact (h.sub (Finset.sdiff_subset.trans hT)).cap.trans
      (by linarith only [mul_nonneg hk.le hm,mul_nonneg hl.le hm])
  · intro S hS
    unfold wind
    rw [(hd S).deriv]
    have he := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := T \ S) fun j _ => (h.sub hS).gain_speed ha ht ht' (h.legal j))
    rw [← Finset.mul_sum] at he
    exact (he.trans (mul_le_mul_of_nonneg_left
      (h.sub (Finset.sdiff_subset.trans hT)).cap hk.le)).trans
        (by linarith only [hm,mul_nonneg hl.le hm])
  intro S hS i hi
  exact (h.wind_jump hT hS ha ht ht' (Finset.mem_sdiff.mp hi).2).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hm,mul_nonneg hk.le hm]) (h.weight_nn i))

def velocity (X:α → ℝ≥0) (Z:ι → Chip α) (T:Finset ι) (c u:ℝ)
    (S:Finset ι) (t:ℝ) : ℝ :=
  rise X (pile Z S) u t + wind X Z T S t * (c-t)⁻¹

def velocityLimit (M a:ℝ) : ℝ :=
  (1 + accel M a + speed M a) +
    2*(1+M+speed M a*M+bulk M a*M)*invLimit 1 a

def floorRate (M a:ℝ) : ℝ := a/(M+2)

lemma floorRate_pos (hm:0 ≤ M) (ha:0 < a) : 0 < floorRate M a := by
  unfold floorRate; positivity

omit [DecidableEq ι] in
lemma Panel.floor (h:Panel X Z B M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) :
    floorRate M a ≤ deriv (deckV X (pile Z B)) t := by
  have hm := h.nn
  rw [floorRate,div_le_iff₀ (by positivity),mul_comm]
  exact ((fourth_unit (ht.trans ht')).1.trans (fourth_mono ht)).trans
    (h.drift (ha.trans_le ht) ht')

lemma Panel.velocity_floor (h:Panel X Z B M) (T:Finset ι) (hu:0 < u) (ha:0 < a)
    (ht:a ≤ t) (ht':t ≤ c) (hc:c ≤ 1) :
    floorRate M a ≤ velocity X Z T c u B t :=
  le_add_of_le_of_nonneg ((h.floor ha ht (ht'.trans hc)).trans
    (h.room.rise_clip (ha.trans_le ht) hu).1)
    (mul_nonneg (h.wind_nonneg T B (ha.le.trans ht)) (inv_nonneg.mpr (sub_nonneg.mpr ht')))

lemma Panel.velocity_field (h:Panel X Z B M) (hT:T ⊆ B)
    (ha:0 < a) (ht:a ≤ t) (ht':a ≤ c-t) (hu:0 < u) (hcu:c+u ≤ 1) :
    FieldAt (fun i => weight X (Z i)) B (velocity X Z T c u) t (velocityLimit M a) := by
  have hh : t+u ≤ 1 := by linarith
  have he := (field_left _ B h.weight_nn
    (show c-t ∈ Set.Icc (0:ℝ) 1 from ⟨ha.le.trans ht',by linarith⟩)).inv
    h.weight_nn ha (fun _ _ => ht')
  exact (h.rise_field ha ht hu hh).add
    ((h.wind_field hT ha ht (by linarith)).mul he)

def paceLimit (M a:ℝ) : ℝ := invLimit (velocityLimit M a) (floorRate M a)

lemma Panel.pace_field (h:Panel X Z B M) (hT:T ⊆ B)
    (ha:0 < a) (ht:a ≤ t) (ht':a ≤ c-t) (hu:0 < u) (hcu:c+u ≤ 1) :
    FieldAt (fun i => weight X (Z i)) B (fun S v => (velocity X Z T c u S v)⁻¹)
        t (paceLimit M a) :=
  (h.velocity_field hT ha ht ht' hu hcu).inv h.weight_nn (floorRate_pos h.nn ha)
    (fun S hS => (h.sub hS).velocity_floor T hu ha ht (by linarith) (by linarith))

end Shift

section Score

variable {ι:Type} [DecidableEq ι] {A B T S:Finset ι}
    {i:ι} {a c t u x p q L:ℝ}

def points (c t:ℝ) (i:ι) (S:Finset ι) : ℝ :=
  if i ∈ S then 1/t else -(1/(c-t))

def score (A:Finset ι) (c t:ℝ) (S:Finset ι) : ℝ :=
  ∑ i ∈ A, points c t i S

lemma score_insert (hi:i ∉ A) (c t:ℝ) (S:Finset ι) :
    score A c t (insert i S) = score A c t S := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [points,h]

lemma avg_score_next (hi:i ∉ A) (hb:i ∉ B) (c t u:ℝ) (k:ℕ) :
    avg (insert i B) u (fun S => score (insert i A) c t S ^ k) =
    avg B u (fun S =>
      (1-u)*(score A c t S + -(1/(c-t)))^k + u*(score A c t S + 1/t)^k) := by
  rw [avg_insert hb,avg_add,avg_mul,avg_mul]
  congr 2
  · refine avg_congr _ fun S hS => ?_
    have he := Finset.notMem_mono hS hb
    simp [score,Finset.sum_insert hi,points,he,add_comm]
  refine avg_congr _ fun S _ => ?_
  rw [score,Finset.sum_insert hi,← score,score_insert hi]
  simp [points,add_comm]

lemma next_second (hu:0 ≤ u) (hu':u ≤ 1) (hm:(1-u)*p + u*q = 0)
    (hp:|p| ≤ L) (hq:|q| ≤ L) (x:ℝ) :
    (1-u)*(x+p)^2 + u*(x+q)^2 ≤ x^2 + L^2 := by
  have he (y:ℝ) (hy:|y| ≤ L) : (x+y)^2 ≤ x^2 + 2*x*y + L^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hh
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left (he p hp) (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left (he q hq) hu,congrArg (fun z => 2*x*z) hm]

lemma next_fourth (hu:0 ≤ u) (hu':u ≤ 1) (hm:(1-u)*p + u*q = 0)
    (hp:|p| ≤ L) (hq:|q| ≤ L) (x:ℝ) :
    (1-u)*(x+p)^4 + u*(x+q)^4 ≤ x^4 + 8*L^2*x^2 + 3*L^4 := by
  have he (y:ℝ) (hy:|y| ≤ L) :
      (x+y)^4 ≤ x^4 + 4*x^3*y + 8*L^2*x^2 + 3*L^4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hh
    linarith only [sq_nonneg (x*y-y^2),mul_le_mul_of_nonneg_right hh (sq_nonneg x),
      pow_le_pow_left₀ (sq_nonneg y) hh 2]
  linarith only [mul_le_mul_of_nonneg_left (he p hp) (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left (he q hq) hu,congrArg (fun z => 4*x^3*z) hm]

lemma avg_score_moments (hA:A ⊆ B) (ha:0 < a) (ht:a ≤ t) (ht':a ≤ c-t) :
    avg B (t/c) (fun S => score A c t S ^ 2) ≤ A.card*(1/a)^2 ∧
    avg B (t/c) (fun S => score A c t S ^ 4) ≤ 4*(A.card:ℝ)^2*(1/a)^4 := by
  have ht0 := ha.trans_le ht
  have hct := ha.trans_le ht'
  have hc := ht0.trans (sub_pos.mp hct)
  have hu := prob_scale hc ht0.le (sub_pos.mp hct).le
  have hm : (1-t/c)*(-(1/(c-t))) + (t/c)*(1/t) = 0 := by field_simp; ring
  have hp : |-(1/(c-t))| ≤ 1/a := by
    rw [abs_neg,abs_of_pos (by positivity:0 < 1/(c-t))]
    exact one_div_le_one_div_of_le ha ht'
  have hq : |1/t| ≤ 1/a := by
    rw [abs_of_pos (by positivity:0 < 1/t)]
    exact one_div_le_one_div_of_le ha ht
  induction A using Finset.induction_on generalizing B with
  | empty => simp [score]
  | insert i A hi ih =>
    obtain ⟨hb,haB⟩ := Finset.insert_subset_iff.mp hA
    have hh := ih (B := B.erase i) (Finset.subset_erase.mpr ⟨haB,hi⟩)
    rw [← Finset.insert_erase hb,avg_score_next hi (Finset.notMem_erase i B),
      avg_score_next hi (Finset.notMem_erase i B),Finset.card_insert_of_notMem hi,Nat.cast_succ]
    constructor
    · refine (avg_mono hu (fun S _ => next_second hu.1 hu.2 hm hp hq (score A c t S))).trans ?_
      rw [avg_add,avg_const]
      linarith only [hh.1]
    refine (avg_mono hu (fun S _ => next_fourth hu.1 hu.2 hm hp hq (score A c t S))).trans ?_
    rw [avg_add,avg_const,avg_add,avg_mul]
    linarith only [hh.2,mul_le_mul_of_nonneg_left hh.1
      (by positivity:0 ≤ 8*(1/a)^2),pow_nonneg (by positivity:0 ≤ 1/a) 4]

lemma avg_points (hi:i ∈ B) (ht:0 < t) (ht':t < c) (f:Finset ι → ℝ) :
    avg B (t/c) (fun S => (1/(c-t))*(if i ∉ S then f (insert i S)-f S else 0)) =
      avg B (t/c) (fun S => points c t i S * f S) := by
  have hc := ht.trans ht'
  have hp := sub_pos.mpr ht'
  have he (S:Finset ι) : points c t i S * f S =
      (1/t)*(if i ∈ S then f S else 0) - (1/(c-t))*(if i ∉ S then f S else 0) := by
    by_cases h : i ∈ S <;> simp [points,h]
  simp only [he]
  rw [avg_mul,avg_absent hi _ (fun S => f (insert i S)-f S),avg_sub,avg_sub,avg_mul,avg_mul,
    avg_absent hi,avg_present hi]
  field_simp

lemma avg_split_gen (hT:T ⊆ B) (ht:0 < t) (ht':t < c) (f:Finset ι → ℝ) :
    avg B (t/c) (fun S => (1/(c-t))*(∑ j ∈ B \ S, (f (insert j S)-f S))) =
    avg B (t/c) (fun S => score (B \ T) c t S * f S +
      (1/(c-t))*(∑ j ∈ T \ S, (f (insert j S)-f S))) := by
  have he : ∀ S U : Finset ι, U \ S = U.filter (fun j => j ∉ S) := by
    intro S U
    ext
    simp
  simp only [he,Finset.sum_filter,Finset.mul_sum]
  simp only [score,Finset.sum_mul]
  let g := fun j S => 1/(c-t)*(if j ∉ S then f (insert j S)-f S else 0)
  rw [← he T B,avg_sum B _ B g,avg_add,avg_sum B _ T g,avg_sum B _ _ (fun j S => points c t j S*f S),
    ← Finset.sum_sdiff hT]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  exact avg_points (Finset.mem_sdiff.mp hj).1 ht ht' f

lemma avg_drift_split (hT:T ⊆ B) (ht:0 < t) (ht':t < c)
    {F:Finset ι → ℝ → ℝ} {D:Finset ι → ℝ}
    (hd:∀ S ⊆ B, HasDerivAt (F S) (D S) t) :
    HasDerivAt (fun x => avg B (x/c) (fun S => F S x))
      (avg B (t/c) (fun S => D S + (score (B \ T) c t S * F S t +
        (1/(c-t))*(∑ j ∈ T \ S, (F (insert j S) t - F S t))))) t := by
  have hh := avg_drift_out ht ht' hd
  rw [avg_add,avg_split_gen hT ht ht' (fun S => F S t),← avg_add] at hh
  exact hh

def light (r:ι → ℝ) (B:Finset ι) (u:ℝ) : Finset ι :=
  B.filter (fun j => r j ≤ u^10)

omit [DecidableEq ι] in
lemma light_sub (r:ι → ℝ) (B:Finset ι) (u:ℝ) : light r B u ⊆ B :=
  Finset.filter_subset _ _

lemma score_bound {r:ι → ℝ} {M:ℝ} (hr:∀ j, 0 ≤ r j)
    (hm:∑ j ∈ B, r j ≤ M) (hu:0 < u) (ha:0 < a) (ht:a ≤ t) (ht':a ≤ c-t) :
    u^21 * avg B (t/c) (fun S => score (B \ light r B u) c t S ^ 4) ≤
      4*M^2*(1/a)^4*u := by
  let A := B \ light r B u
  have he : (A.card:ℝ)*u^10 ≤ M := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum (g := r) fun j hj => ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun j _ _ => hr j)).trans hm)
    have h := Finset.mem_sdiff.mp hj
    exact le_of_not_ge (fun hh => h.2 (Finset.mem_filter.mpr ⟨h.1,hh⟩))
  have hs := (avg_score_moments (A := A) Finset.sdiff_subset ha ht ht').2
  refine (mul_le_mul_of_nonneg_left hs (by positivity:0 ≤ u^21)).trans ?_
  have hw := pow_le_pow_left₀ (by positivity) he 2
  have hh := mul_le_mul_of_nonneg_right hw (by positivity:0 ≤ 4*(1/a)^4*u)
  linarith only [hh]

end Score

section Ledger

/-- A primitive majorant. This keeps all endpoint estimates in ordinary
calculus, even for summands defined with sharp cutoffs. -/
def Bill (a b:ℝ) (f:ℝ → ℝ) (k:ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc a b) ∧ g b - g a ≤ k ∧
    ∀ t, a < t → t < b → ∃ d, HasDerivAt g d t ∧ f t ≤ d

/-- Two-sided bounds, allowing cancellation inside the interval. -/
def Tally (a b:ℝ) (f:ℝ → ℝ) (k:ℝ) : Prop :=
  ∀ ε : ℝ, |ε| ≤ 1 → Bill a b (fun t => ε*f t) k

variable {ι:Type} {a b c k l u:ℝ} {f g:ℝ → ℝ} {P:ι → ℝ → ℝ} {C:ι → ℝ}

lemma Bill.mono (h:Bill a b f k) (hle:∀ t, a < t → t < b → g t ≤ f t)
    (hkl:k ≤ l := by exact le_rfl) : Bill a b g l := by
  obtain ⟨z,hz,hk,hd⟩ := h
  refine ⟨z,hz,hk.trans hkl,?_⟩
  intro t ht ht'
  obtain ⟨d,hde,hd'⟩ := hd t ht ht'
  exact ⟨_,hde,(hle t ht ht').trans hd'⟩

lemma Bill.add (h:Bill a b f k) (j:Bill a b g l) :
    Bill a b (fun t => f t + g t) (k+l) := by
  obtain ⟨z,hz,hk,hd⟩ := h
  obtain ⟨w,hw,hl,he⟩ := j
  refine ⟨fun t => z t + w t,hz.add hw,by linarith only [hk,hl],?_⟩
  intro t ht ht'
  obtain ⟨d,hde,hd'⟩ := hd t ht ht'
  obtain ⟨e,hee,he'⟩ := he t ht ht'
  exact ⟨_,hde.fun_add hee,add_le_add hd' he'⟩

lemma Bill.scale (h:Bill a b f k) (hu:0 ≤ u) :
    Bill a b (fun t => u*f t) (u*k) := by
  obtain ⟨z,hz,hk,hd⟩ := h
  refine ⟨fun t => u*z t,continuousOn_const.mul hz,?_,?_⟩
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hk hu
  intro t ht ht'
  obtain ⟨d,hde,hd'⟩ := hd t ht ht'
  exact ⟨_,hde.const_mul _,mul_le_mul_of_nonneg_left hd' hu⟩

lemma Bill.const (a b k:ℝ) : Bill a b (fun _ => k) (k*(b-a)) :=
  ⟨fun t => k*t,by fun_prop,by rw [mul_sub],fun t _ _ =>
    ⟨_,(hasDerivAt_id' t).const_mul _,by rw [mul_one]⟩⟩

lemma Bill.zero (a b:ℝ) : Bill a b (fun _ => 0) 0 :=
  by simpa only [zero_mul] using Bill.const a b 0

lemma Bill.sum (T:Finset ι) (h:∀ i ∈ T, Bill a b (P i) (C i)) :
    Bill a b (fun t => ∑ i ∈ T, P i t) (∑ i ∈ T, C i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Bill.zero a b
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Bill.absolute (h:Bill a b f k) (hl:∀ t, a < t → t < b → |g t| ≤ f t)
    (hkl:k ≤ l := by exact le_rfl) : Tally a b g l := by
  intro ε hε
  refine h.mono (fun t ht ht' => (le_abs_self _).trans ?_) hkl
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hε).trans (hl t ht ht')

lemma Bill.end_le (h:Bill a b f k) (hab:a ≤ b) (hg:ContinuousOn g (Set.Icc a b))
    (hd:∀ t, a < t → t < b → HasDerivAt g (f t) t) :
    g b - g a ≤ k := by
  obtain ⟨z,hz,hk,he⟩ := h
  have hh : g b - z b ≤ g a - z a := by
    refine PSLimit.end_le (f := fun t => g t - z t) hab (hg.sub hz) ?_
    intro t ht ht'
    obtain ⟨d,hde,hd'⟩ := he t ht ht'
    exact ⟨_,(hd t ht ht').fun_sub hde,sub_nonpos.mpr hd'⟩
  linarith only [hk,hh]

lemma Tally.eq (h:Tally a b f k) (he:∀ t, a < t → t < b → g t = f t)
    (hkl:k ≤ l := by exact le_rfl) : Tally a b g l :=
  fun ε hε => (h ε hε).mono (by intro t ht ht'; rw [he t ht ht']) hkl

lemma Tally.add (h:Tally a b f k) (j:Tally a b g l) :
    Tally a b (fun t => f t + g t) (k+l) :=
  fun ε hε => ((h ε hε).add (j ε hε)).mono (by intros; rw [mul_add])

lemma Tally.scale (h:Tally a b f k) (hu:0 ≤ u) :
    Tally a b (fun t => u*f t) (u*k) :=
  fun ε hε => ((h ε hε).scale hu).mono (by intros; rw [mul_left_comm ε])

lemma Tally.neg (h:Tally a b f k) : Tally a b (fun t => -f t) k :=
  fun ε hε => (h (-ε) (by rwa [abs_neg])).mono (by intros; rw [neg_mul,mul_neg])

lemma Tally.sub (h:Tally a b f k) (j:Tally a b g l) :
    Tally a b (fun t => f t - g t) (k+l) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

lemma Tally.sum (T:Finset ι) (h:∀ i ∈ T, Tally a b (P i) (C i)) :
    Tally a b (fun t => ∑ i ∈ T, P i t) (∑ i ∈ T, C i) := by
  intro ε hε
  simp only [Finset.mul_sum]
  exact Bill.sum (P := fun i t => ε*P i t) _ (fun i hi => h i hi ε hε)

lemma Tally.end_abs (h:Tally a b f k) (hab:a ≤ b) (hg:ContinuousOn g (Set.Icc a b))
    (hd:∀ t, a < t → t < b → HasDerivAt g (f t) t) : |g b - g a| ≤ k := by
  have he (ε:ℝ) (hε:|ε| ≤ 1) := (h ε hε).end_le hab
    (g := fun t => ε*g t) (continuousOn_const.mul hg)
    (fun t ht ht' => (hd t ht ht').const_mul ε)
  rw [abs_le]
  constructor <;> linarith only [he 1 (by norm_num),he (-1) (by norm_num)]

lemma Bill.cancellation (h:Bill a b f k) {p:ℝ → ℝ} (hp:ContinuousOn p (Set.Icc a b))
    (he:p a = p b)
    (hd:∀ t, a < t → t < b → ∃ d, HasDerivAt p d t ∧ |g t + d| ≤ f t) :
    Tally a b g k := by
  obtain ⟨z,hz,hk,hz'⟩ := h
  intro ε hε
  refine ⟨fun t => z t - ε*p t, hz.sub (continuousOn_const.mul hp),?_,?_⟩
  · dsimp only
    rw [he,sub_sub_sub_cancel_right]; exact hk
  intro t ht ht'
  obtain ⟨d,hde,hd'⟩ := hd t ht ht'
  obtain ⟨r,hre,hr'⟩ := hz' t ht ht'
  refine ⟨_,hre.fun_sub (hde.const_mul ε),?_⟩
  have hh := (mul_le_of_le_one_left (abs_nonneg (g t + d)) hε).trans (hd'.trans hr')
  rw [← abs_mul] at hh
  linarith only [(le_abs_self _).trans hh]

end Ledger

section Bands

variable {ι:Type} {S B:Finset ι} {f g:Finset ι → ℝ}
    {a b c u t x v w d k:ℝ}

lemma avg_abs_le (hu:u ∈ Set.Icc (0:ℝ) 1) (h:∀ S ⊆ B, |f S| ≤ g S) :
    |avg B u f| ≤ avg B u g := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  have hn : 0 ≤ bin B S u := mul_nonneg (pow_nonneg hu.1 _)
    (pow_nonneg (sub_nonneg.mpr hu.2) _)
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h _ (Finset.mem_powerset.mp hS)) hn

lemma avg_abs_const (hu:u ∈ Set.Icc (0:ℝ) 1) (h:∀ S ⊆ B, |f S| ≤ k) :
    |avg B u f| ≤ k := (avg_abs_le (g := fun _ => k) hu h).trans_eq (avg_const _ _ _)

lemma avg_contOn {F:Finset ι → ℝ → ℝ} (h:∀ S ⊆ B, ContinuousOn (F S) (Set.Icc a b))
    (c:ℝ) :
    ContinuousOn (fun t => avg B (t/c) (fun S => F S t)) (Set.Icc a b) := by
  unfold avg bin
  refine continuousOn_finsetSum _ fun S hS => ?_
  exact ContinuousOn.mul (by fun_prop) (h S (Finset.mem_powerset.mp hS))

def band (x w v:ℝ) : ℝ :=
  if 0 ≤ x-v ∧ x-v ≤ w then 1 else 0

lemma band_nn (x w v:ℝ) : 0 ≤ band x w v := by
  unfold band; split_ifs <;> norm_num

lemma band_size (hw:0 < w) (x v:ℝ) :
    w * band x w v ≤ tent (2*w) (2*w) (x-v+w) := by
  unfold band
  split_ifs with h
  · rw [mul_one,tent, max_eq_right (show x-v+w-2*w-2*w ≤ 0 by linarith only [h.2,hw]),
      max_eq_right (show x-v+w-2*w ≤ 0 by linarith only [h.2]),
      max_eq_left (show 0 ≤ x-v+w by linarith only [h.1,hw])]
    linarith only [h.1]
  rw [mul_zero]
  exact tent_nn (by positivity) (by positivity) _

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {R:Deck α}
  {Z:ι → Chip α} {M:ℝ}

def crossing (X:α → ℝ≥0) (x w:ℝ) (R:Deck α) (t:ℝ) : ℝ :=
  (2*w)*(2*w)-area (2*w) (2*w) (x-deckV X R t+w)

lemma crossing_range (hw:0 < w) (X:α → ℝ≥0) (x:ℝ) (R:Deck α) (t:ℝ) :
    0 ≤ crossing X x w R t ∧ crossing X x w R t ≤ (2*w)*(2*w) :=
  ⟨sub_nonneg.mpr (area_range (by positivity) (by positivity) _).2,
    sub_le_self _ (area_range (by positivity) (by positivity) _).1⟩

lemma crossing_der (hR:Valid R) (X:α → ℝ≥0) (x w:ℝ) (ht:0 < t) :
    HasDerivAt (crossing X x w R)
      (tent (2*w) (2*w) (x-deckV X R t+w)*deriv (deckV X R) t) t := by
  have he := (area_der (2*w) (2*w) _).comp t
    (((hR.has_deriv X ht).const_sub x).add_const w)
  unfold crossing
  simpa only [mul_neg,neg_neg,Function.comp_def] using he.const_sub ((2*w)*(2*w))

def passing (X:α → ℝ≥0) (Z:ι → Chip α) (B:Finset ι)
    (c x w t:ℝ) : ℝ :=
  avg B (t/c) (fun S => band x w (deckV X (pile Z S) t))

def spanLimit (M a:ℝ) : ℝ := 4/floorRate M a

variable [DecidableEq ι]

lemma Panel.band_bill (h:Panel X Z B M) (ha:0 < a) (hab:a ≤ b) (hb:b ≤ c)
    (hc:c ≤ 1) (x:ℝ) (hw:0 < w) :
    Bill a b (passing X Z B c x w) (spanLimit M a * w) := by
  let F := fun S => crossing X x w (pile Z S)
  let f := fun t => avg B (t/c) (fun S => F S t)
  have hc' := ha.trans_le (hab.trans hb)
  have hd := floorRate_pos h.nn ha
  have hp := mul_pos hw hd
  have hv : Continuous f := by
    refine avg_cont (F := F) (fun S _ => ?_) (by fun_prop)
    have hh := (h.valid S).cont X
    unfold F crossing area
    fun_prop
  refine ⟨fun t => f t/(w*floorRate M a), (hv.div_const _).continuousOn,?_,?_⟩
  · have hh : f b ≤ (2*w)*(2*w) :=
      avg_le (prob_scale hc' (ha.le.trans hab) hb) fun _ _ => (crossing_range hw _ _ _ _).2
    have hl : 0 ≤ f a := avg_nonneg (prob_scale hc' ha.le (hab.trans hb))
      fun _ _ => (crossing_range hw _ _ _ _).1
    dsimp only
    rw [← sub_div,div_le_iff₀ hp,spanLimit]
    exact ((sub_le_self _ hl).trans hh).trans_eq (by field_simp; ring)
  intro t ht ht'
  have ht0 := ha.trans ht
  have hu := ht'.trans_le hb
  have he := avg_increasing (F := F) (B := B) ht0 hu
    (fun S _ => (crossing_der (h.valid S) X x w ht0).differentiableAt) (by
      intro S _ j hj
      unfold F crossing
      rw [pile_insert _ (Finset.mem_sdiff.mp hj).2]
      exact sub_le_sub_left (area_mono (by positivity) (by positivity)
        (add_le_add_left (sub_le_sub_left (sub_nonneg.mp
          (gain_bound h.grid (h.valid S) (h.legal j) ht0.le).1) _) _)) _)
  refine ⟨_,he.1.hasDerivAt.div_const _,?_⟩
  rw [le_div_iff₀ hp,mul_comm,passing,← avg_mul]
  refine le_trans (avg_mono (prob_scale hc' ht0.le hu.le) ?_) he.2
  intro S hS
  unfold F
  rw [(crossing_der (h.valid S) X x w ht0).deriv,mul_right_comm]
  exact mul_le_mul (band_size hw _ _) ((h.sub hS).floor ha ht.le (hu.le.trans hc))
    hd.le (tent_nn (by positivity) (by positivity) _)

def cloud (X:α → ℝ≥0) (z:Chip α) (w v:ℝ) : ℝ :=
  ∑ i, z.2 i * band (X i:ℝ) w v

def massAt (X:α → ℝ≥0) (z:Chip α) (a:ℝ) (i:α) : ℝ :=
  if a ≤ (X i:ℝ) then z.2 i else 0

variable {z:Chip α}

lemma cloud_nn (X:α → ℝ≥0) (hz:0 ≤ z) (w v:ℝ) :
    0 ≤ cloud X z w v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hz.2 i) (band_nn _ _ _)

omit [Fintype α] in
lemma massAt_nn (X:α → ℝ≥0) (hz:0 ≤ z) (a:ℝ) (i:α) :
    0 ≤ massAt X z a i := by
  unfold massAt
  split_ifs
  · exact hz.2 _
  exact le_rfl

lemma massAt_sum (X:α → ℝ≥0) (hz:0 ≤ z) (ha:0 < a) (ha':a ≤ 1) :
    ∑ i, massAt X z a i ≤ weight X z / a := by
  rw [le_div_iff₀ ha, Finset.sum_mul,weight]
  refine le_add_of_nonneg_of_le hz.1 (Finset.sum_le_sum fun i _ => ?_)
  unfold massAt
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_left ((fourth_unit ha').1.trans (fourth_mono hx)) (hz.2 i)
  rw [zero_mul]
  exact mul_nonneg (hz.2 i) (fourth_nn _)

omit [Fintype α] in
lemma band_above (X:α → ℝ≥0) (z:Chip α) (w:ℝ) (hv:a ≤ v) (i:α) :
    z.2 i * band (X i:ℝ) w v = massAt X z a i * band (X i:ℝ) w v := by
  unfold massAt
  split_ifs with hx
  · rfl
  have he : ¬ (0 ≤ (X i:ℝ)-v ∧ (X i:ℝ)-v ≤ w) :=
    fun h => hx (hv.trans (sub_nonneg.mp h.1))
  simp only [band,if_neg he,mul_zero]

def haze (X:α → ℝ≥0) (Z:ι → Chip α) (B:Finset ι)
    (c:ℝ) (z:Chip α) (w t:ℝ) : ℝ :=
  avg B (t/c) (fun S => cloud X z w (deckV X (pile Z S) t))

def hazeLimit (M a:ℝ) : ℝ := spanLimit M a / a

lemma spanLimit_pos (hm:0 ≤ M) (ha:0 < a) : 0 < spanLimit M a :=
  div_pos (by norm_num) (floorRate_pos hm ha)

lemma hazeLimit_pos (hm:0 ≤ M) (ha:0 < a) : 0 < hazeLimit M a :=
  div_pos (spanLimit_pos hm ha) ha

lemma Panel.haze_bill (h:Panel X Z B M) (ha:0 < a) (hab:a ≤ b) (hb:b ≤ c)
    (hc:c ≤ 1) (hz:0 ≤ z) (hw:0 < w) :
    Bill a b (haze X Z B c z w) (hazeLimit M a * w * weight X z) := by
  have hh := Bill.sum Finset.univ
    (P := fun i t => massAt X z a i * passing X Z B c (X i:ℝ) w t)
    (C := fun i => massAt X z a i * (spanLimit M a*w))
    (fun i _ => (h.band_bill ha hab hb hc (X i:ℝ) hw).scale (massAt_nn X hz a i))
  refine hh.mono ?_ ?_
  · intro t ht ht'
    unfold haze cloud passing
    simp only [← avg_mul]
    rw [← avg_sum B (t/c) _ (fun i S =>
      massAt X z a i * band (X i:ℝ) w (deckV X (pile Z S) t))]
    exact le_of_eq (avg_congr _ fun S _ => Finset.sum_congr rfl fun i _ =>
      band_above X z w (ht.le.trans ((h.valid S).lower X (ha.le.trans ht.le))) i)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (massAt_sum X hz ha (hab.trans (hb.trans hc)))
    (mul_nonneg (spanLimit_pos h.nn ha).le hw.le)).trans_eq (by unfold hazeLimit; ring)

def fog (X:α → ℝ≥0) (Z:ι → Chip α) (B:Finset ι)
    (c w t:ℝ) : ℝ :=
  ∑ j ∈ B, haze X Z (B.erase j) c (Z j) w t

lemma Panel.fog_bill (h:Panel X Z B M) (ha:0 < a) (hab:a ≤ b) (hb:b ≤ c)
    (hc:c ≤ 1) (hw:0 < w) :
    Bill a b (fog X Z B c w) (hazeLimit M a * w * M) := by
  have hh := Bill.sum B (P := fun j => haze X Z (B.erase j) c (Z j) w)
    (C := fun j => hazeLimit M a * w * weight X (Z j)) fun j _ =>
      (h.sub (Finset.erase_subset _ _)).haze_bill ha hab hb hc (h.legal j).1 hw
  refine hh.mono (by intro t _ _; exact le_rfl) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.cap (mul_nonneg (hazeLimit_pos h.nn ha).le hw.le)

end Bands

section Tents

variable {A B z y r h s d t:ℝ}

lemma tent_peak (hA:0 ≤ A) (z:ℝ) : tent A A z ≤ A := by
  have hh := max_le_max_right (0:ℝ) (sub_le_self (z-A) hA)
  have he : max z 0 ≤ max (z-A) 0 + A :=
    max_le (by linarith only [le_max_left (z-A) 0]) (add_nonneg (le_max_right _ _) hA)
  unfold tent
  linarith only [hh,he]

lemma tent_lip (A z y:ℝ) : |tent A A z - tent A A y| ≤ 4*|z-y| := by
  have h₁ := abs_max_sub_max_le_abs (z-A-A) (y-A-A) 0
  have h₂ := abs_max_sub_max_le_abs (z-A) (y-A) 0
  have h₃ := abs_max_sub_max_le_abs z y 0
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₁
  rw [sub_sub_sub_cancel_right] at h₂
  rw [abs_le] at h₁ h₂ h₃
  unfold tent
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

lemma tent_gap (A B z:ℝ) : |tent A A z - tent B B z| ≤ 4*|A-B| := by
  have h₁ := abs_max_sub_max_le_abs (z-A-A) (z-B-B) 0
  have h₂ := abs_max_sub_max_le_abs (z-A) (z-B) 0
  rw [show z-A-A-(z-B-B) = 2*(B-A) by ring,abs_mul, abs_sub_comm B,
    abs_of_pos (by norm_num:(0:ℝ)<2)] at h₁
  rw [sub_sub_sub_cancel_left,abs_sub_comm B] at h₂
  rw [abs_le] at h₁ h₂
  unfold tent
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

lemma tent_scale (hr:0 < r) (A z:ℝ) :
    tent (r*A) (r*A) z = r * tent A A (z/r) := by
  rw [tent,tent,mul_add,mul_sub,mul_sub,mul_max_of_nonneg _ _ hr.le,
    mul_max_of_nonneg _ _ hr.le,mul_max_of_nonneg _ _ hr.le]
  simp only [mul_zero,mul_sub,mul_div_cancel₀ _ hr.ne']

def piecewiseD (A z:ℝ) : ℝ :=
  2*(max (z-A) 0 - max (z-A-A) 0)

lemma piecewiseD_range (ha:A ∈ Set.Icc (0:ℝ) 1) (z:ℝ) :
    |piecewiseD A z| ≤ 2 := by
  have he := max_le_max_right (0:ℝ) (sub_le_self (z-A) ha.1)
  have hh : max (z-A) 0 ≤ max (z-A-A) 0 + A :=
    max_le (by linarith only [le_max_left (z-A-A) 0]) (add_nonneg (le_max_right _ _) ha.1)
  unfold piecewiseD
  rw [abs_le]
  constructor <;> linarith only [he,hh,ha.2]

lemma piecewiseD_zero (ha:0 ≤ A) (hz:z ≤ 0) : piecewiseD A z = 0 := by
  simp [piecewiseD,max_eq_right (by linarith:z-A ≤ 0),
    max_eq_right (by linarith:z-A-A ≤ 0)]

lemma piecewiseD_top (ha:0 ≤ A) (hz:A+A ≤ z) : piecewiseD A z = 2*A := by
  rw [piecewiseD,max_eq_left (show 0 ≤ z-A by linarith),
    max_eq_left (show 0 ≤ z-A-A by linarith)]
  ring

lemma area_joint_der {f g:ℝ → ℝ} (hf:HasDerivAt f A t) (hg:HasDerivAt g z t) :
    HasDerivAt (fun u => area (f u) (f u) (g u))
      (piecewiseD (f t) (g t)*A + tent (f t) (f t) (g t)*z) t := by
  have h₁ := (pos_sq_der _).comp t ((hg.fun_sub hf).fun_sub hf)
  have h₂ := (pos_sq_der _).comp t (hg.fun_sub hf)
  have h₃ := (pos_sq_der _).comp t hg
  convert (((h₁.fun_sub h₂).fun_sub h₂).fun_add h₃).div_const 2 using 1
  all_goals try rfl
  unfold piecewiseD tent
  ring

def spike (s A z:ℝ) : ℝ := tent A A (z/s)/s

def pulse (h r A z:ℝ) : ℝ :=
  area A A (z/h) - area A A (z/r)

def pulseA (h r A z:ℝ) : ℝ :=
  piecewiseD A (z/h) - piecewiseD A (z/r)

def pulseX (h r A z:ℝ) : ℝ := spike h A z - spike r A z

lemma pulse_der {f g:ℝ → ℝ} (h r:ℝ) (hf:HasDerivAt f A t) (hg:HasDerivAt g z t) :
    HasDerivAt (fun u => pulse h r (f u) (g u))
      (pulseA h r (f t) (g t)*A + pulseX h r (f t) (g t)*z) t := by
  convert (area_joint_der hf (hg.div_const h)).fun_sub
    (area_joint_der hf (hg.div_const r)) using 1
  all_goals try rfl
  unfold pulseA pulseX spike
  ring

lemma spike_range (hs:0 < s) (ha:A ∈ Set.Icc (0:ℝ) 1) (z:ℝ) :
    spike s A z ∈ Set.Icc (0:ℝ) (1/s) :=
  ⟨div_nonneg (tent_nn ha.1 ha.1 _) hs.le,
    div_le_div_of_nonneg_right ((tent_peak ha.1 _).trans ha.2) hs.le⟩

lemma spike_gap (hs:0 < s) (A B z:ℝ) :
    |spike s A z - spike s B z| ≤ (4/s)*|A-B| := by
  rw [spike,spike,← sub_div,abs_div,abs_of_pos hs,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (tent_gap A B _) hs.le

lemma spike_lip (hs:0 < s) (A z y:ℝ) :
    |spike s A z - spike s A y| ≤ (4/s^2)*|z-y| := by
  rw [spike,spike,← sub_div,abs_div,abs_of_pos hs]
  refine (div_le_div_of_nonneg_right (tent_lip _ _ _) hs.le).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos hs]
  ring

lemma spike_outside (hs:0 < s) (ha:A ∈ Set.Icc (0:ℝ) 1)
    (hz:z ≤ 0 ∨ 2*s ≤ z) : spike s A z = 0 := by
  unfold spike
  rcases hz with hh|hh
  · rw [tent_zero ha.1 ha.1 (div_nonpos_of_nonpos_of_nonneg hh hs.le),zero_div]
  rw [tent_full ha.1 ha.1 (show A+A ≤ z/s from
    le_trans (by linarith only [ha.2] : A+A ≤ 2) ((le_div_iff₀ hs).mpr hh)),zero_div]

structure Adjacent (h r:ℝ) : Prop where
  pos : 0 < r
  le : r ≤ h
  ratio : h ≤ 2*r

lemma Adjacent.hp (hr:Adjacent h r) : 0 < h := hr.pos.trans_le hr.le

lemma pulse_small (ha:A ∈ Set.Icc (0:ℝ) 1) (h r z:ℝ) :
    |pulse h r A z| ≤ 1 := by
  have he := area_range ha.1 ha.1 (z/h)
  have he' := area_range ha.1 ha.1 (z/r)
  have hh := mul_le_one₀ ha.2 ha.1 ha.2
  rw [pulse,abs_le]
  constructor <;> linarith only [he.1,he.2,he'.1,he'.2,hh]

lemma pulseA_small (ha:A ∈ Set.Icc (0:ℝ) 1) (h r z:ℝ) :
    |pulseA h r A z| ≤ 4 :=
  (abs_sub _ _).trans ((add_le_add (piecewiseD_range ha _) (piecewiseD_range ha _)).trans_eq
    (by norm_num))

lemma Adjacent.pulseX_small (hr:Adjacent h r) (ha:A ∈ Set.Icc (0:ℝ) 1) (z:ℝ) :
    |pulseX h r A z| ≤ 3/h := by
  have hh := spike_range hr.hp ha z
  have hk := spike_range hr.pos ha z
  have hv : 1/r ≤ 2/h := (div_le_div_iff₀ hr.pos hr.hp).mpr (by linarith only [hr.ratio])
  rw [pulseX]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hh.1,abs_of_nonneg hk.1]
  exact (add_le_add hh.2 (hk.2.trans hv)).trans_eq (by ring)

lemma Adjacent.outside (hr:Adjacent h r) (ha:A ∈ Set.Icc (0:ℝ) 1)
    (hz:z ≤ 0 ∨ 2*h ≤ z) :
    pulse h r A z = 0 ∧ pulseA h r A z = 0 ∧ pulseX h r A z = 0 := by
  have he := spike_outside hr.hp ha hz
  have he' := spike_outside hr.pos ha (hz.imp_right (fun hh => by linarith only [hh,hr.le]))
  refine ⟨?_,?_,by rw [pulseX,he,he',sub_self]⟩
  · rcases hz with hh|hh
    · rw [pulse,area_zero ha.1 ha.1 (div_nonpos_of_nonpos_of_nonneg hh hr.hp.le),
        area_zero ha.1 ha.1 (div_nonpos_of_nonpos_of_nonneg hh hr.pos.le),sub_self]
    have hw : A+A ≤ 2 := by linarith only [ha.2]
    rw [pulse,area_full ha.1 ha.1 (hw.trans ((le_div_iff₀ hr.hp).mpr hh)),
      area_full ha.1 ha.1 (hw.trans ((le_div_iff₀ hr.pos).mpr (by linarith only [hh,hr.le]))),
      sub_self]
  rcases hz with hh|hh
  · rw [pulseA,piecewiseD_zero ha.1 (div_nonpos_of_nonpos_of_nonneg hh hr.hp.le),
      piecewiseD_zero ha.1 (div_nonpos_of_nonpos_of_nonneg hh hr.pos.le),sub_self]
  have hw : A+A ≤ 2 := by linarith only [ha.2]
  rw [pulseA,piecewiseD_top ha.1 (hw.trans ((le_div_iff₀ hr.hp).mpr hh)),
    piecewiseD_top ha.1 (hw.trans ((le_div_iff₀ hr.pos).mpr (by linarith only [hh,hr.le]))),
    sub_self]

lemma pulseA_lip (ha:A ∈ Set.Icc (0:ℝ) 1) (hb:B ∈ Set.Icc (0:ℝ) 1)
    (h r z:ℝ) :
    |pulse h r B z - pulse h r A z| ≤ 4*|B-A| := by
  let f := fun u : ℝ => A + u*(B-A)
  have he (u:ℝ) :
      HasDerivAt (fun v => pulse h r (f v) z)
        (pulseA h r (f u) z * (B-A)) u := by
    have hh : HasDerivAt f (B-A) u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (B-A)).const_add A
    simpa only [mul_zero,add_zero] using pulse_der h r hh (hasDerivAt_const _ z)
  obtain ⟨v,hv,hd⟩ := exists_hasDerivAt_eq_slope (fun u => pulse h r (f u) z)
    (fun u => pulseA h r (f u) z * (B-A)) zero_lt_one
    (fun y _ => (he y).continuousAt.continuousWithinAt) (fun u _ => he u)
  have h₀ : f 0 = A := by simp [f]
  have h₁ : f 1 = B := by simp [f]
  simp only [h₀,h₁,sub_zero,div_one] at hd
  have hc : f v ∈ Set.Icc (0:ℝ) 1 := by
    have hv' := sub_pos.mpr hv.2
    have hw := hv.1
    unfold f
    constructor
    · nlinarith only [mul_nonneg hv'.le ha.1,mul_nonneg hw.le hb.1]
    nlinarith only [mul_le_mul_of_nonneg_left ha.2 hv'.le,mul_le_mul_of_nonneg_left hb.2 hw.le]
  rw [← hd,abs_mul]
  exact mul_le_mul_of_nonneg_right (pulseA_small hc _ _ _) (abs_nonneg _)

lemma Adjacent.pulseX_lip (hr:Adjacent h r) (A z y:ℝ) :
    |pulseX h r A z - pulseX h r A y| ≤ (20/h^2)*|z-y| := by
  have hv : 4/r^2 ≤ 16/h^2 := by
    apply (div_le_div_iff₀ (pow_pos hr.pos 2) (pow_pos hr.hp 2)).mpr
    linarith only [pow_le_pow_left₀ hr.hp.le hr.ratio 2]
  rw [pulseX,pulseX,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (spike_lip hr.hp A z y)
    ((spike_lip hr.pos A z y).trans
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))).trans_eq (by ring))

lemma Adjacent.taylor (hr:Adjacent h r) (ha:A ∈ Set.Icc (0:ℝ) 1)
    (hb:B ∈ Set.Icc (0:ℝ) 1) (z:ℝ) (hd:0 ≤ d) :
    |pulse h r B (z-d) - pulse h r A z + pulseX h r A z*d| ≤
      4*|B-A| + 20/h^2*d^2 := by
  have he (u:ℝ) :
      HasDerivAt (fun v => pulse h r A (z-v)) (-pulseX h r A (z-u)) u := by
    simpa only [mul_zero,zero_add,mul_neg,mul_one] using pulse_der h r (hasDerivAt_const u A)
      ((hasDerivAt_id' u).const_sub z)
  rw [show pulse h r B (z-d) - pulse h r A z + pulseX h r A z*d =
    (pulse h r B (z-d) - pulse h r A (z-d)) +
    (pulse h r A (z-d) - pulse h r A z + pulseX h r A z*d) by ring]
  refine (abs_add_le _ _).trans (add_le_add (pulseA_lip ha hb _ _ _) ?_)
  rcases hd.eq_or_lt with hh|hh
  · simp [← hh]
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (fun u => pulse h r A (z-u))
    (fun u => -pulseX h r A (z-u)) hh
    (fun y _ => (he y).continuousAt.continuousWithinAt) (fun u _ => he u)
  rw [sub_zero,sub_zero,eq_div_iff hh.ne'] at hv'
  rw [← hv',← add_mul,neg_add_eq_sub,abs_mul,abs_of_pos hh]
  have hs := hr.pulseX_lip A z (z-v)
  rw [sub_sub_cancel,abs_of_pos hv.1] at hs
  rw [sq d,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_left hv.2.le (by positivity))) hd

end Tents

section Pulse

variable {A B h r v x d u z w K l m:ℝ}

lemma point_cap (hu:0 < u) (z:ℝ) :
    |z| ≤ 1/u^7 + u^21*z^4 := by
  rcases le_total |z| (1/u^7) with he|he
  · exact le_add_of_le_of_nonneg he (by positivity)
  have hh := (div_le_iff₀ (pow_pos hu 7)).mp he
  have hw := pow_le_pow_left₀ zero_le_one hh 3
  have he' := mul_le_mul_of_nonneg_right hw (abs_nonneg z)
  have hv : (|z| *u^7)^3*|z| = u^21*z^4 := by
    calc
      _ = u^21 * (|z|^2)^2 := by ring
      _ = _ := by rw [sq_abs]; ring
  exact le_add_of_nonneg_of_le (by positivity) (by rwa [one_pow,one_mul,hv] at he')

lemma attenuate (hu:0 < u) (hu':u ≤ 1) {s C:ℝ} (hs:0 ≤ s)
    (hC:0 ≤ C) (h:z ≤ s*C) : z ≤ s*C/u^7 := by
  exact h.trans (le_div_iff₀ (pow_pos hu 7) |>.mpr
    (mul_le_of_le_one_right (mul_nonneg hs hC) (pow_le_one₀ hu.le hu')))

def jumpLimit (K:ℝ) : ℝ := K + K*(4*K+20)

lemma jumpLimit_nn (hK:0 ≤ K) : 0 ≤ jumpLimit K := by
  unfold jumpLimit
  positivity

lemma jump_arith (hu:0 < u) (hu':u ≤ 1) (hK:0 ≤ K)
    (hd:0 ≤ d) (hd':d ≤ w) (hw:w ≤ u^10) :
    K*w + K*(4*(K*w) + 20/(u^8)^2*d^2) ≤ jumpLimit K/u^7*w := by
  have hn := hd.trans hd'
  have he : 20/(u^8)^2*d^2 ≤ 20*w/u^7 := by
    refine (mul_le_mul_of_nonneg_left
      (show d^2 ≤ w*u^10 by rw [sq]; exact mul_le_mul hd' (hd'.trans hw) hd hn)
        (by positivity:0 ≤ 20/(u^8)^2)).trans ?_
    field_simp
    linarith only [mul_le_of_le_one_right hn hu']
  have hh : K*w ≤ K*w/u^7 := attenuate hu hu' hK hn le_rfl
  unfold jumpLimit
  have hh' := mul_le_mul_of_nonneg_left hh hK
  simp only [div_eq_mul_inv] at he hh hh' ⊢
  linarith only [hh,hh',mul_le_mul_of_nonneg_left he hK]

lemma pulse_jump_raw (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ha:A ∈ Set.Icc (0:ℝ) 1) (hb:B ∈ Set.Icc (0:ℝ) 1)
    (hl:|l| ≤ K) (hm:|m-l| ≤ K*w) (hab:|B-A| ≤ K*w)
    (hd:0 ≤ d) (hd':d ≤ w) (hw:w ≤ u^10) (z:ℝ) :
    |m*pulse (u^8) r B (z-d) - l*pulse (u^8) r A z +
      l*pulseX (u^8) r A z*d| ≤ jumpLimit K/u^7*w := by
  have hk := (abs_nonneg _).trans hl
  have he := hr.taylor ha hb z hd
  refine le_trans ?_ (jump_arith hu hu' hk hd hd' hw)
  rw [show m*pulse (u^8) r B (z-d) - l*pulse (u^8) r A z +
      l*pulseX (u^8) r A z*d =
    (m-l)*pulse (u^8) r B (z-d) +
    l*(pulse (u^8) r B (z-d) - pulse (u^8) r A z + pulseX (u^8) r A z*d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (pulse_small hb _ _ _)).trans hm)
    (mul_le_mul hl (he.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hab (by norm_num:(0:ℝ) ≤ 4)) _)) (abs_nonneg _) hk)

lemma pulse_jump (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ha:A ∈ Set.Icc (0:ℝ) 1) (hb:B ∈ Set.Icc (0:ℝ) 1)
    (hl:|l| ≤ K) (hm:|m-l| ≤ K*w) (hab:|B-A| ≤ K*w)
    (hd:0 ≤ d) (hd':d ≤ w) (hw:w ≤ u^10) (x v:ℝ) :
    |m*pulse (u^8) r B (x-(v+d)) - l*pulse (u^8) r A (x-v) +
      l*pulseX (u^8) r A (x-v)*d| ≤
      jumpLimit K/u^7*w*band x (3*u^8) v := by
  rw [← sub_sub]
  by_cases hh : 0 ≤ x-v ∧ x-v ≤ 3*u^8
  · rw [band,if_pos hh,mul_one]
    exact pulse_jump_raw hu hu' hr ha hb hl hm hab hd hd' hw _
  have he : x-v ≤ 0 ∨ 2*u^8 ≤ x-v := by
    push Not at hh
    by_cases hz : 0 ≤ x-v
    · exact Or.inr (by linarith only [hh hz,hr.hp])
    exact Or.inl (le_of_not_ge hz)
  have he' : x-v-d ≤ 0 ∨ 2*u^8 ≤ x-v-d := by
    have hh' := hd'.trans (hw.trans (pow_le_pow_of_le_one hu.le hu' (by decide:8 ≤ 10)))
    push Not at hh
    by_cases hz : 0 ≤ x-v
    · exact Or.inr (by linarith only [hh hz,hh'])
    exact Or.inl ((sub_le_self _ hd).trans (le_of_not_ge hz))
  rw [(hr.outside ha he).1,(hr.outside ha he).2.2,(hr.outside hb he').1,band,if_neg hh]
  simp

def localLimit (K L:ℝ) : ℝ := K + K*(4*K) + K*3*L + K

lemma localLimit_nn {L:ℝ} (hK:0 ≤ K) (hL:0 ≤ L) : 0 ≤ localLimit K L := by
  unfold localLimit
  positivity

lemma pulse_local {L j e b:ℝ} (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ha:A ∈ Set.Icc (0:ℝ) 1) (hl:|l| ≤ K) (hj:|j| ≤ K)
    (hb:|b| ≤ K) (hL:0 ≤ L) (he:|e| ≤ L*u^8) (Q x v:ℝ) :
    |j*pulse (u^8) r A (x-v) + l*(pulseA (u^8) r A (x-v)*b) +
      l*pulseX (u^8) r A (x-v)*e + Q*(l*pulse (u^8) r A (x-v))| ≤
      localLimit K L/u^7*band x (3*u^8) v + K*u^21*Q^4 := by
  have hk := (abs_nonneg _).trans hl
  have hq : 0 ≤ K*u^21*Q^4 := by positivity
  by_cases hh : 0 ≤ x-v ∧ x-v ≤ 3*u^8
  · rw [band,if_pos hh,mul_one]
    have h₁ := mul_le_of_le_one_right (abs_nonneg j) (pulse_small ha (u^8) r (x-v))
    have h₂ := mul_le_mul hl (mul_le_mul (pulseA_small ha (u^8) r (x-v)) hb (abs_nonneg _)
      (by norm_num:(0:ℝ) ≤ 4)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hk
    have h₃ := mul_le_mul (mul_le_mul hl (hr.pulseX_small ha (x-v)) (abs_nonneg _) hk)
      he (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul (point_cap hu Q)
      ((mul_le_of_le_one_right (abs_nonneg l) (pulse_small ha (u^8) r (x-v))).trans hl)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    simp only [abs_mul]
    refine (add_le_add (add_le_add (add_le_add (h₁.trans hj) h₂) h₃) h₄).trans ?_
    have ht := mul_le_of_le_one_right (show 0 ≤ K + K*(4*K)+K*3*L by positivity)
      (pow_le_one₀ hu.le hu' (n := 7))
    unfold localLimit
    field_simp
    linarith only [ht]
  have hv : x-v ≤ 0 ∨ 2*u^8 ≤ x-v := by
    push Not at hh
    by_cases hz : 0 ≤ x-v
    · exact Or.inr (by linarith only [hh hz,hr.hp])
    exact Or.inl (le_of_not_ge hz)
  obtain ⟨hp,hp',hp''⟩ := hr.outside ha hv
  simpa only [hp,hp',hp'',band,if_neg hh,mul_zero,zero_mul,zero_add,abs_zero] using hq

variable {ι α:Type} [DecidableEq ι] [Fintype α] {X:α → ℝ≥0}
  {Z:ι → Chip α} {S T D:Finset ι} {M a b c t:ℝ} {F G:Finset ι → ℝ → ℝ}

def signal (X:α → ℝ≥0) (Z:ι → Chip α) (F G:Finset ι → ℝ → ℝ)
    (u r x:ℝ) (S:Finset ι) (t:ℝ) : ℝ :=
  F S t * pulse (u^8) r (G S t) (x-deckV X (pile Z S) t)

def wave (X:α → ℝ≥0) (Z:ι → Chip α) (G:Finset ι → ℝ → ℝ)
    (u r x:ℝ) (S:Finset ι) (t:ℝ) : ℝ :=
  pulseX (u^8) r (G S t) (x-deckV X (pile Z S) t)

omit [DecidableEq ι] in
lemma signal_der (h:Panel X Z D M) (hf:DifferentiableAt ℝ (F S) t)
    (hg:DifferentiableAt ℝ (G S) t) (ht:0 < t) (u r x:ℝ) :
    HasDerivAt (signal X Z F G u r x S)
      (deriv (F S) t * pulse (u^8) r (G S t) (x-deckV X (pile Z S) t) +
        F S t * (pulseA (u^8) r (G S t) (x-deckV X (pile Z S) t) * deriv (G S) t +
          wave X Z G u r x S t * -deriv (deckV X (pile Z S)) t)) t :=
  hf.hasDerivAt.fun_mul (pulse_der (u^8) r hg.hasDerivAt (((h.valid S).has_deriv X ht).const_sub x))

def lightSet (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι) (u:ℝ) :=
  light (fun i => weight X (Z i)) D u

lemma Panel.jump_signal (h:Panel X Z D M) (hS:S ⊆ D)
    (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ht:0 < t) (hf:FieldAt (fun j => weight X (Z j)) D F t K)
    (hg:FieldAt (fun j => weight X (Z j)) D G t K)
    (hg':∀ S ⊆ D, G S t ∈ Set.Icc (0:ℝ) 1) (x:ℝ) :
    let T := lightSet X Z D u
    let V := signal X Z F G u r x
    |(∑ j ∈ T \ S, (V (insert j S) t - V S t)) +
       F S t * wave X Z G u r x S t * wind X Z T S t| ≤
      jumpLimit K/u^7*M*band x (3*u^8) (deckV X (pile Z S) t) := by
  let T := lightSet X Z D u
  let V := signal X Z F G u r x
  have he : ∀ j ∈ T \ S, |V (insert j S) t - V S t +
      F S t * wave X Z G u r x S t * gain X (Z j) (pile Z S) t| ≤
      jumpLimit K/u^7*weight X (Z j)*band x (3*u^8) (deckV X (pile Z S) t) := by
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hj
    have hs' := Finset.insert_subset hd hS
    have hw := gain_bound h.grid (h.valid S) (h.legal j) ht.le
    have hh := pulse_jump hu hu' hr (hg' S hS) (hg' _ hs') (hf.value S hS)
      (hf.site S hS j (Finset.mem_sdiff.mpr ⟨hd,hj'⟩))
      (hg.site S hS j (Finset.mem_sdiff.mpr ⟨hd,hj'⟩)) hw.1 hw.2 hs x
      (deckV X (pile Z S) t)
    rw [show deckV X (pile Z S) t + gain X (Z j) (pile Z S) t =
      deckV X (pile Z (insert j S)) t by rw [pile_insert _ hj',gain,add_sub_cancel]] at hh
    exact hh
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum] at hs
  have hm := (h.sub (S := T \ S) (Finset.sdiff_subset.trans (light_sub _ _ _))).cap
  exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (div_nonneg (jumpLimit_nn hf.nn) (by positivity))) (band_nn _ _ _))

def signalLimit (M a K:ℝ) : ℝ :=
  localLimit K (accel M a) + (1/a)*jumpLimit K*M

lemma signalLimit_nn (hm:0 ≤ M) (ha:0 < a) (hk:0 ≤ K) :
    0 ≤ signalLimit M a K :=
  add_nonneg (localLimit_nn hk (accel_pos hm ha).le)
    (mul_nonneg (mul_nonneg (by positivity) (jumpLimit_nn hk)) hm)

def gen (D T:Finset ι) (V:Finset ι → ℝ → ℝ) (c:ℝ)
    (S:Finset ι) (t:ℝ) : ℝ :=
  deriv (V S) t + (score (D \ T) c t S * V S t +
    (1/(c-t))*(∑ j ∈ T \ S, (V (insert j S) t - V S t)))

lemma Panel.signal_error (h:Panel X Z D M) (hS:S ⊆ D)
    (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ha:0 < a) (ht:a ≤ t) (ht':a ≤ c-t) (hc:c ≤ 1)
    (hf:FieldAt (fun j => weight X (Z j)) D F t K)
    (hg:FieldAt (fun j => weight X (Z j)) D G t K)
    (hg':∀ S ⊆ D, G S t ∈ Set.Icc (0:ℝ) 1) (x:ℝ) :
    let T := lightSet X Z D u
    let V := signal X Z F G u r x
    |F S t * velocity X Z T c (u^8) S t * wave X Z G u r x S t + gen D T V c S t| ≤
      signalLimit M a K/u^7*band x (3*u^8) (deckV X (pile Z S) t) +
        K*u^21*score (D \ T) c t S^4 := by
  let T := lightSet X Z D u
  let V := signal X Z F G u r x
  let W := wave X Z G u r x S t
  let v := deckV X (pile Z S) t
  let q := score (D \ T) c t S
  let J := (∑ j ∈ T \ S, (V (insert j S) t - V S t)) + F S t * W * wind X Z T S t
  let f := deriv (F S) t * pulse (u^8) r (G S t) (x-v) +
    F S t * (pulseA (u^8) r (G S t) (x-v) * deriv (G S) t) +
    F S t * W * (rise X (pile Z S) (u^8) t - deriv (deckV X (pile Z S)) t) +
    q * (F S t * pulse (u^8) r (G S t) (x-v))
  have ht0 := ha.trans_le ht
  have ht1 := ha.trans_le ht'
  have he := (h.sub hS).room.rise_err ha ht ((sub_pos.mp ht1).le.trans hc) hr.hp
  have hh : |f| ≤ localLimit K (accel M a)/u^7 * band x (3*u^8) v + K*u^21*q^4 :=
    pulse_local hu hu' hr (hg' S hS) (hf.value _ hS) (hf.rate _ hS) (hg.rate _ hS)
      (accel_pos h.nn ha).le he.1 q x v
  have hj : |J| ≤ jumpLimit K/u^7*M*band x (3*u^8) v :=
    h.jump_signal hS hu hu' hr ht0 hf hg hg' x
  have halg : F S t*velocity X Z T c (u^8) S t*W + gen D T V c S t =
      f + 1/(c-t)*J := by
    unfold gen V
    rw [(signal_der h (hf.diff S hS) (hg.diff S hS) ht0 _ _ _).deriv]
    unfold velocity f q J V W v signal
    ring
  dsimp only
  rw [halg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity:0 < 1/(c-t))]
  refine (add_le_add hh (mul_le_mul (one_div_le_one_div_of_le ha ht') hj
    (abs_nonneg _) (by positivity))).trans_eq ?_
  change _ = signalLimit M a K/u^7*band x (3*u^8) v + K*u^21*q^4
  unfold signalLimit
  ring

end Pulse

section Density

variable {ι α:Type} [DecidableEq ι] [Fintype α] {X:α → ℝ≥0}
  {Z:ι → Chip α} {S T D:Finset ι} {M a b c t u r K L:ℝ} {F G:Finset ι → ℝ → ℝ}

lemma Panel.signal_avg (h:Panel X Z D M)
    (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ha:0 < a) (ht:a ≤ t) (ht':a ≤ c-t) (hc:c ≤ 1)
    (hf:FieldAt (fun j => weight X (Z j)) D F t K)
    (hg:FieldAt (fun j => weight X (Z j)) D G t K)
    (hg':∀ S ⊆ D, G S t ∈ Set.Icc (0:ℝ) 1) (x:ℝ) :
    let T := lightSet X Z D u
    let V := signal X Z F G u r x
    ∃ d, HasDerivAt (fun y => avg D (y/c) (fun S => V S y)) d t ∧
      |avg D (t/c) (fun S => F S t * velocity X Z T c (u^8) S t *
        wave X Z G u r x S t) + d| ≤
        signalLimit M a K/u^7*passing X Z D c x (3*u^8) t +
          K*(4*M^2*(1/a)^4*u) := by
  let T := lightSet X Z D u
  let V := signal X Z F G u r x
  have ht0 := ha.trans_le ht
  have ht1 := sub_pos.mp (ha.trans_le ht')
  have hd : ∀ S ⊆ D, HasDerivAt (V S) (deriv (V S) t) t := fun S hS =>
    (signal_der h (hf.diff S hS) (hg.diff S hS) ht0 u r x).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun y => avg D (y/c) (fun S => V S y))
      (avg D (t/c) (fun S => gen D T V c S t)) t :=
    avg_drift_split (light_sub _ _ _) ht0 ht1 hd
  refine ⟨_,he,?_⟩
  have hh := avg_abs_le (prob_scale (ht0.trans ht1) ht0.le ht1.le) (B := D)
    (fun S hS => h.signal_error hS hu hu' hr ha ht ht' hc hf hg hg' x)
  rw [avg_add,avg_add,avg_mul,avg_mul, mul_assoc K] at hh
  exact hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (score_bound h.weight_nn h.cap hu ha ht ht') hf.nn) _)

def noise (M a K:ℝ) : ℝ :=
  signalLimit M a K * spanLimit M a * 3 + K*(4*M^2*(1/a)^4)

lemma noise_nn (hm:0 ≤ M) (ha:0 < a) (hk:0 ≤ K) : 0 ≤ noise M a K := by
  have := signalLimit_nn hm ha hk
  have := spanLimit_pos hm ha
  unfold noise; positivity

lemma Panel.signal_tally (h:Panel X Z D M)
    (hu:0 < u) (hu':u ≤ 1) (hr:Adjacent (u^8) r)
    (ha:0 < a) (hab:a ≤ b) (hb:a ≤ c-b) (hc:c ≤ 1)
    (hk:0 ≤ K)
    (hf:∀ t, a < t → t < b → FieldAt (fun j => weight X (Z j)) D F t K)
    (hg:∀ t, a < t → t < b → FieldAt (fun j => weight X (Z j)) D G t K)
    (hg':∀ t, a < t → t < b → ∀ S ⊆ D, G S t ∈ Set.Icc (0:ℝ) 1)
    (hfc:∀ S ⊆ D, ContinuousOn (F S) (Set.Icc a b))
    (hgc:∀ S ⊆ D, ContinuousOn (G S) (Set.Icc a b))
    (h₀:∀ S ⊆ D, F S a = 0) (h₁:∀ S ⊆ D, F S b = 0) (x:ℝ) :
    let T := lightSet X Z D u
    Tally a b (fun t => avg D (t/c) (fun S =>
      F S t * velocity X Z T c (u^8) S t * wave X Z G u r x S t)) (noise M a K*u) := by
  let V := signal X Z F G u r x
  have hn := signalLimit_nn h.nn ha hk
  have he := ((h.band_bill ha hab (by linarith) hc x
    (by positivity:0 < 3*u^8)).scale (show 0 ≤ signalLimit M a K/u^7 by positivity)).add
      (Bill.const a b (K*(4*M^2*(1/a)^4*u)))
  have ht : signalLimit M a K/u^7 * (spanLimit M a * (3*u^8)) +
      K*(4*M^2*(1/a)^4*u)*(b-a) ≤ noise M a K*u := by
    refine (add_le_add_right (mul_le_of_le_one_right
      (by positivity:0 ≤ K*(4*M^2*(1/a)^4*u)) (by linarith:b-a ≤ 1)) _).trans_eq ?_
    unfold noise
    field_simp
  have hw : ContinuousOn (fun t => avg D (t/c) (fun S => V S t)) (Set.Icc a b) := by
    refine avg_contOn (F := V) (fun S hS => ?_) _
    have hf' := hfc S hS
    have hg'' := hgc S hS
    have hv := (h.valid S).cont X
    unfold V signal pulse area
    fun_prop
  have hz (y:ℝ) (hy:∀ S ⊆ D, F S y = 0) : avg D (y/c) (fun S => V S y) = 0 := by
    refine (avg_congr (g := fun _ => 0) _ fun S hS => ?_).trans (avg_const _ _ _)
    simp only [V,signal,hy S hS,zero_mul]
  exact (he.mono (by intro t _ _; exact le_rfl) ht).cancellation hw
    ((hz a h₀).trans (hz b h₁).symm)
    (fun t ht ht' => h.signal_avg hu hu' hr ha ht.le (by linarith) hc
      (hf t ht ht') (hg t ht ht') (hg' t ht ht') x)

lemma Panel.velocity_cont (h:Panel X Z D M) (T:Finset ι) (S:Finset ι) (u:ℝ)
    (hb:b < c) : ContinuousOn (velocity X Z T c u S) (Set.Icc a b) := by
  have hv := (h.valid S).cont X
  have hw : Continuous (wind X Z T S) := continuous_finsetSum _ fun j _ =>
    gain_cont X (h.valid S) (h.legal j)
  exact ((show Continuous (rise X (pile Z S) u) by unfold rise; fun_prop).continuousOn).add
    (hw.continuousOn.mul ((continuousOn_const.sub continuousOn_id).inv₀ (fun t ht =>
      (sub_pos.mpr (ht.2.trans_lt hb)).ne')))

structure Window (a b c:ℝ) : Prop where
  pos : 0 < a
  order : a ≤ b
  margin : a ≤ c-b
  cap : c ≤ 1/4

lemma Window.stop (h:Window a b c) : b < c := sub_pos.mp (h.pos.trans_le h.margin)

lemma Window.cpos (h:Window a b c) : 0 < c := (h.pos.trans_le h.order).trans h.stop

lemma Window.cle (h:Window a b c) : c ≤ 1 := h.cap.trans (by norm_num)

structure TestPair (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι) (a b K:ℝ)
    (F G:Finset ι → ℝ → ℝ) : Prop where
  nn : 0 ≤ K
  f : ∀ t, a < t → t < b → FieldAt (fun j => weight X (Z j)) D F t K
  g : ∀ t, a < t → t < b → FieldAt (fun j => weight X (Z j)) D G t K
  range : ∀ t, a < t → t < b → ∀ S ⊆ D, G S t ∈ Set.Icc (0:ℝ) 1
  fc : ∀ S ⊆ D, ContinuousOn (F S) (Set.Icc a b)
  gc : ∀ S ⊆ D, ContinuousOn (G S) (Set.Icc a b)
  left : ∀ S ⊆ D, F S a = 0
  right : ∀ S ⊆ D, F S b = 0

def smoothed (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι) (c:ℝ)
    (F G:Finset ι → ℝ → ℝ) (x r t:ℝ) : ℝ :=
  avg D (t/c) (fun S => F S t * spike r (G S t) (x-deckV X (pile Z S) t))

def ripple (M a K:ℝ) : ℝ :=
  noise M a (max (2*K*paceLimit M a) K)

lemma ripple_nn (hm:0 ≤ M) (ha:0 < a) (hk:0 ≤ K) : 0 ≤ ripple M a K :=
  noise_nn hm ha (hk.trans (le_max_right _ _))

/-- The averaged cancellation estimate, uniform in the number of labels,
the value of the atom, and both test functions. -/
lemma TestPair.cancel (h:Panel X Z D M) (hw:Window a b c) (hp:TestPair X Z D a b K F G)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:Adjacent (u^8) r) (x:ℝ) :
    Tally a b (fun t => smoothed X Z D c F G x (u^8) t - smoothed X Z D c F G x r t)
      (ripple M a K*u) := by
  let T := lightSet X Z D u
  let V := velocity X Z T c (u^8)
  let H := fun S t => F S t * (V S t)⁻¹
  let L := max (2*K*paceLimit M a) K
  have hV : ∀ S ⊆ D, ∀ t ∈ Set.Icc a b, 0 < V S t := fun S hS t ht =>
    (floorRate_pos h.nn hw.pos).trans_le ((h.sub hS).velocity_floor T hr.hp hw.pos ht.1
      (ht.2.trans hw.stop.le) hw.cle)
  have he : Tally a b (fun t => avg D (t/c) (fun S =>
      H S t * V S t * wave X Z G u r x S t)) (noise M a L*u) := by
    refine h.signal_tally hu hu' hr hw.pos hw.order hw.margin hw.cle
      (hp.nn.trans (le_max_right _ _)) ?_ ?_ hp.range ?_ hp.gc ?_ ?_ x
    · intro t ht ht'
      have hvel := h.pace_field (T := T) (light_sub _ _ _) hw.pos ht.le
        (hw.margin.trans (sub_le_sub_left ht'.le c)) hr.hp
        (by linarith only [hw.cap,hu''] : c+u^8 ≤ 1)
      exact ((hp.f t ht ht').mul hvel).raise h.weight_nn (le_max_left _ _)
    · exact fun t ht ht' => (hp.g t ht ht').raise h.weight_nn (le_max_right _ _)
    · exact fun S hS => (hp.fc S hS).mul ((h.velocity_cont T S (u^8) hw.stop).inv₀
        (fun t ht => (hV S hS t ht).ne'))
    · intro S hS; simp [H,hp.left S hS]
    · intro S hS; simp [H,hp.right S hS]
  refine he.eq ?_
  intro t ht ht'
  rw [smoothed,smoothed,← avg_sub]
  refine avg_congr _ fun S hS => ?_
  rw [show H S t * V S t = F S t by
    unfold H
    rw [mul_assoc,inv_mul_cancel₀ (hV S hS t ⟨ht.le,ht'.le⟩).ne',
      mul_one],wave,pulseX,mul_sub]

end Density

section Oscillation

variable {a b k l r s u:ℝ} {f:ℝ → ℝ → ℝ}

lemma telescope_at (hk:0 ≤ k)
    (hh:∀ v, 0 < v → v ≤ 1 → v^8 ≤ 1/2 → ∀ w, Adjacent (v^8) w →
      Tally a b (fun t => f (v^8) t - f w t) (k*v))
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:0 < r) (hr':r ≤ u^8) :
    Tally a b (fun t => f (u^8) t - f r t) (16*k*u) := by
  let β := (15/16:ℝ)
  have he : 0 < β := by norm_num [β]
  have he' : β ≤ 1 := by norm_num [β]
  have he'' : 1 ≤ 2*β^8 := by norm_num [β]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hr (pow_pos hu 8))
    (show β^8 < 1 by norm_num [β])
  rw [lt_div_iff₀ (by positivity)] at hn
  induction n generalizing u with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (hn.not_ge hr').elim
  | succ n ih =>
    have hv := mul_pos he hu
    have hv' := (mul_le_of_le_one_left hu.le he').trans hu'
    have hw := pow_le_pow_left₀ hv.le (mul_le_of_le_one_left hu.le he') 8
    have hv'' : u^8 ≤ 2*(β*u)^8 := by
      rw [mul_pow,← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) he''
    rcases le_total r ((β*u)^8) with h|h
    · have h₁ := hh u hu hu' hu'' _ ⟨pow_pos hv _,hw,hv''⟩
      have h₂ := ih hv hv' (hw.trans hu'') h (by
        rw [mul_pow,← mul_assoc,← pow_succ]
        exact hn)
      exact (h₁.add h₂).eq (by intros; ring) (by unfold β; linarith)
    exact (hh u hu hu' hu'' r ⟨hr,hr',hv''.trans
      (mul_le_mul_of_nonneg_left h (by norm_num))⟩).eq (by intros; rfl)
        (by linarith only [mul_nonneg hk hu.le])

variable {ι α:Type} [DecidableEq ι] [Fintype α] {X:α → ℝ≥0}
  {Z:ι → Chip α} {S T D:Finset ι} {M c t K L:ℝ} {F G H:Finset ι → ℝ → ℝ}

lemma TestPair.scales (h:Panel X Z D M) (hw:Window a b c) (hp:TestPair X Z D a b K F G)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2)
    (hr:0 < r) (hr':r ≤ u^8) (hs:0 < s) (hs':s ≤ u^8) (x:ℝ) :
    Tally a b (fun t => smoothed X Z D c F G x r t - smoothed X Z D c F G x s t)
      (32*ripple M a K*u) := by
  have he := fun v hv hv' hv'' w hw' => TestPair.cancel h hw hp (u := v) (r := w)
    hv hv' hv'' hw' x
  have hk := ripple_nn h.nn hw.pos hp.nn
  have h₁ := telescope_at (f := smoothed X Z D c F G x) hk he hu hu' hu'' hr hr'
  have h₂ := telescope_at (f := smoothed X Z D c F G x) hk he hu hu' hu'' hs hs'
  exact (h₂.sub h₁).eq (by intros; ring) (le_of_eq (by ring))

lemma spike_change (hr:0 < r) {A B v x:ℝ}
    (ha:A ∈ Set.Icc (0:ℝ) 1) (hb:B ∈ Set.Icc (0:ℝ) 1) (he:|A-B| ≤ l) :
    |spike r A (x-v) - spike r B (x-v)| ≤ (4/r)*l*band x (2*r) v := by
  by_cases hh : 0 ≤ x-v ∧ x-v ≤ 2*r
  · rw [band,if_pos hh,mul_one]
    exact (spike_gap hr A B _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hz : x-v ≤ 0 ∨ 2*r ≤ x-v := by
    push Not at hh
    by_cases h : 0 ≤ x-v
    · exact Or.inr (hh h).le
    exact Or.inl (le_of_not_ge h)
  rw [spike_outside hr ha hz,spike_outside hr hb hz,band,if_neg hh]
  simp

lemma TestPair.shape (h:Panel X Z D M) (hw:Window a b c)
    (hp:TestPair X Z D a b K F G) (hp':TestPair X Z D a b K F H)
    (hl:0 ≤ l) (he:∀ t, a < t → t < b → ∀ S ⊆ D, |G S t - H S t| ≤ l)
    (hr:0 < r) (x:ℝ) :
    Tally a b (fun t => smoothed X Z D c F G x r t - smoothed X Z D c F H x r t)
      (8*K*spanLimit M a*l) := by
  have hk := hp.nn
  refine ((h.band_bill hw.pos hw.order hw.stop.le hw.cle x
    (by positivity:0 < 2*r)).scale (show 0 ≤ K*((4/r)*l) by positivity)).absolute ?_ ?_
  · intro t ht ht'
    have ht0 := hw.pos.trans ht
    have ht1 := ht'.trans hw.stop
    rw [smoothed,smoothed,← avg_sub,passing,← avg_mul]
    refine avg_abs_le (prob_scale hw.cpos ht0.le ht1.le) fun S hS => ?_
    rw [← mul_sub,abs_mul,mul_assoc K]
    exact mul_le_mul ((hp.f t ht ht').value _ hS)
      (spike_change hr (hp.range _ ht ht' S hS) (hp'.range _ ht ht' S hS) (he t ht ht' S hS))
      (abs_nonneg _) hk
  exact le_of_eq (by field_simp; ring)

end Oscillation

section Shape

variable {f:ℝ → ℝ} {a b d v w θ:ℝ}

lemma UnitSlope.scaled_compare (hf:UnitSlope f) (hc:ConvexOn ℝ Set.univ f)
    (ht:0 ≤ θ) (ht':θ ≤ 1) (v a b:ℝ) :
    f a - f v - θ*(f b-f v) ≤ max (a-v-θ*(b-v)) 0 := by
  let y := θ*b + (1-θ)*v
  have he : f y ≤ θ*f b + (1-θ)*f v :=
    hc.2 (Set.mem_univ _) (Set.mem_univ _) ht (sub_nonneg.mpr ht') (by ring)
  rcases le_total a y with ha|ha
  · exact le_trans (by linarith only [hf.mono ha,he] : _ ≤ (0:ℝ)) (le_max_right _ _)
  have hh := hf.lip ha
  unfold y at hh he
  exact le_trans (by linarith only [he,hh] : _ ≤ a-v-θ*(b-v)) (le_max_left _ _)

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y:Chip α}
  {R:Deck α} {M t c e r s:ℝ} {B:Finset ι} {Z:ι → Chip α}

lemma Legal.shrink (h:Legal x) (hθ:0 ≤ θ) (hθ':θ ≤ 1) : Legal (θ • x) := by
  refine ⟨smul_nonneg hθ h.1,?_⟩
  rw [total_smul]
  exact mul_le_one₀ hθ' (total_nn h.1) h.2

lemma Panel.gain_compare [DecidableEq ι] (h:Panel X Z B M) (hx:Legal x)
    (hy:Legal y) (hθ:0 ≤ θ) (hθ':θ ≤ 1) (he:0 ≤ e)
    (hf:∀ v, 0 ≤ v → bonus X x v - θ*bonus X y v ≤ e)
    (hc:0 < c) : gain X x (pile Z B) c - θ*gain X y (pile Z B) c ≤ e := by
  let H := fun S t => gain X x (pile Z S) t - θ*gain X y (pile Z S) t
  let G := fun S t => t * H S t
  have hd : ∀ S ⊆ B, Continuous (G S) := fun S _ =>
    continuous_id.mul ((gain_cont X (h.valid S) hx).sub
      (continuous_const.mul (gain_cont X (h.valid S) hy)))
  have hb : ∀ t, 0 < t → t < c → ∀ S ⊆ B,
      0 ≤ e ∧ DifferentiableAt ℝ (G S) t ∧
        t*deriv (G S) t + S.card*G S t ≤ (∑ j ∈ S, max (G (S.erase j) t) 0) + t*e := by
    intro t ht _ S _
    have hl := (gain_der X (h.valid S) hx ht).differentiableAt.hasDerivAt
    have hr := (gain_der X (h.valid S) hy ht).differentiableAt.hasDerivAt
    have hh := (hasDerivAt_id' t).fun_mul (hl.fun_sub (hr.const_mul θ))
    refine ⟨he,hh.differentiableAt,?_⟩
    have he' := fun j => (act_slope X (h.legal j)).scaled_compare
      (act_convex X (h.legal j).1) hθ hθ'
        (deckV X (pile Z (S.erase j)) t)
        (deckV X (x ::ₘ pile Z (S.erase j)) t)
        (deckV X (y ::ₘ pile Z (S.erase j)) t)
    have hu := Finset.sum_le_sum (s := S) fun j _ =>
      mul_le_mul_of_nonneg_left (he' j) ht.le
    simp only [mul_max_of_nonneg _ _ ht.le,mul_zero] at hu
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum] at hu
    unfold G H
    rw [hh.deriv]
    have hev := hf _ (ht.le.trans ((h.valid S).lower X ht.le))
    have hj := h.gain_ode S ht hx
    have hj' := h.gain_ode S ht hy
    simp only [gain] at hj hj' ⊢
    linarith only [hu,mul_le_mul_of_nonneg_left hev ht.le,
      congrArg (fun z => t*z) hj,congrArg (fun z => t*θ*z) hj']
  have hh := avg_barrier hc hd (by simp [G]) (G := fun _ _ => e) hb
    (g := fun z => z*e) (by fun_prop)
    (fun z _ _ => ⟨_,(hasDerivAt_id' z).mul_const _,by simp⟩)
  rw [zero_mul,sub_zero] at hh
  exact le_of_mul_le_mul_left hh hc

lemma Room.gain_compare (h:Room X R M) (hx:Legal x)
    (hy:Legal y) (hθ:0 ≤ θ) (hθ':θ ≤ 1) (he:0 ≤ e)
    (hf:∀ v, 0 ≤ v → bonus X x v - θ*bonus X y v ≤ e)
    (hc:0 < c) : gain X x R c - θ*gain X y R c ≤ e := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  have hh : Panel X Z Finset.univ M := by
    refine ⟨h.grid,fun j => Valid.of_pile (by rw [hZ]; exact h.valid) (Finset.mem_univ j),?_⟩
    rw [← pile_sum Z _ (weight X),← weight_deck,hZ]
    exact h.cap
  rw [← hZ]
  exact hh.gain_compare hx hy hθ hθ' he hf hc

lemma Room.gain_scale (h:Room X R M) (hx:Legal x) (hθ:0 ≤ θ)
    (hθ':θ ≤ 1) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) :
    0 ≤ θ*gain X x R t - gain X (θ • x) R t ∧
    θ*gain X x R t - gain X (θ • x) R t ≤ bulk M a*θ*(weight X x)^2 := by
  have he (u:ℝ) (hu:0 ≤ u) (hu':u ≤ 1) :=
    h.gain_compare (hx.shrink hu hu') hx hu hu' le_rfl
      (fun v _ => by rw [bonus_smul,sub_self]) (ha.trans_le ht)
  have hlo := he θ hθ hθ'
  have hu := sub_nonneg.mpr hθ'
  have hu' := sub_le_self 1 hθ
  have hh := he (1-θ) hu hu'
  have hf : θ • x + (1-θ) • x = x := by rw [← add_smul,add_sub_cancel,one_smul]
  have hw := h.gap_le ha ht ht' (p := false) (x := θ • x) (y := (1-θ) • x)
    ⟨hx.shrink hθ hθ',hx.shrink hu hu',fun _ => by rw [hf]; exact hx⟩
  have hw' := (le_abs_self _).trans hw
  rw [gap,branch,if_neg (by decide:¬ false = true),hf,weight_smul,weight_smul] at hw'
  have hl := bulk_pos h.nn ha
  have ht'' := mul_nonneg (mul_nonneg hl.le (sq_nonneg θ)) (sq_nonneg (weight X x))
  unfold gain at hh hlo ⊢
  constructor <;> linarith only [hlo,hh,hw',ht'']

/-- Distance at the level of normalized excess functions. -/
def Near (X:α → ℝ≥0) (x:Chip α) (r:ℝ) (y:Chip α) (s e:ℝ) : Prop :=
  ∀ v, 0 ≤ v → |bonus X x v/r - bonus X y v/s| ≤ e

lemma Near.symm (h:Near X x r y s e) : Near X y s x r e :=
  fun v hv => (abs_sub_comm _ _).trans_le (h v hv)

lemma Near.nn (h:Near X x r y s e) : 0 ≤ e := (abs_nonneg _).trans (h 0 le_rfl)

lemma Near.refl (X:α → ℝ≥0) (x:Chip α) (r:ℝ) : Near X x r x r 0 := by
  intro v _
  rw [sub_self,abs_zero]

lemma Near.swap {z:Chip α} {u k:ℝ} (h:Near X x r y s e) (g:Near X y s z u k) :
    Near X x r z u (e+k) :=
  fun v hv => (abs_sub_le _ _ _).trans (add_le_add (h v hv) (g v hv))

lemma Room.gain_near_le (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) (hy:Legal y) (hr:0 < r) (hs:0 < s) (hw:weight X x ≤ r)
    (hg:Near X x r y s e) :
    gain X x R t/r - gain X y R t/s ≤ e + bulk M a*r := by
  let θ := s/r
  have he := mul_nonneg (bulk_pos h.nn ha).le hr.le
  have ht0 := ha.trans_le ht
  rcases le_total r s with hh|hh
  · have hb := h.gain_compare hx hy (div_nonneg hr.le hs.le) ((div_le_one hs).mpr hh)
      (mul_nonneg hg.nn hr.le) (fun v hv => by
        have hn := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg v hv)) hr.le
        convert hn using 1 <;> try rfl
        field_simp) ht0
    exact le_add_of_le_of_nonneg (by
      apply le_of_mul_le_mul_right _ hr
      convert hb using 1 <;> try rfl
      field_simp) he
  have hθ : 0 ≤ θ := div_nonneg hs.le hr.le
  have hθ' : θ ≤ 1 := (div_le_one hr).mpr hh
  have hb := h.gain_compare (hx.shrink hθ hθ') hy zero_le_one le_rfl
    (mul_nonneg hg.nn hs.le) (fun v hv => by
      have hn := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg v hv)) hs.le
      rw [bonus_smul, one_mul]
      unfold θ
      convert hn using 1 <;> try rfl
      field_simp) ht0
  have hz := (h.gain_scale hx hθ hθ' ha ht ht').2
  have hh' := hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_nn X hx.1) hw 2)
    (mul_nonneg (bulk_pos h.nn ha).le hθ))
  apply le_of_mul_le_mul_right _ hs
  rw [sub_mul,div_mul_cancel₀ _ hs.ne',show gain X x R t/r*s = θ*gain X x R t by unfold θ; ring]
  have hi : bulk M a*θ*r^2 = bulk M a*r*s := by unfold θ; field_simp
  rw [hi] at hh'
  linarith only [hb,hh']

lemma Room.gain_near (h:Room X R M) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (hx:Legal x) (hy:Legal y) (hr:0 < r) (hs:0 < s) (hw:weight X x ≤ r)
    (hw':weight X y ≤ s) (hg:Near X x r y s e) (hd:r ≤ d) (hd':s ≤ d) :
    |gain X x R t/r - gain X y R t/s| ≤ e + bulk M a*d := by
  rw [abs_sub_le_iff]
  exact ⟨(h.gain_near_le ha ht ht' hx hy hr hs hw hg).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hd (bulk_pos h.nn ha).le) _),
    (h.gain_near_le ha ht ht' hy hx hs hr hw' hg.symm).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hd' (bulk_pos h.nn ha).le) _)⟩

end Shape

section Atoms

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M t a b c e r s u d η:ℝ} {D:Finset ι} {Z:ι → Chip α}

structure Sample (X:α → ℝ≥0) (x:Chip α) (r:ℝ) : Prop where
  legal : Legal x
  joint : Legal (x+x)
  pos : 0 < r
  size : weight X x ≤ r

lemma Sample.probes (h:Sample X x r) (p:Bool) : Probes x x p :=
  ⟨h.legal,h.legal,fun _ => h.joint⟩

lemma Sample.amp_range (hx:Sample X x r) (h:Panel X Z D M) (S:Finset ι) (ht:0 ≤ t) :
    amp X Z x r S t ∈ Set.Icc (0:ℝ) 1 :=
  h.amp_range hx.legal hx.pos hx.size S ht

lemma dualLimit_pos (hm:0 ≤ M) (ha:0 < a) (he:0 < η) :
    0 < dualLimit M a η := by unfold dualLimit; positivity

def testLimit (M a η:ℝ) : ℝ := max (4*dualLimit M a η) (ampLimit M a)

lemma testLimit_pos (hm:0 ≤ M) (ha:0 < a) (he:0 < η) :
    0 < testLimit M a η :=
  lt_of_lt_of_le (mul_pos (by norm_num) (dualLimit_pos hm ha he)) (le_max_left _ _)

variable [DecidableEq ι] {j:ι}

lemma field_right (r:ι → ℝ) (B:Finset ι) (hr:∀ i, 0 ≤ r i)
    (ht:t-a ∈ Set.Icc (0:ℝ) 1) :
    FieldAt r B (fun _ x => x-a) t 1 := by
  refine ⟨zero_le_one,fun _ _ => (abs_of_nonneg ht.1).trans_le ht.2,
    fun _ _ => by fun_prop, fun _ _ => ?_,fun _ _ i _ => ?_⟩
  · rw [((hasDerivAt_id' t).sub_const a).deriv]; norm_num
  simp [hr i]

def shield (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η:ℝ) (S:Finset ι) (t:ℝ) : ℝ :=
  dual D (gate X Z c η) c S t

def multiplier (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η a b:ℝ) (j:ι) (S:Finset ι) (t:ℝ) : ℝ :=
  (t-a)*(b-t)*shield X Z D c η (insert j S) t

lemma Panel.test (h:Panel X Z D M) (hw:Window a b c) (he:0 < η)
    (hx:Sample X x r) (hj:j ∈ D) :
    TestPair X Z (D.erase j) a b (testLimit M a η) (multiplier X Z D c η a b j)
      (amp X Z x r) := by
  have h₀ := hw.pos
  have h₁ := hw.stop
  have h₂ := hw.cle
  refine ⟨(testLimit_pos h.nn hw.pos he).le,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht ht'
    have hh := ((field_right _ (D.erase j) h.weight_nn
      (show t-a ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)).mul
      (field_left _ (D.erase j) h.weight_nn
      (show b-t ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩))).mul
      ((h.dual_field he hw.pos ht.le (hw.margin.trans (sub_le_sub_left ht'.le _)) hw.cle).shift hj)
    exact hh.raise h.weight_nn ((le_of_eq (by ring :
      2*(2*1*1)*dualLimit M a η = 4*dualLimit M a η)).trans (le_max_left _ _))
  · exact fun t ht ht' => ((h.sub (Finset.erase_subset j D)).amp_field hx.legal hx.pos
      hx.size hw.pos ht.le (ht'.le.trans (hw.stop.le.trans hw.cle))).raise h.weight_nn
        (le_max_right _ _)
  · exact fun t ht _ S _ => hx.amp_range h S (hw.pos.trans ht).le
  · intro S _
    have hc : Continuous (shield X Z D c η (insert j S)) := (h.gates c he).dual_cont _ _ _
    unfold multiplier
    fun_prop
  · intro S _
    exact ((gain_cont X (h.valid S) hx.legal).div_const r).continuousOn
  · intro S _; simp [multiplier]
  · intro S _; simp [multiplier]

def atomLimit (M a η e u:ℝ) : ℝ :=
  let K := testLimit M a η
  32*ripple M a K*u + 8*K*spanLimit M a*(e+bulk M a*u^8)

lemma atomLimit_nn (hm:0 ≤ M) (ha:0 < a) (he:0 < η) (he':0 ≤ e) (hu:0 < u) :
    0 ≤ atomLimit M a η e u := by
  have hk := testLimit_pos hm ha he
  have hr := ripple_nn hm ha hk.le
  have hs := spanLimit_pos hm ha
  have hb := bulk_pos hm ha
  unfold atomLimit; dsimp only
  positivity

def atomTerm (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η a b:ℝ) (j:ι) (x:Chip α) (r w t:ℝ) : ℝ :=
  smoothed X Z (D.erase j) c (multiplier X Z D c η a b j) (amp X Z x r) w r t

lemma Panel.atom_estimate (h:Panel X Z D M) (hw:Window a b c) (he:0 < η)
    (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:r ≤ u^8) (hs:s ≤ u^8)
    (hj:j ∈ D) (w:ℝ) :
    Tally a b (fun t => atomTerm X Z D c η a b j x r w t -
      atomTerm X Z D c η a b j y s w t) (atomLimit M a η e u) := by
  have ha := h.test hw he hx hj
  have hb := h.test hw he hy hj
  have hh := h.sub (Finset.erase_subset j D)
  have hc := ha.scales hh hw hu hu' hu'' hx.pos hr hy.pos hs w
  have hf := ha.shape hh hw hb
    (add_nonneg hg.nn (mul_nonneg (bulk_pos h.nn hw.pos).le (pow_nonneg hu.le 8)))
    (fun t ht ht' S hS => (hh.sub hS).room.gain_near hw.pos ht.le
      ((ht'.trans hw.stop).le.trans hw.cle) hx.legal hy.legal hx.pos hy.pos hx.size hy.size
      hg hr hs) hy.pos w
  refine (hc.add hf).eq ?_
  intro t _ _
  unfold atomTerm
  ring

def wake (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι) (c η:ℝ)
    (x:Chip α) (j:ι) (t:ℝ) : ℝ :=
  avg (D.erase j) (t/c) (fun S => shield X Z D c η (insert j S) t *
    turn X (Z j) (gain X x (pile Z S) t) (gain X x (pile Z S) t) (deckV X (pile Z S) t))

def storm (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι) (c η:ℝ)
    (x:Chip α) (t:ℝ) : ℝ := ∑ j ∈ D, wake X Z D c η x j t

omit [DecidableEq ι] in
lemma Sample.spike_eq (hx:Sample X x r) (h:Panel X Z D M)
    (ht:a ≤ t) (ha:0 < a) (S:Finset ι) (j:ι) (i:α) :
    (Z j).2 i * tent (gain X x (pile Z S) t) (gain X x (pile Z S) t)
      ((X i:ℝ)-deckV X (pile Z S) t) / r^2 =
    massAt X (Z j) a i * spike r (amp X Z x r S t) ((X i:ℝ)-deckV X (pile Z S) t) := by
  have he : gain X x (pile Z S) t = r * amp X Z x r S t := by
    rw [amp,mul_div_cancel₀ _ hx.pos.ne']
  have hr := hx.pos
  have hz := hx.amp_range h S (ha.le.trans ht)
  rw [he,tent_scale hr]
  by_cases hh : a ≤ (X i:ℝ)
  · rw [massAt,if_pos hh,spike]
    field_simp
  have ht' := ht.trans ((h.valid S).lower X (ha.le.trans ht))
  have hl := sub_nonpos.mpr ((le_of_not_ge hh).trans ht')
  rw [massAt,if_neg hh, tent_zero hz.1 hz.1 (div_nonpos_of_nonpos_of_nonneg hl hr.le)]
  simp

lemma Panel.wake_eq (h:Panel X Z D M) (hx:Sample X x r) (ht:a ≤ t) (ha:0 < a)
    (j:ι) (c η b:ℝ) :
    (t-a)*(b-t)*wake X Z D c η x j t/r^2 =
    ∑ i, massAt X (Z j) a i * atomTerm X Z D c η a b j x r (X i:ℝ) t := by
  simp only [atomTerm,smoothed,← avg_mul]
  let g := fun i S => massAt X (Z j) a i * (multiplier X Z D c η a b j S t *
    spike r (amp X Z x r S t) ((X i:ℝ)-deckV X (pile Z S) t))
  rw [wake,div_eq_inv_mul,← avg_mul,← avg_mul,← avg_sum (D.erase j) _ _ g]
  refine avg_congr _ fun S _ => ?_
  unfold turn
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g multiplier
  have hh := hx.spike_eq h ht ha S j i
  rw [div_eq_inv_mul] at hh
  linear_combination ((t-a)*(b-t)*shield X Z D c η (insert j S) t) * hh

lemma Panel.wake_estimate (h:Panel X Z D M) (hw:Window a b c) (he:0 < η)
    (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:r ≤ u^8) (hs:s ≤ u^8)
    (hj:j ∈ D) :
    Tally a b (fun t => (t-a)*(b-t)*wake X Z D c η x j t/r^2 -
      (t-a)*(b-t)*wake X Z D c η y j t/s^2)
      (weight X (Z j)/a*atomLimit M a η e u) := by
  have hh := Tally.sum Finset.univ
    (P := fun i t => massAt X (Z j) a i * (atomTerm X Z D c η a b j x r (X i:ℝ) t -
      atomTerm X Z D c η a b j y s (X i:ℝ) t))
    (C := fun i => massAt X (Z j) a i * atomLimit M a η e u) fun i _ =>
      (h.atom_estimate hw he hx hy hg hu hu' hu'' hr hs hj (X i:ℝ)).scale
        (massAt_nn X (h.legal j).1 a i)
  refine hh.eq ?_ ?_
  · intro t ht _
    rw [h.wake_eq hx ht.le hw.pos,h.wake_eq hy ht.le hw.pos,← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (massAt_sum X (h.legal j).1 hw.pos (hw.order.trans (hw.stop.le.trans hw.cle)))
    (atomLimit_nn h.nn hw.pos he hg.nn hu)

lemma Panel.storm_estimate (h:Panel X Z D M) (hw:Window a b c) (he:0 < η)
    (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:r ≤ u^8) (hs:s ≤ u^8) :
    Tally a b (fun t => (t-a)*(b-t)*storm X Z D c η x t/r^2 -
      (t-a)*(b-t)*storm X Z D c η y t/s^2)
      (M/a*atomLimit M a η e u) := by
  have hh := Tally.sum D (P := fun j t => (t-a)*(b-t)*wake X Z D c η x j t/r^2 -
      (t-a)*(b-t)*wake X Z D c η y j t/s^2)
    (C := fun j => weight X (Z j)/a*atomLimit M a η e u)
    fun _ hj => h.wake_estimate hw he hx hy hg hu hu' hu'' hr hs hj
  refine hh.eq ?_ ?_
  · intro t _ _
    simp only [storm, Finset.mul_sum,Finset.sum_div,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,← Finset.sum_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h.cap hw.pos.le)
    (atomLimit_nn h.nn hw.pos he hg.nn hu)

end Atoms

section Residue

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M t a b c e r s u d η v w:ℝ} {D:Finset ι} {Z:ι → Chip α}

lemma hinge_reduce (ha:0 ≤ a) (v b:ℝ) :
    max (b-v) 0 - max (b-(v+a)) 0 ∈ Set.Icc (0:ℝ) a := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_left (le_add_of_nonneg_right ha) _))
  rw [sub_le_iff_le_add']
  exact max_le (by linarith only [le_max_left (b-(v+a)) 0]) (add_nonneg (le_max_right _ _) ha)

def hingeRate (b v η:ℝ) : ℝ :=
  (max (b-v) 0 - max (b-(v+η)) 0)/η

lemma hinge_error_le {k:ℝ} (hk:k ∈ Set.Icc (0:ℝ) 1) (hab:a ≤ b) (v w:ℝ) :
    |max (w-(v+a)) 0 - max (w-(v+b)) 0 + k*(a-b)| ≤ b-a := by
  have he := hinge_reduce (sub_nonneg.mpr hab) (v+a) w
  rw [add_assoc,add_sub_cancel] at he
  rw [abs_le]
  have hl := mul_nonneg hk.1 (sub_nonneg.mpr hab)
  have hu := mul_le_of_le_one_left (sub_nonneg.mpr hab) hk.2
  constructor <;> linarith only [he.1,he.2,hl,hu]

lemma hinge_error (he:0 < η) (ha:a ∈ Set.Icc (0:ℝ) η) (hb:b ∈ Set.Icc (0:ℝ) η)
    (v w:ℝ) :
    |max (w-(v+a)) 0 - max (w-(v+b)) 0 + hingeRate w v η*(a-b)| ≤
      |a-b| * band w η v := by
  by_cases hh : 0 ≤ w-v ∧ w-v ≤ η
  · rw [band,if_pos hh,mul_one]
    have hn := hinge_reduce he.le v w
    have hk : hingeRate w v η ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hn.1 he.le,(div_le_one he).mpr hn.2⟩
    rcases le_total a b with h|h
    · rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hinge_error_le hk h v w
    rw [abs_of_nonneg (sub_nonneg.mpr h),← abs_neg,show
      -(max (w-(v+a)) 0 - max (w-(v+b)) 0 + hingeRate w v η*(a-b)) =
      max (w-(v+b)) 0 - max (w-(v+a)) 0 + hingeRate w v η*(b-a) by ring]
    exact hinge_error_le hk h v w
  rw [band,if_neg hh,mul_zero,hingeRate]
  push Not at hh
  by_cases h : 0 ≤ w-v
  · have hh' := hh h
    rw [max_eq_left (show 0 ≤ w-(v+a) by linarith only [hh',ha.2]),
      max_eq_left (show 0 ≤ w-(v+b) by linarith only [hh',hb.2]),
      max_eq_left h,max_eq_left (show 0 ≤ w-(v+η) by linarith only [hh']),
      show w-v-(w-(v+η)) = η by ring,div_self he.ne',abs_nonpos_iff]
    ring
  simp only [max_eq_right (show w-(v+a) ≤ 0 by linarith only [h,ha.1]),
    max_eq_right (show w-(v+b) ≤ 0 by linarith only [h,hb.1]),max_eq_right (le_of_not_ge h),
    max_eq_right (show w-(v+η) ≤ 0 by linarith only [h,he])]
  simp

lemma slide_sum (X:α → ℝ≥0) (z:Chip α) (η v:ℝ) :
    slide X z η v = ∑ i, z.2 i * hingeRate (X i:ℝ) v η := by
  simp only [slide,bonus,hingeRate,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.sum_div,← mul_div_assoc,mul_sub]

lemma local_bonus_diff (X:α → ℝ≥0) (hz:0 ≤ z)
    (he:0 < η) (ha:a ∈ Set.Icc (0:ℝ) η) (hb:b ∈ Set.Icc (0:ℝ) η) (v:ℝ) :
    |bonus X z (v+a) - bonus X z (v+b) + slide X z η v*(a-b)| ≤
      |a-b| * cloud X z η v := by
  rw [bonus,bonus,add_sub_add_left_eq_sub,slide_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,cloud,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,mul_assoc,← mul_add,abs_mul,abs_of_nonneg (hz.2 i),mul_left_comm |a-b|]
  exact mul_le_mul_of_nonneg_left (hinge_error he ha hb v _) (hz.2 i)

lemma coarse_bonus_diff (hX:∀ i, X i ≤ 1) (hz:Legal z) (ht:0 < t)
    (ha:t ≤ a) (hb:t ≤ b) :
    |bonus X z a - bonus X z b| ≤ weight X z / fourth t * |a-b| := by
  have he {v w:ℝ} (hv:t ≤ v) (hw:v ≤ w) :
      |bonus X z v - bonus X z w| ≤ weight X z / fourth t * |v-w| := by
    have hh := sub_nonneg.mpr (bonus_anti X hz.1 hw)
    have hl := (act_mark hX hz).tail (ht.le.trans hv) hw
    simp only [actOf,add_sub_cancel_left] at hl
    rw [abs_of_nonneg hh,abs_sub_comm v,abs_of_nonneg (sub_nonneg.mpr hw),
      div_mul_eq_mul_div,le_div_iff₀ (fourth_pos ht),mul_comm]
    exact (mul_le_mul_of_nonneg_right (fourth_mono hv) hh).trans hl
  rcases le_total a b with h|h
  · exact he ha h
  rw [abs_sub_comm,abs_sub_comm a]
  exact he hb h

lemma coarse_slide (hX:∀ i, X i ≤ 1) (hz:Legal z) (ht:0 < t)
    (hv:t ≤ v) (he:0 < η) : |slide X z η v| ≤ weight X z / fourth t := by
  have hh := coarse_bonus_diff hX hz ht hv (hv.trans (le_add_of_nonneg_right he.le))
  rw [abs_sub_comm v (v+η),add_sub_cancel_left,abs_of_pos he] at hh
  rw [slide,abs_div,abs_of_pos he,div_le_iff₀ he]
  exact hh

def residue (X:α → ℝ≥0) (x:Chip α) (p:Bool) (η:ℝ) (z:Chip α)
    (R:Deck α) (t:ℝ) : ℝ :=
  change X x x p z R t - (1-slide X z η (deckV X R t))*gap X x x p R t

def offset (X:α → ℝ≥0) (x:Chip α) (p:Bool) (R:Deck α) (t:ℝ) : ℝ :=
  deckV X (branch p x x R) t - deckV X R t

lemma Sample.offset_range (hx:Sample X x r) (h:Room X R M) (p:Bool) (ht:0 ≤ t) :
    offset X x p R t ∈ Set.Icc (0:ℝ) (2*r) := by
  cases p
  · have hh := gain_bound h.grid h.valid hx.joint ht
    rw [weight_add] at hh
    exact ⟨hh.1,hh.2.trans (by linarith only [hx.size])⟩
  have hh := gain_bound h.grid h.valid hx.legal ht
  have hk := gain_bound h.grid (h.valid.cons hx.legal) hx.legal ht
  simp only [offset,branch,if_true]
  unfold gain at hh hk
  constructor <;> linarith only [hh.1,hh.2,hk.1,hk.2,hx.size]

lemma gap_offset (X:α → ℝ≥0) (x:Chip α) (p:Bool) (R:Deck α) (t:ℝ) :
    gap X x x p R t = offset X x p R t - 2*gain X x R t := by
  unfold gap offset gain
  ring

lemma residue_eq (X:α → ℝ≥0) (x:Chip α) (p:Bool) (η:ℝ) (z:Chip α)
    (R:Deck α) (t:ℝ) :
    residue X x p η z R t = bonus X z (deckV X R t + offset X x p R t) -
      bonus X z (deckV X R t + 2*gain X x R t) +
      slide X z η (deckV X R t)*(offset X x p R t - 2*gain X x R t) := by
  rw [residue,change,gap_offset,actOf,actOf,show deckV X R t + offset X x p R t =
    deckV X (branch p x x R) t by rw [offset,add_sub_cancel],two_mul,← add_assoc]
  unfold offset
  ring

lemma Sample.residue_rate (hx:Sample X x r) (h:Room X R M) (p:Bool) (hz:Legal z)
    (ht:0 < t) (he:0 < η) :
    |residue X x p η z R t| ≤ (2*weight X z / fourth t) * |gap X x x p R t| := by
  have hv := h.valid.lower X ht.le
  have hw := (gain_bound h.grid h.valid hx.legal ht.le).1
  have hs := coarse_bonus_diff h.grid hz ht
    (hv.trans (le_add_of_nonneg_right (hx.offset_range h p ht.le).1))
    (hv.trans (le_add_of_nonneg_right (show 0 ≤ 2*gain X x R t by positivity)))
  rw [add_sub_add_left_eq_sub] at hs
  rw [residue_eq,gap_offset]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hs (mul_le_mul_of_nonneg_right (coarse_slide h.grid hz ht hv he)
    (abs_nonneg _))).trans_eq (by ring)

lemma Sample.residue_local (hx:Sample X x r) (h:Room X R M) (p:Bool) (hz:Legal z)
    (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1) (he:0 < η) (hr:2*r ≤ η) :
    |residue X x p η z R t| ≤ bulk M a*r^2*cloud X z η (deckV X R t) := by
  have ht0 := ha.le.trans ht
  have hw := gain_bound h.grid h.valid hx.legal ht0
  have hh := hx.offset_range h p ht0
  have hl := h.gap_le ha ht ht' (hx.probes p)
  rw [gap_offset] at hl
  rw [residue_eq]
  refine (local_bonus_diff X hz.1 he ⟨hh.1,hh.2.trans hr⟩
    ⟨mul_nonneg (by norm_num) hw.1, by linarith only [hw.2,hx.size,hr]⟩ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_self_le_mul_self (weight_nn X hx.legal.1) hx.size)
    (bulk_pos h.nn ha).le)) (cloud_nn X hz.1 _ _)

end Residue

section Delay

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y:Chip α}
  {R:Deck α} {M t a b c e r s u d η v w:ℝ} {D:Finset ι} {Z:ι → Chip α}

lemma Sample.delay_bound (hx:Sample X x r) (h:Room X R M) (ht:0 < t)
    (ht':t ≤ 1) : |t*(delay X x x R t/r^2)| ≤ 2 := by
  have he := delay_size h.grid hx.legal hx.legal h.valid ht ht'
  rw [← mul_div_assoc,abs_div,abs_of_nonneg (mul_nonneg ht.le he.1),
    abs_of_nonneg (sq_nonneg _),div_le_iff₀ (pow_pos hx.pos 2),sq]
  exact he.2.trans (mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (weight_nn X hx.legal.1) hx.size) (by norm_num))

def smoothDelay (X:α → ℝ≥0) (x:Chip α) (r η:ℝ)
    (R:Deck α) (t:ℝ) : ℝ :=
  2 * (slide X x η (deckV X R t)/r * (gain X x R t/r))

lemma Sample.delay_close (hx:Sample X x r) (h:Room X R M) (ht:0 ≤ t)
    (he:0 < η) (hr:r ≤ η) :
    |delay X x x R t/r^2 - smoothDelay X x r η R t| ≤
      (2/r)*cloud X x η (deckV X R t) := by
  have hv := gain_bound h.grid h.valid hx.legal ht
  have hh := local_bonus_diff X hx.legal.1 he
    (a := 0) ⟨le_rfl,he.le⟩ ⟨hv.1,(hv.2.trans hx.size).trans hr⟩ (deckV X R t)
  rw [add_zero,show deckV X R t + gain X x R t = deckV X (x ::ₘ R) t
    by rw [gain,add_sub_cancel],zero_sub,abs_neg,abs_of_nonneg hv.1] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (hv.2.trans hx.size)
    (cloud_nn X hx.legal.1 _ _))
  have hr' := hx.pos
  have hw := mul_le_mul_of_nonneg_left hh' (by positivity:0 ≤ 2/r^2)
  rw [← abs_of_pos (by positivity:0 < 2/r^2),← abs_mul,
    abs_of_pos (by positivity:0 < 2/r^2)] at hw
  refine le_trans (le_of_eq ?_) (hw.trans_eq ?_)
  · congr 1
    unfold delay smoothDelay
    ring
  field_simp

lemma Near.slide (hg:Near X x r y s e) (hv:0 ≤ v) (he:0 < η) :
    |PSLimit.slide X x η v/r - PSLimit.slide X y η v/s| ≤ 2*e/η := by
  have h₁ := hg v hv
  have h₂ := hg (v+η) (add_nonneg hv he.le)
  unfold PSLimit.slide
  rw [show (bonus X x v - bonus X x (v+η))/η/r - (bonus X y v - bonus X y (v+η))/η/s =
    ((bonus X x v/r-bonus X y v/s) - (bonus X x (v+η)/r - bonus X y (v+η)/s))/η by ring,
    abs_div,abs_of_pos he]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq
    (by ring))) he.le

def delayLimit (M a η e d:ℝ) : ℝ :=
  2*(2*e/η + (1/a)*(e+bulk M a*d))

lemma Room.delay_near (h:Room X R M) (hx:Sample X x r) (hy:Sample X y s)
    (hg:Near X x r y s e) (ha:0 < a) (ht:a ≤ t) (ht':t ≤ 1)
    (he:0 < η) (hr:r ≤ d) (hs:s ≤ d) :
    |smoothDelay X x r η R t - smoothDelay X y s η R t| ≤ delayLimit M a η e d := by
  have ht0 := ha.le.trans ht
  have hv := ht.trans (h.valid.lower X ht0)
  have he' := hg.slide (ha.le.trans hv) he
  have hu := gain_bound h.grid h.valid hx.legal ht0
  have h₁ := h.gain_near ha ht ht' hx.legal hy.legal hx.pos hy.pos hx.size hy.size hg hr hs
  have h₂ : |gain X x R t/r| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hu.1 hx.pos.le)]
    exact (div_le_one hx.pos).mpr (hu.2.trans hx.size)
  have h₃ : |slide X y η (deckV X R t)/s| ≤ 1/a := by
    rw [abs_of_nonneg (div_nonneg (slide_range X hy.legal he _).1 hy.pos.le),div_le_iff₀ hy.pos]
    exact (slide_le h.grid hy.legal ha (ht.trans ht') he hv).trans
      (mul_le_mul_of_nonneg_left hy.size (by positivity))
  rw [smoothDelay,smoothDelay,← mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  unfold delayLimit
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show ∀ z w p q : ℝ, z*p-w*q = (z-w)*p+w*(p-q) from by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h₂).trans he')
    (mul_le_mul h₃ h₁ (abs_nonneg _) (by positivity))

variable [DecidableEq ι]

lemma Panel.shield_range (h:Panel X Z D M) (he:0 < η) (c:ℝ) (S:Finset ι) (t:ℝ) :
    shield X Z D c η S t ∈ Set.Icc (0:ℝ) 1 :=
  (h.gates c he).dual_range _ _ _ _

def shaded (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η:ℝ) (F:Deck α → ℝ → ℝ) (t:ℝ) : ℝ :=
  avg D (t/c) (fun S => shield X Z D c η S t * (t * F (pile Z S) t))

def waitTerm (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η:ℝ) (x:Chip α) (r t:ℝ) : ℝ :=
  shaded X Z D c η (fun R t => delay X x x R t/r^2) t

lemma limit_mul {p x k:ℝ} (hp:p ∈ Set.Icc (0:ℝ) 1) (hx:|x| ≤ k) :
    |p*x| ≤ k := by
  rw [abs_mul,abs_of_nonneg hp.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hx

lemma Panel.wait_bound (h:Panel X Z D M) (hx:Sample X x r) (he:0 < η)
    (ht:0 < t) (ht':t ≤ c) (hc:c ≤ 1) : |waitTerm X Z D c η x r t| ≤ 2 :=
  avg_abs_const (prob_scale (ht.trans_le ht') ht.le ht') fun _ hS =>
    limit_mul (h.shield_range he _ _ _) (hx.delay_bound (h.sub hS).room ht (ht'.trans hc))

lemma Panel.wait_close (h:Panel X Z D M) (hw:Window a b c)
    (hx:Sample X x r) (he:0 < η) (hr:r ≤ η) :
    Tally a b (fun t => waitTerm X Z D c η x r t - shaded X Z D c η (smoothDelay X x r η) t)
      (2*hazeLimit M a*η) := by
  have hr' := hx.pos
  have hh := (h.haze_bill hw.pos hw.order hw.stop.le hw.cle hx.legal.1 he).scale
    (by positivity:0 ≤ 2/r)
  refine hh.absolute ?_ ?_
  · intro t ht ht'
    have ht0 := hw.pos.trans ht
    have ht1 := ht'.trans hw.stop
    rw [waitTerm,shaded,shaded,← avg_sub,haze,← avg_mul]
    refine avg_abs_le (prob_scale hw.cpos ht0.le ht1.le) fun S hS => ?_
    rw [← mul_sub,← mul_sub]
    exact limit_mul (h.shield_range he _ _ _)
      (limit_mul ⟨ht0.le,ht1.le.trans hw.cle⟩ (hx.delay_close (h.sub hS).room ht0.le he hr))
  have hl := hazeLimit_pos h.nn hw.pos
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.size (by positivity :
    0 ≤ hazeLimit M a*η)) (by positivity:0 ≤ 2/r)).trans_eq (by field_simp)

lemma Panel.wait_diff (h:Panel X Z D M) (hw:Window a b c) (he:0 < η)
    (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hr:r ≤ d) (hs:s ≤ d) (hd:d ≤ η) :
    Tally a b (fun t => waitTerm X Z D c η x r t - waitTerm X Z D c η y s t)
      (4*hazeLimit M a*η + delayLimit M a η e d) := by
  have h₁ := h.wait_close hw hx he (hr.trans hd)
  have h₂ := h.wait_close hw hy he (hs.trans hd)
  have hh : Tally a b (fun t => shaded X Z D c η (smoothDelay X x r η) t -
      shaded X Z D c η (smoothDelay X y s η) t) (delayLimit M a η e d) := by
    refine (Bill.const a b (delayLimit M a η e d)).absolute ?_ ?_
    · intro t ht ht'
      have ht0 := hw.pos.trans ht
      have ht1 := ht'.trans hw.stop
      rw [shaded,shaded,← avg_sub]
      refine avg_abs_const (prob_scale hw.cpos ht0.le ht1.le) fun S hS => ?_
      rw [← mul_sub,← mul_sub]
      exact limit_mul (h.shield_range he _ _ _) (limit_mul ⟨ht0.le,ht1.le.trans hw.cle⟩
        ((h.sub hS).room.delay_near hx hy hg hw.pos ht.le (ht1.le.trans hw.cle) he hr hs))
    have hl := bulk_pos h.nn hw.pos
    have he' := hg.nn
    have ha := hw.pos
    have hd' := hx.pos.trans_le hr
    exact mul_le_of_le_one_right (by unfold delayLimit; positivity)
      ((sub_le_self _ ha.le).trans (hw.stop.le.trans hw.cle))
  exact ((h₁.sub h₂).add hh).eq (by intros; ring) (le_of_eq (by ring))

end Delay

section Slack

variable {α ι:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M t a b c e r s u d η v w:ℝ} {D:Finset ι} {Z:ι → Chip α}

lemma fourth_der (ht:0 < t) : HasDerivAt fourth (1/(4*(fourth t)^3)) t := by
  convert (Real.hasDerivAt_sqrt ht.ne').sqrt (Real.sqrt_pos.mpr ht).ne' using 1
  all_goals try rfl
  change _ = 1/(2*Real.sqrt t)/(2*fourth t)
  rw [← fourth_sq t]
  ring

lemma fourth_cont : Continuous fourth := by unfold fourth; fun_prop

lemma Bill.fourth_cost (ha:0 ≤ a) (b:ℝ) :
    Bill a b (fun t => 1/(fourth t)^3) (4*(fourth b-fourth a)) := by
  refine ⟨fun t => 4*fourth t,(continuous_const.mul fourth_cont).continuousOn,by simp [mul_sub],?_⟩
  intro t ht _
  exact ⟨_,(fourth_der (ha.trans_lt ht)).const_mul 4,le_of_eq (by ring)⟩

def crestCap (M:ℝ) : ℝ := (M+2)*M+2

lemma crest_cap (_hm:0 ≤ M) (ht:0 < t) (ht':t ≤ 1) :
    (fourth t)^2 * crest M t ≤ crestCap M := by
  rw [fourth_sq,crest,mul_add,← mul_assoc,← mul_div_assoc, mul_left_comm (Real.sqrt t),
    Real.mul_self_sqrt ht.le,mul_div_cancel_right₀ _ ht.ne',crestCap]
  refine add_le_add le_rfl ?_
  have h := mul_le_one₀ (Real.sqrt_le_one.mpr ht') ht.le ht'
  linarith only [h]

def pairError (X:α → ℝ≥0) (x:Chip α) (r c η:ℝ)
    (z:Chip α) (R:Deck α) (t:ℝ) : ℝ :=
  (t/c) * ((c*residue X x false η z R t - t*residue X x true η z R t)/r^2)

lemma Sample.pair_error_local (hx:Sample X x r) (h:Room X R M) (hz:Legal z)
    (ha:0 < a) (ht:a ≤ t) (ht':t ≤ c) (hc:c ≤ 1) (he:0 < η) (hr:2*r ≤ η) :
    |pairError X x r c η z R t| ≤ 2*bulk M a*cloud X z η (deckV X R t) := by
  have ht0 := ha.trans_le ht
  have hc' := ht0.trans_le ht'
  unfold pairError
  apply limit_mul (prob_scale hc' ht0.le ht')
  rw [abs_div,abs_of_nonneg (sq_nonneg r),div_le_iff₀ (pow_pos hx.pos 2)]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (limit_mul ⟨hc'.le,hc⟩
      (hx.residue_local h false hz ha ht (ht'.trans hc) he hr))
    (limit_mul ⟨ht0.le,ht'.trans hc⟩
      (hx.residue_local h true hz ha ht (ht'.trans hc) he hr))).trans_eq ?_
  ring

lemma Sample.residue_growth (hx:Sample X x r) (h:Room X R M) (hz:Legal z)
    (p:Bool) (ht:0 < t) (ht':t ≤ 1) (he:0 < η) :
    (fourth t)^3 * (t^hits p * |residue X x p η z R t|) ≤
      2*weight X z * crestCap M * r^2 := by
  have hq := fourth_pos ht
  have hn := weight_nn X hz.1
  have hm := crest_nn h.nn ht
  have hg := weight_nn X hx.legal.1
  have hg' := (h.gap_bound ht ht' (hx.probes p)).trans
    (mul_le_mul_of_nonneg_left (mul_self_le_mul_self hg hx.size) hm)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hx.residue_rate h p hz ht he) (by positivity:0 ≤ t^hits p))
      (by positivity:0 ≤ (fourth t)^3)).trans ?_
  rw [show (fourth t)^3*(t^hits p*(2*weight X z/fourth t * |gap X x x p R t|)) =
      (2*weight X z*(fourth t)^2)*(t^hits p*|gap X x x p R t|) by field_simp]
  refine (mul_le_mul_of_nonneg_left hg' (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_right (crest_cap h.nn ht ht')
    (by positivity:0 ≤ 2*weight X z*r^2)
  linarith only [hh]

lemma Sample.pair_error_global (hx:Sample X x r) (h:Room X R M) (hz:Legal z)
    (ht:0 < t) (ht':t ≤ c) (hc:c ≤ 1) (he:0 < η) :
    |pairError X x r c η z R t| ≤
      (4 * crestCap M/c * (1/(fourth t)^3))*weight X z := by
  have hl := hx.residue_growth h hz false ht (ht'.trans hc) he
  have hu := hx.residue_growth h hz true ht (ht'.trans hc) he
  simp only [hits,Bool.false_eq_true,if_false,if_true,pow_one] at hl hu
  have hq := fourth_pos ht
  have hc' := ht.trans_le ht'
  have hr := hx.pos
  rw [pairError,abs_mul,abs_of_pos (div_pos ht hc'),abs_div,abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg r)) (div_nonneg ht.le hc'.le)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hc',abs_of_pos ht]
  have hw := mul_le_of_le_one_left (abs_nonneg (residue X x false η z R t)) hc
  field_simp
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hw
    (by positivity:0 ≤ t*(fourth t)^3)]

variable [DecidableEq ι]

def bias (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι) (c η:ℝ)
    (x:Chip α) (r t:ℝ) : ℝ :=
  ∑ j ∈ D, avg (D.erase j) (t/c) (fun S => shield X Z D c η (insert j S) t *
    pairError X x r c η (Z j) (pile Z S) t)

def edgeRate (M c:ℝ) : ℝ := 4*crestCap M/c*M

lemma edgeRate_nn (hm:0 ≤ M) (hc:0 < c) : 0 ≤ edgeRate M c := by
  unfold edgeRate crestCap
  positivity

lemma Panel.bias_bound (h:Panel X Z D M) (hx:Sample X x r)
    (ht:0 < t) (ht':t ≤ c) (hc:c ≤ 1) (he:0 < η) :
    |bias X Z D c η x r t| ≤ edgeRate M c * (1/(fourth t)^3) := by
  have hc' := ht.trans_le ht'
  have hu := prob_scale hc' ht.le ht'
  have hh : ∀ j ∈ D, |avg (D.erase j) (t/c) (fun S => shield X Z D c η (insert j S) t *
      pairError X x r c η (Z j) (pile Z S) t)| ≤
        (4 * crestCap M/c * (1/(fourth t)^3))*weight X (Z j) := by
    intro j _
    exact avg_abs_const hu (fun _ hS => limit_mul (h.shield_range he _ _ _)
      (hx.pair_error_global (h.sub (hS.trans (Finset.erase_subset _ _))).room
        (h.legal j) ht ht' hc he))
  have hl := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hh)
  rw [← Finset.mul_sum] at hl
  have hm := h.nn
  have hq := fourth_pos ht
  exact hl.trans ((mul_le_mul_of_nonneg_left h.cap
    (by unfold crestCap; positivity : 0 ≤ 4*crestCap M/c*(1/(fourth t)^3))).trans_eq
      (by unfold edgeRate; ring))

lemma Panel.bias_global (h:Panel X Z D M) (hx:Sample X x r) (ha:0 ≤ a)
    (hb:b ≤ c) (hc:c ≤ 1) (hc':0 < c) (he:0 < η) :
    Tally a b (bias X Z D c η x r) (edgeRate M c * (4*(fourth b-fourth a))) :=
  ((Bill.fourth_cost ha b).scale (edgeRate_nn h.nn hc')).absolute (fun _ ht ht' =>
    h.bias_bound hx (ha.trans_lt ht) (ht'.le.trans hb) hc he)

lemma Panel.bias_local (h:Panel X Z D M) (hx:Sample X x r) (hw:Window a b c)
    (he:0 < η) (hr:2*r ≤ η) :
    Tally a b (bias X Z D c η x r) (2*bulk M a*(hazeLimit M a*η*M)) := by
  refine ((h.fog_bill hw.pos hw.order hw.stop.le hw.cle he).scale
    (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) (bulk_pos h.nn hw.pos).le)).absolute ?_
  intro t ht ht'
  rw [bias,fog, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [haze,← avg_mul]
  have hu := ht'.le.trans hw.stop.le
  exact avg_abs_le (prob_scale hw.cpos (hw.pos.le.trans ht.le) hu) fun _ hS =>
    limit_mul (h.shield_range he _ _ _) (hx.pair_error_local
      (h.sub (hS.trans (Finset.erase_subset _ _))).room (h.legal j) hw.pos ht.le hu hw.cle he hr)

end Slack

section Edges

variable {α ι:Type} [Fintype α] [DecidableEq ι] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M t a b c e r s u d η v w:ℝ} {D:Finset ι} {Z:ι → Chip α}

lemma Panel.watch_early (h:Panel X Z D M) (hz:0 ≤ z)
    (hr:0 ≤ r) (ht:0 < t) (ht':t < c) (hc:c ≤ 1) :
    DifferentiableAt ℝ (watch X Z D z r r c) t ∧
    Real.sqrt t * avg D (t/c) (fun S => turn X z r r (deckV X (pile Z S) t)) ≤
      (M+2) * deriv (watch X Z D z r r c) t := by
  have hm := h.nn
  have hw := avg_increasing (B := D) (F := fun S => reach X z r r (pile Z S)) ht ht'
    (fun S _ => (reach_der X z r r (h.valid S) ht).differentiableAt) (by
      intro S _ j hj
      rw [pile_insert Z (Finset.mem_sdiff.mp hj).2]
      exact reach_mono X hz hr hr (sub_nonneg.mp
        (gain_bound h.grid (h.valid S) (h.legal j) ht.le).1))
  refine ⟨hw.1, le_trans ?_ (mul_le_mul_of_nonneg_left hw.2 (by positivity))⟩
  rw [← avg_mul,← avg_mul]
  refine avg_mono (prob_scale (ht.trans ht') ht.le ht'.le) fun S hS => ?_
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr ht)
  rw [← mul_assoc,Real.mul_self_sqrt ht.le,mul_left_comm]
  simpa only [mul_assoc] using (h.sub hS).reach_rate hz hr hr ht le_rfl (ht'.le.trans hc)

lemma Panel.wake_bound (h:Panel X Z D M) (hx:Sample X x r) (j:ι) (ht:0 < t)
    (ht':t < c) (hc:c ≤ 1) (he:0 < η) :
    Real.sqrt t * |wake X Z D c η x j t| ≤ (M+2) *
      deriv (watch X Z (D.erase j) (Z j) r r c) t := by
  have hh := (h.sub (Finset.erase_subset j D)).watch_early (h.legal j).1 hx.pos.le ht ht' hc
  refine le_trans (mul_le_mul_of_nonneg_left (avg_abs_le (prob_scale (ht.trans ht') ht.le ht'.le)
    ?_) (Real.sqrt_nonneg _)) hh.2
  intro S _
  have hv := gain_bound h.grid (h.valid S) hx.legal ht.le
  apply limit_mul (h.shield_range he _ _ _)
  rw [abs_of_nonneg (turn_nn X (h.legal j).1 hv.1 hv.1 _)]
  exact turn_mono X (h.legal j).1 hv.1 hv.1 (hv.2.trans hx.size) (hv.2.trans hx.size) _

def stormEdge (M a:ℝ) : ℝ := Real.sqrt a * (M+2)*M

lemma Panel.storm_edge (h:Panel X Z D M) (hx:Sample X x r)
    (hu:0 ≤ u) (hu':u ≤ v) (hv:v ≤ c) (hc:c ≤ 1) (hc':0 < c) (he:0 < η)
    {g:ℝ → ℝ} (hg:∀ t, u < t → t < v → |g t| ≤ Real.sqrt a * Real.sqrt t) :
    Tally u v (fun t => g t * storm X Z D c η x t /r^2) (stormEdge M a) := by
  have hm := h.nn
  have hr := hx.pos
  have hz : Bill u v (fun t => Real.sqrt t * |storm X Z D c η x t|)
      ((M+2)*(M*(r*r))) := by
    refine ⟨fun t => (M+2)*counter X Z D r r c t,
      (continuous_const.mul (h.counter_cont r r c)).continuousOn,?_,?_⟩
    · dsimp only
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _
        (h.counter_range hr.le hr.le hc' hu (hu'.trans hv)).1).trans
          (h.counter_range hr.le hr.le hc' (hu.trans hu') hv).2) (by positivity)
    intro t ht ht'
    have ht0 := hu.trans_lt ht
    have ht1 := ht'.trans_le hv
    have hd := HasDerivAt.fun_sum (u := D) fun j _ =>
      ((h.sub (Finset.erase_subset j D)).watch_early (h.legal j).1 hr.le ht0 ht1 hc).1.hasDerivAt
    refine ⟨_,hd.const_mul (M+2),?_⟩
    have hh := Finset.sum_le_sum (s := D) fun j _ => h.wake_bound hx j ht0 ht1 hc he
    rw [← Finset.mul_sum,← Finset.mul_sum] at hh
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans hh
  refine (hz.scale (by positivity:0 ≤ Real.sqrt a/r^2)).absolute ?_ ?_
  · intro t ht ht'
    rw [abs_div,abs_of_nonneg (sq_nonneg r),abs_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hg t ht ht')
      (abs_nonneg _)) (sq_nonneg r)).trans_eq (by ring)
  unfold stormEdge
  exact le_of_eq (by field_simp)

lemma sqrt_bridge (ha:0 ≤ a) (_ht:0 ≤ t) (he:|w| ≤ a) (hf:|w| ≤ t) :
    |w| ≤ Real.sqrt a * Real.sqrt t := by
  rw [← Real.sqrt_mul ha,← Real.sqrt_sq (abs_nonneg w)]
  exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul he hf (abs_nonneg _) ha)

def flux (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η:ℝ) (x:Chip α) (r t:ℝ) : ℝ :=
  waitTerm X Z D c η x r t + bias X Z D c η x r t +
    (t*(c-t)/c)*storm X Z D c η x t /r^2

def allowance (M c a u v:ℝ) : ℝ :=
  2*(v-u) + edgeRate M c*(4*(fourth v-fourth u)) + stormEdge M a

lemma Panel.flux_edge (h:Panel X Z D M) (hx:Sample X x r)
    (ha:0 ≤ a) (hu:0 ≤ u) (hu':u ≤ v) (hv:v ≤ c) (hc:c ≤ 1) (hc':0 < c)
    (he:0 < η) (hd:v ≤ a ∨ c-a ≤ u) :
    Tally u v (flux X Z D c η x r) (allowance M c a u v) := by
  have h₁ : Tally u v (waitTerm X Z D c η x r) (2*(v-u)) :=
    (Bill.const u v 2).absolute fun _ ht ht' =>
      h.wait_bound hx he (hu.trans_lt ht) (ht'.le.trans hv) hc
  have h₂ := h.bias_global hx hu hv hc hc' he
  refine (h₁.add h₂).add (h.storm_edge hx hu hu' hv hc hc' he
    (g := fun t => t*(c-t)/c) ?_)
  intro t ht ht'
  have ht0 := hu.trans ht.le
  have ht1 := ht'.le.trans hv
  have hn := sub_nonneg.mpr ht1
  have hl : |t*(c-t)/c| ≤ t := by
    rw [abs_of_nonneg (by positivity:0 ≤ t*(c-t)/c),div_le_iff₀ hc']
    exact mul_le_mul_of_nonneg_left (sub_le_self c ht0) ht0
  refine sqrt_bridge ha ht0 ?_ hl
  rcases hd with hd|hd
  · exact hl.trans (ht'.le.trans hd)
  rw [abs_of_nonneg (by positivity:0 ≤ t*(c-t)/c),div_le_iff₀ hc',mul_comm a]
  exact mul_le_mul ht1 (by linarith only [ht,hd] : c-t ≤ a) hn hc'.le

lemma Panel.storm_cutoff (h:Panel X Z D M) (hx:Sample X x r)
    (hw:Window a b c) (hb:b = c-a) (he:0 < η) :
    Tally a b (fun t => (t*(c-t)/c)*storm X Z D c η x t/r^2 -
      1/c*((t-a)*(b-t)*storm X Z D c η x t/r^2)) (stormEdge M a) := by
  refine (h.storm_edge hx hw.pos.le hw.order hw.stop.le hw.cle hw.cpos he
    (g := fun _ => a*b/c) ?_).eq ?_
  · intro t ht _
    have ha := hw.pos
    have hc := hw.cpos
    have hb' := hw.pos.trans_le hw.order
    have hh : |a*b/c| ≤ a := by
      rw [abs_of_nonneg (by positivity:0 ≤ a*b/c),div_le_iff₀ hc]
      exact mul_le_mul_of_nonneg_left hw.stop.le ha.le
    exact sqrt_bridge ha.le (ha.trans ht).le hh (hh.trans ht.le)
  intro t _ _
  rw [hb]
  ring

def inside (M c a η e u:ℝ) : ℝ :=
  (4*hazeLimit M a*η + delayLimit M a η e (u^8)) +
  2*(2*bulk M a*(hazeLimit M a*η*M)) + 2*stormEdge M a +
  (1/c)*(M/a*atomLimit M a η e u)

lemma Panel.flux_inside (h:Panel X Z D M) (hw:Window a b c) (hb:b = c-a)
    (he:0 < η) (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:r ≤ u^8) (hs:s ≤ u^8)
    (huη:2*u^8 ≤ η) :
    Tally a b (fun t => flux X Z D c η x r t - flux X Z D c η y s t)
      (inside M c a η e u) := by
  have h₁ := h.wait_diff hw he hx hy hg hr hs (by linarith only [huη,he] : u^8 ≤ η)
  have h₂ := (h.bias_local hx hw he (by linarith only [hr,huη])).sub
    (h.bias_local hy hw he (by linarith only [hs,huη]))
  have h₃ := (h.storm_cutoff hx hw hb he).sub (h.storm_cutoff hy hw hb he)
  have h₄ := (h.storm_estimate hw he hx hy hg hu hu' hu'' hr hs).scale
    (one_div_nonneg.mpr hw.cpos.le)
  refine (((h₁.add h₂).add h₃).add h₄).eq ?_ ?_
  · intro t _ _; unfold flux; ring
  exact le_of_eq (by unfold inside; ring)

end Edges

section Combine

variable {α ι:Type} [Fintype α] [DecidableEq ι] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M t a b c e r s u d η v w:ℝ} {D S:Finset ι} {Z:ι → Chip α}

def excess (X:α → ℝ≥0) (x:Chip α) (c r:ℝ) (R:Deck α) (t:ℝ) : ℝ :=
  (c*t*gap X x x false R t - t^2*gap X x x true R t)/r^2

def drive (X:α → ℝ≥0) (x:Chip α) (c r η:ℝ) (z:Chip α) (R:Deck α)
    (t:ℝ) : ℝ :=
  (c*residue X x false η z R t - t*residue X x true η z R t +
    (c-t)*turn X z (gain X x R t) (gain X x R t) (deckV X R t))/r^2

lemma Sample.excess_cont (hx:Sample X x r) (c:ℝ) (hR:Valid R) :
    Continuous (excess X x c r R) :=
  (((continuous_const.mul continuous_id).mul (gap_cont X (hx.probes _) hR)).sub
    ((continuous_id.pow _).mul (gap_cont X (hx.probes _) hR))).div_const (r^2)

lemma Sample.excess_der (hx:Sample X x r) (c:ℝ) (hR:Valid R) (ht:0 < t) :
    HasDerivAt (excess X x c r R) ((c*gap X x x false R t +
      c*t*deriv (gap X x x false R) t - (2*t*gap X x x true R t +
      t^2*deriv (gap X x x true R) t))/r^2) t := by
  have hh (p:Bool) := (gap_der X (hx.probes p) hR ht).differentiableAt.hasDerivAt
  have hd := ((((hasDerivAt_id' t).const_mul c).fun_mul (hh false)).fun_sub
    (((hasDerivAt_id' t).fun_pow 2).fun_mul (hh true))).div_const (r^2)
  unfold excess
  simpa only [mul_one,Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one] using hd

lemma Panel.excess_ode (h:Panel X Z D M) (hx:Sample X x r)
    (S:Finset ι) (ht:0 < t) (c η:ℝ) :
    deriv (excess X x c r (pile Z S)) t + (1/t)*(S.card*excess X x c r (pile Z S) t -
      ∑ j ∈ S, gate X Z c η j (S.erase j) (c-t)*excess X x c r (pile Z (S.erase j)) t) =
    t*(delay X x x (pile Z S) t/r^2) +
      ∑ j ∈ S, drive X x c r η (Z j) (pile Z (S.erase j)) t := by
  have ha := h.gap_ode S ht (hx.probes false)
  have hb := h.gap_ode S ht (hx.probes true)
  simp only [hits,Bool.false_eq_true,if_false,if_true,Nat.cast_one,Nat.cast_ofNat,sub_zero] at ha hb
  rw [(hx.excess_der c (h.valid S) ht).deriv, mul_sub (1/t), ← add_sub_assoc,
    sub_eq_iff_eq_add, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hw : ∀ j ∈ S, drive X x c r η (Z j) (pile Z (S.erase j)) t +
      1/t*(gate X Z c η j (S.erase j) (c-t)*excess X x c r (pile Z (S.erase j)) t) =
    c/r^2 * (change X x x false (Z j) (pile Z (S.erase j)) t +
      turn X (Z j) (gain X x (pile Z (S.erase j)) t) (gain X x (pile Z (S.erase j)) t)
        (deckV X (pile Z (S.erase j)) t)) -
    t/r^2 * (change X x x true (Z j) (pile Z (S.erase j)) t +
      turn X (Z j) (gain X x (pile Z (S.erase j)) t) (gain X x (pile Z (S.erase j)) t)
        (deckV X (pile Z (S.erase j)) t)) := by
    intro j _
    rw [drive,gate,sub_sub_cancel,excess,residue,residue]
    have hr := hx.pos
    field_simp
    ring
  rw [Finset.sum_congr rfl hw,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← ha,← eq_sub_iff_add_eq.mp hb,excess]
  have hr := hx.pos
  field_simp
  ring

def balance (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η:ℝ) (x:Chip α) (r t:ℝ) : ℝ :=
  avg D (t/c) (fun S => shield X Z D c η S t * excess X x c r (pile Z S) t)

lemma weighted_arrival (D:Finset ι) (u:ℝ) (W:Finset ι → ℝ)
    (f:ι → Finset ι → ℝ) :
    avg D u (fun S => W S * (∑ j ∈ S, f j (S.erase j))) =
      ∑ j ∈ D, avg (D.erase j) u (fun S => W (insert j S) * (u*f j S)) := by
  let g := fun j S => W (insert j S) * f j S
  have he : ∀ S : Finset ι, W S * (∑ j ∈ S, f j (S.erase j)) =
      ∑ j ∈ S, g j (S.erase j) := by
    intro S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [show g j (S.erase j) = W (insert j (S.erase j))
      * f j (S.erase j) from rfl,Finset.insert_erase hj]
  simp only [he]
  rw [avg_erase _ _ g,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← avg_mul]
  exact avg_congr _ fun _ _ => mul_left_comm _ _ _

lemma Panel.balance_cont (h:Panel X Z D M) (hx:Sample X x r) (c:ℝ) (he:0 < η) :
    Continuous (balance X Z D c η x r) := by
  exact avg_cont (F := fun S t => shield X Z D c η S t * excess X x c r (pile Z S) t)
    (fun S _ => ((h.gates c he).dual_cont D c S).mul (hx.excess_cont _ (h.valid S))) (by fun_prop)

lemma Panel.balance_der (h:Panel X Z D M) (hx:Sample X x r)
    (he:0 < η) (ht:0 < t) (ht':t < c) :
    HasDerivAt (balance X Z D c η x r) (flux X Z D c η x r t) t := by
  have hd := (h.gates c he).adjoint ht ht' (B := D)
    (F := fun S => excess X x c r (pile Z S))
    (fun S _ => (hx.excess_der c (h.valid S) ht).differentiableAt)
  simp only [h.excess_ode hx _ ht c η, mul_add (dual _ _ _ _ t)] at hd
  rw [avg_add,weighted_arrival D (t/c) (fun S => dual D (gate X Z c η) c S t)
    (fun j S => drive X x c r η (Z j) (pile Z S) t)] at hd
  refine hd.congr_deriv ?_
  rw [flux,add_assoc]
  congr 1
  rw [bias,storm,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wake,div_eq_inv_mul _ (r^2),← avg_mul,← avg_mul,← avg_add]
  refine avg_congr _ fun S _ => ?_
  unfold drive pairError shield
  ring

def mergeV (X:α → ℝ≥0) (c:ℝ) (R:Deck α) (x:Chip α) (r:ℝ) : ℝ :=
  (deckV X ((x+x) ::ₘ R) c - deckV X (x ::ₘ x ::ₘ R) c)/r^2

@[simp] theorem balance_zero (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (c η:ℝ) (x:Chip α) (r:ℝ) :
    balance X Z D c η x r 0 = 0 := by simp [balance,excess]

lemma balance_end (X:α → ℝ≥0) (Z:ι → Chip α) (D:Finset ι)
    (hc:0 < c) (η:ℝ) (x:Chip α) (r:ℝ) :
    balance X Z D c η x r c = c^2 * mergeV X c (pile Z D) x r := by
  rw [balance,div_self hc.ne',avg_one,shield,dual_full]
  simp only [excess,gap,branch,Bool.false_eq_true,if_false,if_true,mergeV]
  ring

def onlineError (M c a η e u:ℝ) : ℝ :=
  (2*allowance M c a 0 a + inside M c a η e u + 2*allowance M c a (c-a) c)/c^2

lemma Panel.compareV (h:Panel X Z D M) (hw:Window a (c-a) c)
    (he:0 < η) (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:r ≤ u^8) (hs:s ≤ u^8)
    (huη:2*u^8 ≤ η) :
    |mergeV X c (pile Z D) x r - mergeV X c (pile Z D) y s| ≤ onlineError M c a η e u := by
  let f := fun t => balance X Z D c η x r t - balance X Z D c η y s t
  let g := fun t => flux X Z D c η x r t - flux X Z D c η y s t
  have hc : Continuous f := (h.balance_cont hx c he).sub (h.balance_cont hy c he)
  have hd : ∀ t, 0 < t → t < c → HasDerivAt f (g t) t := fun _ ht ht' =>
    (h.balance_der hx he ht ht').fun_sub (h.balance_der hy he ht ht')
  have hf : ∀ a' b' k, 0 ≤ a' → a' ≤ b' → b' ≤ c → Tally a' b' g k → |f b'-f a'| ≤ k :=
    fun _ _ _ ha hab hb ht => ht.end_abs hab hc.continuousOn (fun t h₁ h₂ =>
      hd t (ha.trans_lt h₁) (h₂.trans_le hb))
  have Hedge (v w:ℝ) (hv:0 ≤ v) (hw':v ≤ w) (hc':w ≤ c)
      (hh:w ≤ a ∨ c-a ≤ v) : |f w - f v| ≤ 2*allowance M c a v w := by
    rw [two_mul]
    exact hf _ _ _ hv hw' hc' ((h.flux_edge hx hw.pos.le hv hw' hc' hw.cle hw.cpos he hh).sub
      (h.flux_edge hy hw.pos.le hv hw' hc' hw.cle hw.cpos he hh))
  have hmid := hf _ _ _ hw.pos.le hw.order hw.stop.le
    (h.flux_inside hw rfl he hx hy hg hu hu' hu'' hr hs huη)
  have hstart := Hedge 0 a le_rfl hw.pos.le (hw.order.trans hw.stop.le) (Or.inl le_rfl)
  have hend := Hedge (c-a) c (hw.pos.le.trans hw.order) hw.stop.le le_rfl (Or.inr le_rfl)
  have he' := (abs_sub_le (f c) (f (c-a)) (f 0)).trans
    (add_le_add hend ((abs_sub_le _ (f a) _).trans (add_le_add hmid hstart)))
  have hh : f c-f 0 = c^2*(mergeV X c (pile Z D) x r - mergeV X c (pile Z D) y s) := by
    simp only [f,balance_end X Z D hw.cpos,balance_zero,sub_zero,mul_sub]
  rw [hh,abs_mul,abs_of_nonneg (sq_nonneg c)] at he'
  rw [onlineError,le_div_iff₀ (pow_pos hw.cpos 2),mul_comm]
  linarith only [he']

lemma Room.compareV (h:Room X R M) (hw:Window a (c-a) c)
    (he:0 < η) (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e)
    (hu:0 < u) (hu':u ≤ 1) (hu'':u^8 ≤ 1/2) (hr:r ≤ u^8) (hs:s ≤ u^8)
    (huη:2*u^8 ≤ η) :
    |mergeV X c R x r - mergeV X c R y s| ≤ onlineError M c a η e u := by
  obtain ⟨Z,hZ⟩ := pile_enum R _ rfl
  have hh : Panel X Z Finset.univ M := by
    refine ⟨h.grid,fun j => Valid.of_pile (by rw [hZ]; exact h.valid) (Finset.mem_univ j),?_⟩
    rw [← pile_sum Z _ (weight X),← weight_deck,hZ]
    exact h.cap
  rw [← hZ]
  exact hh.compareV hw he hx hy hg hu hu' hu'' hr hs huη

end Combine

section Continuity

variable {M c a η u ε d:ℝ}

lemma small_value {f:ℝ → ℝ} (hf:ContinuousAt f 0) (h:f 0 < ε) (hd:0 < d) :
    ∃ x, 0 < x ∧ x ≤ d ∧ f x < ε := by
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ d ∧ f x < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
      mem_nhdsWithin_of_mem_nhds (hf.eventually (gt_mem_nhds h))] with x hx hx' he
    exact ⟨hx,le_of_lt hx',he⟩
  exact hh.exists

lemma online_at_zero (M c a η:ℝ) :
    onlineError M c a η 0 0 = (2*allowance M c a 0 a +
      ((4*hazeLimit M a*η) + 2*(2*bulk M a*(hazeLimit M a*η*M)) + 2*stormEdge M a) +
      2*allowance M c a (c-a) c)/c^2 := by
  simp [onlineError,inside,atomLimit,delayLimit]

lemma online_continuous_u (M c a η:ℝ) :
    Continuous (fun u:ℝ => onlineError M c a η u u) := by
  unfold onlineError inside atomLimit delayLimit
  dsimp only
  fun_prop

lemma online_continuous_η (M c a:ℝ) :
    Continuous (fun η => onlineError M c a η 0 0) := by
  simp only [online_at_zero]
  fun_prop

lemma online_continuous_a (M c:ℝ) :
    Continuous (fun a => onlineError M c a 0 0 0) := by
  simp only [online_at_zero,mul_zero,zero_mul,zero_add,allowance,stormEdge]
  have hh := fourth_cont
  fun_prop

lemma online_start (M c:ℝ) : onlineError M c 0 0 0 0 = 0 := by
  simp [online_at_zero,allowance,stormEdge,fourth]

lemma choose_online (M:ℝ) (hc:0 < c) (hc':c ≤ 1/4) (he:0 < ε) :
    ∃ a η u : ℝ, Window a (c-a) c ∧ 0 < η ∧ 0 < u ∧ u ≤ 1 ∧ u^8 ≤ 1/2 ∧
      2*u^8 ≤ η ∧ onlineError M c a η u u < ε := by
  obtain ⟨a,ha,ha',h₁⟩ := small_value (online_continuous_a M c).continuousAt
    (by simpa only [online_start] using he) (by positivity:0 < c/2)
  obtain ⟨η,hη,_,h₂⟩ := small_value (online_continuous_η M c a).continuousAt h₁ zero_lt_one
  obtain ⟨u,hu,hu',h₃⟩ := small_value (online_continuous_u M c a η).continuousAt h₂
    (by positivity:0 < min (1/2:ℝ) (η/2))
  have hl := (le_min_iff.mp hu').1
  have hq := (le_min_iff.mp hu').2
  have hh : u ≤ 1 := by linarith
  have hp : u^8 ≤ u := by simpa using pow_le_pow_of_le_one hu.le hh (by decide:1 ≤ 8)
  exact ⟨a,η,u,⟨ha,by linarith,by linarith,hc'⟩,hη,hu,hh,hp.trans hl,by linarith,h₃⟩

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y:Chip α}
  {R:Deck α} {r s e:ℝ}

lemma Near.raise (hg:Near X x r y s e) (h:e ≤ d) : Near X x r y s d :=
  fun _ hv => (hg _ hv).trans h

lemma regularV (M:ℝ) (hc:0 < c) (hc':c ≤ 1/4) (he:0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {α:Type} [Fintype α] {X:α → ℝ≥0} {R:Deck α}
      {x y:Chip α} {r s:ℝ}, Room X R M → Sample X x r → Sample X y s →
      r ≤ d → s ≤ d → Near X x r y s d →
      |mergeV X c R x r - mergeV X c R y s| ≤ ε := by
  obtain ⟨a,η,u,hw,hη,hu,hu',hu'',hh,herr⟩ := choose_online M hc hc' he
  refine ⟨u^8,by positivity,?_⟩
  intro α inst X R x y r s h hx hy hr hs hg
  have hp : u^8 ≤ u := by simpa using pow_le_pow_of_le_one hu.le hu' (by decide:1 ≤ 8)
  exact (h.compareV hw hη hx hy (hg.raise hp) hu hu' hu'' hr hs hh).trans herr.le

end Continuity

section Tail

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {l a b c e r s v w:ℝ} {f:ℝ → ℝ}

lemma tail_add (X:α → ℝ≥0) (x y:Chip α) (t:ℝ) :
    upperTail X (x+y) t = upperTail X x t + upperTail X y t := by
  simp only [upperTail,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma tail_smul (X:α → ℝ≥0) (b:ℝ) (x:Chip α) (t:ℝ) :
    upperTail X (b • x) t = b*upperTail X x t := by
  rw [upperTail,upperTail,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc b (x.2 i) _

lemma tail_int (X:α → ℝ≥0) (hz:0 ≤ z) (a b:ℝ) :
    IntegrableOn (upperTail X z) (Set.Ioc a b) := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioc])
    (tail_measurable X z).aestronglyMeasurable (total z) ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (tail_nn X hz t)]
  exact tail_le X hz t

@[simp] theorem survive_empty (X:α → ℝ≥0) (t:ℝ) : survive X 0 t = 1 := by simp [survive]

lemma survive_cons (X:α → ℝ≥0) (z:Chip α) (R:Deck α) (t:ℝ) :
    survive X (z ::ₘ R) t = (1 - upperTail X z t) * survive X R t := by
  simp [survive]

lemma int_tail_prod (X:α → ℝ≥0) (hz:0 ≤ z) (hf:IntegrableOn f (Set.Ioc a b)) :
    IntegrableOn (fun t => upperTail X z t * f t) (Set.Ioc a b) := by
  refine (hf.norm.const_mul (total z)).mono' ((tail_measurable X z).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul, Real.norm_of_nonneg (tail_nn X hz t)]
  exact mul_le_mul_of_nonneg_right (tail_le X hz t) (norm_nonneg _)

lemma int_survive_prod (X:α → ℝ≥0) (hR:Valid R) (hf:IntegrableOn f (Set.Ioc a b)) :
    IntegrableOn (fun t => survive X R t * f t) (Set.Ioc a b) := by
  refine hf.norm.mono' ((survive_measurable X R).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards with t
  have hh := survive_range X t hR
  rw [norm_mul, Real.norm_of_nonneg hh.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hh.2

lemma tail_dot (X:α → ℝ≥0) (z:Chip α) (hf:IntegrableOn f (Set.Ioc a b)) :
    (∫ t in Set.Ioc a b, upperTail X z t * f t) =
      ∑ i, z.2 i * ∫ t in Set.Ioc a (min b (X i:ℝ)), f t := by
  have he (t:ℝ) : upperTail X z t * f t =
      ∑ i, z.2 i * (Set.Iic (X i:ℝ)).indicator f t := by
    rw [upperTail,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t ≤ (X i:ℝ) <;> simp [h]
  simp only [he]
  rw [integral_finsetSum _ (fun i _ =>
    (hf.indicator measurableSet_Iic).const_mul (z.2 i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, setIntegral_indicator measurableSet_Iic,
    show Set.Ioc a b ∩ Set.Iic (X i:ℝ) = Set.Ioc a (min b (X i:ℝ)) by
      ext t; simp]

lemma tail_integral (X:α → ℝ≥0) (z:Chip α) (_ha:0 ≤ a) (hab:a ≤ b) :
    (∫ t in Set.Ioc a b, upperTail X z t) = bonus X z a - bonus X z b := by
  have hf : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have ht := tail_dot X z hf
  simp only [mul_one,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc] at ht
  rw [ht,bonus,bonus,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  congr 1
  rcases le_total b (X i:ℝ) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr hab),
      max_eq_left (sub_nonneg.mpr (hab.trans h)),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_zero]

lemma suffix_dot {k:ℝ} (X:α → ℝ≥0) (hz:Legal z)
    (hf:IntegrableOn f (Set.Ioc a b)) (hab:a ≤ b)
    (hb:∀ l, a ≤ l → l ≤ b → |∫ t in Set.Ioc l b, f t| ≤ k) :
    |∫ t in Set.Ioc a b, (1-upperTail X z t)*f t| ≤ k := by
  let I := ∫ t in Set.Ioc a b, f t
  let J := fun i => ∫ t in Set.Ioc a (min b (X i:ℝ)), f t
  have hh (i:α) : |I-J i| ≤ k := by
    let y := min b (X i:ℝ)
    rcases le_total a y with ha|ha
    · have h₁ := hf.mono_set (Set.Ioc_subset_Ioc le_rfl (min_le_left b (X i:ℝ)))
      have h₂ := hf.mono_set (Set.Ioc_subset_Ioc ha le_rfl)
      have he := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc h₁ h₂
      rw [Set.Ioc_union_Ioc_eq_Ioc ha (min_le_left _ _)] at he
      unfold I J
      rw [he,add_sub_cancel_left]
      exact hb y ha (min_le_left _ _)
    have he : J i = 0 := by
      unfold J; rw [Set.Ioc_eq_empty_of_le ha,setIntegral_empty]
    rw [he,sub_zero]
    exact hb _ le_rfl hab
  have hn := sub_nonneg.mpr hz.2
  simp only [sub_mul,one_mul]
  rw [integral_sub hf (int_tail_prod X hz.1 hf),tail_dot _ _ hf]
  change |I - ∑ i, z.2 i * J i| ≤ k
  rw [show I - ∑ i, z.2 i * J i =
      (1-total z)*I + ∑ i, z.2 i * (I-J i) by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hn]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb a le_rfl hab) hn)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun i => z.2 i*k) ?_))).trans_eq ?_
  · intro i _
    rw [abs_mul,abs_of_nonneg (hz.1.2 i)]
    exact mul_le_mul_of_nonneg_left (hh i) (hz.1.2 i)
  rw [← Finset.sum_mul,total]
  ring

lemma suffix_survive {k:ℝ} (X:α → ℝ≥0) (hR:Valid R)
    (hf:IntegrableOn f (Set.Ioc 0 b)) (ha:0 ≤ a) (hab:a ≤ b)
    (hb:∀ l, 0 ≤ l → l ≤ b → |∫ t in Set.Ioc l b, f t| ≤ k) :
    |∫ t in Set.Ioc a b, survive X R t*f t| ≤ k := by
  induction R using Multiset.induction_on generalizing a with
  | empty => simpa using hb _ ha hab
  | cons z R ih =>
    obtain ⟨hz,hR⟩ := valid_cons.mp hR
    simp only [survive_cons,mul_assoc]
    exact suffix_dot X hz (int_survive_prod X hR
      (hf.mono_set (Set.Ioc_subset_Ioc ha le_rfl))) hab
      (fun l hl hl' => ih hR (ha.trans hl) hl')

lemma mark_min (hv:0 ≤ v) (hw:0 ≤ w) :
    min v w ≤ fourth v * fourth w ^ 3 := by
  have he := fourth_mono (min_le_left v w)
  have he' := fourth_mono (min_le_right v w)
  calc
    _ = fourth (min v w)*fourth (min v w)^3 := by
      rw [← pow_succ',fourth_pow (le_min hv hw)]
    _ ≤ _ := mul_le_mul he (pow_le_pow_left₀ (fourth_nn _) he' 3)
      (pow_nonneg (fourth_nn _) _) (fourth_nn _)

lemma tail_prefix (X:α → ℝ≥0) (hz:0 ≤ z) (ha:0 ≤ a) (hab:a ≤ b) :
    (∫ t in Set.Ioc a b, upperTail X z t) ≤ weight X z * fourth b ^ 3 := by
  rw [tail_integral X z ha hab, bonus,bonus,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,weight,add_mul,Finset.sum_mul]
  refine le_add_of_nonneg_of_le (mul_nonneg hz.1 (pow_nonneg (fourth_nn _) _))
    (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mark_min (X i).coe_nonneg (ha.trans hab))) (hz.2 i)
  have hl := max_le (sub_le_self (X i:ℝ) ha) (X i).coe_nonneg
  exact le_min ((sub_le_self _ (le_max_right _ _)).trans hl)
    (by linarith only [hl,le_max_left ((X i:ℝ)-b) 0])

lemma tail_product_cap (hz:0 ≤ z) (hg:∀ i, X i ≤ 1) (he:0 ≤ e)
    (hf:IntegrableOn f (Set.Ioc 0 1))
    (h:∀ i, |∫ t in Set.Ioc 0 (X i:ℝ), f t| ≤ e*fourth (X i:ℝ)) :
    |∫ t in Set.Ioc 0 1, upperTail X z t * f t| ≤ weight X z * e := by
  rw [tail_dot X z hf,weight,add_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_of_le (mul_nonneg hz.1 he)
    (Finset.sum_le_sum fun i _ => ?_))
  rw [abs_mul,abs_of_nonneg (hz.2 i),min_eq_right (show (X i:ℝ) ≤ 1 by exact_mod_cast hg i)]
  exact (mul_le_mul_of_nonneg_left (h i) (hz.2 i)).trans_eq (by unfold fourth; ring)

lemma tail_pair_bound (hx:0 ≤ x) (hy:0 ≤ y) (hg:∀ i, X i ≤ 1) :
    (∫ t in Set.Ioc 0 1, upperTail X x t * upperTail X y t) ≤ weight X x*weight X y := by
  refine (le_abs_self _).trans (tail_product_cap hx hg (weight_nn X hy)
    (tail_int X hy _ _) ?_)
  intro i
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ => tail_nn X hy t)]
  have he := (fourth_unit (show (X i:ℝ) ≤ 1 by exact_mod_cast hg i)).2
  exact (tail_prefix X hy le_rfl (X i).coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one (fourth_nn (X i:ℝ)) he (by decide:1 ≤ 3)) (weight_nn X hy))

lemma deckD_gain (X:α → ℝ≥0) (hR:Valid R) (hz:Legal z) :
    deckD X (z ::ₘ R) - deckD X R =
    z.1 + ∫ t in Set.Ioc (0:ℝ) 1, survive X R t * upperTail X z t := by
  rw [deckD,deckD,Multiset.map_cons,Multiset.sum_cons]
  change ((∫ t in Set.Ioc (0:ℝ) 1, 1-survive X (z ::ₘ R) t) + _) -
    ((∫ t in Set.Ioc (0:ℝ) 1, 1-survive X R t) + _) = _
  rw [add_sub_add_comm, add_sub_cancel_right,add_comm _ z.1,
    ← integral_sub (prob_int X (hR.cons hz)) (prob_int X hR)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [survive_cons]
  ring

lemma deckD_increment (hg:∀ i, X i ≤ 1) (hR:Valid R) (hz:Legal z) :
    0 ≤ deckD X (z ::ₘ R) - deckD X R ∧
    deckD X (z ::ₘ R) - deckD X R ≤ weight X z := by
  rw [deckD_gain X hR hz]
  refine ⟨add_nonneg hz.1.1 (setIntegral_nonneg measurableSet_Ioc
    (fun t _ => mul_nonneg (survive_range X t hR).1 (tail_nn X hz.1 t))),?_⟩
  have hh := tail_int X hz.1 0 1
  have he := integral_mono (int_survive_prod X hR hh) hh
    (fun t => mul_le_of_le_one_left (tail_nn X hz.1 t) (survive_range X t hR).2)
  rw [tail_integral X z le_rfl zero_le_one] at he
  have hl := le_add_of_nonneg_right (a := z.1)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg
      (hz.1.2 i) (le_max_right ((X i:ℝ)-1) 0))
  change z.1 ≤ bonus X z 1 at hl
  linarith only [he,hl,bonus_cap hg hz (le_refl 0)]

lemma deckD_join (X:α → ℝ≥0) (hR:Valid R) (hx:Legal x) (hy:Legal y)
    (hxy:Legal (x+y)) :
    deckD X ((x+y) ::ₘ R) - deckD X (x ::ₘ y ::ₘ R) =
      ∫ t in Set.Ioc (0:ℝ) 1, upperTail X x t * (survive X R t * upperTail X y t) := by
  have hh := deckD_gain X hR hxy
  have hl := deckD_gain X (hR.cons hy) hx
  have hu := deckD_gain X hR hy
  have hi := int_survive_prod X hR (tail_int X hxy.1 0 1)
  have hj := int_survive_prod X (hR.cons hy) (tail_int X hx.1 0 1)
  have hk := int_survive_prod X hR (tail_int X hy.1 0 1)
  have he : (∫ t in Set.Ioc (0:ℝ) 1, survive X R t * upperTail X (x+y) t) -
      (∫ t in Set.Ioc (0:ℝ) 1, survive X (y ::ₘ R) t * upperTail X x t) -
      (∫ t in Set.Ioc (0:ℝ) 1, survive X R t * upperTail X y t) =
      ∫ t in Set.Ioc (0:ℝ) 1, upperTail X x t * (survive X R t * upperTail X y t) := by
    have hs : IntegrableOn (fun t => survive X R t * upperTail X (x+y) t -
        survive X (y ::ₘ R) t * upperTail X x t) (Set.Ioc 0 1) := hi.sub hj
    rw [← integral_sub hi hj,← integral_sub hs hk]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [survive_cons,tail_add]
    ring
  rw [Prod.fst_add] at hh
  linarith only [hh,hl,hu,he]

lemma deckD_join_bound (hg:∀ i, X i ≤ 1) (hR:Valid R) (hx:Legal x) (hy:Legal y)
    (hxy:Legal (x+y)) :
    |deckD X ((x+y) ::ₘ R) - deckD X (x ::ₘ y ::ₘ R)| ≤ weight X x*weight X y := by
  rw [deckD_join X hR hx hy hxy]
  have hi := tail_int X hy.1 0 1
  have hh (t:ℝ) : 0 ≤ upperTail X x t * (survive X R t * upperTail X y t) :=
    mul_nonneg (tail_nn X hx.1 t) (mul_nonneg (survive_range X t hR).1 (tail_nn X hy.1 t))
  rw [abs_of_nonneg (integral_nonneg hh)]
  exact (integral_mono (int_tail_prod X hx.1 (int_survive_prod X hR hi))
    (int_tail_prod X hx.1 hi) (fun t => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (tail_nn X hy.1 t) (survive_range X t hR).2)
      (tail_nn X hx.1 t))).trans (tail_pair_bound hx.1 hy.1 hg)

def normChip (x:Chip α) (r:ℝ) : Chip α := r⁻¹ • x

omit [Fintype α] in
lemma normChip_nn (hx:0 ≤ x) (hr:0 < r) : 0 ≤ normChip x r :=
  smul_nonneg (inv_nonneg.mpr hr.le) hx

lemma normChip_weight (X:α → ℝ≥0) (x:Chip α) (r:ℝ) :
    weight X (normChip x r) = weight X x/r := by rw [normChip,weight_smul,div_eq_inv_mul]

lemma normChip_bonus (X:α → ℝ≥0) (x:Chip α) (r v:ℝ) :
    bonus X (normChip x r) v = bonus X x v/r := by rw [normChip,bonus_smul,div_eq_inv_mul]

lemma Sample.norm_nn (hx:Sample X x r) : 0 ≤ normChip x r :=
  normChip_nn hx.legal.1 hx.pos

lemma Sample.norm_le (hx:Sample X x r) : weight X (normChip x r) ≤ 1 := by
  rw [normChip_weight]
  exact (div_le_one hx.pos).mpr hx.size

lemma tail_oscillation (hg:Near X x r y s e) (hx:Sample X x r) (hy:Sample X y s)
    (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ 1) :
    |∫ t in Set.Ioc a b, upperTail X (normChip x r) t - upperTail X (normChip y s) t| ≤
      2 * Real.sqrt e * fourth b := by
  have ht := ha.trans hab
  have hi := tail_int X hx.norm_nn a b
  have hj := tail_int X hy.norm_nn a b
  have he := hg.nn
  have hw := fourth_nn b
  rw [integral_sub hi hj]
  rcases le_total (Real.sqrt e) (fourth b) with h|h
  · rw [tail_integral X _ ha hab,tail_integral X _ ha hab,
      normChip_bonus,normChip_bonus,normChip_bonus,normChip_bonus,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add (hg a ha) (hg b ht)).trans ?_)
    have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg e)
    rw [Real.mul_self_sqrt he] at hh
    linarith only [hh]
  have hh {z:Chip α} (hz:0 ≤ z) (hwz:weight X z ≤ 1) :
      |∫ t in Set.Ioc a b, upperTail X z t| ≤ Real.sqrt e * fourth b := by
    rw [abs_of_nonneg (integral_nonneg (tail_nn X hz))]
    refine (tail_prefix X hz ha hab).trans
      ((mul_le_of_le_one_left (pow_nonneg hw _) hwz).trans ?_)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((show fourth b^2 ≤ fourth b by rw [sq]; exact mul_le_of_le_one_right hw (fourth_unit hb).2).trans h) hw
  exact (abs_sub _ _).trans ((add_le_add (hh hx.norm_nn hx.norm_le)
    (hh hy.norm_nn hy.norm_le)).trans_eq (by ring))

def pairD (X:α → ℝ≥0) (R:Deck α) (x y:Chip α) : ℝ :=
  ∫ t in Set.Ioc (0:ℝ) 1, upperTail X x t * (survive X R t * upperTail X y t)

lemma pairD_comm (X:α → ℝ≥0) (R:Deck α) (x y:Chip α) :
    pairD X R x y = pairD X R y x := by
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  ring

lemma Near.pairD (hg:Near X x r y s e) (hx:Sample X x r) (hy:Sample X y s)
    (hX:∀ i, X i ≤ 1) (hR:Valid R) (hz:0 ≤ z) (hw:weight X z ≤ 1) :
    |PSLimit.pairD X R z (normChip x r) - PSLimit.pairD X R z (normChip y s)| ≤
      2 * Real.sqrt e := by
  let f := fun t => upperTail X (normChip x r) t - upperTail X (normChip y s) t
  have hf (b:ℝ) : IntegrableOn f (Set.Ioc 0 b) :=
    (tail_int X hx.norm_nn _ _).sub (tail_int X hy.norm_nn _ _)
  have he : ∀ i, |∫ t in Set.Ioc 0 (X i:ℝ), survive X R t * f t| ≤
      2*Real.sqrt e*fourth (X i:ℝ) := fun i =>
    suffix_survive X hR (hf _) le_rfl (X i).coe_nonneg
      (fun l hl hl' => tail_oscillation hg hx hy hl hl' (by exact_mod_cast hX i))
  have hi := int_tail_prod X hz (int_survive_prod X hR (tail_int X hx.norm_nn 0 1))
  have hj := int_tail_prod X hz (int_survive_prod X hR (tail_int X hy.norm_nn 0 1))
  unfold PSLimit.pairD
  rw [← integral_sub hi hj]
  have hh := tail_product_cap hz hX (by positivity:0 ≤ 2*Real.sqrt e)
    (int_survive_prod X hR (hf 1)) he
  simp only [f,mul_sub] at hh
  exact hh.trans (mul_le_of_le_one_left (by positivity) hw)

def mergeD (X:α → ℝ≥0) (R:Deck α) (x:Chip α) (r:ℝ) : ℝ :=
  (deckD X ((x+x) ::ₘ R) - deckD X (x ::ₘ x ::ₘ R))/r^2

lemma Sample.mergeD_eq (hx:Sample X x r) (hR:Valid R) :
    mergeD X R x r = pairD X R (normChip x r) (normChip x r) := by
  rw [mergeD,deckD_join X hR hx.legal hx.legal hx.joint,pairD,
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [normChip,tail_smul]
  ring

lemma regularD (hX:∀ i, X i ≤ 1) (hR:Valid R)
    (hx:Sample X x r) (hy:Sample X y s) (hg:Near X x r y s e) :
    |mergeD X R x r - mergeD X R y s| ≤ 4*Real.sqrt e := by
  rw [hx.mergeD_eq hR,hy.mergeD_eq hR]
  have hh := hg.pairD hx hy hX hR hx.norm_nn hx.norm_le
  have hl := hg.pairD hx hy hX hR hy.norm_nn hy.norm_le
  rw [pairD_comm X R (normChip y s) (normChip x r)] at hl
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hl).trans_eq (by ring))

end Tail

section Price

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z:Chip α}
  {R:Deck α} {M t a b c e r s u d η ρ K:ℝ}

def twinCost (X:α → ℝ≥0) (ρ c:ℝ) (R:Deck α) (x:Chip α) (r:ℝ) : ℝ :=
  (deckLoss X ρ c ((x+x) ::ₘ R) - deckLoss X ρ c (x ::ₘ x ::ₘ R))/(2*r^2)

lemma twinCost_eq (X:α → ℝ≥0) (ρ c:ℝ) (R:Deck α) (x:Chip α) (r:ℝ) :
    twinCost X ρ c R x r = (mergeV X c R x r - ρ*mergeD X R x r)/2 := by
  unfold twinCost deckLoss mergeV mergeD
  ring

lemma twinCost_rescale (X:α → ℝ≥0) (ρ c:ℝ) (R:Deck α) (x:Chip α)
    (r u:ℝ) (hu:0 < u) :
    twinCost X ρ c R x r = u^2*twinCost X ρ c R x (u*r) := by
  unfold twinCost
  rw [mul_pow,← mul_div_assoc, mul_left_comm (2:ℝ),mul_div_mul_left _ _ (by positivity:0 < u^2).ne']

def priceCap (M c ρ:ℝ) : ℝ := 1 + bulk M c + ρ

lemma priceCap_ge (hM:0 ≤ M) (hc:0 < c) (hρ:0 ≤ ρ) : 1 ≤ priceCap M c ρ :=
  (le_add_of_nonneg_right (bulk_pos hM hc).le).trans (le_add_of_nonneg_right hρ)

lemma Room.loss_join (h:Room X R M) (hx:Legal x) (hy:Legal y) (hxy:Legal (x+y))
    (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1) :
    |deckLoss X ρ c ((x+y) ::ₘ R) - deckLoss X ρ c (x ::ₘ y ::ₘ R)| ≤
      2*priceCap M c ρ*weight X x*weight X y := by
  rw [deckLoss,deckLoss,sub_sub_sub_comm,← mul_sub,add_sub_add_right_eq_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hρ]
  have hv := h.join_change hc le_rfl hc' hx hy hxy
  have hd := deckD_join_bound h.grid h.valid hx hy hxy
  refine (add_le_add hv (mul_le_mul_of_nonneg_left hd hρ)).trans ?_
  unfold priceCap
  have he := mul_nonneg (weight_nn X hx.1) (weight_nn X hy.1)
  linarith only [he,mul_nonneg hρ he]

lemma Room.twinCost_bound (h:Room X R M) (hx:Sample X x r) (hρ:0 ≤ ρ)
    (hc:0 < c) (hc':c ≤ 1) :
    |twinCost X ρ c R x r| ≤ priceCap M c ρ := by
  have hr := hx.pos
  have hk := zero_le_one.trans (priceCap_ge h.nn hc hρ)
  rw [twinCost,abs_div,abs_of_pos (by positivity:0 < 2*r^2),div_le_iff₀ (by positivity)]
  refine (h.loss_join hx.legal hx.legal hx.joint hρ hc hc').trans ?_
  rw [mul_assoc (2*priceCap M c ρ),sq r,mul_left_comm (priceCap M c ρ) 2,
    ← mul_assoc 2 (priceCap M c ρ)]
  exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (weight_nn X hx.legal.1) hx.size)
    (by positivity)

lemma regular_twinCost (M:ℝ) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1/4) (he:0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ {α:Type} [Fintype α] {X:α → ℝ≥0} {R:Deck α}
      {x y:Chip α} {r s:ℝ}, Room X R M → Sample X x r → Sample X y s →
      r ≤ d → s ≤ d → Near X x r y s d →
      |twinCost X ρ c R x r - twinCost X ρ c R y s| ≤ e := by
  obtain ⟨l,hl,hv⟩ := regularV M hc hc' he
  obtain ⟨d,hd,hdl,hsmall⟩ := small_value
    (f := fun t => ρ * (4*Real.sqrt t)) (by fun_prop) (by simpa using he) hl
  refine ⟨d,hd,?_⟩
  intro α inst X R x y r s h hx hy hr hs hg
  rw [twinCost_eq,twinCost_eq,← sub_div,sub_sub_sub_comm,← mul_sub,abs_div,
    abs_of_pos (by norm_num:(0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hρ]
  have hh := hv h hx hy (hr.trans hdl) (hs.trans hdl) (hg.raise hdl)
  exact (add_le_add hh ((mul_le_mul_of_nonneg_left (regularD h.grid h.valid hx hy hg)
    hρ).trans hsmall.le)).trans_eq (by ring)

end Price

section Context

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z W:Chip α}
  {A B R H P:Deck α} {M t a b c e r s u d η ρ K γ:ℝ} {J:Deck α → ℝ}

/-- The fixed labels H and the total mass profile W of the remaining ones. -/
structure Frame (X:α → ℝ≥0) (H:Deck α) (W:Chip α) (M:ℝ) : Prop where
  grid : ∀ i, X i ≤ 1
  valid : Valid H
  positive : 0 ≤ W
  cap : weight X H.sum + weight X W ≤ M

lemma Frame.weight_le (h:Frame X H W M) : weight X W ≤ M :=
  (le_add_of_nonneg_left (weight_nn X h.valid.sum_nn)).trans h.cap

lemma Frame.nn (h:Frame X H W M) : 0 ≤ M :=
  (weight_nn X h.positive).trans h.weight_le

lemma Frame.trim (h:Frame X H W M) (γ:ℝ) : Frame X H (cut X γ W) M :=
  ⟨h.grid,h.valid,cut_nn X γ h.positive,
    (add_le_add_right (weight_mono X (cut_le X γ h.positive)) _).trans h.cap⟩

lemma Frame.with_probes (h:Frame X H W M) (hp:Valid P) (hw:weight X P.sum ≤ 2) :
    Frame X (P+H) W (M+2) := by
  refine ⟨h.grid,hp.add h.valid,h.positive,?_⟩
  rw [Multiset.sum_add,weight_add]
  linarith only [h.cap,hw]

lemma Frame.all (h:Frame X H W M) (ha:Valid A) (he:A.sum = W) :
    Room X (H+A) M := by
  refine ⟨h.grid,h.valid.add ha,?_⟩
  rw [Multiset.sum_add,he,weight_add]
  exact h.cap

lemma Frame.rest (h:Frame X H W M) (ha:Small X d (z ::ₘ B))
    (he:z + B.sum = W) : Room X (H+B) M := by
  have hh := small_cons.mp ha
  refine ⟨h.grid,h.valid.add hh.2.valid,?_⟩
  rw [Multiset.sum_add,weight_add]
  refine le_trans (add_le_add_right (weight_mono X ?_) _) h.cap
  rw [← he]
  exact le_add_of_nonneg_left hh.1.1.1

def BothMerge (X:α → ℝ≥0) (d:ℝ) (W:Chip α) (J:Deck α → ℝ) (K:ℝ) : Prop :=
  ∀ (x y:Chip α) (B:Deck α), 0 ≤ x → 0 ≤ y →
    Small X d ((x+y) ::ₘ B) → (x+y) + B.sum = W →
    |J ((x+y) ::ₘ B) - J (x ::ₘ y ::ₘ B)| ≤ 2*K*weight X x*weight X y

lemma BothMerge.pos (h:BothMerge X d W J K) : MergeLe X d W (fun _ => True) J K :=
  fun x y B hx hy _ _ ha he => (abs_le.mp (h x y B hx hy ha he)).2

lemma BothMerge.neg (h:BothMerge X d W J K) :
    MergeLe X d W (fun _ => True) (fun R => -J R) K := by
  intro x y B hx hy _ _ ha he
  linarith only [(abs_le.mp (h x y B hx hy ha he)).1]

lemma BothMerge.raise (h:BothMerge X d W J K) (hk:K ≤ a) : BothMerge X d W J a := by
  intro x y B hx hy ha he
  exact (h x y B hx hy ha he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by gcongr) (weight_nn X hx)) (weight_nn X hy))

lemma Legal.pair (h:Legal (x+y)) (hx:0 ≤ x) (hy:0 ≤ y) : Legal x ∧ Legal y :=
  ⟨⟨hx,(total_mono (le_add_of_nonneg_right hy)).trans h.2⟩,
    ⟨hy,(total_mono (le_add_of_nonneg_left hx)).trans h.2⟩⟩

lemma Frame.loss (h:Frame X H W M) (d:ℝ) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1) :
    BothMerge X d W (fun R => deckLoss X ρ c (H+R)) (priceCap M c ρ) := by
  intro x y B hx hy ha he
  have hxy := (small_cons.mp ha).1.1
  have hl := hxy.pair hx hy
  simp only [Multiset.add_cons]
  exact (h.rest ha he).loss_join hl.1 hl.2 hxy hρ hc hc'

lemma Frame.cost (h:Frame X H W M) (d:ℝ) :
    BothMerge X d W (fun R => deckD X (H+R)) 1 := by
  intro x y B hx hy ha he
  have hxy := (small_cons.mp ha).1.1
  have hl := hxy.pair hx hy
  simp only [Multiset.add_cons]
  refine (deckD_join_bound h.grid (h.rest ha he).valid hl.1 hl.2 hxy).trans ?_
  linarith only [mul_nonneg (weight_nn X hx) (weight_nn X hy)]

lemma exists_copies_small (X:α → ℝ≥0) (hw:0 ≤ W) (hd:0 < d) :
    ∃ k : ℕ, 0 < k ∧ Small X d (copies k W) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (max (total W) (weight X W/d)))
  obtain ⟨hk,ht,hu⟩ := (max_lt_iff.mp hk).imp_right (max_lt_iff.mp)
  have hk' : 0 < k := by exact_mod_cast hk
  refine ⟨k,hk',?_⟩
  have hh : Small X d (balanced k ({W} : Deck α)) :=
    balanced_small (by simpa) hk' (by simpa using ht.le)
      (by simpa [mul_comm d] using ((div_lt_iff₀ hd).mp hu).le)
  simpa [balanced] using hh

lemma BothMerge.compare (h:BothMerge X d W J K) (hk:0 ≤ K) {n:ℕ} (hn:0 < n)
    (hs:Small X d (copies n W)) (ha:Small X d A) (he:A.sum = W) (hne:A ≠ 0) :
    |J A - J (copies n W)| ≤ 2*K*d*weight X W := by
  have hp : ClosedMix (fun _:Chip α => True) := ⟨trivial,by simp,by simp⟩
  have hb : balanced n A = copies n W := by
    rw [balanced,if_neg (mt Multiset.card_eq_zero.mp hne),he]
  have hs' : Small X d (balanced n A) := hb.symm ▸ hs
  have hl := rebalance hk hk hp (A := A) (B := 0) (fun _ _ => trivial) hn
    (by simpa) hs' (by simpa) h.pos h.neg
  have hu := rebalance hk hk hp (A := A) (B := 0) (fun _ _ => trivial) hn
    (by simpa) hs' (by simpa) h.neg (by simpa only [neg_neg] using h.pos)
  have h₁ := squares_small ha
  have h₂ := squares_small hs
  rw [copies_squares X hn,copies_sum hn] at h₂
  rw [he] at h₁
  simp only [hb,he,add_zero] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl,hu,mul_le_mul_of_nonneg_left h₁ hk,
    mul_le_mul_of_nonneg_left h₂ hk]

lemma loss_increment (hg:∀ i, X i ≤ 1) (hR:Valid R) (hz:Legal z) (hc:0 ≤ c)
    (hρ:0 ≤ ρ) :
    |deckLoss X ρ c R - deckLoss X ρ c (z ::ₘ R)| ≤ (1+ρ)*weight X z := by
  rw [abs_sub_comm,deckLoss,deckLoss,sub_sub_sub_comm,← mul_sub,add_sub_add_right_eq_sub]
  have hh := gain_bound hg hR hz hc
  unfold gain at hh
  have hd := deckD_increment hg hR hz
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hh.1,abs_of_nonneg (mul_nonneg hρ hd.1),add_mul,one_mul]
  exact add_le_add hh.2 (mul_le_mul_of_nonneg_left hd.2 hρ)

lemma cut_bonus_bound (X:α → ℝ≥0) (hz:0 ≤ z) (hγ:0 ≤ γ) (hγ':γ ≤ 1)
    (ht:0 ≤ t) :
    bonus X z t - bonus X (cut X γ z) t ≤ γ*weight X z := by
  rw [bonus,bonus,show (cut X γ z).1 = z.1 from rfl,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,weight,mul_add,Finset.mul_sum]
  refine le_add_of_nonneg_of_le (mul_nonneg hγ hz.1) (Finset.sum_le_sum fun i _ => ?_)
  change z.2 i * _ - (if γ ≤ fourth (X i:ℝ) then z.2 i else 0)*_ ≤ γ*(z.2 i*fourth (X i:ℝ))
  have hi := fourth_nn (X i:ℝ)
  rw [mul_left_comm γ]
  split_ifs with h
  · rw [sub_self]
    exact mul_nonneg (hz.2 i) (mul_nonneg hγ hi)
  have he := (lt_of_not_ge h).le
  have hh : fourth (X i:ℝ) ^ 3 ≤ γ :=
    le_trans (by simpa using pow_le_pow_of_le_one hi (he.trans hγ') (by decide:1 ≤ 3)) he
  rw [zero_mul,sub_zero]
  refine mul_le_mul_of_nonneg_left (max_le ((sub_le_self _ ht).trans ?_)
    (mul_nonneg hγ hi)) (hz.2 i)
  simpa only [← pow_succ,fourth_pow (X i).coe_nonneg] using mul_le_mul_of_nonneg_right hh hi

lemma cut_value_bound (hg:∀ i, X i ≤ 1) (hH:Valid H) (ha:Valid A)
    (hc:0 < c) (hγ:0 ≤ γ) (hγ':γ ≤ 1) :
    deckV X (H+A) c - deckV X (H + A.map (cut X γ)) c ≤ γ*weight X A.sum := by
  induction A using Multiset.induction_on generalizing H with
  | empty => simp
  | cons z A ih =>
    obtain ⟨hz,ha⟩ := valid_cons.mp ha
    have h := ih (hH.cons (hz.cut_of X γ)) ha
    have hR : Room X (H+A) (weight X (H+A).sum) := ⟨hg,hH.add ha,le_rfl⟩
    have hl := hR.gain_compare hz (hz.cut_of X γ) zero_le_one le_rfl
      (mul_nonneg hγ (weight_nn X hz.1)) (fun v hv => by
        rw [one_mul]; exact cut_bonus_bound X hz.1 hγ hγ' hv) hc
    rw [one_mul,gain,gain] at hl
    simp only [Multiset.cons_add] at h
    rw [Multiset.map_cons, Multiset.add_cons,Multiset.add_cons,Multiset.sum_cons,weight_add]
    linarith only [h,hl]

lemma cut_cost_le (X:α → ℝ≥0) (hH:Valid H) (ha:Valid A) (γ:ℝ) :
    deckD X (H + A.map (cut X γ)) ≤ deckD X (H+A) := by
  induction A using Multiset.induction_on generalizing H with
  | empty => simp
  | cons z A ih =>
    obtain ⟨hz,ha⟩ := valid_cons.mp ha
    have h := ih (hH.cons (hz.cut_of X γ)) ha
    simp only [Multiset.cons_add] at h
    rw [Multiset.map_cons, Multiset.add_cons,Multiset.add_cons]
    refine le_trans h (sub_le_sub_iff_right (deckD X (H+A)) |>.mp ?_)
    have hv := hH.add ha
    rw [deckD_gain X hv (hz.cut_of X γ),deckD_gain X hv hz]
    refine add_le_add le_rfl (integral_mono (int_survive_prod X hv
      (tail_int X (cut_nn X γ hz.1) _ _)) (int_survive_prod X hv (tail_int X hz.1 _ _)) ?_)
    intro t
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (survive_range X t hv).1
    exact mul_le_mul_of_nonneg_right ((cut_le X γ hz.1).2 i) (by split_ifs <;> simp)

lemma cut_loss_abs (hg:∀ i, X i ≤ 1) (hH:Valid H) (ha:Valid A)
    (hw:weight X A.sum ≤ M) (hc:0 < c) (hρ:0 ≤ ρ)
    (hγ:0 ≤ γ) (hγ':γ ≤ 1) (hd:γ ≤ d) :
    |deckLoss X ρ c (H+A) - deckLoss X ρ c (H + A.map (cut X γ))| ≤ (M+ρ)*d := by
  have hn := (weight_nn X ha.sum_nn).trans hw
  have hh : γ^4 ≤ d :=
    le_trans (by simpa using pow_le_pow_of_le_one hγ hγ' (by decide:1 ≤ 4)) hd
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [deckLoss_cut X c γ hρ hH ha,mul_le_mul_of_nonneg_left hh hρ,
      mul_nonneg hn (hγ.trans hd)]
  unfold deckLoss
  linarith only [cut_value_bound hg hH ha hc hγ hγ',
    mul_le_mul hd hw (weight_nn X ha.sum_nn) (hγ.trans hd),
    mul_le_mul_of_nonneg_left (cut_cost_le X hH ha γ) hρ,mul_nonneg hρ (hγ.trans hd)]

/-- A common reference background for all rearrangements, before or after trimming. -/
def widthCost (M c ρ:ℝ) : ℝ :=
  (1+ρ) + (M+ρ) + 2*priceCap (M+2) c ρ*M

lemma Frame.common (h:Frame X H W M) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1)
    (hγ:0 ≤ γ) (hγ':γ ≤ d) (hd:d ≤ 1) {n:ℕ} (hn:0 < n)
    (hs:Small X d (copies n (cut X γ W)))
    (ha:Small X d (z ::ₘ B)) (he:z + B.sum = W ∨ z + B.sum = cut X γ W)
    (hp:Valid P) (hw:weight X P.sum ≤ 2) :
    |deckLoss X ρ c (P+(H+B)) - deckLoss X ρ c (P+(H+copies n (cut X γ W)))| ≤
      widthCost M c ρ*d := by
  have hv := (h.with_probes hp hw).trim γ
  have hs₀ := small_cons.mp ha
  have hM := h.nn
  have hk := zero_le_one.trans (priceCap_ge (by linarith:0 ≤ M+2) hc hρ)
  have hd' := hγ.trans hγ'
  have hb (C:Deck α) (hC:Small X d C) (hW:C.sum = cut X γ W) (hne:C ≠ 0) :=
    ((hv.loss d hρ hc hc').compare hk hn hs hC hW hne).trans
      (mul_le_mul_of_nonneg_left (h.trim γ).weight_le (by positivity))
  have hi := (loss_increment h.grid ((hp.add h.valid).add hs₀.2.valid) hs₀.1.1 hc.le hρ).trans
    (mul_le_mul_of_nonneg_left hs₀.1.2 (by positivity))
  have h₀ : (z ::ₘ B).sum = z + B.sum := Multiset.sum_cons _ _
  rw [← add_assoc,← add_assoc,widthCost]
  rw [← Multiset.add_cons] at hi
  refine (abs_sub_le _ _ _).trans ((add_le_add (d := (M+ρ)*d + 2*priceCap (M+2) c ρ*d*M) hi ?_).trans_eq ?_)
  · show |deckLoss X ρ c (P+H+(z ::ₘ B)) - deckLoss X ρ c (P+H+copies n (cut X γ W))| ≤
        (M+ρ)*d + 2*priceCap (M+2) c ρ*d*M
    rcases he with he|he
    · have hl := cut_loss_abs (M := M) h.grid (hp.add h.valid) ha.valid
        (by rw [h₀,he]; exact h.weight_le) hc hρ hγ (hγ'.trans hd) hγ'
      exact (abs_sub_le _ _ _).trans (add_le_add hl (hb _ (ha.cut_of γ)
        (by rw [cut_sum,h₀,he]) (by simp)))
    exact (hb _ ha (h₀.trans he) (by simp)).trans (le_add_of_nonneg_left (by positivity))
  ring

lemma Frame.common_probe (h:Frame X H W M) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1)
    (hγ:0 ≤ γ) (hγ':γ ≤ d) (hd:d ≤ 1) {n:ℕ} (hn:0 < n)
    (hs:Small X d (copies n (cut X γ W)))
    (ha:Small X d (z ::ₘ B)) (he:z + B.sum = W ∨ z + B.sum = cut X γ W)
    (hx:Sample X x r) (hr:r ≤ 1) (hw:widthCost M c ρ*d ≤ e*r^2) :
    |twinCost X ρ c (H+B) x r - twinCost X ρ c (H+copies n (cut X γ W)) x r| ≤ e := by
  have hh {P:Deck α} := h.common (P := P) hρ hc hc' hγ hγ' hd hn hs ha he
  have hi := hh (P := (x+x) ::ₘ 0) (valid_cons.mpr ⟨hx.joint,by simp [Valid]⟩)
    (by rw [Multiset.sum_cons,Multiset.sum_zero,add_zero,weight_add]; linarith only [hx.size,hr])
  have hj := hh (P := x ::ₘ x ::ₘ 0)
    (valid_cons.mpr ⟨hx.legal,valid_cons.mpr ⟨hx.legal,by simp [Valid]⟩⟩)
    (by rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_zero,add_zero,weight_add]
        linarith only [hx.size,hr])
  simp only [Multiset.cons_add,zero_add] at hi hj
  have hr' := hx.pos
  rw [twinCost,twinCost,← sub_div,sub_sub_sub_comm,abs_div,abs_of_pos (by positivity:0 < 2*r^2),
    div_le_iff₀ (by positivity)]
  exact (abs_sub _ _).trans ((add_le_add (hi.trans hw) (hj.trans hw)).trans_eq (by ring))

end Context

section Classes

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z W:Chip α}
  {A B R H P:Deck α} {M t a b c e r s u d η ρ K γ:ℝ} {J:Deck α → ℝ}

/-- A common modulus for the excess payoff of all nonnegative profiles. -/
lemma bonus_change (X:α → ℝ≥0) (hz:0 ≤ z)
    (ha:0 ≤ a) (hab:a ≤ b) :
    bonus X z a - bonus X z b ≤ weight X z * fourth (b-a)^3 := by
  rw [bonus,bonus,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    weight,add_mul,Finset.sum_mul]
  refine le_add_of_nonneg_of_le (mul_nonneg hz.1 (pow_nonneg (fourth_nn _) _))
    (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mark_min (X i).coe_nonneg
    (sub_nonneg.mpr hab))) (hz.2 i)
  refine le_min ((sub_le_self _ (le_max_right _ _)).trans
    (max_le (sub_le_self _ ha) (X i).coe_nonneg)) ?_
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [le_max_left ((X i:ℝ)-b) 0])
    (add_nonneg (sub_nonneg.mpr hab) (le_max_right _ _))

lemma bonus_clamp (hg:∀ i, X i ≤ 1) (z:Chip α) (t:ℝ) :
    bonus X z (min t 1) = bonus X z t := by
  rcases le_total t 1 with ht|ht
  · rw [min_eq_left ht]
  rw [min_eq_right ht,bonus,bonus]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : (X i:ℝ) ≤ 1 := by exact_mod_cast hg i
  rw [max_eq_right (sub_nonpos.mpr hh),max_eq_right (sub_nonpos.mpr (hh.trans ht))]

def tick (n:ℕ) (v:ℝ) : Fin (n+1) :=
  ⟨⌊min v 1*n⌋₊,Nat.lt_succ_iff.mpr (Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right _ _)))⟩

def level {n:ℕ} (j:Fin (n+1)) : ℝ := (j.val:ℝ)/n

variable {n:ℕ}

lemma tick_bounds (hn:0 < n) (ht:0 ≤ t) (ht':t ≤ 1) :
    level (tick n t) ≤ t ∧ t - level (tick n t) ≤ 1/(n:ℝ) := by
  simp only [level,tick,min_eq_left ht']
  have hn' : 0 < (n:ℝ) := by positivity
  refine ⟨(div_le_iff₀ hn').mpr (Nat.floor_le (by positivity)),?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn',add_comm]
  exact (Nat.lt_floor_add_one _).le

lemma tick_approx (hg:∀ i, X i ≤ 1) (hz:0 ≤ z)
    (hn:0 < n) (ht:0 ≤ t) :
    |bonus X z t - bonus X z (level (tick n t))| ≤
      fourth (1/(n:ℝ))^3 * weight X z := by
  have he := tick_bounds hn (le_min ht zero_le_one) (min_le_right t 1)
  simp only [tick,min_assoc,min_self] at he
  change level (tick n t) ≤ min t 1 ∧ min t 1 - level (tick n t) ≤ _ at he
  rw [← bonus_clamp hg z t,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (bonus_anti X hz he.1)),mul_comm]
  exact (bonus_change X hz (by unfold level; positivity) he.1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fourth_nn _) (fourth_mono he.2) 3)
      (weight_nn X hz))

abbrev Pattern (n:ℕ) := Fin (n+1) → Fin (n+1)

def coding (X:α → ℝ≥0) (n:ℕ) (z:Chip α) : Pattern n :=
  fun i => tick n (bonus X z (level i) / weight X z)

def meshError (n:ℕ) : ℝ := fourth (1/(n:ℝ))^3 + 1/(n:ℝ)

def fits (X:α → ℝ≥0) (p:Pattern n) (z:Chip α) : Prop :=
  ∀ t, 0 ≤ t → |bonus X z t - level (p (tick n t)) * weight X z| ≤ meshError n * weight X z

lemma fits.closed (X:α → ℝ≥0) (p:Pattern n) : ClosedMix (fits X p) := by
  constructor
  · intro t _
    simp [bonus]
  · intro x y hx hy t ht
    rw [bonus_add,weight_add,mul_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hx t ht) (hy t ht))
  intro x a ha hx t ht
  rw [bonus_smul,weight_smul,mul_left_comm (level _),← mul_sub,abs_mul,abs_of_nonneg ha,
    mul_left_comm (meshError _)]
  exact mul_le_mul_of_nonneg_left (hx t ht) ha

lemma fits_coding (hg:∀ i, X i ≤ 1) (hz:Legal z) (hn:0 < n) :
    fits X (coding X n z) z := by
  intro t ht
  have hw := weight_nn X hz.1
  let v := level (tick n t)
  have hv : 0 ≤ v := by unfold v level; positivity
  have hb := bonus_cap hg hz hv
  have h₀ := bonus_nn X hz.1 v
  have he : |bonus X z v - level (coding X n z (tick n t))*weight X z| ≤ 1/(n:ℝ)*weight X z := by
    rcases hw.eq_or_lt with h|h
    · have h' := le_antisymm (hb.trans h.ge) h₀
      rw [← h,h']
      simp
    have hh := tick_bounds hn (div_nonneg h₀ hw) ((div_le_one h).mpr hb)
    have hu := mul_le_mul_of_nonneg_right hh.2 hw
    have hl := mul_le_mul_of_nonneg_right hh.1 hw
    rw [sub_mul,div_mul_cancel₀ _ h.ne'] at hu
    rw [div_mul_cancel₀ _ h.ne'] at hl
    exact (abs_of_nonneg (sub_nonneg.mpr hl)).trans_le hu
  rw [meshError,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (tick_approx hg hz.1 hn ht) he)

lemma fits.close {p:Pattern n} (hx:fits X p x) (hy:fits X p y)
    (hx':0 < weight X x) (hy':0 < weight X y) :
    Near X x (weight X x) y (weight X y) (2*meshError n) := by
  have hh {z:Chip α} (hz:fits X p z) (hz':0 < weight X z) (v:ℝ) (hv:0 ≤ v) :
      |bonus X z v/weight X z - level (p (tick n v))| ≤ meshError n := by
    rw [div_sub' hz'.ne',abs_div,abs_of_pos hz',div_le_iff₀ hz']
    rw [mul_comm (weight X z) (level _)]
    exact hz v hv
  intro v hv
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (hh hx hx' v hv) ((abs_sub_comm _ _).trans_le (hh hy hy' v hv)))

/-- A finite family of cones with small diameter after normalization. -/
structure Grouping (X:α → ℝ≥0) (k:ℕ) (u:ℝ) where
  group : Chip α → Fin k
  test : Fin k → Chip α → Prop
  closed : ∀ i, ClosedMix (test i)
  member : ∀ z, Legal z → test (group z) z
  close : ∀ {i x y}, test i x → test i y → 0 < weight X x → 0 < weight X y →
    Near X x (weight X x) y (weight X y) u

lemma finite_classes (hu:0 < u) :
    ∃ k : ℕ, 0 < k ∧ ∀ {α:Type} [Fintype α] {X:α → ℝ≥0}, (∀ i, X i ≤ 1) →
      Nonempty (Grouping X k u) := by
  have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he : Tendsto (fun n:ℕ => 2 * meshError n) atTop (𝓝 0) := by
    simpa [meshError,fourth] using (((ht.sqrt.sqrt.pow 3).add ht).const_mul 2)
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (gt_mem_nhds hu))).exists
  let f := Fintype.equivFin (Pattern n)
  refine ⟨Fintype.card (Pattern n),Fintype.card_pos,?_⟩
  intro α inst X hg
  refine ⟨⟨fun z => f (coding X n z),fun i => fits X (f.symm i),fun _ => fits.closed _ _,
    ?_,fun hx hy hx' hy' => (fits.close hx hy hx' hy').raise hn'.le⟩⟩
  intro z hz
  simp only [Equiv.symm_apply_apply]
  exact fits_coding hg hz hn

end Classes

section Probe

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z W:Chip α}
  {A B R H P:Deck α} {M t a b c e r s u d η ρ K γ:ℝ} {J:Deck α → ℝ}

/-- The fraction of the label's weight retained by the truncation. -/
def fraction (X:α → ℝ≥0) (γ:ℝ) (z:Chip α) : ℝ :=
  weight X (cut X γ z)/weight X z

lemma fraction_range (X:α → ℝ≥0) (γ:ℝ) (hz:0 ≤ z) :
    0 ≤ fraction X γ z ∧ fraction X γ z ≤ 1 := by
  have h := weight_nn X hz
  have hn := weight_nn X (cut_nn X γ hz)
  refine ⟨div_nonneg hn h,?_⟩
  rcases h.eq_or_lt with he|he
  · simp [fraction,← he]
  exact (div_le_one he).mpr (weight_mono X (cut_le X γ hz))

lemma fraction_mul (X:α → ℝ≥0) (γ:ℝ) (hz:0 ≤ z) :
    fraction X γ z * weight X z = weight X (cut X γ z) := by
  have h := weight_nn X hz
  rcases h.eq_or_lt with he|he
  · rw [← he,mul_zero]
    exact (weight_nn X (cut_nn X γ hz)).antisymm
      ((weight_mono X (cut_le X γ hz)).trans he.ge)
  exact div_mul_cancel₀ _ he.ne'

lemma near_cut (X:α → ℝ≥0) (hz:0 ≤ z) (hw:0 < weight X z)
    (hγ:0 ≤ γ) (hγ':γ ≤ 1) :
    Near X z (weight X z) (cut X γ z) (weight X z) γ := by
  intro v hv
  rw [← sub_div,abs_div,abs_of_pos hw,abs_of_nonneg
    (sub_nonneg.mpr (bonus_mono X (cut_le X γ hz) v)),div_le_iff₀ hw]
  exact cut_bonus_bound X hz hγ hγ' hv

lemma Near.dilate (h:Near X x r y s e) (ha:0 < a) :
    Near X x r (a • y) (a*s) e := by
  intro v hv
  rw [bonus_smul,mul_div_mul_left _ _ ha.ne']
  exact h v hv

lemma Near.trimmed (h:Near X (cut X γ z) (weight X (cut X γ z)) x s e) (hz:0 ≤ z)
    (hw:0 < weight X z) (hcut:0 < weight X (cut X γ z)) (hγ:0 ≤ γ)
    (hγ':γ ≤ 1) :
    Near X z (weight X z) (fraction X γ z • x) s (γ+e) := by
  refine (near_cut X hz hw hγ hγ').swap ?_
  intro v hv
  have hf := fraction_range X γ hz
  have ht := (mul_le_mul_of_nonneg_left (h v hv) hf.1).trans
    (mul_le_of_le_one_left h.nn hf.2)
  rw [← abs_of_nonneg hf.1,← abs_mul,mul_sub,← mul_div_assoc,← mul_div_assoc] at ht
  rw [bonus_smul]
  rw [show fraction X γ z * bonus X (cut X γ z) v / weight X (cut X γ z) =
    bonus X (cut X γ z) v / weight X z by unfold fraction; field_simp] at ht
  exact ht

lemma exists_probe (X:α → ℝ≥0) (hz:0 ≤ z) (hw:0 < weight X z)
    (hu:0 < u) (hu':u ≤ 1) {s:ℝ} (hs:0 < s) (hs':2*s ≤ u) :
    ∃ x : Chip α, Sample X x s ∧ Near X z (weight X z) x s u := by
  let a := s / weight X z
  have ha : 0 < a := div_pos hs hw
  have he : a * weight X z = s := div_mul_cancel₀ _ hw.ne'
  let x := a • cut X u z
  have hx : 0 ≤ x := smul_nonneg ha.le (cut_nn X u hz)
  have hc : weight X x ≤ s := by
    unfold x
    rw [weight_smul]
    exact (mul_le_mul_of_nonneg_left (weight_mono X (cut_le X u hz)) ha.le).trans_eq he
  have ht : u*total x ≤ s := by
    refine le_trans ?_ hc
    unfold x
    rw [total_smul,weight_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cut_total X u hz) ha.le
  have ht' : total x + total x ≤ 1 := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [ht,hs']
  have hj : Legal (x+x) := ⟨add_nonneg hx hx,by rwa [total_add]⟩
  have hh := (near_cut X hz hw hu.le hu').dilate ha
  rw [he] at hh
  exact ⟨x,⟨(hj.pair hx hx).1,hj,hs,hc⟩,hh⟩

lemma Sample.shrink (h:Sample X x r) (ha:0 ≤ a) (ha':a ≤ 1) :
    Sample X (a • x) r := by
  refine ⟨h.legal.shrink ha ha',?_,h.pos,?_⟩
  · rw [← smul_add]
    exact h.joint.shrink ha ha'
  rw [weight_smul]
  exact (mul_le_of_le_one_left (weight_nn X h.legal.1) ha').trans h.size

lemma Sample.dilate (h:Sample X x r) (ha:0 < a) (ha':a ≤ 1) :
    Sample X (a • x) (a*r) := by
  have hx := h.shrink ha.le ha'
  exact ⟨hx.legal,hx.joint,mul_pos ha h.pos,by rw [weight_smul]
                                               exact mul_le_mul_of_nonneg_left h.size ha.le⟩

def sameRay (z x:Chip α) : Prop := ∃ a : ℝ, 0 ≤ a ∧ x = a • z

omit [Fintype α] in
lemma ray_closed (z:Chip α) : ClosedMix (sameRay z) := by
  refine ⟨⟨0,le_rfl,by rw [zero_smul]⟩,?_,?_⟩
  · rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,add_nonneg ha hb,(add_smul a b z).symm⟩
  rintro x b hb ⟨a,ha,rfl⟩
  exact ⟨b*a,mul_nonneg hb ha,(smul_smul _ _ _)⟩

omit [Fintype α] in
lemma ray_self (z:Chip α) : sameRay z z := ⟨1,zero_le_one,(one_smul _ _).symm⟩

lemma sameRay.near (h:sameRay z x) (hx:0 < weight X x) :
    Near X x (weight X x) z (weight X z) 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  have ht : a ≠ 0 := fun he => by simp [he] at hx
  intro v _
  rw [bonus_smul,weight_smul,mul_div_mul_left _ _ ht,sub_self,abs_zero]

end Probe

section Calibration

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z W:Chip α}
  {A B R H P:Deck α} {M t a b c e r s u d η ρ K γ:ℝ} {J:Deck α → ℝ}
variable {δ p q:ℝ} {n k:ℕ}

/-- The tolerances are chosen before the ground set or the distributions. -/
structure Tolerances (M c ρ δ u s d e:ℝ) : Prop where
  rate : 0 ≤ ρ
  time : 0 < c
  time_le : c ≤ 1
  discount : 0 < δ
  width : 0 < u
  width_le : u ≤ 1
  probe : 0 < s
  probe_le : 2*s ≤ u
  size : 0 < d
  size_le : d ≤ u
  error : 0 < e
  small : 2*e ≤ 1
  paid : 5*e ≤ δ^2
  narrow : widthCost M c ρ*d ≤ e*s^2
  smooth : ∀ {α:Type} [Fintype α] {X:α → ℝ≥0} {R:Deck α}
    {x y:Chip α} {r t:ℝ}, Room X R M → Sample X x r → Sample X y t →
    r ≤ u → t ≤ u → Near X x r y t (3*u) →
    |twinCost X ρ c R x r - twinCost X ρ c R y t| ≤ e

lemma choose_tolerances (M:ℝ) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1/4)
    (hδ:0 < δ) (hδ':δ ≤ 1/4) :
    ∃ u s d e : ℝ, Tolerances M c ρ δ u s d e := by
  let e := δ^2/8
  have he : 0 < e := by unfold e; positivity
  obtain ⟨l,hl,hreg⟩ := regular_twinCost M hρ hc hc' he
  let u := min 1 (l/3)
  have hu : 0 < u := by unfold u; positivity
  have hu' : 3*u ≤ l := by linarith only [show u ≤ l/3 from min_le_right _ _]
  obtain ⟨d,hd,hd',hw⟩ := small_value (f := fun t => widthCost M c ρ*t)
    (by fun_prop) (by rw [mul_zero]; positivity : widthCost M c ρ*0 < e*(u/2)^2) hu
  refine ⟨u,u/2,d,e,⟨hρ,hc,by linarith,hδ,hu,min_le_left _ _,half_pos hu,
    by linarith,hd,hd',he,?_,?_,hw.le,?_⟩⟩
  · unfold e
    nlinarith only [pow_le_pow_left₀ hδ.le hδ' 2]
  · unfold e
    linarith only [sq_nonneg δ]
  intro α inst X R x y r t h hx hy hr ht hn
  have hl' : u ≤ l := by linarith
  exact hreg h hx hy (hr.trans hl') (ht.trans hl') (hn.raise hu')

lemma Tolerances.probe_bound (h:Tolerances M c ρ δ u s d e) : s ≤ u :=
  by linarith only [h.probe,h.probe_le]

lemma Grouping.probe (g:Grouping X k u) (i:Fin k)
    (hu:0 < u) (hu':u ≤ 1) (hs:0 < s) (hs':2*s ≤ u) :
    ∃ y : Chip α, Sample X y s ∧
      ∀ z, Legal z → g.test i z → 0 < weight X z → Near X z (weight X z) y s (u+u) := by
  by_cases h : ∃ z, Legal z ∧ g.test i z ∧ 0 < weight X z
  · obtain ⟨z,hz,hg,hw⟩ := h
    obtain ⟨y,hy,hn⟩ := exists_probe X hz.1 hw hu hu' hs hs'
    exact ⟨y,hy,fun _ _ hp hw' => (g.close hp hg hw' hw).swap hn⟩
  exact ⟨0,⟨legal_zero,by simp,hs,by simpa using hs.le⟩,fun z hz hp hw => (h ⟨z,hz,hp,hw⟩).elim⟩

/-- A reference deck with which to compare all small mergers. -/
structure Calibration (X:α → ℝ≥0) (H:Deck α) (W:Chip α)
    (M c ρ δ u s d e γ:ℝ) (n:ℕ) : Prop where
  tol : Tolerances M c ρ δ u s d e
  frame : Frame X H W M
  trim : 0 < γ
  trim_le : γ ≤ d
  count : 0 < n
  small : Small X d (copies n (cut X γ W))

def standard (X:α → ℝ≥0) (H:Deck α) (W:Chip α) (γ:ℝ) (n:ℕ) :
    Deck α := H + copies n (cut X γ W)

lemma Calibration.room (h:Calibration X H W M c ρ δ u s d e γ n) :
    Room X (standard X H W γ n) M :=
  (h.frame.trim γ).all h.small.valid (copies_sum h.count _)

lemma Calibration.variation (h:Calibration X H W M c ρ δ u s d e γ n)
    (ha:Small X d ((x+x) ::ₘ B))
    (he:(x+x) + B.sum = W ∨ (x+x) + B.sum = cut X γ W)
    (hx:Sample X x (weight X x)) (hy:Sample X y s)
    (hg:Near X x (weight X x) y s (3*u)) :
    |twinCost X ρ c (H+B) x (weight X x) -
      twinCost X ρ c (standard X H W γ n) y s| ≤ 2*e := by
  have ht := h.tol
  have hr : Room X (H+B) M := he.elim (h.frame.rest ha) ((h.frame.trim γ).rest ha)
  have hw : weight X x ≤ u := by
    have hh := (small_cons.mp ha).1.2
    rw [weight_add] at hh
    linarith only [hh,ht.size_le,hx.pos]
  have hl := ht.smooth hr hx hy hw ht.probe_bound hg
  have hh := h.frame.common_probe ht.rate ht.time ht.time_le h.trim.le h.trim_le
    (ht.size_le.trans ht.width_le) h.count h.small ha he hy (ht.probe_bound.trans ht.width_le)
    ht.narrow
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hh).trans_eq (two_mul _).symm)

lemma Calibration.rescaled (h:Calibration X H W M c ρ δ u s d e γ n)
    (ha:Small X d ((x+x) ::ₘ B)) (he:(x+x) + B.sum = W)
    (hx:Sample X x (weight X x)) (hy:Sample X y s)
    (hb:0 < b) (hb':b ≤ 1) (hg:Near X x (weight X x) (b • y) s (3*u)) :
    b^2 * twinCost X ρ c (standard X H W γ n) y s - 3*e ≤
      twinCost X ρ c (H+B) x (weight X x) := by
  have ht := h.tol
  have hi := (abs_le.mp (h.variation ha (Or.inl he) hx (hy.shrink hb.le hb') hg)).1
  have hh := (abs_le.mp (ht.smooth h.room hy (hy.dilate hb hb') ht.probe_bound
    ((mul_le_of_le_one_left ht.probe.le hb').trans ht.probe_bound)
    (((Near.refl X y s).dilate hb).raise (by linarith only [ht.width])))).2
  rw [twinCost_rescale X ρ c _ (b • y) s b hb] at hi
  have h₀ : b^2 ≤ 1 := pow_le_one₀ hb.le hb'
  linarith only [hi,mul_le_mul_of_nonneg_left hh (sq_nonneg b),
    mul_le_of_le_one_left ht.error.le h₀]

/-- The factorization includes zero-weight labels. -/
lemma Frame.factor (h:Frame X H W M) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1)
    (hx:0 ≤ x) (ha:Small X d ((x+x) ::ₘ B)) (he:x+x+B.sum = W) :
    deckLoss X ρ c (H+((x+x) ::ₘ B)) - deckLoss X ρ c (H+(x ::ₘ x ::ₘ B)) =
      2 * twinCost X ρ c (H+B) x (weight X x) * weight X x * weight X x := by
  by_cases hw : weight X x = 0
  · have hh := h.loss d hρ hc hc' x x B hx hx ha he
    simpa only [hw,mul_zero,abs_nonpos_iff] using hh
  simp only [Multiset.add_cons,twinCost]
  field_simp

lemma Frame.debit (h:Frame X H W M) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1)
    {F:Chip α → Prop}
    (hu:∀ x B, Sample X x (weight X x) → F x → Small X d ((x+x) ::ₘ B) →
      x+x+B.sum = W → twinCost X ρ c (H+B) x (weight X x) ≤ p^2) :
    TwinLe X d W F (fun A => deckLoss X ρ c (H+A)) (p^2) := by
  intro x B hx hf ha he
  rw [h.factor hρ hc hc' hx ha he]
  rcases (weight_nn X hx).eq_or_lt with hw|hw
  · rw [← hw]; simp
  have hj := (small_cons.mp ha).1.1
  have hh := hu x B ⟨(hj.pair hx hx).1,hj,hw,le_rfl⟩ hf ha he
  gcongr

lemma Frame.credit (h:Frame X H W M) (hρ:0 ≤ ρ) (hc:0 < c) (hc':c ≤ 1)
    {F:Chip α → Prop}
    (hu:∀ x B, Sample X x (weight X x) → F x → Small X d ((x+x) ::ₘ B) →
      x+x+B.sum = W → p^2 ≤ twinCost X ρ c (H+B) x (weight X x)) :
    TwinLe X d W F (fun A => -deckLoss X ρ c (H+A)) (-(p^2)) := by
  intro x B hx hf ha he
  rw [← neg_sub_neg, neg_neg,neg_neg,← neg_sub,h.factor hρ hc hc' hx ha he]
  rcases (weight_nn X hx).eq_or_lt with hw|hw
  · rw [← hw]; simp
  have hj := (small_cons.mp ha).1.1
  have hh := hu x B ⟨(hj.pair hx hx).1,hj,hw,le_rfl⟩ hf ha he
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (weight X x))]

end Calibration

section Quote

variable {α:Type} [Fintype α] {X:α → ℝ≥0} {x y z W:Chip α}
  {A B R H P:Deck α} {M t a b c e r s u d η ρ K γ:ℝ} {J:Deck α → ℝ}
variable {δ p q:ℝ} {n k:ℕ}

/-- The factor retained after subtracting the allowed error. -/
def discounted (δ b p:ℝ) : ℝ := max (b*p-δ) 0

lemma discounted_nn (δ b p:ℝ) : 0 ≤ discounted δ b p := le_max_right _ _

lemma discounted_le (hδ:0 ≤ δ) (hp:0 ≤ p) (hb:b ≤ 1) :
    discounted δ b p ≤ p :=
  max_le ((sub_le_self _ hδ).trans (mul_le_of_le_one_left hp hb)) hp

lemma discounted_pos (hδ:0 < δ) (hp:0 ≤ p) (h:discounted δ b p ≠ 0) :
    0 < b ∧ 0 < p ∧ δ < b*p := by
  have hh : δ < b*p := by
    by_contra! hle
    exact h (max_eq_right (sub_nonpos.mpr hle))
  have hb : 0 < b := pos_of_mul_pos_left (hδ.trans hh) hp
  exact ⟨hb,pos_of_mul_pos_right (hδ.trans hh) hb.le,hh⟩

lemma Tolerances.cushion (h:Tolerances M c ρ δ u s d e) (hb:b ≤ 1)
    (hp:p = Real.sqrt (q+2*e)) (hn:discounted δ b p ≠ 0) :
    (discounted δ b p)^2 ≤ b^2*q-3*e := by
  obtain ⟨hb',hp',hh⟩ := discounted_pos h.discount
    (by rw [hp]; apply Real.sqrt_nonneg) hn
  have hq : p^2 = q+2*e := by
    rw [hp] at hp' ⊢
    exact Real.sq_sqrt (Real.sqrt_pos.mp hp').le
  have hl := mul_le_mul_of_nonneg_right hh.le h.discount.le
  have hu := mul_le_of_le_one_left h.error.le (pow_le_one₀ hb'.le hb (n := 2))
  rw [discounted,max_eq_left (sub_nonneg.mpr hh.le)]
  linarith only [hl,hu,h.paid,congrArg (fun r:ℝ => b^2*r) hq]

lemma Calibration.price_bound (h:Calibration X H W M c ρ δ u s d e γ n)
    (hy:Sample X y s) :
    Real.sqrt (twinCost X ρ c (standard X H W γ n) y s + 2*e) ≤ priceCap M c ρ + 1 := by
  have hk := priceCap_ge h.frame.nn h.tol.time h.tol.rate
  have hh := (abs_le.mp (h.room.twinCost_bound hy h.tol.rate h.tol.time h.tol.time_le)).2
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith only [hk,hh,h.tol.small,sq_nonneg (priceCap M c ρ)]⟩

/-- Uniform two-sided price inequalities for a single class. -/
structure Quote (X:α → ℝ≥0) (H:Deck α) (W:Chip α)
    (F:Chip α → Prop) (c ρ δ d γ K p:ℝ) : Prop where
  nn : 0 ≤ p
  bounded : p ≤ K
  debit : TwinLe X d (cut X γ W) F (fun A => deckLoss X ρ c (H+A)) (p^2)
  credit : ∀ z, Legal z → F (cut X γ z) → discounted δ (fraction X γ z) p ≠ 0 →
    TwinLe X d W (sameRay z) (fun A => -deckLoss X ρ c (H+A))
      (-(discounted δ (fraction X γ z) p)^2)

lemma Calibration.quote (h:Calibration X H W M c ρ δ u s d e γ n)
    (g:Grouping X k u) (i:Fin k) :
    ∃ p : ℝ, Quote X H W (g.test i) c ρ δ d γ (priceCap M c ρ+1) p := by
  have ht := h.tol
  obtain ⟨y,hy,hg⟩ := g.probe i ht.width ht.width_le ht.probe ht.probe_le
  let q := twinCost X ρ c (standard X H W γ n) y s
  let p := Real.sqrt (q+2*e)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  refine ⟨p,hp,h.price_bound hy,?_,?_⟩
  · apply (h.frame.trim γ).debit ht.rate ht.time ht.time_le
    intro x B hx hf ha he
    have hu := (abs_le.mp (h.variation ha (Or.inr he) hx hy
      ((hg x hx.legal hf hx.pos).raise (by linarith only [ht.width])))).2
    rw [show p^2 = max (q+2*e) 0 from Real.sq_sqrt']
    exact le_trans (by linarith only [hu] : twinCost X ρ c (H+B) x (weight X x) ≤ q+2*e)
      (le_max_left _ _)
  intro z hz hf hn
  apply h.frame.credit ht.rate ht.time ht.time_le
  intro x B hx hr ha he
  have hb := (discounted_pos ht.discount hp hn).1
  have hb' := (fraction_range X γ hz.1).2
  have hw : 0 < weight X z := by
    refine lt_of_le_of_ne (weight_nn X hz.1) ?_
    intro h₀
    simp [fraction,← h₀] at hb
  have hw' : 0 < weight X (cut X γ z) := by
    rw [← fraction_mul X γ hz.1]
    exact mul_pos hb hw
  have hγ := h.trim_le.trans ht.size_le
  have hh := (hr.near hx.pos).swap
    ((hg _ (hz.cut_of X γ) hf hw').trimmed hz.1 hw hw' h.trim.le (hγ.trans ht.width_le))
  exact (ht.cushion hb' (q := q) rfl hn).trans
    (h.rescaled ha he hx hy hb hb' (hh.raise (by linarith only [hγ])))

lemma Calibration.rates (h:Calibration X H W M c ρ δ u s d e γ n) (g:Grouping X k u) :
    Nonempty (Rates X H W ρ c (priceCap M c ρ+1) δ d γ k) := by
  classical
  have ht := h.tol
  have hk := priceCap_ge h.frame.nn ht.time ht.rate
  have hu : 1 ≤ priceCap M c ρ+1 := by linarith
  have hl := ((h.frame.trim γ).loss d ht.rate ht.time ht.time_le).raise
    (le_add_of_nonneg_right zero_le_one)
  have hc := ((h.frame.trim γ).cost d).raise hu
  choose p hp using h.quote g
  let i := fun z => g.group (cut X γ z)
  let a := fun z => if Legal z then discounted δ (fraction X γ z) (p (i z)) else 0
  have hmem : ∀ z, Legal z → g.test (i z) (cut X γ z) :=
    fun z hz => g.member _ (hz.cut_of X γ)
  refine ⟨⟨i,g.test,g.closed,p,fun j => (hp j).nn,a,?_,?_,?_,hmem,?_,
    fun j => (hp j).debit,hl.pos,hl.neg,hc.pos,hc.neg⟩⟩
  · intro z
    unfold a
    split_ifs
    · exact discounted_nn _ _ _
    exact le_rfl
  · intro z
    unfold a
    split_ifs with hz
    · exact (discounted_le ht.discount.le (hp _).nn (fraction_range X γ hz.1).2).trans
        (hp _).bounded
    exact zero_le_one.trans hu
  · intro z hz
    simp only [a,if_pos hz]
    have he : fraction X γ z * p (i z) ≤ discounted δ (fraction X γ z) (p (i z)) + δ :=
      sub_le_iff_le_add.mp (le_max_left _ _)
    rw [← fraction_mul X γ hz.1,← mul_assoc,mul_comm (p _)]
    exact mul_le_mul_of_nonneg_right he (weight_nn X hz.1)
  intro z hz hn
  refine ⟨sameRay z,ray_closed z,ray_self z,?_⟩
  simp only [a,if_pos hz] at hn ⊢
  exact (hp (i z)).credit z hz (hmem z hz) hn

/-- All parameters are uniform in the number of grid values and labels. -/
theorem local_estimate (ρ M c:ℝ) (hρ:0 ≤ ρ) (hM:1 ≤ M) (hc:0 < c)
    (hc':c ≤ 1/4) : LocalEstimate ρ M c := by
  have hk := priceCap_ge (zero_le_one.trans hM) hc hρ
  refine ⟨priceCap M c ρ+1,by linarith,?_⟩
  intro δ hδ hδ'
  obtain ⟨u,s,d,e,ht⟩ := choose_tolerances M hρ hc hc' hδ hδ'
  obtain ⟨k,hk,hg⟩ := finite_classes ht.width
  refine ⟨d,k,ht.size,hk,?_⟩
  intro α inst X hX H W γ hH hw hcap hγ hγ'
  obtain ⟨g⟩ := hg hX
  obtain ⟨n,hn,hs⟩ := exists_copies_small X (cut_nn X γ hw) ht.size
  have hh : Calibration X H W M c ρ δ u s d e γ n :=
    ⟨ht,⟨hX,hH,hw,hcap⟩,hγ,hγ',hn,hs⟩
  exact hh.rates g

end Quote

section Complete

/-- The first-order correction to the limiting prophet secretary ratio exists. -/
theorem finite_size_limit :
    ∃ L : ℝ, Tendsto (fun n:ℕ+ => (n.val : ℝ) * (worstRatio n - limitingRatio))
      atTop (𝓝 L) :=
  limit_of_local local_estimate

end Complete

end PSLimit

end

theorem OMA.solution : type_of% @OMA.S_finance_prophet_secretary_finite_size_limit.main :=
  PSLimit.finite_size_limit
