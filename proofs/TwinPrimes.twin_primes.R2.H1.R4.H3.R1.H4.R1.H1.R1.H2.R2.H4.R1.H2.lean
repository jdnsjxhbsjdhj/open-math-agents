import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2_H4_R1
import Mathlib
/-!
Sum the four marked-prime rows using a shared estimate.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1HybridRanges
end H1HybridRanges
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.FiniteGain
end H1Tail.FiniteGain
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.Front
end H1Tail.Flow.Front
namespace H1Tail.Flow.Front.Tariff
end H1Tail.Flow.Front.Tariff
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse
end H1Tail.Sparse
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid
end H1Tail.WuGrid
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A
def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)
theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]
theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))
theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]
theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih
def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u
theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm
theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl
theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le
def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)
theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]
def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u
theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp
theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]
theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)
theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]
theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith
theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv
theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))
theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))
def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false
def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true
theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu
theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le
theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u
theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)
theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]
theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring
theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith
private theorem exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ x ∈ Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]
theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith
theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)
theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu
theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp
theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu
theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu
private theorem hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le
private theorem jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)
private theorem jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Ioc 0 c)) : MonotoneOn jr1965f (Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))
theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Icc 3 u) := by
    apply (continuousOn_jr1965F.mono (fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith
theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Ioi 0) := by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy
theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- H1WuConvexDelay -/
section
noncomputable section
open Real Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
namespace H1Tail.WuGrid
def U (x : ℝ) := exp (-eulerMascheroniConstant)*jr1965F x
def V (x : ℝ) := exp (-eulerMascheroniConstant)*jr1965f x
theorem U_antitone : AntitoneOn U (Ioi 0) := by
  intro x hx y hy h
  exact mul_le_mul_of_nonneg_left (antitoneOn_jr1965F hx hy h) (exp_nonneg _)
theorem V_monotone : MonotoneOn V (Ioi 0) := by
  intro x hx y hy h
  exact mul_le_mul_of_nonneg_left (monotoneOn_jr1965f hx hy h) (exp_nonneg _)
theorem U_cont : ContinuousOn U (Ioi 0) := continuousOn_const.mul continuousOn_jr1965F
theorem V_cont : ContinuousOn V (Ioi 0) := continuousOn_const.mul continuousOn_jr1965f
theorem U_initial {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3) : t*U t = 2 := by
  unfold U
  rw [jr1965F_eq_of_le_three ht',exp_neg]
  field_simp [(exp_pos eulerMascheroniConstant).ne',ht.ne']
theorem V_initial {t : ℝ} (ht : t ≤ 2) : t*V t = 0 := by
  simp [V,jr1965f_initial ht]
theorem U_delay {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b*U b = a*U a + ∫ t in (a-1)..(b-1), V t := by
  rw [← intervalIntegral.integral_comp_sub_right V 1]
  unfold U V
  rw [intervalIntegral.integral_const_mul]
  linear_combination exp (-eulerMascheroniConstant) * jr1965F_integral_recurrence ha hab
theorem V_delay {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b*V b = a*V a + ∫ t in (a-1)..(b-1), U t := by
  rw [← intervalIntegral.integral_comp_sub_right U 1]
  unfold U V
  rw [intervalIntegral.integral_const_mul]
  linear_combination exp (-eulerMascheroniConstant) * jr1965f_integral_recurrence ha hab
private theorem cont_int {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hc.mono (fun _ h => ha.trans_le h.1))
private theorem U_scaled_secant {a b t : ℝ} (ha : 1 ≤ a) (hcell : 2 ≤ a ∨ b ≤ 3)
    (hat : a ≤ t) (htb : t ≤ b) :
    (b-a)*(t*U t) ≤ (b-t)*(a*U a)+(t-a)*(b*U b) := by
  rcases hcell with ha₂ | hb
  · have ha' : 0 < a-1 := by linarith
    have ht' : 0 < t-1 := by linarith
    have hL := intervalIntegral.integral_mono_on (μ := volume) (sub_le_sub_right hat 1)
      (cont_int V_cont ha' (sub_le_sub_right hat 1))
      (intervalIntegrable_const (c := V (t-1))) (fun u hu =>
        V_monotone (ha'.trans_le hu.1) ht' hu.2)
    have hR := intervalIntegral.integral_mono_on (μ := volume) (sub_le_sub_right htb 1)
      (intervalIntegrable_const (c := V (t-1)))
      (cont_int V_cont ht' (sub_le_sub_right htb 1)) (fun u hu =>
        V_monotone ht' (ht'.trans_le hu.1) hu.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hL hR
    have hL' : t*U t - a*U a ≤ (t-a)*V (t-1) := by
      linarith only [U_delay ha₂ hat,hL]
    have hR' : (b-t)*V (t-1) ≤ b*U b-t*U t := by
      linarith only [U_delay (ha₂.trans hat) htb,hR]
    linarith only [mul_le_mul_of_nonneg_left hL' (sub_nonneg.mpr htb),
      mul_le_mul_of_nonneg_left hR' (sub_nonneg.mpr hat)]
  · have ha' := zero_lt_one.trans_le ha
    rw [U_initial (ha'.trans_le hat) (htb.trans hb),U_initial ha' (hat.trans (htb.trans hb)),
      U_initial ((ha'.trans_le hat).trans_le htb) hb]
    linarith
theorem U_secant {a b t A B : ℝ} (ha : 1 ≤ a) (hcell : 2 ≤ a ∨ b ≤ 3)
    (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) (hA : U a ≤ A) (hB : U b ≤ B) :
    U t ≤ A+(t-a)*((B-A)/(b-a)) := by
  have ha' := zero_lt_one.trans_le ha
  have ht := ha'.trans_le hat
  have hbase := U_scaled_secant ha hcell hat htb
  have hd := U_antitone ha' (ha'.trans hab) hab.le
  have hcor := mul_nonneg (mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb))
    (sub_nonneg.mpr hd)
  have h : (b-a)*U t ≤ (b-t)*U a+(t-a)*U b := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hbase,hcor]
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr htb))
    (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hat)))
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hab)]
  linarith only [h']
theorem V_tangent {a t : ℝ} (ha : 2 ≤ a) (hat : a ≤ t) :
    V t ≤ V a+(t-a)*((U (a-1)-V a)/a) := by
  have ha' : 0 < a-1 := by linarith
  have ha₀ : 0 < a := by linarith
  have hI := intervalIntegral.integral_mono_on (μ := volume) (sub_le_sub_right hat 1)
    (cont_int U_cont ha' (sub_le_sub_right hat 1))
    (intervalIntegrable_const (c := U (a-1))) (fun u hu =>
      U_antitone ha' (ha'.trans_le hu.1) hu.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI
  have hgo := mul_nonneg (sub_nonneg.mpr hat)
    (sub_nonneg.mpr (V_monotone ha₀ (ha₀.trans_le hat) hat))
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ ha₀]
  linarith only [hI,V_delay ha hat,hgo]
private theorem affine_integral {a b : ℝ} (x y : ℝ) :
    (∫ t in a..b, x+(t-a)*y) = (b-a)*x+(b-a)^2*y/2 := by
  let P (t : ℝ) := x*t+(t-a)^2*(y/2)
  have hD (t : ℝ) (_ : t ∈ [[a,b]]) : HasDerivAt P (x+(t-a)*y) t := by
    have h := ((hasDerivAt_id' t).const_mul x).fun_add
      ((((hasDerivAt_id' t).sub_const a).pow 2).mul_const (y/2))
    convert h using 1 <;> first | rfl | (norm_num; ring)
  have hc : Continuous (fun t : ℝ => x+(t-a)*y) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hc.intervalIntegrable _ _)]
  dsimp only [P]
  ring
theorem U_trapezoid {a b : ℝ} (ha : 1 ≤ a) (hcell : 2 ≤ a ∨ b ≤ 3) (hab : a < b) :
    (∫ t in a..b, U t) ≤ (b-a)*(U a+U b)/2 := by
  have hc : Continuous (fun t : ℝ => U a+(t-a)*((U b-U a)/(b-a))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (cont_int U_cont (zero_lt_one.trans_le ha) hab.le) (hc.intervalIntegrable _ _)
    (fun _ ht => U_secant ha hcell hab ht.1 ht.2 le_rfl le_rfl)
  rw [affine_integral] at hi
  refine hi.trans_eq ?_
  field_simp [(sub_pos.mpr hab).ne']
  ring
theorem V_left_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, V t) ≤ (b-a)*V a+(b-a)^2*((U (a-1)-V a)/a)/2 := by
  have hc : Continuous (fun t : ℝ => V a+(t-a)*((U (a-1)-V a)/a)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    (cont_int V_cont (by linarith) hab) (hc.intervalIntegrable _ _)
    (fun _ ht => V_tangent ha ht.1)
  rwa [affine_integral] at hi
end H1Tail.WuGrid
end
end
/- H1WuDelayTable -/
section
noncomputable section
open Real
open scoped Interval
namespace H1Tail.WuGrid
def lowerAdd (k X Y : ℝ) : ℝ := ((k+1)*X+k*Y)/(2*k*(k+1))
def upperAdd (n k X Y : ℝ) : ℝ :=
  ((2*k-1)*(k-n)*X+k*Y)/(2*k*k*(k-n))
theorem table_lower_cell {n k X Y : ℝ} (hn : 0 < n) (hk : n ≤ k)
    (hcell : 2*n ≤ k ∨ k+1 ≤ 3*n)
    (hX : (k/n)*U (k/n) ≤ X) (hY : ((k+1)/n)*U ((k+1)/n) ≤ Y) :
    ((k+1)/n+1)*V ((k+1)/n+1) ≤ (k/n+1)*V (k/n+1)+lowerAdd k X Y := by
  have hk₀ := hn.trans_le hk
  have ha : 1 ≤ k/n := (le_div_iff₀ hn).mpr (by simpa)
  have hB : k/n < (k+1)/n := (div_lt_div_iff_of_pos_right hn).mpr (by linarith)
  have hcell' : 2 ≤ k/n ∨ (k+1)/n ≤ 3 := by
    rwa [le_div_iff₀ hn,div_le_iff₀ hn]
  rw [V_delay (by linarith only [ha] : 2 ≤ k/n+1) (by linarith only [hB]),
    add_sub_cancel_right,add_sub_cancel_right]
  refine add_le_add le_rfl ((U_trapezoid ha hcell' hB).trans ?_)
  calc
    _ = lowerAdd k ((k/n)*U (k/n)) (((k+1)/n)*U ((k+1)/n)) := by
      unfold lowerAdd
      field_simp
      ring
    _ ≤ _ := by
      unfold lowerAdd
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hX (by positivity))
        (mul_le_mul_of_nonneg_left hY hk₀.le)) (by positivity)
theorem table_upper_cell {n k X Y : ℝ} (hn : 1 ≤ n) (hk : 2*n ≤ k)
    (hX : (k/n)*V (k/n) ≤ X) (hY : ((k-n)/n)*U ((k-n)/n) ≤ Y) :
    ((k+1)/n+1)*U ((k+1)/n+1) ≤ (k/n+1)*U (k/n+1)+upperAdd n k X Y := by
  have hn₀ := zero_lt_one.trans_le hn
  have hk₀ : 0 < k := by linarith
  have hkn : 0 < k-n := by linarith
  have ha : 2 ≤ k/n := (le_div_iff₀ hn₀).mpr hk
  have hB : k/n ≤ (k+1)/n := (div_le_div_iff_of_pos_right hn₀).mpr (by linarith)
  rw [U_delay (by linarith only [ha] : 2 ≤ k/n+1) (by linarith only [hB]),
    add_sub_cancel_right,add_sub_cancel_right]
  refine add_le_add le_rfl ((V_left_integral ha hB).trans ?_)
  rw [show k/n-1 = (k-n)/n by field_simp]
  calc
    _ = upperAdd n k ((k/n)*V (k/n)) (((k-n)/n)*U ((k-n)/n)) := by
      unfold upperAdd
      field_simp
      ring
    _ ≤ _ := by
      unfold upperAdd
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) hkn.le))
        (mul_le_mul_of_nonneg_left hY hk₀.le)) (by positivity)
structure DelayBounds (n last : ℕ) (A B : ℕ → ℝ) : Prop where
  initialU : ∀ j, n ≤ j → j ≤ 3*n → j ≤ last → 2 ≤ A j
  initialV : ∀ j, n ≤ j → j ≤ 2*n → j ≤ last → 0 ≤ B j
  stepU : ∀ k, 2*n ≤ k → k+n+1 ≤ last →
    A (k+n)+upperAdd n k (B k) (A (k-n)) ≤ A (k+n+1)
  stepV : ∀ k, n ≤ k → k+n+1 ≤ last →
    B (k+n)+lowerAdd k (A k) (A (k+1)) ≤ B (k+n+1)
private theorem grid_cell {n k : ℕ} (_hn : 0 < n) :
    2*(n : ℝ) ≤ k ∨ (k : ℝ)+1 ≤ 3*n := by
  exact_mod_cast (show 2*n ≤ k ∨ k+1 ≤ 3*n by omega)
theorem DelayBounds.valid {n last : ℕ} {A B : ℕ → ℝ} (hn : 0 < n)
    (D : DelayBounds n last A B) :
    ∀ j, n ≤ j → j ≤ last →
      ((j : ℝ)/n)*U ((j : ℝ)/n) ≤ A j ∧ ((j : ℝ)/n)*V ((j : ℝ)/n) ≤ B j := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hlast
    have hj₀ : 0 < (j : ℝ)/n := div_pos (Nat.cast_pos.mpr (hn.trans_le hj)) hn₀
    have idx (k : ℕ) : ((k+n : ℕ) : ℝ)/n = (k : ℝ)/n+1 := by
      rw [Nat.cast_add,add_div,div_self hn₀.ne']
    have next (k : ℕ) : ((k+n+1 : ℕ) : ℝ)/n = ((k : ℝ)+1)/n+1 := by
      rw [show k+n+1 = k+1+n by omega,idx,Nat.cast_add,Nat.cast_one]
    constructor
    · by_cases h : j ≤ 3*n
      · rw [U_initial hj₀ ((div_le_iff₀ hn₀).mpr (by exact_mod_cast h))]
        exact D.initialU j hj h hlast
      · let k := j-n-1
        have hk : 2*n ≤ k := by dsimp only [k]; omega
        have he : j = k+n+1 := by dsimp only [k]; omega
        have hprev := (ih (k+n) (by omega) (by omega) (by omega)).1
        rw [idx] at hprev
        have hX := (ih k (by omega) (by omega) (by omega)).2
        have hY := (ih (k-n) (by omega) (by omega) (by omega)).1
        rw [Nat.cast_sub (show n ≤ k by omega)] at hY
        rw [he,next]
        exact (table_upper_cell hn₁ (by exact_mod_cast hk) hX hY).trans
          ((add_le_add hprev le_rfl).trans (D.stepU k hk (by omega)))
    · by_cases h : j ≤ 2*n
      · rw [V_initial ((div_le_iff₀ hn₀).mpr (by exact_mod_cast h))]
        exact D.initialV j hj h hlast
      · let k := j-n-1
        have hk : n ≤ k := by dsimp only [k]; omega
        have he : j = k+n+1 := by dsimp only [k]; omega
        have hprev := (ih (k+n) (by omega) (by omega) (by omega)).2
        rw [idx] at hprev
        have hX := (ih k (by omega) (by omega) (by omega)).1
        have hY := (ih (k+1) (by omega) (by omega) (by omega)).1
        rw [Nat.cast_add,Nat.cast_one] at hY
        rw [he,next]
        exact (table_lower_cell hn₀ (by exact_mod_cast hk) (grid_cell hn) hX hY).trans
          ((add_le_add hprev le_rfl).trans (D.stepV k hk (by omega)))
theorem DelayBounds.interpolate {n last k : ℕ} {A B : ℕ → ℝ} (hn : 0 < n)
    (D : DelayBounds n last A B) (hk : n ≤ k) (hlast : k+1 ≤ last)
    {x : ℝ} (h₀ : (k : ℝ)/n ≤ x) (h₁ : x ≤ ((k : ℝ)+1)/n) :
    U x ≤ (k+1-x*n)*(A k/((k : ℝ)/n))+(x*n-k)*(A (k+1)/(((k : ℝ)+1)/n)) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hn.trans_le hk
  have ha : 1 ≤ (k : ℝ)/n := (le_div_iff₀ hn₀).mpr (by simpa using (Nat.cast_le (α := ℝ)).mpr hk)
  have hab : (k : ℝ)/n < ((k : ℝ)+1)/n :=
    (div_lt_div_iff_of_pos_right hn₀).mpr (by linarith)
  have hc : 2 ≤ (k : ℝ)/n ∨ ((k : ℝ)+1)/n ≤ 3 := by
    rw [le_div_iff₀ hn₀,div_le_iff₀ hn₀]
    exact grid_cell hn
  have hA := (D.valid hn k hk (by omega)).1
  have hB := (D.valid hn (k+1) (by omega) hlast).1
  rw [Nat.cast_add,Nat.cast_one] at hB
  have h := U_secant (A := A k/((k : ℝ)/n)) (B := A (k+1)/(((k : ℝ)+1)/n))
    ha hc hab h₀ h₁ ((le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact hA)) ((le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact hB))
  refine h.trans_eq ?_
  rw [show ((k : ℝ)+1)/n-k/n = 1/n by ring]
  field_simp
  ring
end H1Tail.WuGrid
end
end
/- H1WuDelayInteger -/
section
namespace H1Tail.WuGrid.Fixed
open H1Tail.WuGrid
abbrev Pair := ℕ × ℕ
def ceilDiv (p d : ℕ) : ℕ := (p+d-1)/d
theorem mul_ceilDiv (p : ℕ) {d : ℕ} (hd : 0 < d) : p ≤ ceilDiv p d*d := by
  have h := Nat.mod_add_div (p+d-1) d
  have hlt := Nat.mod_lt (p+d-1) hd
  rw [mul_comm d] at h
  unfold ceilDiv
  omega
def incU (n k X Y : ℕ) : ℕ :=
  ceilDiv ((2*k-1)*(k-n)*X+k*Y) (2*k*k*(k-n))
def incV (k X Y : ℕ) : ℕ :=
  ceilDiv ((k+1)*X+k*Y) (2*k*(k+1))
def next (n unit j : ℕ) (r : ℕ → Pair) : Pair :=
  let k := j-n-1
  (if 3*n < j then (r (j-1)).1+incU n k (r k).2 (r (k-n)).1 else 2*unit,
   if 2*n < j then (r (j-1)).2+incV k (r k).1 (r (k+1)).1 else 0)
def read (xs : Array Pair) (i : ℕ) : Pair := (xs[i]?).getD (0,0)
def table (n unit : ℕ) : ℕ → Array Pair
  | 0 => #[]
  | j+1 =>
    let xs := table n unit j
    xs.push (next n unit j (read xs))
theorem table_size (n unit j : ℕ) : (table n unit j).size = j := by
  induction j with
  | zero => simp [table]
  | succ j ih => simp only [table,Array.size_push,ih]
theorem read_stable {n unit j i m : ℕ} (hi : i < j) (hjm : j ≤ m) :
    read (table n unit m) i = read (table n unit j) i := by
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have him : i ≠ m := (hi.trans_le hm).ne
    simpa only [table,read,Array.getElem?_push,table_size,if_neg him] using ih
theorem entry {n unit j m : ℕ} (hn : 0 < n) (hj : j < m) :
    read (table n unit m) j = next n unit j (read (table n unit m)) := by
  have hr : read (table n unit m) j = next n unit j (read (table n unit j)) := by
    rw [read_stable (Nat.lt_succ_self j) hj]
    simp only [table,read,Array.getElem?_push,table_size,if_true,Option.getD_some]
  rw [hr]
  unfold next
  dsimp only
  have hs (i : ℕ) (hi : i < j) : read (table n unit m) i = read (table n unit j) i :=
    read_stable hi hj.le
  apply Prod.ext
  · simp only
    split
    · rw [hs (j-1) (by omega),hs (j-n-1) (by omega),hs (j-n-1-n) (by omega)]
    · rfl
  · simp only
    split
    · rw [hs (j-1) (by omega),hs (j-n-1) (by omega),hs (j-n-1+1) (by omega)]
    · rfl
theorem incV_le {k unit : ℕ} (hk : 0 < k) (hu : 0 < unit) (X Y : ℕ) :
    lowerAdd k ((X : ℝ)/unit) ((Y : ℝ)/unit) ≤ (incV k X Y : ℝ)/unit := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hu' : 0 < (unit : ℝ) := by exact_mod_cast hu
  have h : ((k : ℝ)+1)*X+k*(Y : ℝ) ≤ (incV k X Y : ℝ)*(2*k*(k+1)) := by
    exact_mod_cast (mul_ceilDiv ((k+1)*X+k*Y) (show 0 < 2*k*(k+1) by positivity))
  rw [le_div_iff₀ hu']
  calc
    _ = (((k : ℝ)+1)*X+k*(Y : ℝ))/(2*k*(k+1)) := by
      unfold lowerAdd
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr h
theorem incU_le {n k unit : ℕ} (hn : 0 < n) (hk : 2*n ≤ k) (hu : 0 < unit) (X Y : ℕ) :
    upperAdd n k ((X : ℝ)/unit) ((Y : ℝ)/unit) ≤ (incU n k X Y : ℝ)/unit := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (unit : ℝ) := by exact_mod_cast hu
  have hd : 0 < (k : ℝ)-n := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hd' : 0 < k-n := by omega
  have hkNat : 0 < k := by omega
  have h : (((2*k-1)*(k-n)*X+k*Y : ℕ) : ℝ) ≤
      (incU n k X Y : ℝ)*((2*k*k*(k-n) : ℕ) : ℝ) := by
    exact_mod_cast (mul_ceilDiv ((2*k-1)*(k-n)*X+k*Y)
      (show 0 < 2*k*k*(k-n) by positivity))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*k),
    Nat.cast_sub (by omega : n ≤ k)] at h
  push_cast at h
  rw [Nat.cast_sub (by omega : n ≤ k)] at h
  rw [le_div_iff₀ hu']
  calc
    _ = ((2*(k : ℝ)-1)*(k-n)*X+k*(Y : ℝ))/(2*k*k*(k-n)) := by
      unfold upperAdd
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr h
noncomputable def A (n unit last j : ℕ) : ℝ :=
  ((read (table n unit (last+1)) j).1 : ℝ)/unit
noncomputable def B (n unit last j : ℕ) : ℝ :=
  ((read (table n unit (last+1)) j).2 : ℝ)/unit
theorem rounded_table {n unit : ℕ} (hn : 0 < n) (hu : 0 < unit) (last : ℕ) :
    DelayBounds n last (A n unit last) (B n unit last) := by
  have hu' : 0 < (unit : ℝ) := by exact_mod_cast hu
  let f := read (table n unit (last+1))
  have hf (j : ℕ) (hj : j ≤ last) : f j = next n unit j f :=
    entry hn (by omega)
  constructor
  · intro j _ hj hl
    change 2 ≤ ((f j).1 : ℝ)/unit
    rw [hf j hl]
    simp only [next,if_neg (not_lt.mpr hj),Nat.cast_mul,Nat.cast_ofNat]
    exact (le_div_iff₀ hu').mpr le_rfl
  · intro j _ _ _
    unfold B
    positivity
  · intro k hk hl
    have he : (f (k+n+1)).1 = (f (k+n)).1+incU n k (f k).2 (f (k-n)).1 := by
      rw [hf (k+n+1) hl]
      simp only [next,if_pos (by omega : 3*n < k+n+1),
        show k+n+1-n-1 = k by omega,Nat.add_sub_cancel]
    change ((f (k+n)).1 : ℝ)/unit+upperAdd n k (((f k).2 : ℝ)/unit)
      (((f (k-n)).1 : ℝ)/unit) ≤ ((f (k+n+1)).1 : ℝ)/unit
    rw [he,Nat.cast_add,add_div]
    exact add_le_add le_rfl (incU_le hn hk hu _ _)
  · intro k hk hl
    have he : (f (k+n+1)).2 = (f (k+n)).2+incV k (f k).1 (f (k+1)).1 := by
      rw [hf (k+n+1) hl]
      simp only [next,if_pos (by omega : 2*n < k+n+1),
        show k+n+1-n-1 = k by omega,Nat.add_sub_cancel]
    change ((f (k+n)).2 : ℝ)/unit+lowerAdd k (((f k).1 : ℝ)/unit)
      (((f (k+1)).1 : ℝ)/unit) ≤ ((f (k+n+1)).2 : ℝ)/unit
    rw [he,Nat.cast_add,add_div]
    exact add_le_add le_rfl (incV_le (hn.trans_le hk) hu _ _)
theorem linear_sample_upper {n unit last k : ℕ} (hn : 0 < n) (hu : 0 < unit)
    (hk : n ≤ k) (hl : k+1 ≤ last) {x : ℝ} (h₀ : (k : ℝ)/n ≤ x)
    (h₁ : x ≤ ((k : ℝ)+1)/n) :
    U x ≤ (k+1-x*n)*(A n unit last k/((k : ℝ)/n))+
      (x*n-k)*(A n unit last (k+1)/(((k : ℝ)+1)/n)) :=
  (rounded_table hn hu last).interpolate hn hk hl h₀ h₁
end H1Tail.WuGrid.Fixed
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x : ℝ) : ℝ := x / (log x)^2
end
end H1ShellCounts
end
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twinEulerConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
end TwinH2
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def sequenceSifted (I : Finset ι) (a : ι → ℕ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if (a i).Coprime (P.prod id) then 1 else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- H1SiftedShell -/
section
open Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
open scoped Classical
def shellPrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
end
end H1Transfer
end
/- H1WuPackedDelay -/
section
namespace H1Tail.WuGrid.Fixed
open H1Tail.WuGrid
def digit (z i : ℕ) : ℕ := (z >>> (53*i)) % 9007199254740992
def packed (a b i : ℕ) : Pair := (digit a i,digit b i)
def verifyRow (n unit a b j : ℕ) : Bool :=
  let r := packed a b
  let t := next n unit j r
  (r j).1 == t.1 && (r j).2 == t.2
def verifyRows (n unit a b : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => verifyRow n unit a b j && verifyRows n unit a b j
private theorem verifyRows_spec {n unit a b m : ℕ} (h : verifyRows n unit a b m = true) :
    ∀ i < m, packed a b i = next n unit i (packed a b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [verifyRows,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | rfl
    · exact ih h.2 i him
    · have he := h.1
      simp only [verifyRow,Bool.and_eq_true,beq_iff_eq] at he
      exact Prod.ext he.1 he.2
theorem agree {n unit a b m : ℕ} (hn : 0 < n) (h : verifyRows n unit a b m = true) :
    ∀ i < m, read (table n unit m) i = packed a b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [entry hn hi,verifyRows_spec h i hi]
    have hs (j : ℕ) (hj : j < i) : read (table n unit m) j = packed a b j :=
      ih j hj (hj.trans hi)
    unfold next
    dsimp only
    apply Prod.ext
    · simp only
      split
      · rw [hs (i-1) (by omega),hs (i-n-1) (by omega),hs (i-n-1-n) (by omega)]
      · rfl
    · simp only
      split
      · rw [hs (i-1) (by omega),hs (i-n-1) (by omega),hs (i-n-1+1) (by omega)]
      · rfl
def rawA : Nat := 0xff52a101248257f94e38527e95bfc03b44ec90fdfdb0263a99630feaf39271ffa27f432f98968003f97614edd2a29fc69568befba2fe0bd150b789e7ef17badda4f9bf6e8759bc0431fb2286e4d5ac0fd68697e25ea17e9fc7c51125fbf45ad65983f99f9dbb745c6104fcc501afa973c7e4e13de5aa803f1cd37281ebe5f894e7af43528fc2199e5845837dfc5ff9d86dd3ef3f9808a15cdf74e1821d7e5afb7e321ffcdb07daaac17ae2053ecb1f8fc2d64df607489e16bdafadaca5f5d9057d58f8380198abea245a03f628df4c079249bd0afa3762a3f59e17d07445afb0163e796bb2141cb9f379a9b60ca04f993faee190177cb59080c4f99be5091c556a5c5f232da5318c8af8f0933e20d7c7c63dca98cb9f3e27b7da1df03df0ec0afc7a9a0f84d2b946bac07c1228d5823bfbdfeddf0825439efa53bb2f7ba0f7a9c3f15dc8d7bc07504d86393dd604089da44dee5e6c7761cdaf7065c55618e77b6ec137c52a9bdad2a228b43c5ed179d4a972def662f4c0e7cea7b1d0d6e81cf9bd84503e683e35ebd0ce2d83a62f5bf8d34682ce7acb59a94b0663d5b765c536035ea89ff21213def51c25b06184e7a79a5e8612c2bd329c7c6d51c1e9433026790def478be355a5677a27f22c087e1bd09c29ed8b1e1e7fc613ea420af3d556c3e137679d63e74895333ce0e8c3ba3401e6b5926acc608f331ef5c8d4c479848ac2305963cb80eeb38befde56ec3ac2d938f28e87fffec817932d7154ed653c8f35157d8dd9e427f50416652f1eb20aedf72d78e1236e3aebabc665b42b45281e2e12673e97f6f147b969e3383788f6fcd4fdf4bc3d81730b5a49e19a57fd1eb38f0a45231c8bdf783dbc32ee6793c14a7a6b3b4a9e05389a144340f000eb075a03277ec089f7cfc33bebcddde15c39df0cbb61ffe12ef5d83eb6d088779a5513682b7bbc2f418cb61e5ddc5ed4110a76eeba1cdee48277748a18f22f47bb9a1a57ac1aa5dc7f1f404ff20ee16b5e2b094a76f6ee13272653b71409ac14fcddb385161b3338ed734ef7cf99376a53a9ff5c513b4866e24c723dd9f183a74d848eccfe81f4ef2f76538736177443b1f8d2e92d051d8aab61351590ec2c815a4beaf7601d3d61ce763af6b37fddcef5d763e8a812506eb891aa9f49c275b020809f5933acdd9d67b2629d61d1b68071f2eae5b40f88eb3755e6d36410993aa50032bd20bdd4d64e55cb94cea424d8c5b8d8750cb9f7adc2aba7c2694fadfedd38f817422bfce99ee721d31ed74bb06c59b65b3a534cfd90a2a9d248b4c5f9306e8fb80d16b46a746953a0ca7fdba2a736ce0112dd101e84e675d6e8581a9cb5ef17417a08a06e7dba0199e3508cd9cfbb1c10b42c2e7b4b4855c8d673c5ed822864739d8c0614f84a1ce745010579d8e7114e8d217d573743a8a135cab9afe6e750ce69cd2d8450fda30e66de8b5e170c732287a2b9921b9870d75cf0589cbe6b8d6891d8e5ca830194f4772d0d4cd1ae63b95e340d4beec1ca9feda517082e5271d72520b9727f220a462af39355aae50e219c95922c101d3ce483b80a4de30722d6f5b59ff6b90c81596f3acdc812582ee4f2ae3e052cbde9e471dbbcc185b9bb8e3a80f40cdc9c6cb8df3a09a0e33cedb97d3ea718a0a3e0a5e038baced068670dc584c4145dbb8e29988d5c7a77713857d23ba44b891f59d924e71c43dfa96923b0e1f6242382c0b70e6a57f810dab8691c7774d439c2f731800562ae152bfa59cb957094f34757099b840435ed0e5d9c1b068d6d49a6e0af5b5f2f6b77043412b502c938176a5472ab85c069a0a178674e00bf75382e586ff18f2d1679337ee9159322f21bf22d8e6c9b58df689386101916f9fdd4e6cbcab7c5b86df40d0dbddc11ae07738dec52ffa83b286f4e2b912ffff379cdf93aa2f51bc954afedc816de21ccb4c11bc6efc79f7590e3377406cb549371bb4e84e165f20dd7e69b8e5a636eaac882fe0e9b74b2e160219a1ba07bf5e39986dcdb070b4bdab6e5917365430eb7225574d15d6db8c0fa7e6cdf2dc37a4b08eeee6e076613b16d136f97ce8f197f5b77a364b9bef0db9442ad8e62b6db5b51d8e56fb6d0a473a38c6db63372cff126edaf0e10771c6b6d6404568807036a7cc163a7f01b4ecb0162ce90da4d7fc3acad96d1253c162184b67ef3d21d36cdb3a5ee29adc18d9aa1ee802cb26cc0a36108bdfb6561ba8c70b71b25f2d1678ea4d906be7a8c41d6c6ef33892f00b62d439bc8fe69b1186ce9432e2d8635e81ba2106c1d434b44b0a36046baccae109afd1adaf7a336d7bfff045b1706bcb939c916bc35db93dd8c878dae8aef774e2ded71ca009a057f6b79e4301e71835b2bc2fe709b5ad44324fbc00ed679419922bca6b283509c58ca3589e4a5ce11adabfd764897d2cd5d5e3bae81b26ad6862d97b64b5610d415139b5aab6bb7298198d532867768dcb6a84d79fdfe8eb53836049d7971a97001df61248d48f29d795d286a33296526128b50f5ef1fea349a82949a191290d3ebcde4de4cf69e17b8232290b4e6880be0f2bda6e292ccccd76d34872a936778698fcdfc0f61034bdb154d2ac55a59bdd75cc7f6d2a5182f1dfd6693e20d80f8933494dacf85d019a45529b269c90d201be81a6f9368ec741bce8c2b46c047ed1df35a30e7799ae098d15e65ac7d336689ac7cd3619834432e65b5b5bda1c7c743e13b8d0bb0dbbedb3168491bf28178eb41a588759798da08118ca99a00d017b6bceea4867f7709241886b3f182e7109efd9f3a6c48cc122cf7460bd2799d67a5c5b360e8433c8ad885c04999df3c1dadd13cced10bcafa29267541b5d28562339fd86eec26e99cad199eb29d0ce2db7f58aed3670271974339f3377039ea36d319b6673b3c6b5acd8a654ccaec366b0c869c4667b34e2f1b9890619a1fd03b3ae2ecce713e18169f665f1fdd2b10533255aea191d9598d92f57ec738cc43c3c5562a4660d77fa67fd5b2fc870eac15119792912e89b2acba0750adc28665bbd0cae2ef8b2d3b38e14a73d964bf5e5a80d4cafd27c59cc8d656a2a58804db32aae06d55111995055da5db368ca59dc0a238c1651884ada70d4b2820db1b1996193bec899cd540c9b691ee0a46c64c6dfd546dfb32593b60b3aff5927836ee583fcc913498805e6864753bdadea6c323069802d31359131a8d29feccc87002eff3c99642398ca83337320798163bcef18feb1e782dfc4c7ccbe3ee7b0563d1f6b0e6527b1dec7294ca0a98ea498130e900c7297b8f3a4fa6380559b5e2a031b5f6c01fdced8d5e15d9ee6a6c6863afc988b6632eb597ececbb18d26e1ccbdcd8c1798063a6acc5e2fca41361f62dd16b548e63b1645795c5929d8ad11ed440780c53fc0a430902628b7902e4e4c313b88e3dc00bd898aaa8351e84c49c871cfbf666239dc90f904b3112bad44575fd88443b55e77a4c3f9503019c8f61e841708be2bb0e9ed6f9fcef586fdd191c6f2cc3561c00d994d6196a7b37c39c30c120bef633a985b76d802a714c2b2eab44a22961450f6c8af0cb09854cbc62d2184710f6de992ac20fbc714e42f60f378af659f7306f89a004f6c1832ab7aba476cc16c9160b290460a1e390b18e03046bf46250e4981e4668df0c10c0c969ad442f86050502617371b01df5c91c056d809e1c6d88ad4c0264583e89fa5ffebe864e51eaff52d3468985d7f57d9a77c512bf832513b6a1e5fad2ec92a6acafcc6594190c917e119e9d6527cbee0088e104b05f5ba107a811eafa39ef4d1db5d7ccb6bb59c02cbe3cf026be4ac5f0a155bfaa702f7ad963d4ac157b85415b717eebd99dc140c7975eb88be19aca42f5214ef07a1bd7a3f1fff691e8bcf6cc8ee7bc35e6704b5557a8af2951a4fd008578f9081777296bc53c1d2fd5045e157ff55be94af008f94fb2f2577b2fa1f41766bbb0bc1edb9065dc3fdc1540e02ed7cecf051945766cf6986345cbb0dbbb4144685d727e3a6a0222eaf0f63e2f7457526fe0ab4510ba6ac0d7609e35d210183623002e8651652b810573e11104933dab9c7cbd0c6cd55ccf87c0ac5fd2e5d94e54d90dd729b301b339d0b924dcebc18995c7e111877ad9ae34d9f79a3cb571555beaefa7cb881f477696135c2c9db2c7741ae0c20b04f6b29700f95179de86b7df12c6a01265bdb2db9893a42de36924a2eb716ec9dc4ceb06eb73c38303df985b89c158abaf72dbab36ace169d6d84323eb7ef8b699650f41b3f5b3858be36c59ad91ff9a1a016d6c3e97a97c8b0b5f699c30213f5ae6f41a64f7bad694dcaec466d6af90d52af4b2b553d6af6285a5a95939fbdcd4ad409e16d4707969b3940931c94b4b11c3d0a06a5a44378331aad2d17f0989a0e25686e2ca5c2becb40e6ad99cd2a59f2dffc3701c2cef456c4b77056728d80b759f0b36bc2f7f8eac59a18d44e8f2aacc69caf4d4c8d65e3972830220b2c92510759f859503f9a277592c9df6806ac0b9649e6af52e12ab22691a12646d58fef73bb91e12c7552ffe6ad49635954778bb76b184092e204af58adb46c6e915ac4cb24f8d86cd621454c0d731cb0e18c41c4c0c585c777247c652c241492c8380160cf6cefa939ab03f1b6d0db8d580b40969b2972bfb79eeaff2395f8a9e30459b4af9cb747df7f457ba10263ebedabd2e28a2300695e45e9bd43e72aefa60715e0365768e671b35ffabaa4e8ddaabcd5d0150e040cd4ae58179046a3e5717c3cd5232cab81be248241355bbcd4f2989d6adb5dd534e9e556c6a8917c7b8ab59317acf47c95a78775e2b754ad13b2718666e5675951acdeafab30a8bf9afab15934399e2bab2ac7197aac2309562489ca518e92b082423fd184d57f01d3ff70aaabcf8dc807f2e55d38705b9895aadfa3db681b0956ac23e3fb896ab2d959c033fc55828d3799bf8aab7281bc6f0d555684f3ea81b0aa8bb0037f40555319ccfa5a12aa8eb11d9c48215424a1196a626a9e9dde5e737854e0b642f1439aa663f1c238a4152e11b53b9ff8a9482035cded6548fda0c35fc8aa3dd255739d5d519dbfe4324eea8a677f17c6df543f08ac1ab4b2a156b0aa3891d505a90d9bb7a0a804e623888dc53ee42a9802c1a9ed097ff11be14f17905cc3c7aa7636be373ae1539d8891d16e2a9c4adfce9afc94dd4c0b08a2e2a6c20a5652432534cdaf958b7ca99c58cc9531714c9224347b386a620c2af7ca7a52fc3a7b9916529740a3da38c714b4fbd65a1658a57f963149d4252aba7bbad0bda94bc2a29ca4694a0d8ee02a3cca4de862dd4997525b2364aa8a52923825213041948cb9b610169aa43d9407cc0b6520aae2a0c9cca8fb49a6d96f194789e5c783494a39cc1334fd4051ba48c8231d9a8d319003b862d464871174871aa2fc0f36d93635169f40488ddc28aaf0c239b18d4507407a0bd3ca25b7fac3194f5119b0aea0ab12882d155c888b943c65741ad3e6a1bb14417765f50c97fa019a96a85abb2913f3354285b8ea52246a11aceba32858507961bd7b7dc2832aeafc642a54145691ca6b60a07ab0f078f8a502957f6bad2d280aac63538bad40056bb0418029fdabcd6253c64fd96347d6ca7a7e2b4c347f0653ec5c4addf0629f3af4759e7c44f8984b8de25b27bac854f9a8e13d86784992cc69e9b59ed1ebd54f39bd5ad79ab2792e7a1d475f13c478ad5d88a49dfbef6972d064eea0e45f44cd276b1336d7ea553b0900c1f21789d5cb725e4ecd4e9a7899b159da7434ba4b047d539cade9abcc4e9cbdb36ca84074e4afd7d0e151a71b917fd1d6c1388d290b8dec69c1ee697482484dfb9e1ec4190a6f3e560952b1d374fe4df170209b80530f1b1b94dac5bb581429a6cc47e35460e136131700516fc9ae1fb4db9bf44d5d378023a90a6a4b9a889591d34d6c47b728d89a43e1dd79c654d0e32c5f7a73a67d3b54ed0279339af27ee808e99a60959ed4cd4cbf4ed6f80b72655cd9197b789325fa65c5d11699087470668a34c708d0c1083aa62e710c22be613124e589c8a60986b25e0802344c21eec7625dca6072676caf5052feab5a28562297ce207caa48b4bd375748bb4725dfee8894b76d2eb11c68732fe9731672abcd454b852288f1214a5b8c9fd710b552d781fc5234409694fce48e9964b36f7840a101a591b99664201d2c3fc5cb0ed5695f8e4b8922014ae8f5efafce4256abe19ad30512b0814b6d8ffe955d21ca780604a9b1f606f7442543d852efd40529d112f09c4b894c1b753d73fe4a4d7575dec7b251d09135ed371289ac70d445629426a8a4db7cc49fff9daf436524f65131e88a19276537cff422e938bf924f9ed849b2ae46620b8a4cfb18b64ebc126306c2b799c092f1ac53acb6d4965947af5048a4a92b02c53d0524fc6b43ced529257c5c93556d4918ae47f66772482be8145928123c93c6fa9ab891be4937664c648cbfd8991c58a45c6cf6a02a492296e73a1a5ee91253a6a74509487f84293e90b2436375942b4892165736439d04908c9d49cf77f4833441e2db01a4101ea685a1352034e8e6e815e8ff475d90495747e73f6dbb40ea3ea23e2e5897d1f054ff49c1c48f5cc838a73c0479b782be4b2ea3c4481a3ecda11dd6b0fb451ca8ec598a744c40474ff07bc3735a39e8c600b80151ca914a63eb1e8e2eeb8260ba64704aa900c5a62378f1cfa3b8e51b7c83e05866e8d98c5477b28b46b9a8ab94133a353798c806d991a5107d5f1a308d032a9521294466eed21d8b8ca32e24c280eae51926a9f72ae1e8c6e202c0840546247a5790e512308f4a6330f9517fd73fa2d3588bd9aaf034fac45da52c34073722e3ea751e697916d56fdd891ce8b45cfea2d599459078edd33afa2bf077612570515aea7eaadc6a8ab294483797a4546ef733e083a29a4cf977520d148926b879e968a1ffd5fa5e0b44fdb90326230a275bc59a38a451364f72de7690898e10ae2f96c44b4d8618fafea25156fb32f81512422484d313288fcd3db58ce6446c506793429a22d1e4d6312bd1120ba4ce1ce4886c4cb9e8b0c442424041afa4a20913ca7257091000c46e84ac087dc81496f7f243dc563ca786a21e538f803ce990ee24f2e1d630874d77b7dcfc54394ea2e1d792a1c18f6786ca390dc5672f44c8e86bf3663280b4434de30d9b4c7a19e18b6a304dd0caa19783502c8631c3db086154307442958916217ad68fa967fd0b9073755932c85a526e2c332742c110e98eb7a2157caaa09ad190a7882fd048e8851966730bd09427b4cd16befda134f6cacd1bed0962565352dbc848e89bbf94184235fb8010aaaa1125cc516a89d084dfc2e3479a8404982711e1041f120b19841fa0effe7aa8b8fd073b83b9a836a837b99596e35041acc0402d61220cddddc70dca1062afc9c2559482f39535f42a04168de252ac9b20abfceb19c7dd051c76fb38660826c93dfac03441257e7a491cea08a5db7a3e6a1041003805555e81e69dbc305c440e2a57ada5b5a069026404e1bd0305b35de21b68161bb763ab1240a0578513d842047ed23ce766101fd98547c80680ddf6004df89405e991b676952027203cdd061d00f7c4b87e9cc805b569780f5d401d6ee5eca8f20069e080e4ba0fff44b77c55407fd9e6c66a00c3fdcddb3db2db9fe668f200a7f4fef3401fbc8727f59b0682e2213f9cea7d16aa39fc6837bdb8310fdf4b6e3b4e1a7edabdabb57f23f5d9a63cdf639fa6f03c2142e8fcf8c4a3876a67e5d1917073233f1ef2b62e14f9f87b1df8b64a0fbff7ef28b4887de0cd8aced043ee0f8f02a5ce9f68cb29f14cb0fb08fc1ee27667d65e6460e0413ea3b2bd5afa89f4a3ef73a6d6cfa155339227327cec6ee9fcd043e6725faf31c19f2c103c5c6d40f9249c1c5e5347c74737e1b35a3e2b58b9d02b11f0e42086602a0f836ef7697f967bfe0074772d13df05140a39131ef0d78597474cf74c66d19e9f27b8922ae2a1883db6160e38a1b9ed3d3fa8852f0f6651c9c614927b15e7801104a3d7caddbd85b41eb73acb5efb3cf5812c34bc3807aa45cb7c35653d441f9fccd771e9b0f7b14a7ecf4a0b1f1c8e9c7a3490a0cbbca3d0c7290065df9e7f55accd3a08f3c3cb2eb8cb279c6920a278b53cd5ae24e435e9e6411254018c0f2ea96564352e795a704c10ed13c9fda1c2377a1e4945cc348a1cf21532eeb0e3478f03b4e18b313c6afe7bf64ca9e2ef7ae1293f8f143c1a68c8427888038d94e1b3c372396463a29e152afd89b998f0766462074a27821da24697ea3c04520c244499dfbe4154f0418efad3e491913a77bdd0d0319063bd292d169f361de32779f3e048eee873d66b2c0775bf9f9ceb6a3ba1ef308e7779dcaf9dbd77b44ee282ae71a61676fc68bd664283b7270ceb379c1db36019346928ed6c8acb5f2d4769f30f2d342a3b4421afed5d89d9c5f404c8568ecb5bc582bbc0764467369591c3b170c3bcb12c1d85fc91b524dcec03e9f9d0e6a75ec20f3469c93aeb3b4221e8d9d703d82c5dda0eb573fc7bc9fe7596746b9d4eb3ac0ba00223241d5b27c02c5908eaafeb9965d86754378c50b5db3a979425b9eec1d46c130a7d86cea0e1d1c7b95274f34612ff07f3a6fd5db4b2539d330ff7ef5060e97205ec6ecbe74a5f562d55193a498bc7bc1201d201a79c53d30e8dbd9ab70a66745ba0c889d493a24c316e7d7e1d0de75d3c99fce84bce1d010be7414636c326053a01898076f989cfc7d9032b1b0e7c21b422bcf673d0599855ed239dfed4f278881cebe44b01d628e73efb77959d0738fa0c92fcd839bffd688daef1cdc231471692ce6c2ab957ccb2735257bcf197539a1c9555605f9ccd41c5e80b14e64d6b11d58f673189e8517f813985614a140d69cbf488fe537d4e5df7c24acd5072e29698e8915396ad630a81489cb23ffec81bdce57923ef0113272b062e9311b8395239b248fbe1ca630ffe9fa14e51aaaa44521e728227f5626b7393b9e423f6f69c9b24e7131c5ce4c45bb6c62e272580be2249ae39271729619381c91257451fa44e476860733aaa72323691848863914b8925fa449c883cda3d09dce4317c178e8867210d1bcde2fa39049796f3b959c8075c4a88df8e3f59441cc31271f40910ab0f238f6ca4e08c749c79db5fdab01ce3c328f281d3e71dc0a4a5ff9238eb67daef1da1c747960494f38e39a98e7f5aa271c905588a5c438e2887db70829c705c0aee2994e37c4775fe16c71bb2c7d6255c38dc45a4ccf379c6d903e3f7024e3689ccf2219071b2b4740cda138d8b9fff58899c6c237bdc674ce36006537ba0071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d0000
def rawB : Nat := 0xff5298438fb7b7f94df18a0d983fc03907af3a91fdb0141801080feaf2ff90ba3a7f432af2eeb483f975ef49d3c2dfc69437da2a7afe0bc7aaf1a7d7ef176cb6a7f5bf6e84e09e99b5fb2272dbc1d5afd685f59079197e9fc2a1f6af1bf45aacba453fdf9dba231e4c46fcc4f7030f8c57e4e0e7673e0dbf1cd0b59e7c61f894d17f8a0dcfc218ea8c7e8c7dfc5a48c0bcdbef3f69e7c25fdf74e00c4283acfb7e2649eadf77daaa618b9d773ecb1c862b5601f6072fff2d44afadabde62e50a7d58f1e639907bea2426c98f315f4c05f2ffe0defa37557d437fe7d073db117f08be796851b0b3d5f3798e55f5d44f993ed0ed6cbb7cb589792a8463e508e355d0c21f232bd7065994f8f0849a8f6117c63d53e443603e27b417871979f0ebec7e93822f84d1c200eea17c12210035239bdfed9f8168e21efa51b7fba2fcf7a9b39ef138c7bc06cbeca741bdd5ffd6f19b21ee5e4a73080b0f7064b16cbec27b6eb879ce294bdad25b3fcd8fded1779579e88af662e2872e10a7b1d043106ef43d844b8f1b2f0debd0a82c91610f5bf79ef9fba97acb4fe437e8f3d5b71682db985ea89d6f0e5bdcf51c114fa19be7a799b93207a53d32973f13ae11e94305a3915b2f478a8a6ac92d7a27e73d7c0ed3d09bd13aa3eb5e7fc3443799c8f3d53ff43132e79d632e301dd33ce0e2e5cc7b4de6b562cf7294af331d7379747379847e8364a7c3cb808b5533149e56e91463dffef28e6e703d4dc7932ca1e52790bc8f2e8214c979e427bfa68a2f8f1eb059d77eb778e115b3745cf3c66544be5243de2e0edeef0e6cf1479cbe91588788f61426e1613c3d7a129573a1e19a1c1df627ef0a433d2c8c4c783daccaddce9bc149fd5f41345e0534a3206ef4f000cad951b3977ebf84c5bc553bebc595cc5e5ddf0c782977df0ef5d61d1534ed779a43c679f5ebbc2eb51e68345ddc5a60283d68eeb9f8b9e7b0b77488f38c3bcbbb9a110a0754bddc7ed3bb4a778ee168f921b23876f6daa2bd7553b7136bdf01885db380151ce966ed732658eb57676a52603e4140bb485c6d5e5395d9f12ec3f4956eccfbd0d468d07653715bacba03b1f82180b9351d8aa5c0f80a9cec2c53ae0ab547601bca984436baf6a7bdad33f5d763893215082eb88ea3a0484a75b007eccecfd3acdcd5df423fdd61cb6292ffa0eae580afee7a7755e5324e743f3aa4f2f88ca42dd4d5e2f229d72ea42170e6fda7750c9e511ec50ba7c188d1e046dd38f0f8a32e5ee99ead541b99674bae970bc2d1ba533e1b4a5d01d2483bee511d0e8fb437f6f3a274693482fb77dba2a63a2ae4409d101681b5dc88e857d98ed19c574177f870d27d3a018922e07f19cfba940e030e4e7b46f8091ba973c5ca7c15a39b9d8ae9b71b0b9ce73bfc2b9512e7110552e557d737415612c8a4b9afd40bec01a9cd2ceb35c472ee66d9b03e79ba732260355bff43986f973d2c579cbe6166330ef2e5ca3091979af72d0aaf79fec4b95e1ed2a21a75ca9f4146d0d0ee526c5f9d6ce1727ef5a6e539f39354427ce848dc9586bdc387fae4835b3a6771e722d404208fd9b90c6972c482f5c811961ebb618e3dff050ead3471db8ac7d79c438e38eb2e82045c6cac0096850ee33c853adf8487189d5370be28b8bab3e7947cddc583e99705e36e29919f59f7a671381f8e4e0ff3891d9101b52fdc43d12c20e7e2e1f5ae7e5e10170e669cc32d5ab868fe2bc474a1c2f63b84ac378e15242d225f147094b3ef3a48538402339cd4291c1af63d8b4818e0aed6edd6e887042fdf5cec3638174839681c4dc0688bb7a39ace00b6ace238fe6ff147de43bdf37ee6d29bbc899bf21b31a97c30df67fe6f8ee406f9f91a6d490337c59209e2d61dbddad9fa4c30adec491ce69b616f4ddb4da3285379cb6d8eaf3ddbc94004f13c30de2124e6cffcb6efc24d0b6ae83773db95d440f5bb4d2610d36e4dd7db7b4a600c6eaa6e2dfa16d374b003f909335ba064b36fc5dcdcda4a33956516e58b7633aa03372224d502b431b8bf6fb885c8adc36dc5f0a0676e07006e263f6b6f94954fd9431b778938be6744db936e322eb286db5494c49f52b6d06dbe437279b631b6a70de0cdaefffa7e9b316d6391fb100e136a7920f84fa7db4ead8ff5d1bada4c90bad92b46d11da77be4b6367eb647605535b3a3fa899f320d9a921654f44d6cc022bf73f34b655da64602e21b25d1b3a013f0d905b1a14e2a06c6e6acf27c78b62cfe64faab41b1163b040a10ad862416883cab6c1cb2a3a5e0c3604224790573dafcf59da915d4d7bed0b4456866bcafa398d6d835db460a6afd49ae8877afb683cd71b5f7d8ae786b79418d4e53135b269abbc759dad419474d6d0ed677edbce9e1f6b27889b26aeab5898d299d61fdabfab01a8341ed5d47b6a9077d6ad5cf5f203563560b0820bd95daab3ca9075becd531087e3fda86a8415d50d70cb537d3b2ea01b1a96ce3c585c3ed48d94ef468f36a325bf886d6a350ef6b9fc96f1a825fba79c738d3ea20b47a63f69e0a1c4e7b9834e61994e95e79a6df1223a8082d346abc43213f698ee7354b10734bd3c41358561a59827258e9bad2a336143e957693d2c448812e34945ebc43e8fda4513a98203e2d1ffbf99e40e368eb70ed2ea73346b810353482da30a4c6508508d15c4849d26826899b52983a0a3442a3137c5c19a1c35c74be17ed0b8d0181d81d6847f8f37ccab3419c4e9afd745a07c6aae74806d01556f834f4c67f63c44bcbe8b3f0e682b4495d9f3576f80903ecf71dcdcdb6be67a47f168e7fb33c807db23e6419dee8135f1a68cece61b81d8416752c161e0dd2339f28ef6a2eb99ca7894b29fd8ce2ae57b482fb6701031f4192eb37649bbc1793d9b608f191f336cd876816de96e66af4446d8293b34d6a3c3058b99a19927f9af80cce3e97a8f6c5665d84d0608ceb3248a6c86dfc598d2935cad506cc40699529af9660bc4b3255d7b2fbaa485bbe05978b918c95332cb9ce85490d3a65ba03e5f9ec5b2d2c9cb09358996448ce9a7e18caf965a5b04196568425f33e9032a9e8efa9e62594fd854c36ea8ca55e1746e2dd65168014a4b51328107b1156c1d93b67a8a74c36c9b25bab9db5864c4bcfb925b3b2582609dccf85926f6c7857e1ac90ed434f03a16472f908b0240322f43f446c1e591285ae77c402c86b4af8e5ef16421343016c1fb206616a4ba6e18fe145a703376c7c7bfdebd8f063cf6e653c0feb1dd7e659164f98e9a2c83718f2c72432cc63293637da79aea5a1b1b49adf66fb098d530f468bafac680a3a65dfc6632bdfc3372bfb18bb6d0bfd72d8c0bedb72fd72c5dd124fbd4ef62da16cf799aab162d2322eeaf18ac4c7992e310c5397eaa0435362884cb04004bb139ecfbe17939897d9cad1eb2ec495e8951435562368155453e8b111072599996188366cb0349b2c3f24fef16b8061e4b4ad65228b0e820a6a86b0986ef375c0f6a4c34eb4946531f6192e6a6907bdb0bf3975e7f60185a7fc6689342c2ab165f6ff3b6141172dc0411b0965189b4b0c98460bb81821a8c2077528a388f60ef462ee8145306d68d7e6a8618319745aa8c6ec163d0c64c918609d7394e7fceb0447f55ca436d81d2269b3fb28c0c0290c79fb6604b9f497d4ea301b94f8189a71808ad1e7df0a0c01c7dccdd8385ff9c93532b0aaff2a9b2ef5e417f4375e032f4ebf78ced6aa61c5fa7f13f4f36e2fc9bd79c845d17dfc121eb613cbed51bf6721db5f56174dc4a85afa0d03f7030097cb4a6386b440be3164f6023e85f043b451ef492f77e1f5ff3e7d7b6d31bca18d6bd8da99c479c05eb25d08765b2af4ef28ed20eb57a25b434be610bce9e9ad3378e5e607c7961e45af2601fa82e83978de2d24068dcbc4624e99fbd75e0e9977e95e92efd1028e2ab2977969c0765326bba25b0f322f05dbcb3e276d8aaed41d08f17ca9764f005530998bafe8bd83e9905d6acb95c793f2eab2888d72e497507597cece72ba5ab6fba7dc95d18e06cdc6802e823295db5de973bfa6e70c852b9b6dc2cbfdce5cc6f240e99362e593b1c5d4af97277e7f4ae350b912fb1b263aa5c7500e945f27ae304207cb5e7571301bff58b04b86f1372a5d405c230c3b5996d2e0747429a61e96fe84258b3bb6b7cb24db10fb15bd1140a8bb85adde4ab63c62e56ea05a4a3e95eb7272ef81c5645b7f18282ff99adb54c4b173ee16d58631503a5ab6833169385c45b2d186372f812d8c4be87ad4556c105bf14945ab5df2bc9695cd5adb1489462102d63497496d52d6ac8440e3f978b53b1daf1e0795a890c644ac35ad3a44d47036a569801a91ab386b49706ac046075a36ffbcbc564ad113debd63a916837de978cb7eb3f2e64cdd10b59e4ee5859ec22ce8349d570dad66ef8f31c4b04b34ebc194d0445992d7fa4ec8facbf28ca33f69d65a72b67b458eb2aa8793ad3f75940bc631a1342c961a525510c9645eb235da6feb2064838d8db658ee9b5075950ac6d09143c8e416316228d6c502b161fd7ff913c589c747d3b83aac43f4ecf97b9d61cd7b53eb0dcb0bda6da4f521584a47a14b4342c1addb81a00356084bb62b46a0b01943b2fd1f557f814716d1a92bf1c34f9d15615f3be1868f738af74d36ec9e5c57a5da9f34cc12bc8a58be3ae9d5df2ec7f34a1caed0556be66a2575399d8e30782b9f8443a14c695ca9dafed139eae2bc901ade3a570151c945a792b765f4bcbf39d5b60aba985c90ad872d806496d56af021796add2b4d36778b82055a175d14df7baace28230f3d91565caa6759eefab24099828597958cdedc74c19aac3dc654a35e2560a4a583960b2afad87cf959c157845c3788698ab98f924cfb1d55b7e185dff96aad1a2f351216d563aa6cc08bacaaf419d29dbd155656f87d311c2aa868c66a8d8154f0cbda5b564aa4f2786ab3555512f3f14a36b2a7f29bf546f1d53a6c9a6848bea9aa2160bbd1654c06e510559daa55e5a4dc6e21525c9e625416aa905067763201546dde31214de2a2c9c3b790f355112482cb3864a85fd5d7aad7d541b4316ea7a72a034d4532d3214fc7c510ed604a7ba8e84b577553c89c82adb31a9d9f8818c64f94e7d1305eca10a7152f775d0af5375e9ef871b329b09dad69cbd94d322fed74424a66fb79dcde9d53232ad32eff9a9873c82f694a94be719934e69ea5ca25db1d3a052d05e9dc48dea95dd4b98ae7614a9bcdac72dc0a5247906db0a5527d84b9964fca93466058f7b2d495049d62447aa47eafec9fcb4522a9c8ae84f3290af018605b7d48048b9504004a3d8c94b94f0651d7a56fb7c7628e172a02e6fbd46b890541bae2a332c3d5f87df51849ebf7c44928b7ed47dfb6a5456c5563dc7bca28c9e309b453513187cae612e288e5fb6ee2505441fd7f9133f4a1e656f2598e450de5fdb99dba2864c99145177942d3152bd1170a13feca38de98508b2633e94d4a83b2a771d44ed418609f647e94a0995dbd7de025037da0e88a9ca8118204d71f854038b3339a2f09ff2a8a9c036c4fe47a9e4113c27e7cfd2d38ff93eeb0d9e9d6a89f4bcbc19c70e4f91070d9f71e27be13754af6993d9d15d08e9f49ea4c54d633f74f3d7e7e9fbc6a7944c7c225bd93c4ec83fb81909dfd9383bf7fb4ee9e00a54875a76a7a72beb9413b00213e07c569d563488ff6ac4e962ac08a98927409cdfd641f939b11cf7955789caea66e559094e425da7685652716b3453f90ed3861b7711762c9c06e7311132e4dee77bb08d81a6ecbd1fbea1253711ec86468d09b5ef4b9cd8f04d9a77ed12601a6c2b9e6cf72d135c1b7e82deba9ab6ccdb979e94d465d244800b2698a90c6e3e953471151b6790e9a0e6d5309cfc4cf2263c162d1a66e89fcdd160d331fff764440e9965d3c55d2ed4c9dd20419f1526445c1e66cf0931ce721edd32898bcfdbf6f7174c495f3fa2886a61a1ed11f14a9307c68090eb529813e8b4bd4da4bf4cca52d05025efd16e9f77792f29dbf45a7be976a91fe507a54ba018ddd9b9a25c57349c153252dd6c869b040696c0f6d9a0b004b4b4284db0b4a59b03ae545dbd2c8327b91b5749617146766f464af64826dd51aa57081e0d1b2312b2ef3f753bc4956ce7aa627024aa128416763a2545ed1e0b240129da26fb3102c94c26d860e02d4a4be14233685251b449ad6a7e92884ba5afd7ec9417a2bd45bb949f671867f7e124f08783b59901272ea769a7de0936c83f0db4e449a0d75a55c1d24c5b4fc779ef125d7e733d14d892c10d9e188ff494b10f7cb3a0249acc1fd8f5812480727cb625a92153c1d2ef3b48f51c86351f7a46fcbff1bd1e5232841baeef6a91690b9f92ef7489ef81953f5fa444b3a19c9d5521cf4d1507a9c90bc782e421f84848a1b073dd72419820460b85120758c5dea472900f7da7f2e9f47f217358179423ee36199f73b51f1af7111abec8f6217bf2c4d6479b567c12c18a3c2cec844e8851dbf844ec0f008eb441f84471647445d4063055a3974aeb6e4fd91c632ad77deec8e05f7a74472446ed292641586a36ba951df77211b05e1080959a8d5733edafcaf4695b7b7f0997a33fe8bd70e4cd19a79cd4935308ca7f1b82d9e3463e0664f82e6a31407e2763ab9184853c3e77868bf82bbc1204e45e61280e484a22e805671c5ac116e7faea4ce8c8b47dc74c560a458dd941f6510a2bbdfe2bec971158686e41f28a8a96fe2107909453557bfbf798a28f95dd33c0e11423ebd01b5da89e58ac00cbb044dc8af1ac7bf226325ce0e5b4512c01d495d0a089337c0e7135244836fad7911822368e1bd631a1115b0e61051168880cb8301dfc442a02a58eb3da209cd1b33bdf50ff4b1978569887cd724b561f643d040674b901a1dce10e10c3c90e8cf8d58b70287196948385bb437625593056521afc822abf23d0d23d564826008664a909d9b43431badb8f3348a18280729ee35d0bb937e6a6e2c85af29cbcd58342c0d599762b2a1550801d58ab10a4d104ea428e84f8e370c7a32426598e09ec1f21275cbd76123508df4dd6b25948441cd7e1cd124209f3450cfc8a0f97c7ab80f49076fdef72d7828389df16fac5a41ade04baf40520cb64f5a9e2e105feb15c9b2fa82d10ef75900341515b4530ac8209d13cfe2fecd048bb1dd151308217536e9970140f45f4b3f2eea06e868f21ae0d0316cc6d0c110815ca259d46334096e73da6645203fba9bd2dff1019fec1358d3480a0f11dc94ec4038edbf3c12ba010ad3f8254490026fadc8bb527fe434a06da123fda6d329ac229fe15ba3316188feabe1cd6dcb47f2661421231d3f7b5fb6a6aa39fb1c2cd926538fd2e88d4a32567e676ad61737f3f1bbf22d8d151f81dfa126c16cfbaed6bb5d0247da7449b25f0c3ebb85034bd901f51aeda3d180cfa2cb115090e67ce5e132e64c23e5aaa997f3261f212d1bcb5c34f8a7fdab506947c2334548c8b93df92a6cf0a061ef05814e579c8f720ad5f056347b5f37db684ab3d9701e277d5b9ebf2e966a7cacf596b70e2076e7a99e73a837343d342eb0a617f1e8daf7a26a138f40a117b0bb1c79d33dcd0cba13cd0ae820a5961e5bd993da875cf27ab3377ff0c790b36d5afb8e3c6c7ef4dc8f11e29abb11080f0f0e892a32c67c7841cd7de738d3c079d9aa61739df72498f064b8ef53a5ea522e87776fcd5496f73ba207f7e71109dc4430c11d5d8edbbe3045350a76aabfd0cdecb3b3bbb83b88491d9105c44cef28ec213fb234db075dd114a0cf613ad4b5a76b3851d5d6b748940d0ea83b17d1355e750debfe780643a6cf3be230fe1d2972c88b0de8e8e32db4891a0743d4a8e8b26b3a0473146ecdd1cf51a64beb69ce73fa96d05e1e736b277cf6d2d399b30e7dc0ff1cc060e6023a70e599197e16f2272977d2dc212439312a66875cc1c8b44e16cbd98e3ef72809f2de71c245e56472038c65caea81499c55c4e413fa8ce242a8ccfe5f070eb7bc7d780a385ac4ce1818c1c1fdf72cf886ce092b07926f4e701318d79f6cc37ee5fc1d6f721be99309f9dd74dedf7d56a16ee6f3916f4ca5f637812a75886671bb2de1d2ef304dd2902f07c9e06e5d6fdbe626a371321c2eddd39b7bbf17086ff4db6f348929e106d801d24ebc0936a442715b09b1b443458d73c10d9b20518446bc6ca11842204d73634893524ee71b0c3c3a5a5e10d7f1674842a506bc05a7eeaed635c3f2af0b6451ad3d509730414d62d4d74109506adddcfe9f04035527b6b9cbe29a9afd09d59430d465a9a4924dc69f998bb3a55e34e01fe2934791a61b274b7a188d29a6d8e0d2e669138684166da346cdc762c5451a27f3787a9fecd0cb8a8d76cba682b9efc8cabd33f8ad727890e19edbe38532de4cef8f1a5a838e6741da9a8c5d533838f0ca541419b310cbeccb18cd22937c745d6665631a5222b4330d7d623e15c1977e93f09ce30cb4860579fe7c65689c32f02b63296747867386193c45911f6b28c96a4819b963c6479122895cf7321e703b0f309190023b4ed97d0c7883a3ecfda263878b3706e6131a56c7c1835098c38190129a08c5a225d9065006293fed9d0d2d312b64f2787cf98865cfa9a0748c3b7f98d025da619e64554d17930b05539511c09848b3be86fa68c1c9a38e33fae60a6b2b4c03a7303438cefaed0180a83975940b0bfd7119af484c5face0c86405c2fb70b140907e17cbca318d3b98bde030f87add85eb0e5235c0f22f38c74a4037d178c852a163060bbe4ee6ea268e5db2b6199362a2eb9689382dd9974cb20dd2baa8b9e53643828405cb249bd821c12e38e9f0b0a08170c4e58fb1210b7e0f436d3f105baf95ddd9a642db746407948016cb577688ce4cb5d8137d2185e5aaa90031642e2d34783e220c31689cabf97cfe0b3ca7ebac144859a32d6cf467b2cb07a803ca089647a57abfed3cb1b81ffe92d0a5899630fc86562c2b47774f3049604e4db66fec8afa0e0bc80072578d2591b6b3f2ba4d96c6c76f15c186010add1cad84a9c7bc46e567e6947cb2492b1d2a7fbb111157d85f682dddcab63634cbebd0556d2232ed1bb2a9434a6eb1339538e1b13853f0a93cf4caf3cb8545943fcaed512a09f1ab98e3994f39610558f98a711450e215d45342c1f3f593f297e5b299c42f94ad9fdbead220a4e03a2779b2852298f09787ab28f16a8d425de1466fbc4089f34a2a9b96657e26510d9dcc139e12863191171aac941fa65fcecbd8a06da750a0fb04feee064ecbe227d35fbdb644e93d79c2c6f9fa89e2be79ac44f04ecd489366e0527423764355b2138ed98c2651349be45d1f551da4da8c7a8e1d3f26af989f8631313455ac520192c9996e9d63757c4c814e8442754261b7bd06f16392fb1c00570a5c97436ecb58d484b56cd8d4048b2585d91b8495c12b019485dcce494e9cc14efc884a2934af74c7e24eea866a907912644e881b4b009289e0c936d0a48f87355287722455e1566a80c1217b789754ba090238af39e4bc47c47861d98dd23bb7b4b3d01e91ca4ff3e8e3f88db6a7896a25a468d322c77aed231f6d5e8e956117c134b0f93fc8b43125db284245528e794fd162281ae5fb2e39912cfced0fcb1488c8a614bd13244147a73a321e21e234d0a393510dd0810f7794086473c16a3db042d2e2a6e33492140f6e292964108c2fc4ff364083beac813db66418db2f78d772209dea724b491103a6eecb46a64812ece193b8524044d69b9f5221ff905045f0ed0fe7c03f08c4e07e97763a6c3863ef838129be2e1f523bc119cb18f941e444528287bf878c718b0e3da7c11d1ba6f1ea983703a5388f3f8353de0ec87951a8166732c3c535ab3ddcf91dfed0746a9e70ee9e99227409876a2d4e1b4d403afaecfe524341d5216c6731b18e934aede4830473ebce30d1dac399e5f48929571ca349f0243db0e3ba11db4bbe4712c61450c5cc383d97f8bf6751bf25d06f0dc40de2e59d54c7a06e645982f2af836d87c83b6bc21b3f42a63383e8d8911aab7065c6b93805ab5466356ef16116cef1a89ece9186a50d2e1e42ec60cc68b99d2f0d7683400d9fe7fdbe19d24d64251048cd2041edb3c2465d6753a8c3e6328e18b2061c91918551e560b78c74bbafc0830062e9cb733193c31168eabc3df8185bf489cabe10c163d1b768f705ff3606c29db82f9a1be67a2bb179d1b7bf602e8bb680387d5fc05cf2f2358c0322e189f172cbef16dbb92549fd90b557c89bf112059e83c39ef2d42c91f59ba46841617bc085451f8af3293a0b22a856d2f719ab0062b05fb67c0c0f155111f03f0008a8f7d17427b9453b2d8839150e29748af1800d01487a7e6a8fc70a2a6e8d2d9a8c5087930aeb11427dd7d1ba193613bb6a28c859809c3f39ff5ac084d50d5fa7d1962640a91ec400c12ec441bc66c7095c01e6388d984a0e4d245360c249de470de54f121a204044c4f08f28e82aef30846bfa0ae0a9aa22f502aaee6ee1144e824f80c888878e1d5afba0436474d948b422145d56cb4773106c845843e9c081af4dc34822c3ffc69c80c5bc1f902c3e4e1fa0f90dc58c0cee87acb65b474f743c871b3c726141dd3d46f7fdb70eb1d68492210873cc5a436107439042053853761c1098f474cd10dcf5807705ab06cb15251381ec35730b3a9f0e41a46423fb80cb0ce944c747aa8865796a681a55431d368ded9aa018749619230c70bff7f4f4802985e23b4104fef42e24c095f8022169b5771751920b11e8b93f8b7856af35177cc9c2a6693c024aee14ba46323f2bb0a20609513e5304f1ae6c86ccbc26985d61ccd2a12d11f09c545f092ac4ce2979684765b511e851022b991b4c935210df9b326b3ac0830f18e8245e83f8e7d9acf1901ec99dafee46a0ee5703535d9a0732c11f56da2037940ec1810841ac7e683ff33c0ce24fa6dab1306300bc6e4a1282f7526845cfb416b3c90cdf9600ad5e6dec7bfd0528a7a323d78027307150d59ac128c9935b9e1008bfdea77908e041c68810d85301ec488b6492580e51a14ea5b82069fdae75bca6030b1fb00e50f8162ff1f969a4c0a02215227da404757a416565601f49bd135b4680d711c8494ba8059d4e18ac2b6024055ac666d900d8a8a1a1bd7804866030fac7401225077d83fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem full_check : verifyRows 200 1000000000000000 rawA rawB 1601 = true := by
  decide +kernel
theorem full_agree {j : ℕ} (hj : j ≤ 1600) :
    read (table 200 1000000000000000 1601) j = packed rawA rawB j :=
  agree (by decide) full_check j (Nat.lt_succ_of_le hj)
noncomputable section
open Real Finset
open scoped Interval
def node (k : ℕ) : ℝ := (digit rawA k : ℝ)/1000000000000000
theorem node_eq {k : ℕ} (hk : k ≤ 1600) : A 200 1000000000000000 1600 k = node k := by
  unfold A
  rw [full_agree hk]
  simp only [node,packed,Nat.cast_ofNat]
def affineSample (x : ℝ) : ℝ :=
  let z := min 8 x
  let k := min 1599 ⌊z*200⌋₊
  (k+1-z*200)*(node k/((k : ℝ)/200))+
    (z*200-k)*(node (k+1)/(((k : ℝ)+1)/200))
theorem U_le_affineSample {x : ℝ} (hx : 1 ≤ x) : U x ≤ affineSample x := by
  let z := min 8 x
  let k := min 1599 ⌊z*200⌋₊
  have hz : 1 ≤ z := le_min (by norm_num) hx
  have hz8 : z ≤ 8 := min_le_left _ _
  have hk : 200 ≤ k := le_min (by decide) (Nat.le_floor (by push_cast; linarith only [hz]))
  have hl : k+1 ≤ 1600 := Nat.succ_le_succ (min_le_left _ _)
  have h₀ : (k : ℝ)/200 ≤ z := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 200)).mpr
    exact (Nat.cast_le.mpr (min_le_right 1599 ⌊z*200⌋₊)).trans (Nat.floor_le (by linarith))
  have h₁ : z ≤ ((k : ℝ)+1)/200 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 200)).mpr
    dsimp only [k]
    rcases le_total 1599 ⌊z*200⌋₊ with h | h
    · rw [min_eq_left h]
      push_cast
      linarith only [hz8]
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  have h := linear_sample_upper (unit := 1000000000000000)
    (by decide : 0 < 200) (by decide) hk hl (x := z)
    (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h₁)
  rw [node_eq (by omega : k ≤ 1600),node_eq hl] at h
  refine (U_antitone (zero_lt_one.trans_le hz) (zero_lt_one.trans_le hx)
    (min_le_right 8 x)).trans ?_
  simpa only [Nat.cast_ofNat,affineSample,k,z] using h
end
end H1Tail.WuGrid.Fixed
end
/- H1MarkedSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def primeShiftMultiples (x : ℝ) (k : ℕ) : Finset ℕ :=
  (shellPrimes x).filter fun p => k ∣ p+2
def markedSifted (x z : ℝ) (k : ℕ) : ℝ :=
  sequenceSifted (primeShiftMultiples x k) (fun p => (p+2)/k) (oddSievePrimes z)
end
end H1Transfer
end
/- H1MarkedDistribution -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Transfer
noncomputable section
def markedPrimeBand (x a b : ℝ) : Finset ℕ :=
  (Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
theorem mem_markedPrimeBand {q : ℕ} {x a b : ℝ} (hx : 0 ≤ x) :
    q ∈ markedPrimeBand x a b ↔ x^a < (q : ℝ) ∧ (q : ℝ) ≤ x^b ∧ q.Prime := by
  rw [markedPrimeBand, mem_filter, mem_Ioc, Nat.floor_lt (rpow_nonneg hx _),
    Nat.le_floor_iff (rpow_nonneg hx _), and_assoc]
end
end H1Transfer
end
/- H1WuAngularRational -/
section
open Finset Filter Real H1AWu H1Tail H1Tail.WuGrid
open scoped BigOperators Interval Topology
namespace H1Tail.WuGrid.Fixed
def qNode (k : ℕ) : ℚ := (digit rawA k : ℚ)/1000000000000000
def qSample (x : ℚ) : ℚ :=
  let z := min 8 x
  let k := min 1599 ⌊z*200⌋₊
  (k+1-z*200)*(qNode k/((k : ℚ)/200))+
    (z*200-k)*(qNode (k+1)/(((k : ℚ)+1)/200))
noncomputable section
theorem cast_qSample (x : ℚ) : (qSample x : ℝ) = affineSample (x : ℝ) := by
  have hfloor : ⌊(min 8 (x : ℝ))*200⌋₊ = ⌊min 8 x*200⌋₊ := by
    suffices ∀ y : ℚ, ⌊(y : ℝ)⌋₊ = ⌊y⌋₊ by
      simpa using this (min 8 x*200)
    intro y
    by_cases hy : 0 ≤ y
    · have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
      apply Nat.le_antisymm
      · rw [Nat.le_floor_iff hy]
        exact_mod_cast Nat.floor_le hy'
      · rw [Nat.le_floor_iff hy']
        exact_mod_cast Nat.floor_le hy
    · have hy' : (y : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hy)
      rw [Nat.floor_of_nonpos hy',Nat.floor_of_nonpos (le_of_not_ge hy)]
  unfold affineSample qSample
  dsimp only
  rw [hfloor]
  simp only [qNode,node]
  push_cast
  rfl
end
end H1Tail.WuGrid.Fixed
end
/- H1WuSparseKernel -/
section
namespace H1Tail.Sparse
abbrev D := Nat × Nat
end H1Tail.Sparse
end
/- H1WuSeedKernel -/
section
namespace H1Tail.Sparse.Cost
open H1Tail.Sparse
def delayData : Nat := 0xff52a101248257f94e38527e95bfc03b44ec90fdfdb0263a99630feaf39271ffa27f432f98968003f97614edd2a29fc69568befba2fe0bd150b789e7ef17badda4f9bf6e8759bc0431fb2286e4d5ac0fd68697e25ea17e9fc7c51125fbf45ad65983f99f9dbb745c6104fcc501afa973c7e4e13de5aa803f1cd37281ebe5f894e7af43528fc2199e5845837dfc5ff9d86dd3ef3f9808a15cdf74e1821d7e5afb7e321ffcdb07daaac17ae2053ecb1f8fc2d64df607489e16bdafadaca5f5d9057d58f8380198abea245a03f628df4c079249bd0afa3762a3f59e17d07445afb0163e796bb2141cb9f379a9b60ca04f993faee190177cb59080c4f99be5091c556a5c5f232da5318c8af8f0933e20d7c7c63dca98cb9f3e27b7da1df03df0ec0afc7a9a0f84d2b946bac07c1228d5823bfbdfeddf0825439efa53bb2f7ba0f7a9c3f15dc8d7bc07504d86393dd604089da44dee5e6c7761cdaf7065c55618e77b6ec137c52a9bdad2a228b43c5ed179d4a972def662f4c0e7cea7b1d0d6e81cf9bd84503e683e35ebd0ce2d83a62f5bf8d34682ce7acb59a94b0663d5b765c536035ea89ff21213def51c25b06184e7a79a5e8612c2bd329c7c6d51c1e9433026790def478be355a5677a27f22c087e1bd09c29ed8b1e1e7fc613ea420af3d556c3e137679d63e74895333ce0e8c3ba3401e6b5926acc608f331ef5c8d4c479848ac2305963cb80eeb38befde56ec3ac2d938f28e87fffec817932d7154ed653c8f35157d8dd9e427f50416652f1eb20aedf72d78e1236e3aebabc665b42b45281e2e12673e97f6f147b969e3383788f6fcd4fdf4bc3d81730b5a49e19a57fd1eb38f0a45231c8bdf783dbc32ee6793c14a7a6b3b4a9e05389a144340f000eb075a03277ec089f7cfc33bebcddde15c39df0cbb61ffe12ef5d83eb6d088779a5513682b7bbc2f418cb61e5ddc5ed4110a76eeba1cdee48277748a18f22f47bb9a1a57ac1aa5dc7f1f404ff20ee16b5e2b094a76f6ee13272653b71409ac14fcddb385161b3338ed734ef7cf99376a53a9ff5c513b4866e24c723dd9f183a74d848eccfe81f4ef2f76538736177443b1f8d2e92d051d8aab61351590ec2c815a4beaf7601d3d61ce763af6b37fddcef5d763e8a812506eb891aa9f49c275b020809f5933acdd9d67b2629d61d1b68071f2eae5b40f88eb3755e6d36410993aa50032bd20bdd4d64e55cb94cea424d8c5b8d8750cb9f7adc2aba7c2694fadfedd38f817422bfce99ee721d31ed74bb06c59b65b3a534cfd90a2a9d248b4c5f9306e8fb80d16b46a746953a0ca7fdba2a736ce0112dd101e84e675d6e8581a9cb5ef17417a08a06e7dba0199e3508cd9cfbb1c10b42c2e7b4b4855c8d673c5ed822864739d8c0614f84a1ce745010579d8e7114e8d217d573743a8a135cab9afe6e750ce69cd2d8450fda30e66de8b5e170c732287a2b9921b9870d75cf0589cbe6b8d6891d8e5ca830194f4772d0d4cd1ae63b95e340d4beec1ca9feda517082e5271d72520b9727f220a462af39355aae50e219c95922c101d3ce483b80a4de30722d6f5b59ff6b90c81596f3acdc812582ee4f2ae3e052cbde9e471dbbcc185b9bb8e3a80f40cdc9c6cb8df3a09a0e33cedb97d3ea718a0a3e0a5e038baced068670dc584c4145dbb8e29988d5c7a77713857d23ba44b891f59d924e71c43dfa96923b0e1f6242382c0b70e6a57f810dab8691c7774d439c2f731800562ae152bfa59cb957094f34757099b840435ed0e5d9c1b068d6d49a6e0af5b5f2f6b77043412b502c938176a5472ab85c069a0a178674e00bf75382e586ff18f2d1679337ee9159322f21bf22d8e6c9b58df689386101916f9fdd4e6cbcab7c5b86df40d0dbddc11ae07738dec52ffa83b286f4e2b912ffff379cdf93aa2f51bc954afedc816de21ccb4c11bc6efc79f7590e3377406cb549371bb4e84e165f20dd7e69b8e5a636eaac882fe0e9b74b2e160219a1ba07bf5e39986dcdb070b4bdab6e5917365430eb7225574d15d6db8c0fa7e6cdf2dc37a4b08eeee6e076613b16d136f97ce8f197f5b77a364b9bef0db9442ad8e62b6db5b51d8e56fb6d0a473a38c6db63372cff126edaf0e10771c6b6d6404568807036a7cc163a7f01b4ecb0162ce90da4d7fc3acad96d1253c162184b67ef3d21d36cdb3a5ee29adc18d9aa1ee802cb26cc0a36108bdfb6561ba8c70b71b25f2d1678ea4d906be7a8c41d6c6ef33892f00b62d439bc8fe69b1186ce9432e2d8635e81ba2106c1d434b44b0a36046baccae109afd1adaf7a336d7bfff045b1706bcb939c916bc35db93dd8c878dae8aef774e2ded71ca009a057f6b79e4301e71835b2bc2fe709b5ad44324fbc00ed679419922bca6b283509c58ca3589e4a5ce11adabfd764897d2cd5d5e3bae81b26ad6862d97b64b5610d415139b5aab6bb7298198d532867768dcb6a84d79fdfe8eb53836049d7971a97001df61248d48f29d795d286a33296526128b50f5ef1fea349a82949a191290d3ebcde4de4cf69e17b8232290b4e6880be0f2bda6e292ccccd76d34872a936778698fcdfc0f61034bdb154d2ac55a59bdd75cc7f6d2a5182f1dfd6693e20d80f8933494dacf85d019a45529b269c90d201be81a6f9368ec741bce8c2b46c047ed1df35a30e7799ae098d15e65ac7d336689ac7cd3619834432e65b5b5bda1c7c743e13b8d0bb0dbbedb3168491bf28178eb41a588759798da08118ca99a00d017b6bceea4867f7709241886b3f182e7109efd9f3a6c48cc122cf7460bd2799d67a5c5b360e8433c8ad885c04999df3c1dadd13cced10bcafa29267541b5d28562339fd86eec26e99cad199eb29d0ce2db7f58aed3670271974339f3377039ea36d319b6673b3c6b5acd8a654ccaec366b0c869c4667b34e2f1b9890619a1fd03b3ae2ecce713e18169f665f1fdd2b10533255aea191d9598d92f57ec738cc43c3c5562a4660d77fa67fd5b2fc870eac15119792912e89b2acba0750adc28665bbd0cae2ef8b2d3b38e14a73d964bf5e5a80d4cafd27c59cc8d656a2a58804db32aae06d55111995055da5db368ca59dc0a238c1651884ada70d4b2820db1b1996193bec899cd540c9b691ee0a46c64c6dfd546dfb32593b60b3aff5927836ee583fcc913498805e6864753bdadea6c323069802d31359131a8d29feccc87002eff3c99642398ca83337320798163bcef18feb1e782dfc4c7ccbe3ee7b0563d1f6b0e6527b1dec7294ca0a98ea498130e900c7297b8f3a4fa6380559b5e2a031b5f6c01fdced8d5e15d9ee6a6c6863afc988b6632eb597ececbb18d26e1ccbdcd8c1798063a6acc5e2fca41361f62dd16b548e63b1645795c5929d8ad11ed440780c53fc0a430902628b7902e4e4c313b88e3dc00bd898aaa8351e84c49c871cfbf666239dc90f904b3112bad44575fd88443b55e77a4c3f9503019c8f61e841708be2bb0e9ed6f9fcef586fdd191c6f2cc3561c00d994d6196a7b37c39c30c120bef633a985b76d802a714c2b2eab44a22961450f6c8af0cb09854cbc62d2184710f6de992ac20fbc714e42f60f378af659f7306f89a004f6c1832ab7aba476cc16c9160b290460a1e390b18e03046bf46250e4981e4668df0c10c0c969ad442f86050502617371b01df5c91c056d809e1c6d88ad4c0264583e89fa5ffebe864e51eaff52d3468985d7f57d9a77c512bf832513b6a1e5fad2ec92a6acafcc6594190c917e119e9d6527cbee0088e104b05f5ba107a811eafa39ef4d1db5d7ccb6bb59c02cbe3cf026be4ac5f0a155bfaa702f7ad963d4ac157b85415b717eebd99dc140c7975eb88be19aca42f5214ef07a1bd7a3f1fff691e8bcf6cc8ee7bc35e6704b5557a8af2951a4fd008578f9081777296bc53c1d2fd5045e157ff55be94af008f94fb2f2577b2fa1f41766bbb0bc1edb9065dc3fdc1540e02ed7cecf051945766cf6986345cbb0dbbb4144685d727e3a6a0222eaf0f63e2f7457526fe0ab4510ba6ac0d7609e35d210183623002e8651652b810573e11104933dab9c7cbd0c6cd55ccf87c0ac5fd2e5d94e54d90dd729b301b339d0b924dcebc18995c7e111877ad9ae34d9f79a3cb571555beaefa7cb881f477696135c2c9db2c7741ae0c20b04f6b29700f95179de86b7df12c6a01265bdb2db9893a42de36924a2eb716ec9dc4ceb06eb73c38303df985b89c158abaf72dbab36ace169d6d84323eb7ef8b699650f41b3f5b3858be36c59ad91ff9a1a016d6c3e97a97c8b0b5f699c30213f5ae6f41a64f7bad694dcaec466d6af90d52af4b2b553d6af6285a5a95939fbdcd4ad409e16d4707969b3940931c94b4b11c3d0a06a5a44378331aad2d17f0989a0e25686e2ca5c2becb40e6ad99cd2a59f2dffc3701c2cef456c4b77056728d80b759f0b36bc2f7f8eac59a18d44e8f2aacc69caf4d4c8d65e3972830220b2c92510759f859503f9a277592c9df6806ac0b9649e6af52e12ab22691a12646d58fef73bb91e12c7552ffe6ad49635954778bb76b184092e204af58adb46c6e915ac4cb24f8d86cd621454c0d731cb0e18c41c4c0c585c777247c652c241492c8380160cf6cefa939ab03f1b6d0db8d580b40969b2972bfb79eeaff2395f8a9e30459b4af9cb747df7f457ba10263ebedabd2e28a2300695e45e9bd43e72aefa60715e0365768e671b35ffabaa4e8ddaabcd5d0150e040cd4ae58179046a3e5717c3cd5232cab81be248241355bbcd4f2989d6adb5dd534e9e556c6a8917c7b8ab59317acf47c95a78775e2b754ad13b2718666e5675951acdeafab30a8bf9afab15934399e2bab2ac7197aac2309562489ca518e92b082423fd184d57f01d3ff70aaabcf8dc807f2e55d38705b9895aadfa3db681b0956ac23e3fb896ab2d959c033fc55828d3799bf8aab7281bc6f0d555684f3ea81b0aa8bb0037f40555319ccfa5a12aa8eb11d9c48215424a1196a626a9e9dde5e737854e0b642f1439aa663f1c238a4152e11b53b9ff8a9482035cded6548fda0c35fc8aa3dd255739d5d519dbfe4324eea8a677f17c6df543f08ac1ab4b2a156b0aa3891d505a90d9bb7a0a804e623888dc53ee42a9802c1a9ed097ff11be14f17905cc3c7aa7636be373ae1539d8891d16e2a9c4adfce9afc94dd4c0b08a2e2a6c20a5652432534cdaf958b7ca99c58cc9531714c9224347b386a620c2af7ca7a52fc3a7b9916529740a3da38c714b4fbd65a1658a57f963149d4252aba7bbad0bda94bc2a29ca4694a0d8ee02a3cca4de862dd4997525b2364aa8a52923825213041948cb9b610169aa43d9407cc0b6520aae2a0c9cca8fb49a6d96f194789e5c783494a39cc1334fd4051ba48c8231d9a8d319003b862d464871174871aa2fc0f36d93635169f40488ddc28aaf0c239b18d4507407a0bd3ca25b7fac3194f5119b0aea0ab12882d155c888b943c65741ad3e6a1bb14417765f50c97fa019a96a85abb2913f3354285b8ea52246a11aceba32858507961bd7b7dc2832aeafc642a54145691ca6b60a07ab0f078f8a502957f6bad2d280aac63538bad40056bb0418029fdabcd6253c64fd96347d6ca7a7e2b4c347f0653ec5c4addf0629f3af4759e7c44f8984b8de25b27bac854f9a8e13d86784992cc69e9b59ed1ebd54f39bd5ad79ab2792e7a1d475f13c478ad5d88a49dfbef6972d064eea0e45f44cd276b1336d7ea553b0900c1f21789d5cb725e4ecd4e9a7899b159da7434ba4b047d539cade9abcc4e9cbdb36ca84074e4afd7d0e151a71b917fd1d6c1388d290b8dec69c1ee697482484dfb9e1ec4190a6f3e560952b1d374fe4df170209b80530f1b1b94dac5bb581429a6cc47e35460e136131700516fc9ae1fb4db9bf44d5d378023a90a6a4b9a889591d34d6c47b728d89a43e1dd79c654d0e32c5f7a73a67d3b54ed0279339af27ee808e99a60959ed4cd4cbf4ed6f80b72655cd9197b789325fa65c5d11699087470668a34c708d0c1083aa62e710c22be613124e589c8a60986b25e0802344c21eec7625dca6072676caf5052feab5a28562297ce207caa48b4bd375748bb4725dfee8894b76d2eb11c68732fe9731672abcd454b852288f1214a5b8c9fd710b552d781fc5234409694fce48e9964b36f7840a101a591b99664201d2c3fc5cb0ed5695f8e4b8922014ae8f5efafce4256abe19ad30512b0814b6d8ffe955d21ca780604a9b1f606f7442543d852efd40529d112f09c4b894c1b753d73fe4a4d7575dec7b251d09135ed371289ac70d445629426a8a4db7cc49fff9daf436524f65131e88a19276537cff422e938bf924f9ed849b2ae46620b8a4cfb18b64ebc126306c2b799c092f1ac53acb6d4965947af5048a4a92b02c53d0524fc6b43ced529257c5c93556d4918ae47f66772482be8145928123c93c6fa9ab891be4937664c648cbfd8991c58a45c6cf6a02a492296e73a1a5ee91253a6a74509487f84293e90b2436375942b4892165736439d04908c9d49cf77f4833441e2db01a4101ea685a1352034e8e6e815e8ff475d90495747e73f6dbb40ea3ea23e2e5897d1f054ff49c1c48f5cc838a73c0479b782be4b2ea3c4481a3ecda11dd6b0fb451ca8ec598a744c40474ff07bc3735a39e8c600b80151ca914a63eb1e8e2eeb8260ba64704aa900c5a62378f1cfa3b8e51b7c83e05866e8d98c5477b28b46b9a8ab94133a353798c806d991a5107d5f1a308d032a9521294466eed21d8b8ca32e24c280eae51926a9f72ae1e8c6e202c0840546247a5790e512308f4a6330f9517fd73fa2d3588bd9aaf034fac45da52c34073722e3ea751e697916d56fdd891ce8b45cfea2d599459078edd33afa2bf077612570515aea7eaadc6a8ab294483797a4546ef733e083a29a4cf977520d148926b879e968a1ffd5fa5e0b44fdb90326230a275bc59a38a451364f72de7690898e10ae2f96c44b4d8618fafea25156fb32f81512422484d313288fcd3db58ce6446c506793429a22d1e4d6312bd1120ba4ce1ce4886c4cb9e8b0c442424041afa4a20913ca7257091000c46e84ac087dc81496f7f243dc563ca786a21e538f803ce990ee24f2e1d630874d77b7dcfc54394ea2e1d792a1c18f6786ca390dc5672f44c8e86bf3663280b4434de30d9b4c7a19e18b6a304dd0caa19783502c8631c3db086154307442958916217ad68fa967fd0b9073755932c85a526e2c332742c110e98eb7a2157caaa09ad190a7882fd048e8851966730bd09427b4cd16befda134f6cacd1bed0962565352dbc848e89bbf94184235fb8010aaaa1125cc516a89d084dfc2e3479a8404982711e1041f120b19841fa0effe7aa8b8fd073b83b9a836a837b99596e35041acc0402d61220cddddc70dca1062afc9c2559482f39535f42a04168de252ac9b20abfceb19c7dd051c76fb38660826c93dfac03441257e7a491cea08a5db7a3e6a1041003805555e81e69dbc305c440e2a57ada5b5a069026404e1bd0305b35de21b68161bb763ab1240a0578513d842047ed23ce766101fd98547c80680ddf6004df89405e991b676952027203cdd061d00f7c4b87e9cc805b569780f5d401d6ee5eca8f20069e080e4ba0fff44b77c55407fd9e6c66a00c3fdcddb3db2db9fe668f200a7f4fef3401fbc8727f59b0682e2213f9cea7d16aa39fc6837bdb8310fdf4b6e3b4e1a7edabdabb57f23f5d9a63cdf639fa6f03c2142e8fcf8c4a3876a67e5d1917073233f1ef2b62e14f9f87b1df8b64a0fbff7ef28b4887de0cd8aced043ee0f8f02a5ce9f68cb29f14cb0fb08fc1ee27667d65e6460e0413ea3b2bd5afa89f4a3ef73a6d6cfa155339227327cec6ee9fcd043e6725faf31c19f2c103c5c6d40f9249c1c5e5347c74737e1b35a3e2b58b9d02b11f0e42086602a0f836ef7697f967bfe0074772d13df05140a39131ef0d78597474cf74c66d19e9f27b8922ae2a1883db6160e38a1b9ed3d3fa8852f0f6651c9c614927b15e7801104a3d7caddbd85b41eb73acb5efb3cf5812c34bc3807aa45cb7c35653d441f9fccd771e9b0f7b14a7ecf4a0b1f1c8e9c7a3490a0cbbca3d0c7290065df9e7f55accd3a08f3c3cb2eb8cb279c6920a278b53cd5ae24e435e9e6411254018c0f2ea96564352e795a704c10ed13c9fda1c2377a1e4945cc348a1cf21532eeb0e3478f03b4e18b313c6afe7bf64ca9e2ef7ae1293f8f143c1a68c8427888038d94e1b3c372396463a29e152afd89b998f0766462074a27821da24697ea3c04520c244499dfbe4154f0418efad3e491913a77bdd0d0319063bd292d169f361de32779f3e048eee873d66b2c0775bf9f9ceb6a3ba1ef308e7779dcaf9dbd77b44ee282ae71a61676fc68bd664283b7270ceb379c1db36019346928ed6c8acb5f2d4769f30f2d342a3b4421afed5d89d9c5f404c8568ecb5bc582bbc0764467369591c3b170c3bcb12c1d85fc91b524dcec03e9f9d0e6a75ec20f3469c93aeb3b4221e8d9d703d82c5dda0eb573fc7bc9fe7596746b9d4eb3ac0ba00223241d5b27c02c5908eaafeb9965d86754378c50b5db3a979425b9eec1d46c130a7d86cea0e1d1c7b95274f34612ff07f3a6fd5db4b2539d330ff7ef5060e97205ec6ecbe74a5f562d55193a498bc7bc1201d201a79c53d30e8dbd9ab70a66745ba0c889d493a24c316e7d7e1d0de75d3c99fce84bce1d010be7414636c326053a01898076f989cfc7d9032b1b0e7c21b422bcf673d0599855ed239dfed4f278881cebe44b01d628e73efb77959d0738fa0c92fcd839bffd688daef1cdc231471692ce6c2ab957ccb2735257bcf197539a1c9555605f9ccd41c5e80b14e64d6b11d58f673189e8517f813985614a140d69cbf488fe537d4e5df7c24acd5072e29698e8915396ad630a81489cb23ffec81bdce57923ef0113272b062e9311b8395239b248fbe1ca630ffe9fa14e51aaaa44521e728227f5626b7393b9e423f6f69c9b24e7131c5ce4c45bb6c62e272580be2249ae39271729619381c91257451fa44e476860733aaa72323691848863914b8925fa449c883cda3d09dce4317c178e8867210d1bcde2fa39049796f3b959c8075c4a88df8e3f59441cc31271f40910ab0f238f6ca4e08c749c79db5fdab01ce3c328f281d3e71dc0a4a5ff9238eb67daef1da1c747960494f38e39a98e7f5aa271c905588a5c438e2887db70829c705c0aee2994e37c4775fe16c71bb2c7d6255c38dc45a4ccf379c6d903e3f7024e3689ccf2219071b2b4740cda138d8b9fff58899c6c237bdc674ce36006537ba0071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d0000
def digit (k : Nat) := (delayData >>> (53*k)) % 9007199254740992
def ceil (p d : Nat) := (p+d-1)/d
def sample (a b : Nat) : D :=
  let z := min (1600*b) a
  let k := min 1599 (z/b)
  (200*(((k+1)*b-z)*(k+1)*digit k+(z-k*b)*k*digit (k+1)),
    1000000000000000*b*k*(k+1))
end H1Tail.Sparse.Cost
end
/- H1WuSeedLogs -/
section
namespace H1Tail.Sparse.Cost
open Finset
def ratio (a b : ℕ) := (a : ℚ)/(b : ℚ)
end H1Tail.Sparse.Cost
end
/- H1WuSeedMass -/
section
namespace H1Tail.Sparse.Cost
def value (p : D) : ℚ := ratio p.1 p.2
end H1Tail.Sparse.Cost
end
/- H1WuSeedSample -/
section
namespace H1Tail.Sparse.Cost
def node (k : ℕ) : ℚ := (digit k : ℚ)/1000000000000000
def interp (x : ℚ) : ℚ :=
  let z := min 8 x
  let k := min 1599 ⌊z*200⌋₊
  (k+1-z*200)*(node k/((k : ℚ)/200))+
    (z*200-k)*(node (k+1)/(((k : ℚ)+1)/200))
private theorem floor_ratio (a : ℕ) {b : ℕ} (hb : 0 < b) : ⌊ratio a b⌋₊ = a/b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  apply (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hb'.le)).mpr
  constructor
  · apply (le_div_iff₀ hb').mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_lt_iff₀ hb').mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))
private theorem clip {a b : ℕ} (hb : 0 < b) :
    min 8 (ratio a b/200)*200 = ratio (min (1600*b) a) b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  unfold ratio
  rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 200),div_mul_cancel₀ _ (by norm_num),
    Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat,← min_div_div_right hb'.le]
  rw [mul_div_cancel_right₀ _ hb'.ne']
  norm_num
private theorem sample_algebra {k z b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (h₀ : k*b ≤ z) (h₁ : z ≤ (k+1)*b) :
    ratio (200*(((k+1)*b-z)*(k+1)*digit k+(z-k*b)*k*digit (k+1)))
      (1000000000000000*b*k*(k+1)) =
      (k+1-ratio z b)*(node k/((k : ℚ)/200))+
      (ratio z b-k)*(node (k+1)/(((k : ℚ)+1)/200)) := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  unfold ratio node
  rw [Nat.cast_mul 200,Nat.cast_add,Nat.cast_mul _ (digit k),Nat.cast_mul _ (k+1),
    Nat.cast_sub h₁,Nat.cast_mul _ (digit (k+1)),Nat.cast_mul (z-k*b),Nat.cast_sub h₀]
  push_cast
  field_simp
theorem sample_value {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    0 < (sample a b).2 ∧ value (sample a b) = interp (ratio a b/200) := by
  let z := min (1600*b) a
  let k := min 1599 (z/b)
  have hzb : b ≤ z := by dsimp only [z]; omega
  have hk : 0 < k := lt_min (by decide) (Nat.div_pos hzb hb)
  have h₀ : k*b ≤ z := (Nat.mul_le_mul_right b (min_le_right _ _)).trans (Nat.div_mul_le_self z b)
  have h₁ : z ≤ (k+1)*b := by
    rcases le_total 1599 (z/b) with h | h
    · rw [show k = 1599 from min_eq_left h]
      exact min_le_left _ _
    · rw [show k = z/b from min_eq_right h]
      exact ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)).le
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb) hk) (Nat.succ_pos _),?_⟩
  unfold interp
  dsimp only
  rw [clip hb,floor_ratio _ hb]
  exact sample_algebra hk hb h₀ h₁
end H1Tail.Sparse.Cost
end
/- H1WuSeedValue -/
section
namespace H1Tail.Sparse.Cost
open Finset
theorem ceil_value (a : ℕ) {b : ℕ} (hb : 0 < b) : ratio a b ≤ (ceil a b : ℚ) := by
  have h : a ≤ ceil a b*b := by
    have h₀ := Nat.mod_add_div (a+b-1) b
    have h₁ := Nat.mod_lt (a+b-1) hb
    rw [mul_comm b] at h₀
    unfold ceil
    omega
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast h)
end H1Tail.Sparse.Cost
end
/- H1FrontCentered -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
open scoped Classical Topology Interval
namespace H1Joint.Mark
def sifted (x a b : ℝ) :=
  ∑ q ∈ markedPrimeBand x a b, markedSifted x (x^(1/10:ℝ)) q
end H1Joint.Mark
end
end
/- H1FrontIntegral -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
open scoped Classical Topology Interval
namespace H1Joint.Mark
open MeasureTheory
def Limit (a b L : ℝ) : Prop :=
  ∀ c : ℝ, L < c → ∀ᶠ x : ℝ in atTop, sifted x a b ≤ 20*twinEulerConstant*c*countScale x
theorem sifted_join {x a b c : ℝ} (hx : 1 ≤ x) (hac : a ≤ c) (hcb : c ≤ b) :
    sifted x a b = sifted x a c + sifted x c b := by
  have hx₀ := zero_le_one.trans hx
  have hu : markedPrimeBand x a b = markedPrimeBand x a c ∪ markedPrimeBand x c b := by
    ext q
    simp only [mem_union,mem_markedPrimeBand hx₀]
    have hk := rpow_le_rpow_of_exponent_le hx hac
    have hl := rpow_le_rpow_of_exponent_le hx hcb
    constructor
    · rintro ⟨h₁,h₂,hp⟩
      exact (le_or_gt (q:ℝ) (x^c)).imp (fun h => ⟨h₁,h,hp⟩) (fun h => ⟨h,h₂,hp⟩)
    · rintro (⟨h₁,h₂,hp⟩|⟨h₁,h₂,hp⟩)
      · exact ⟨h₁,h₂.trans hl,hp⟩
      exact ⟨hk.trans_lt h₁,h₂,hp⟩
  have hd : Disjoint (markedPrimeBand x a c) (markedPrimeBand x c b) := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact ((mem_markedPrimeBand hx₀).mp hq').1.not_ge ((mem_markedPrimeBand hx₀).mp hq).2.1
  unfold sifted
  rw [hu,sum_union hd]
theorem Limit.mono {a b u v : ℝ} (h : Limit a b u) (huv : u ≤ v) : Limit a b v :=
  fun d hd => h d (huv.trans_lt hd)
theorem Limit.join {a b c u v : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : Limit a c u) (h₂ : Limit c b v) : Limit a b (u+v) := by
  intro d hd
  let e := (d-u-v)/2
  have he : 0 < e := by unfold e; linarith only [hd]
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁ (u+e) (lt_add_of_pos_right _ he),
    h₂ (v+e) (lt_add_of_pos_right _ he)] with x hx h₁x h₂x
  rw [sifted_join hx hac hcb]
  exact (add_le_add h₁x h₂x).trans_eq (by unfold e; ring)
end H1Joint.Mark
end
end

namespace H1Joint.Mark
open TwinH2
private theorem C_nonneg : 0 ≤ 20*twinEulerConstant := by
  apply mul_nonneg (by norm_num)
  unfold twinEulerConstant
  apply tprod_nonneg
  intro p
  split_ifs with hp
  · have hp' : (2:ℝ) < p := by exact_mod_cast hp.2
    have hge : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
    exact sub_nonneg.mpr (div_le_one_of_le₀ hge (sq_nonneg _))
  · exact zero_le_one
end H1Joint.Mark
/- H1DirectKernel -/
section
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1Head
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval
namespace H1Joint.Mark.Direct
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse.Cost
theorem log_price {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (b/a) ≤ (b-a)*(a+b)/(2*a*b) := by
  have hb := ha.trans_le hab
  let P := fun t : ℝ => ((a+b)*t-t^2/2)/(a*b)
  have hd (t : ℝ) (_ : t ∈ [[a,b]]) : HasDerivAt P ((a+b-t)/(a*b)) t := by
    have h := (((hasDerivAt_id' t).const_mul (a+b)).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)).div_const (a*b)
    convert h using 1 <;> first | rfl | norm_num
  have hc : Continuous (fun t : ℝ => (a+b-t)/(a*b)) := by fun_prop
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun t ht => (ha.trans_le ht.1).ne'
  rw [← integral_inv_of_pos ha hb]
  refine (intervalIntegral.integral_mono_on hab hi (hc.intervalIntegrable _ _) ?_).trans_eq ?_
  · intro t ht
    have ht₀ := ha.trans_le ht.1
    rw [← one_div,div_le_div_iff₀ ht₀ (mul_pos ha hb)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    unfold P
    ring
def scale : ℕ := 1000000000000
def fraction (n d : ℕ) : ℝ := n/(d:ℝ)
def cash (n : ℕ) := fraction n scale
theorem ceiling (p : ℕ) {q : ℕ} (hq : 0 < q) :
    (p:ℝ)/q ≤ (H1Tail.Sparse.Cost.ceil p q : ℝ) := by
  have h : (ratio p q : ℝ) ≤ ((H1Tail.Sparse.Cost.ceil p q:ℚ):ℝ) :=
    Rat.cast_le.mpr (ceil_value p hq)
  unfold ratio at h
  push_cast at h
  exact h
theorem lookup {d D : ℕ} (hD : 0 < D) (hd : D ≤ 10*d) :
    0 < (sample (2000*d) D).2 ∧
    U (10*fraction d D) ≤ fraction (sample (2000*d) D).1 (sample (2000*d) D).2 := by
  obtain ⟨hp,he⟩ := sample_value hD (show D ≤ 2000*d by omega)
  have he' : interp = qSample := rfl
  have h₁ : 1 ≤ 10*fraction d D := by
    rw [fraction,← mul_div_assoc,one_le_div (Nat.cast_pos.mpr hD)]
    exact_mod_cast hd
  refine ⟨hp,(U_le_affineSample h₁).trans_eq ?_⟩
  rw [he'] at he
  have he'' := congrArg (fun v : ℚ => (v:ℝ)) he
  simp only [cast_qSample,value,ratio,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_mul,
    Nat.cast_ofNat] at he''
  unfold fraction
  rw [he'']
  congr 1
  push_cast
  ring
end H1Joint.Mark.Direct
end
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1Head
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval
namespace H1Joint.Mark.Direct
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse.Cost
def price (a b d D : ℕ) : ℕ :=
  let w := sample (2000*d) D
  H1Tail.Sparse.Cost.ceil (scale*w.1*(b-a)*(a+b)) (w.2*2*a*b)
theorem price_ok {a b d D : ℕ} (hD : 0 < D) (hd : D ≤ 10*d) (ha : 0 < a) (hab : a < b) :
    U (10*fraction d D)*log (fraction b D/fraction a D) ≤ cash (price a b d D) := by
  let w := sample (2000*d) D
  have hw : 0 < w.2 ∧ U (10*fraction d D) ≤ fraction w.1 w.2 := lookup hD hd
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hab' : (a:ℝ) < b := Nat.cast_lt.mpr hab
  have hb' : 0 < (b:ℝ) := ha'.trans hab'
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hw' : 0 < (w.2:ℝ) := Nat.cast_pos.mpr hw.1
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hr : fraction b D/fraction a D = (b:ℝ)/a := by unfold fraction; field_simp
  rw [hr]
  have hlog := log_nonneg ((one_le_div ha').mpr hab'.le)
  refine (mul_le_mul hw.2 (log_price ha' hab'.le) hlog
    (show 0 ≤ fraction w.1 w.2 by unfold fraction; positivity)).trans ?_
  have hc := ceiling (scale*w.1*(b-a)*(a+b))
    (show 0 < w.2*2*a*b by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw.1 (by decide)) ha) (ha.trans hab))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab.le,Nat.cast_add] at hc
  push_cast at hc
  unfold cash price fraction
  refine le_trans ?_ (div_le_div_of_nonneg_right hc hs.le)
  exact le_of_eq (by field_simp)
def Band (a b d : ℝ) : Prop := Limit a b (U (10*d)*log (b/a))
theorem cash_add (m n : ℕ) : cash (m+n) = cash m+cash n := by
  simp only [cash,fraction,Nat.cast_add,add_div]
end H1Joint.Mark.Direct
end
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1Head
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval
namespace H1Joint.Mark.Direct
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse.Cost
structure Row where
  D : ℕ
  start : ℕ
  step : ℕ
  first : ℕ
  drop : ℕ
  n : ℕ
namespace Row
def edge (r : Row) (k : ℕ) := r.start+k*r.step
def res (r : Row) (k : ℕ) := r.first-k*r.drop
def x (r : Row) (k : ℕ) := fraction (r.edge k) r.D
def d (r : Row) (k : ℕ) := fraction (r.res k) r.D
def bill (r : Row) : ℕ → ℕ
  | 0 => 0
  | k+1 => r.bill k + price (r.edge k) (r.edge (k+1)) (r.res k) r.D
def Valid (r : Row) : Prop :=
  0 < r.D ∧ 0 < r.start ∧ 0 < r.step ∧ r.D ≤ 10*r.res r.n
def Estimates (r : Row) : Prop :=
  ∀ k : ℕ, k < r.n → Band (r.x k) (r.x (k+1)) (r.d k)
variable {r : Row}
theorem next_edge (h : r.Valid) (k : ℕ) : r.edge k < r.edge (k+1) := by
  simp only [edge,Nat.add_mul,one_mul]
  have := h.2.2.1
  omega
theorem ascending (h : r.Valid) : StrictMono r.x := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (next_edge h k)) (Nat.cast_pos.mpr h.1)
theorem priced (h : r.Valid) (ht : r.Estimates) {j : ℕ} (hj : j ≤ r.n) :
    Limit (r.x 0) (r.x j) (cash (r.bill j)) := by
  induction j with
  | zero =>
    intro c hc
    have hc' : 0 < c := by simpa [bill,cash,fraction] using hc
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    have he : markedPrimeBand X (r.x 0) (r.x 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hl,hr,_⟩ := (mem_markedPrimeBand hx.le).mp hq
      exact hl.not_ge hr
    simp only [sifted,he,sum_empty]
    exact mul_nonneg (mul_nonneg C_nonneg hc'.le) (div_nonneg hx.le (sq_nonneg _))
  | succ k ih =>
    have hk : k < r.n := hj
    have hr : r.D ≤ 10*r.res k := h.2.2.2.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right r.drop hk.le) r.first))
    have hl : 0 < r.edge k := h.2.1.trans_le (Nat.le_add_right ..)
    have hp := price_ok h.1 hr hl (next_edge h k)
    have hu := Limit.mono (ht k hk) hp
    rw [bill,cash_add]
    exact Limit.join ((ascending h).monotone (Nat.zero_le k))
      ((ascending h) (Nat.lt_succ_self k)).le (ih hk.le) hu
theorem result (h : r.Valid) (ht : r.Estimates) {m : ℕ} (hm : r.bill r.n ≤ m) :
    Limit (r.x 0) (r.x r.n) (cash m) :=
  (priced h ht le_rfl).mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg _))
end Row
end H1Joint.Mark.Direct
end
end
/- H1CurveCovered -/
section
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval
namespace H1Joint.Mark.Direct
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse.Cost
structure Back (b d : ℝ) : Prop where
  lo : 2/7 ≤ b
  hi : b ≤ 1/3-1/50000
  level : b+d = 4/7-1/50000
end H1Joint.Mark.Direct
end
end
/- H1SimpleFront -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Joint.Mark.Direct.Rebate
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
structure Simple (b d : ℝ) : Prop where
  left : 1/9 ≤ b
  right : b ≤ 2/7
  base : 1/2 ≤ b+d
  mark : b ≤ d
  diag : 2*(b+d)-b ≤ 1-2/50000
  step : 2*(b+d)+3*b ≤ 2-2/50000
  short : 23*(b+d)+8*b ≤ 16-23/50000
  radial : 23*(b+d)+16*b ≤ 18-23/50000
theorem Simple.bounds {b d : ℝ} (p : Simple b d) :
    1/5 < d ∧ d ≤ 4/9 ∧ b+d ≤ 8/13 := by
  refine ⟨?_,?_,?_⟩ <;> linarith only [p.base,p.left,p.right,p.diag,p.short]
def diagonalRow : Row := ⟨35100000,3900000,8750,15590548,4375,480⟩
theorem diagonalRow_bill : diagonalRow.bill diagonalRow.n = 416674433310 := by decide +kernel
def shortRow : Row := ⟨89700000,20700000,14375,34478831,19375,120⟩
theorem shortRow_bill : shortRow.bill shortRow.n = 46796968561 := by decide +kernel
def radialRow : Row := ⟨340400000,85100000,43125,122020067,73125,160⟩
theorem radialRow_bill : radialRow.bill radialRow.n = 47258166152 := by decide +kernel
def stepRow : Row := ⟨12950000,3500000,1250,4196616,3125,160⟩
theorem stepRow_bill : stepRow.bill stepRow.n = 36578206437 := by decide +kernel
def Family (r : Row) : Prop :=
  ∀ k : ℕ, k < r.n → Simple (r.x (k+1)) (r.d k) ∨ Back (r.x (k+1)) (r.d k)
theorem diagonalRow_family : Family diagonalRow := by
  intro k hk
  change k < 480 at hk
  have hk' : (k:ℝ) ≤ 479 := by exact_mod_cast (show k ≤ 479 by omega)
  have hk₀ := Nat.cast_nonneg (α := ℝ) k
  have hn : k*4375 ≤ 15590548 := by omega
  left
  simp only [Row.x,Row.edge,Row.d,Row.res,fraction,diagonalRow,Nat.cast_sub hn]
  push_cast
  constructor <;> linarith only [hk',hk₀]
theorem shortRow_family : Family shortRow := by
  intro k hk
  change k < 120 at hk
  have hk' : (k:ℝ) ≤ 119 := by exact_mod_cast (show k ≤ 119 by omega)
  have hk₀ := Nat.cast_nonneg (α := ℝ) k
  have hn : k*19375 ≤ 34478831 := by omega
  left
  simp only [Row.x,Row.edge,Row.d,Row.res,fraction,shortRow,Nat.cast_sub hn]
  push_cast
  constructor <;> linarith only [hk',hk₀]
theorem radialRow_family : Family radialRow := by
  intro k hk
  change k < 160 at hk
  have hk' : (k:ℝ) ≤ 159 := by exact_mod_cast (show k ≤ 159 by omega)
  have hk₀ := Nat.cast_nonneg (α := ℝ) k
  have hn : k*73125 ≤ 122020067 := by omega
  left
  simp only [Row.x,Row.edge,Row.d,Row.res,fraction,radialRow,Nat.cast_sub hn]
  push_cast
  constructor <;> linarith only [hk',hk₀]
theorem stepRow_family : Family stepRow := by
  intro k hk
  change k < 160 at hk
  by_cases he : k = 159
  · subst k
    right
    constructor <;> norm_num [Row.x,Row.edge,Row.d,Row.res,fraction,stepRow]
  have hk' : (k:ℝ) ≤ 158 := by exact_mod_cast (show k ≤ 158 by omega)
  have hk₀ := Nat.cast_nonneg (α := ℝ) k
  have hn : k*3125 ≤ 4196616 := by omega
  left
  simp only [Row.x,Row.edge,Row.d,Row.res,fraction,stepRow,Nat.cast_sub hn]
  push_cast
  constructor <;> linarith only [hk',hk₀]
end H1Joint.Mark.Direct.Rebate
end
end

open Filter Finset Real H1Tail H1Tail.WuGrid H1Joint.Mark H1Joint.Mark.Direct H1Joint.Mark.Direct.Rebate
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology BigOperators

open H1Transfer H1ShellCounts TwinH2 MathlibNt.SieveTheory.LiLiuPrereqWF
private theorem printed_delay (n : ℕ) (b : Bool) (u : ℝ) :
    let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
    let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b)
      (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
    delayStep jr1965DelayConstant n b u = U n b u := by
  induction n generalizing b u with
  | zero => rfl
  | succ n ih =>
    simp only [jr1965DelayConstant] at ih
    simp only [delayStep,delayInitial,jr1965DelayConstant,ih]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2_H4_R1.H2 := by
  intro price last
  have estimate {a b d : ℝ} (ha : 1/10 ≤ a) (hab : a < b) (p : Simple b d) :
      H1Joint.Mark.Direct.Band a b d := by
    have h := price a b d ha hab p.bounds.1
      ⟨p.left,p.right,p.base,p.mark,p.diag,p.step,p.short,p.radial⟩
    simp only [H1Joint.Mark.Direct.Band,H1Joint.Mark.Limit,
      H1Tail.WuGrid.U,jr1965F,delayFunction,delayWeight,printed_delay,sifted,
      markedPrimeBand,markedSifted,sequenceSifted,primeShiftMultiples,oddSievePrimes,
      shellPrimes,countScale,twinEulerConstant] at h ⊢
    intro u hu
    filter_upwards [h u hu] with x hx
    convert hx using 1 <;> congr! <;> exact Subsingleton.elim _ _
  have ofSimple (r : Row) (hv : r.Valid) (ha : 1/10 ≤ r.x 0)
      (h : ∀ k<r.n,Simple (r.x (k+1)) (r.d k)) : r.Estimates := by
    intro k hk
    exact estimate (ha.trans ((Row.ascending hv).monotone (Nat.zero_le k)))
      (Row.ascending hv (Nat.lt_succ_self k)) (h k hk)
  have ofFamily (r : Row) (hv : r.Valid) (ha : 1/10 ≤ r.x 0)
      (h : Family r) (hr : r.x r.n < 2/7) : r.Estimates := by
    apply ofSimple r hv ha
    intro k hk
    rcases h k hk with hs | hb
    · exact hs
    exact False.elim ((((Row.ascending hv).monotone hk).trans_lt hr).not_ge hb.lo)
  have firstValid : diagonalRow.Valid := by unfold Row.Valid; decide +kernel
  have shortValid : shortRow.Valid := by unfold Row.Valid; decide +kernel
  have radialValid : radialRow.Valid := by unfold Row.Valid; decide +kernel
  have stepValid : stepRow.Valid := by unfold Row.Valid; decide +kernel
  have h₁ := Row.result firstValid (ofFamily diagonalRow firstValid
    (by norm_num [Row.x,Row.edge,fraction,diagonalRow]) diagonalRow_family
    (by norm_num [Row.x,Row.edge,fraction,diagonalRow])) diagonalRow_bill.le
  have h₂ := Row.result shortValid (ofFamily shortRow shortValid
    (by norm_num [Row.x,Row.edge,fraction,shortRow]) shortRow_family
    (by norm_num [Row.x,Row.edge,fraction,shortRow])) shortRow_bill.le
  have h₃ := Row.result radialValid (ofFamily radialRow radialValid
    (by norm_num [Row.x,Row.edge,fraction,radialRow]) radialRow_family
    (by norm_num [Row.x,Row.edge,fraction,radialRow])) radialRow_bill.le
  have lastEstimate : H1Joint.Mark.Direct.Band (2959/10360) (2/7) (99993/350000) := by
    simp only [H1Joint.Mark.Direct.Band,H1Joint.Mark.Limit,
      H1Tail.WuGrid.U,jr1965F,delayFunction,delayWeight,printed_delay,sifted,
      markedPrimeBand,markedSifted,sequenceSifted,primeShiftMultiples,oddSievePrimes,
      shellPrimes,countScale,twinEulerConstant] at last ⊢
    intro u hu
    filter_upwards [last u hu] with x hx
    convert hx using 1 <;> congr! <;> exact Subsingleton.elim _ _
  have stepEstimates : stepRow.Estimates := by
    intro k hk
    by_cases he : k = 159
    · subst k
      norm_num [Row.x,Row.edge,Row.d,Row.res,fraction,stepRow] at lastEstimate ⊢
      exact lastEstimate
    rcases stepRow_family k hk with hs | hb
    · exact estimate ((by norm_num [Row.x,Row.edge,fraction,stepRow] : 1/10 ≤ stepRow.x 0).trans
        ((Row.ascending stepValid).monotone (Nat.zero_le k)))
        (Row.ascending stepValid (Nat.lt_succ_self k)) hs
    have hlt : stepRow.x (k+1) < stepRow.x 160 := Row.ascending stepValid (by
      change k < 160 at hk
      omega)
    have hright : stepRow.x 160 = 2/7 := by norm_num [Row.x,Row.edge,fraction,stepRow]
    exact False.elim (hb.lo.not_gt (hright ▸ hlt))
  have h₄ := Row.result stepValid stepEstimates stepRow_bill.le
  norm_num [Row.x,Row.edge,fraction,diagonalRow,shortRow,radialRow,stepRow] at h₁ h₂ h₃ h₄
  have h := Limit.join (by norm_num) (by norm_num)
    (Limit.join (by norm_num) (by norm_num)
      (Limit.join (by norm_num) (by norm_num) h₁ h₂) h₃) h₄
  have ht : Limit (1/9) (2/7) (547307774460/1000000000000) := by
    norm_num [cash,fraction,H1Joint.Mark.Direct.scale] at h ⊢
    exact h
  simp only [Limit,sifted,markedPrimeBand,markedSifted,sequenceSifted,primeShiftMultiples,
    oddSievePrimes,shellPrimes,countScale,twinEulerConstant] at ht ⊢
  intro u hu
  filter_upwards [ht u hu] with x hx
  convert hx using 1 <;> congr! <;> exact Subsingleton.elim _ _

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
