import OMAStatements.S_mo_163495
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := by
  intro n a u c d ha ua hu hc hn hp test limit
  let E := EuclideanSpace ℝ (Fin n)
  let D : Set E := {x | ‖x‖ ≤ 1}
  have compactD : IsCompact D := by
    simpa only [D, Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : E) 1)
  have origin : (0 : E) ∈ D := by simp [D]
  obtain ⟨q, _, cq⟩ := compactD.exists_isMinOn ⟨0,origin⟩ hc
  let C := |c q|
  have C0 : 0 ≤ C := abs_nonneg _
  have cb (x : E) (hx : x ∈ D) : -c x ≤ C :=
    le_trans (neg_le_neg (isMinOn_iff.mp cq x hx)) (neg_le_abs _)
  let M := (n : ℝ) + 1
  have M0 : 0 < M := by unfold M; positivity
  let B := fun s : ℝ => 1-s + M * ((1-s)*(1-s))
  let G := fun s : ℝ => -1 - (2*M)*(1-s)
  let L := fun s : ℝ => 4*s*(2*M) + 2*(n : ℝ)*G s
  have bpos (x : E) (hx : ‖x‖ < 1) : 0 < B (‖x‖^2) := by
    have h : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
    exact add_pos h (mul_pos M0 (mul_pos h h))
  have b1 : B 1 = 0 := by simp [B]
  have strict1 : C * B 1 < L 1 := by
    rw [b1, mul_zero]
    unfold L G M
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let K := D ∩ {x : E | L (‖x‖^2) ≤ C * B (‖x‖^2)}
  have compactK : IsCompact K :=
    compactD.inter_right (isClosed_le (by unfold L G; fun_prop) (by unfold B; fun_prop))
  have zeroK : (0 : E) ∈ K := by
    refine ⟨origin, ?_⟩
    change L (‖(0 : E)‖^2) ≤ C * B (‖(0 : E)‖^2)
    refine le_trans ?_ (mul_nonneg C0 (bpos _ (by simp)).le)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, L, G]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) M0.le]
  have inner (x : E) (hx : x ∈ K) : ‖x‖ < 1 := by
    refine lt_of_le_of_ne hx.1 ?_
    intro h
    have bad : L (‖x‖^2) ≤ C * B (‖x‖^2) := hx.2
    rw [h, one_pow] at bad
    exact strict1.not_ge bad
  have contB : Continuous (fun x : E => B (‖x‖^2)) := by unfold B; fun_prop
  obtain ⟨p, pk, low⟩ := compactK.exists_isMinOn ⟨0,zeroK⟩
    ((hu.mono (show K ⊆ D from Set.inter_subset_left)).div contB.continuousOn
      (fun x hx => (bpos x (inner x hx)).ne'))
  let m := u p / B (‖p‖^2)
  have m0 : 0 < m := div_pos (hp p (inner p pk)) (bpos p (inner p pk))
  let v := fun x : E => u x - m * B (‖x‖^2)
  obtain ⟨x, xd, minx⟩ := compactD.exists_isMinOn ⟨0,origin⟩
    (show ContinuousOn v D from hu.sub (continuous_const.mul contB).continuousOn)
  have vx : 0 ≤ v x := by
    by_contra! neg
    have less : u x < m * B (‖x‖^2) := sub_neg.mp neg
    have notk : x ∉ K := by
      intro h
      have h' : m ≤ u x / B (‖x‖^2) := isMinOn_iff.mp low x h
      exact less.not_ge ((le_div_iff₀ (bpos x (inner x h))).mp h')
    have strict : C * B (‖x‖^2) < L (‖x‖^2) :=
      lt_of_not_ge (fun h => notk ⟨xd,h⟩)
    have ix : ‖x‖ < 1 := by
      refine lt_of_le_of_ne xd ?_
      intro h
      rw [h, one_pow, b1, mul_zero] at less
      exact less.not_ge (hn x xd)
    have db (s : ℝ) : HasDerivAt B (G s) s := by
      have r := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
      convert! r.add ((r.mul r).const_mul M) using 1
      unfold G
      simp only [Pi.sub_apply]
      ring
    have dg (s : ℝ) : HasDerivAt G (2*M) s := by
      have r := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
      convert! (hasDerivAt_const s (-1 : ℝ)).sub (r.const_mul (2*M)) using 1
      ring
    have bound := test x ix (fun s => m * B s + v x) (fun s => m * G s)
      (fun _ => m * (2*M)) (fun s => ((db s).const_mul m).add_const (v x))
      (fun s => (dg s).const_mul m) continuous_const
      (by
        intro y hy
        have h : v x ≤ u y - m * B (‖y‖^2) := isMinOn_iff.mp minx y hy
        linarith)
      (by unfold v; ring)
    have upper : m * L (‖x‖^2) ≤ C * u x := by
      unfold L
      exact le_trans (by linarith only [bound] :
        m * (4 * ‖x‖^2 * (2*M) + 2 * n * G (‖x‖^2)) ≤ -c x * u x)
        (mul_le_mul_of_nonneg_right (cb x xd) (hn x xd))
    linarith only [upper, mul_lt_mul_of_pos_left strict m0,
      mul_le_mul_of_nonneg_left less.le C0]
  have compare (y : E) (hy : ‖y‖ ≤ 1) : m * B (‖y‖^2) ≤ u y :=
    sub_nonneg.mp (vx.trans (isMinOn_iff.mp minx y hy))
  have md : m ≤ d := by
    apply ge_of_tendsto limit
    filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds
      (zero_lt_one : (0:ℝ) < 1) |>.filter_mono nhdsWithin_le_nhds] with t ht ht1
    change 0 < t at ht
    rw [ua, sub_zero, le_div_iff₀ ht]
    have norm : ‖(1-t) • a‖ = 1-t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1), ha, mul_one]
    refine le_trans ?_ (compare _ (norm.le.trans (sub_le_self 1 ht.le)))
    rw [norm]
    apply mul_le_mul_of_nonneg_left _ m0.le
    unfold B
    nlinarith [mul_nonneg M0.le (mul_self_nonneg (1 - (1-t)^2))]
  exact m0.trans_le md
