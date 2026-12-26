import OMAStatements.S_mo_337112
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

open OMA.S_mo_337112 MeasureTheory Set Filter Topology

private lemma slide {X D : Type} [MeasurableSpace X] {μ : Measure X}
    {E : D → ℝ} {good : D → Prop} {z : D → X → ℝ} {v : ℝ → X → ℝ}
    (cont : ∀ x, Continuous (fun r => v r x))
    (bar : Barriers μ E good z v) (w : D) (hw : good w)
    (best : ∀ y, good y → E w ≤ E y)
    (bound : ∃ r : ℝ, 0 ≤ r ∧ ∀ᵐ x ∂μ, z w x ≤ v r x) :
    ∀ᵐ x ∂μ, z w x ≤ v 0 x := by
  let S := {r : ℝ | 0 ≤ r ∧ ∀ᵐ x ∂μ, z w x ≤ v r x}
  have clo : IsClosed S := by
    apply isClosed_of_closure_subset
    intro a ha
    obtain ⟨f, hf, hfa⟩ := mem_closure_iff_seq_limit.mp ha
    refine ⟨ge_of_tendsto hfa (Eventually.of_forall fun n => (hf n).1), ?_⟩
    have all : ∀ᵐ x ∂μ, ∀ n, z w x ≤ v (f n) x := ae_all_iff.mpr fun n => (hf n).2
    filter_upwards [all] with x hx
    exact ge_of_tendsto (((cont x).tendsto a).comp hfa) (Eventually.of_forall hx)
  have lower : BddBelow S := ⟨0, fun _ h => h.1⟩
  let r := sInf S
  have hr : r ∈ S := clo.csInf_mem bound lower
  rcases hr.1.eq_or_lt with e | e
  · rw [e]
    exact hr.2
  obtain ⟨a, C, b, p, ha, har, hc, bp, clip⟩ := bar r e
  let d := fun x => max (z w x - b x) 0
  let loss := fun x => (p x - C * d x) * d x
  obtain ⟨hi, w', hw', cmp⟩ := clip w hw
  have pos : ∀ᵐ x ∂μ, 0 < p x - C * d x := by
    filter_upwards [hr.2] with x hx
    obtain ⟨_, hlt, hp⟩ := bp x
    have hd : d x ≤ v r x - b x := max_le (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hd hc]
  have nn : 0 ≤ᵐ[μ] loss := by
    filter_upwards [pos] with x hx
    exact mul_nonneg hx.le (le_max_right _ _)
  have zero : (∫ x, loss x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    change E w' + (∫ x, loss x ∂μ) ≤ E w at cmp
    linarith [best w' hw']
  have vanish := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp zero
  have mem : a ∈ S := by
    refine ⟨ha, ?_⟩
    filter_upwards [vanish, pos] with x hx hpos
    have he : d x = 0 := (mul_eq_zero.mp hx).resolve_left hpos.ne'
    have hl : z w x - b x ≤ 0 := (le_max_left _ _).trans he.le
    exact (sub_nonpos.mp hl).trans (bp x).1
  exact (har.not_ge (csInf_le lower mem)).elim

theorem OMA.solution : type_of% @OMA.S_mo_337112.main := by
  intro X D _ μ U E leaf ext cont t good direct rays
  have identify (w : D) (hw : good w) (best : ∀ y, good y → E w ≤ E y) : w = leaf t := by
    have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        ∀ᵐ x ∂μ, σ * U w x ≤ σ * U (leaf t) x := by
      obtain ⟨bound, bar⟩ := rays σ hσ
      have hc : ∀ x, Continuous (fun r : ℝ => σ * U (leaf (t + σ * r)) x) :=
        fun x => continuous_const.mul ((cont x).comp
          (continuous_const.add (continuous_const.mul continuous_id)))
      simpa only [mul_zero, add_zero] using slide hc bar w hw best (bound w hw)
    apply ext
    filter_upwards [side 1 (Or.inl rfl), side (-1) (Or.inr rfl)] with x hu hl
    simp only [one_mul, neg_mul, neg_le_neg_iff] at hu hl
    exact le_antisymm hu hl
  obtain ⟨m, hm, hmin⟩ := direct
  have em := identify m hm hmin
  subst m
  intro w hw
  exact ⟨hmin w hw, fun he => identify w hw (fun y hy => he.ge.trans (hmin y hy)),
    fun he => congrArg E he.symm⟩
