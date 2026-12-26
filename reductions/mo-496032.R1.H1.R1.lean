import OMAReductions.R_mo_496032_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter

namespace OMA.R_mo_496032_R1_H1_R1

-- Require smooth slices and local control of secants in time.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Topology.IsEmbedding (F 0) →
    Topology.IsEmbedding (F 1) →
    ∃ G : unitInterval → S → E3, G 0 = F 0 ∧ G 1 = F 1 ∧
      (∀ t, ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (G t)) ∧
      ∀ t, ∀ᶠ u in 𝓝 t, ∀ x y,
        ‖(G u x - G u y) - (G t x - G t y)‖ ≤ (1 / 2 : ℝ) * ‖G t x - G t y‖

-- The secant bound passes to derivatives in charts.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S]
    (f g : S → E3),
    let chartDeriv (k : S → E3) (x : S) : E2 →L[ℝ] E3 :=
      mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) k x
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f →
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g →
    (∀ x y, ‖(g x - g y) - (f x - f y)‖ ≤ (1 / 2 : ℝ) * ‖f x - f y‖) →
    ∀ (x : S) (v : E2),
      ‖chartDeriv g x v -
        chartDeriv f x v‖ ≤
      (1 / 2 : ℝ) * ‖chartDeriv f x v‖

private theorem positive_inner {a b : E3} (ha : a ≠ 0)
    (hab : ‖b - a‖ ≤ (1 / 2 : ℝ) * ‖a‖) :
    0 < inner ℝ a a ∧ 0 < inner ℝ a b := by
  have hn := norm_pos_iff.mpr ha
  have hsq := real_inner_self_eq_norm_sq a
  refine ⟨by rw [hsq]; positivity, ?_⟩
  have h := abs_real_inner_le_norm a (b - a)
  rw [inner_sub_right, hsq] at h
  have he := mul_le_mul_of_nonneg_left hab (norm_nonneg a)
  have hlo := le_trans (neg_le_abs (inner ℝ a b - ‖a‖ ^ 2)) (h.trans he)
  nlinarith [mul_pos hn hn]

private theorem zero_iff_of_bound {a b : E3}
    (hab : ‖b - a‖ ≤ (1 / 2 : ℝ) * ‖a‖) : a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    simpa [ha, norm_le_zero_iff] using hab
  · intro hb
    by_contra ha
    have h := (positive_inner ha hab).2
    simp [hb] at h

private theorem all_of_eventually_iff {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {p : T → Prop} {base : T} (hbase : p base)
    (h : ∀ t, ∀ᶠ u in 𝓝 t, p t ↔ p u) :
    ∀ t, p t := by
  let A : Set T := {t | p t}
  have hopen : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu => hu.mp ht
  have hcompl : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu hu' => ht (hu.mpr hu')
  have hclosed : IsClosed A := by simpa only [compl_compl] using hcompl.isClosed_compl
  have heq : A = univ := (show IsClopen A from ⟨hclosed, hopen⟩).eq_univ ⟨base, hbase⟩
  intro t
  have ht : t ∈ A := by rw [heq]; exact mem_univ t
  exact ht

theorem main : H1 → H2 → OMA.R_mo_496032_R1.H1 := by
  intro paths derivatives
  unfold OMA.R_mo_496032_R1.H1
  intro S _ _ _ _ _ _ _
  dsimp only
  intro F safe hzero hone
  obtain ⟨G, Gzero, Gone, smooth, near⟩ := paths S F safe hzero hone
  let chartDeriv (k : S → E3) (x : S) : E2 →L[ℝ] E3 :=
    mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) k x
  let good (g : S → E3) : Prop :=
    Function.Injective g ∧
      ∀ x, Function.Injective (chartDeriv g x)
  have hgood0 : good (G 0) := by
    rw [Gzero]
    exact ⟨hzero.injective, (safe.2.1 0 (by simp)).2⟩
  have hgood : ∀ t, good (G t) := by
    refine all_of_eventually_iff (p := fun t => good (G t)) hgood0 ?_
    intro t
    filter_upwards [near t] with u hu
    have hs (x y : S) : (G t x = G t y) ↔ (G u x = G u y) := by
      simpa only [sub_eq_zero] using zero_iff_of_bound (hu x y)
    have hd (x : S) (v : E2) :=
      zero_iff_of_bound (derivatives S (G t) (G u) (smooth t) (smooth u) hu x v)
    constructor
    · intro ht
      refine ⟨fun x y h => ht.1 ((hs x y).mpr h), fun x => ?_⟩
      intro v w hvw
      apply sub_eq_zero.mp
      have hz := map_sub (chartDeriv (G u) x) v w
      rw [hvw, sub_self] at hz
      exact (ht.2 x) (by simpa only [map_zero] using (hd x (v - w)).mpr hz)
    · intro hu'
      refine ⟨fun x y h => hu'.1 ((hs x y).mp h), fun x => ?_⟩
      intro v w hvw
      apply sub_eq_zero.mp
      have hz := map_sub (chartDeriv (G t) x) v w
      rw [hvw, sub_self] at hz
      exact (hu'.2 x) (by simpa only [map_zero] using (hd x (v - w)).mp hz)
  let compatible (f g : S → E3) : Prop :=
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f ∧
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g ∧
    (∀ x y, x ≠ y → ∃ w : E3, 0 < inner ℝ w (f x - f y) ∧
      0 < inner ℝ w (g x - g y)) ∧
    ∀ x (v : TangentSpace (𝓘(ℝ, E2)) x), v ≠ 0 →
      ∃ w : E3, 0 < inner ℝ w (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) ∧
        0 < inner ℝ w (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x v)
  change Relation.ReflTransGen compatible (F 0) (F 1)
  have hreached : ∀ t, Relation.ReflTransGen compatible (G 0) (G t) := by
    refine all_of_eventually_iff
      (p := fun t => Relation.ReflTransGen compatible (G 0) (G t))
      (base := (0 : unitInterval)) Relation.ReflTransGen.refl ?_
    intro t
    filter_upwards [near t] with u hu
    have edge : compatible (G t) (G u) := by
      refine ⟨smooth t, smooth u, ?_, ?_⟩
      · intro x y hxy
        exact ⟨_, positive_inner (sub_ne_zero.mpr ((hgood t).1.ne hxy)) (hu x y)⟩
      · intro x v hv
        have hn : chartDeriv (G t) x v ≠ 0 :=
          fun he => hv ((hgood t).2 x (he.trans (map_zero (chartDeriv (G t) x)).symm))
        exact ⟨_, positive_inner hn (derivatives S (G t) (G u) (smooth t) (smooth u) hu x v)⟩
    have edge' := edge
    obtain ⟨h₁, h₂, h₃, h₄⟩ := edge'
    have back : compatible (G u) (G t) := by
      refine ⟨h₂, h₁, ?_, ?_⟩
      · intro x y hxy
        obtain ⟨w, hw₁, hw₂⟩ := h₃ x y hxy
        exact ⟨w, hw₂, hw₁⟩
      · intro x v hv
        obtain ⟨w, hw₁, hw₂⟩ := h₄ x v hv
        exact ⟨w, hw₂, hw₁⟩
    exact ⟨fun ht => ht.tail edge, fun ht => ht.tail back⟩
  simpa only [Gzero, Gone] using hreached 1

end OMA.R_mo_496032_R1_H1_R1
