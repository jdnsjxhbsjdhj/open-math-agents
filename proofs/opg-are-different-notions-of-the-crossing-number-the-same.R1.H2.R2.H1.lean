import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2
import Mathlib

/-!
# Rerouting a repeated crossing pair with an isolated member

Given a good drawing `F` in which edge `a` meets edge `b` in at least two distinct interior
points and meets no third edge, we construct a good drawing `E` with
`E.crossingPairs.ncard <= F.crossingPairs.ncard` and `E.crossings.ncard < F.crossings.ncard`.

We extract two consecutive crossing points `z`, `w` along `a`, isolate them inside small
disjoint disks `B(z, r)` and `B(w, r)` avoiding all other edges, vertices, opposite arc tails,
and other `a`-`b` crossings, route a loop-free axis-aligned grid path between the spheres
inside the remaining open tube, build a disjoint parallel offset polyline on the side matching
the cyclic order of entry points on `S(z, r)`, and reconnect both arcs inside the two disks
by straight chords. Inside `B(z, r)` the two chords are disjoint; inside `B(w, r)` they meet
in at most one point, removing four crossing triples while adding at most two.
-/


namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

open Set Metric
open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

/-! ### Section 1: 2D Euclidean geometry, line segments, and chords of a circle -/

private def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma det2_self (u : P) : det2 u u = 0 := by unfold det2; ring

private lemma det2_add_right (u v w : P) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp; ring

private lemma det2_smul_right (c : ℝ) (u v : P) : det2 u (c • v) = c * det2 u v := by
  unfold det2; simp; ring

private lemma det2_sub_right (u v w : P) : det2 u (v - w) = det2 u v - det2 u w := by
  unfold det2; simp; ring

private lemma det2_antisymm (u v : P) : det2 u v = -det2 v u := by
  unfold det2; ring

private lemma norm_sq_eq_coords (u : P) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_eq_coords (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_coords]
  simp

private lemma inner_eq_coords (u v : P) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, mul_comm]

private lemma ext_coords {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Three distinct points on a circle are never collinear. -/
private lemma det2_ne_zero_of_sphere {c p q s : P} {r : ℝ}
    (hp : dist p c = r) (hq : dist q c = r) (hs : dist s c = r)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    det2 (q - p) (s - p) ≠ 0 := by
  intro hdet
  have hp2 : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq_coords, hp]
  have hq2 : (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq_coords, hq]
  have hs2 : (s 0 - c 0) ^ 2 + (s 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq_coords, hs]
  have hneq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
    intro h0
    apply hpq
    apply ext_coords <;> nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  -- Express s - p = t * (q - p)
  have hdet' : (q 0 - p 0) * (s 1 - p 1) - (q 1 - p 1) * (s 0 - p 0) = 0 := by
    simpa [det2] using hdet
  set t : ℝ := ((q 0 - p 0) * (s 0 - p 0) + (q 1 - p 1) * (s 1 - p 1)) /
    ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
  have hs0 : s 0 - p 0 = t * (q 0 - p 0) := by
    dsimp only [t]
    field_simp [hneq]
    linear_combination -(q 1 - p 1) * hdet'
  have hs1 : s 1 - p 1 = t * (q 1 - p 1) := by
    dsimp only [t]
    field_simp [hneq]
    linear_combination (q 0 - p 0) * hdet'
  have hq_eq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 +
      2 * ((p 0 - c 0) * (q 0 - p 0) + (p 1 - c 1) * (q 1 - p 1)) = 0 := by
    linear_combination hq2 - hp2
  have hs_eq : (s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2 +
      2 * ((p 0 - c 0) * (s 0 - p 0) + (p 1 - c 1) * (s 1 - p 1)) = 0 := by
    linear_combination hs2 - hp2
  have ht_quad : t * (t - 1) * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) = 0 := by
    rw [hs0, hs1] at hs_eq
    linear_combination hs_eq - t * hq_eq
  rcases mul_eq_zero.mp ht_quad with h1 | h2
  · rcases mul_eq_zero.mp h1 with ht0 | ht1
    · rw [ht0, zero_mul] at hs0 hs1
      exact hps (ext_coords (by linarith) (by linarith))
    · have ht1' : t = 1 := sub_eq_zero.mp ht1
      rw [ht1', one_mul] at hs0 hs1
      exact hqs (ext_coords (by linarith) (by linarith))
  · exact hneq h2

/-- Straight-line path between two points in `P`. -/
private def segPath (p q : P) : Path p q where
  toFun t := (1 - (t : ℝ)) • p + (t : ℝ) • q
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma segPath_inj {p q : P} (h : p ≠ q) : Function.Injective (segPath p q) := by
  intro t1 t2 heq
  change (1 - (t1 : ℝ)) • p + (t1 : ℝ) • q = (1 - (t2 : ℝ)) • p + (t2 : ℝ) • q at heq
  have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (q - p) = 0 := by
    rw [sub_smul, smul_sub, smul_sub]
    have h1 := congrArg (fun x => x - ((1 - (t2 : ℝ)) • p + (t2 : ℝ) • q)) heq
    simp only [sub_self] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.mp hsub with ht | hqp
  · exact Subtype.ext (by linarith)
  · exact absurd (sub_eq_zero.mp hqp).symm h

private lemma segPath_range (p q : P) : range (segPath p q) = segment ℝ p q := by
  ext x
  simp only [mem_range, segPath, segment_eq_image, mem_image, mem_Icc, Path.coe_mk_mk]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.1, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

/-- Any open point of a chord of a sphere lies strictly inside the open ball. -/
private lemma segPath_mem_ball_of_sphere {c p q : P} {r : ℝ}
    (hp : dist p c = r) (hq : dist q c = r) (hpq : p ≠ q)
    {t : unitInterval} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    segPath p q t ∈ ball c r := by
  rw [mem_ball]
  have hr : 0 < r := by
    have hpos : 0 < dist p q := dist_pos.mpr hpq
    have htri := dist_triangle p c q
    rw [dist_comm c q] at htri
    linarith
  have hsq : dist (segPath p q t) c ^ 2 < r ^ 2 := by
    rw [dist_sq_eq_coords]
    have hp2 : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq_coords, hp]
    have hq2 : (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq_coords, hq]
    have hne : 0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
      have h0 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≠ 0 := by
        intro h
        apply hpq
        apply ext_coords <;> nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
      exact lt_of_le_of_ne (by positivity) h0.symm
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : 0 < 1 - (t : ℝ) := by linarith [ht.2]
    have hprod : 0 < (t : ℝ) * (1 - (t : ℝ)) := mul_pos ht0 ht1
    change ((1 - (t : ℝ)) * p 0 + (t : ℝ) * q 0 - c 0) ^ 2 +
      ((1 - (t : ℝ)) * p 1 + (t : ℝ) * q 1 - c 1) ^ 2 < r ^ 2
    have hid : ((1 - (t : ℝ)) * p 0 + (t : ℝ) * q 0 - c 0) ^ 2 +
        ((1 - (t : ℝ)) * p 1 + (t : ℝ) * q 1 - c 1) ^ 2 =
        (1 - (t : ℝ)) * ((p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2) +
        (t : ℝ) * ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) -
        (t : ℝ) * (1 - (t : ℝ)) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    rw [hid, hp2, hq2]
    nlinarith
  nlinarith [dist_nonneg (x := segPath p q t) (y := c)]

/-- Two chords on a circle whose endpoints lie on the same side of the first chord are disjoint. -/
private lemma seg_disjoint_of_same_side {p q u v : P}
    (h1 : 0 < det2 (q - p) (u - p) * det2 (q - p) (v - p)) :
    Disjoint (segment ℝ p q) (segment ℝ u v) := by
  rw [Set.disjoint_left]
  intro w hwp hwu
  rw [segment_eq_image] at hwp hwu
  rcases hwp with ⟨s, hs, rfl⟩
  rcases hwu with ⟨t, ht, heq⟩
  have hzero : det2 (q - p) (((1 - s) • p + s • q) - p) = 0 := by
    have hsub : (1 - s) • p + s • q - p = s • (q - p) := by module
    rw [hsub, det2_smul_right, det2_self, mul_zero]
  have hval : det2 (q - p) (((1 - t) • u + t • v) - p) =
      (1 - t) * det2 (q - p) (u - p) + t * det2 (q - p) (v - p) := by
    have hsub : (1 - t) • u + t • v - p = (1 - t) • (u - p) + t • (v - p) := by module
    rw [hsub, det2_add_right, det2_smul_right, det2_smul_right]
  dsimp only at heq
  rw [← heq] at hzero
  rw [hval] at hzero
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have hdu : det2 (q - p) (u - p) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; linarith
  rcases lt_or_gt_of_ne hdu with hneg | hpos
  · have hv : det2 (q - p) (v - p) < 0 := by nlinarith
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith [mul_neg_of_pos_of_neg ht0' hv, mul_nonpos_of_nonneg_of_nonpos ht1 hneg.le]
  · have hv : 0 < det2 (q - p) (v - p) := by nlinarith
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith [mul_pos ht0' hv, mul_nonneg ht1 hpos.le]

/-- Two chords of a circle with 4 pairwise distinct endpoints intersect in at most one point. -/
private lemma sphere_chords_subsingleton {c p q u v : P} {r : ℝ}
    (hp : dist p c = r) (hq : dist q c = r) (hu : dist u c = r)
    (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) (huv : u ≠ v) :
    (segment ℝ p q ∩ segment ℝ u v).Subsingleton := by
  intro w1 hw1 w2 hw2
  by_contra hne
  have hcol : ∀ w ∈ segment ℝ p q, det2 (q - p) (w - p) = 0 := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨s, _, rfl⟩
    have hsub : (1 - s) • p + s • q - p = s • (q - p) := by module
    rw [hsub, det2_smul_right, det2_self, mul_zero]
  have hcol2 : ∀ w ∈ segment ℝ u v, det2 (v - u) (w - u) = 0 := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨s, _, rfl⟩
    have hsub : (1 - s) • u + s • v - u = s • (v - u) := by module
    rw [hsub, det2_smul_right, det2_self, mul_zero]
  have hd1 : det2 (q - p) (w2 - w1) = 0 := by
    have hsub : w2 - w1 = (w2 - p) - (w1 - p) := by abel
    rw [hsub, det2_sub_right, hcol w2 hw2.1, hcol w1 hw1.1, sub_zero]
  have hd2 : det2 (v - u) (w2 - w1) = 0 := by
    have hsub : w2 - w1 = (w2 - u) - (w1 - u) := by abel
    rw [hsub, det2_sub_right, hcol2 w2 hw2.2, hcol2 w1 hw1.2, sub_zero]
  -- Since w2 ≠ w1, q - p and v - u are both parallel to w2 - w1, hence parallel to each other
  -- and w1 lies on both lines, so u lies on the line through p and q!
  have hdu : det2 (q - p) (u - p) = 0 := by
    have hpar : det2 (q - p) (v - u) = 0 := by
      unfold det2 at hd1 hd2 ⊢
      simp only [PiLp.sub_apply] at hd1 hd2 ⊢
      have hne' : w2 0 - w1 0 ≠ 0 ∨ w2 1 - w1 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        exact ext_coords (by linarith) (by linarith)
      rcases hne' with h0 | h1
      · apply mul_left_cancel₀ h0
        linear_combination -(q 0 - p 0) * hd2 + (v 0 - u 0) * hd1
      · apply mul_left_cancel₀ h1
        linear_combination -(q 1 - p 1) * hd2 + (v 1 - u 1) * hd1
    have hw1p : det2 (q - p) (w1 - p) = 0 := hcol w1 hw1.1
    have hw1u : det2 (v - u) (w1 - u) = 0 := hcol2 w1 hw1.2
    have hqp_w1u : det2 (q - p) (w1 - u) = 0 := by
      unfold det2 at hpar hw1u ⊢
      simp only [PiLp.sub_apply] at hpar hw1u ⊢
      have hne' : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply huv
        exact ext_coords (by linarith) (by linarith)
      rcases hne' with h0 | h1
      · apply mul_left_cancel₀ h0
        linear_combination (q 0 - p 0) * hw1u + (w1 0 - u 0) * hpar
      · apply mul_left_cancel₀ h1
        linear_combination (q 1 - p 1) * hw1u + (w1 1 - u 1) * hpar
    have hsub : u - p = (w1 - p) - (w1 - u) := by abel
    rw [hsub, det2_sub_right, hw1p, hqp_w1u, sub_zero]
  exact det2_ne_zero_of_sphere hp hq hu hpq hpu hqu hdu

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1


/-! ### Section 2A: Non-tangent grid origin, Nodup grid path, and polylinePath -/

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

open Set Metric
open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

private def mkPt (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private def rotL (v : P) : P := mkPt (-v 1) (v 0)

private lemma exists_avoid_grid (h : ℝ) (hh : 0 < h) (F : Finset ℝ) :
    ∃ a ∈ Ioo (0 : ℝ) h, ∀ c ∈ F, ∀ m : ℤ, a + (m : ℝ) * h ≠ c := by
  let bad : Finset ℝ := F.image fun c : ℝ => c - (⌊c / h⌋ : ℤ) * h
  have hinf : (Ioo (0 : ℝ) h).Infinite := Set.Ioo_infinite hh
  obtain ⟨a, ha_mem, ha_not⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
  refine ⟨a, ha_mem, fun c hc m heq => ha_not ?_⟩
  have hdiv : c / h = a / h + (m : ℝ) := by
    rw [← heq, add_div, mul_div_cancel_right₀ _ hh.ne']
  have ha0 : 0 < a / h := div_pos ha_mem.1 hh
  have ha1 : a / h < 1 := (div_lt_one hh).mpr ha_mem.2
  have hfl : ⌊c / h⌋ = m := by
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> linarith
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, hc, by rw [hfl]; linarith⟩)

private lemma exists_good_grid_origin (z w : P) (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    ∃ α β : ℝ, α ∈ Ioo (0 : ℝ) h ∧ β ∈ Ioo (0 : ℝ) h ∧
      (∀ i : ℤ, α + (i : ℝ) * h ≠ z 0 - r ∧ α + (i : ℝ) * h ≠ z 0 + r ∧
                α + (i : ℝ) * h ≠ w 0 - r ∧ α + (i : ℝ) * h ≠ w 0 + r) ∧
      (∀ j : ℤ, β + (j : ℝ) * h ≠ z 1 - r ∧ β + (j : ℝ) * h ≠ z 1 + r ∧
                β + (j : ℝ) * h ≠ w 1 - r ∧ β + (j : ℝ) * h ≠ w 1 + r) ∧
      (∀ g : ℤ × ℤ,
        dist (mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)) z ≠ r ∧
        dist (mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)) w ≠ r) := by
  classical
  let Fy : Finset ℝ := {z 1 - r, z 1 + r, w 1 - r, w 1 + r}
  obtain ⟨β, hβ_mem, hβ_av⟩ := exists_avoid_grid h hh Fy
  let jLo : ℤ := ⌊(min (z 1) (w 1) - r - β) / h⌋ - 1
  let jHi : ℤ := ⌈(max (z 1) (w 1) + r - β) / h⌉ + 1
  let Js : Finset ℤ := Finset.Icc jLo jHi
  let Fx : Finset ℝ :=
    ({z 0 - r, z 0 + r, w 0 - r, w 0 + r} : Finset ℝ) ∪
    Js.biUnion (fun j =>
      let y := β + (j : ℝ) * h
      {z 0 + Real.sqrt (r ^ 2 - (y - z 1) ^ 2),
       z 0 - Real.sqrt (r ^ 2 - (y - z 1) ^ 2),
       w 0 + Real.sqrt (r ^ 2 - (y - w 1) ^ 2),
       w 0 - Real.sqrt (r ^ 2 - (y - w 1) ^ 2)})
  obtain ⟨α, hα_mem, hα_av⟩ := exists_avoid_grid h hh Fx
  refine ⟨α, β, hα_mem, hβ_mem, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hα_av _ ?_ i, hα_av _ ?_ i, hα_av _ ?_ i, hα_av _ ?_ i⟩ <;>
      simp [Fx]
  · intro j
    refine ⟨hβ_av _ ?_ j, hβ_av _ ?_ j, hβ_av _ ?_ j, hβ_av _ ?_ j⟩ <;>
      simp [Fy]
  · rintro ⟨i, j⟩
    have hj_in : ∀ c : P, (c = z ∨ c = w) →
        (α + (i : ℝ) * h - c 0) ^ 2 + (β + (j : ℝ) * h - c 1) ^ 2 = r ^ 2 → j ∈ Js := by
      intro c hc hsq
      have hdy : |β + (j : ℝ) * h - c 1| ≤ r := by
        have hle : (β + (j : ℝ) * h - c 1) ^ 2 ≤ r ^ 2 := by
          nlinarith [sq_nonneg (α + (i : ℝ) * h - c 0)]
        rw [abs_le]
        constructor <;> nlinarith
      rw [abs_le] at hdy
      have hmin : min (z 1) (w 1) ≤ c 1 := by rcases hc with rfl | rfl; exact min_le_left _ _; exact min_le_right _ _
      have hmax : c 1 ≤ max (z 1) (w 1) := by rcases hc with rfl | rfl; exact le_max_left _ _; exact le_max_right _ _
      simp only [Js, Finset.mem_Icc]
      constructor
      · have h1 : (min (z 1) (w 1) - r - β) / h ≤ (j : ℝ) := by
          rw [div_le_iff₀ hh]; linarith
        have h2 : (⌊(min (z 1) (w 1) - r - β) / h⌋ : ℝ) ≤ (j : ℝ) :=
          le_trans (Int.floor_le _) h1
        have h3 : ⌊(min (z 1) (w 1) - r - β) / h⌋ ≤ j := by exact_mod_cast h2
        omega
      · have h1 : (j : ℝ) ≤ (max (z 1) (w 1) + r - β) / h := by
          rw [le_div_iff₀ hh]; linarith
        have h2 : (j : ℝ) ≤ (⌈(max (z 1) (w 1) + r - β) / h⌉ : ℝ) :=
          le_trans h1 (Int.le_ceil _)
        have h3 : j ≤ ⌈(max (z 1) (w 1) + r - β) / h⌉ := by exact_mod_cast h2
        omega
    constructor
    · intro hdz
      have hsq : (α + (i : ℝ) * h - z 0) ^ 2 + (β + (j : ℝ) * h - z 1) ^ 2 = r ^ 2 := by
        rw [← hdz, dist_sq_eq_coords, mkPt_zero, mkPt_one]
      have hj : j ∈ Js := hj_in z (Or.inl rfl) hsq
      have hrem : (α + (i : ℝ) * h - z 0) ^ 2 = r ^ 2 - (β + (j : ℝ) * h - z 1) ^ 2 := by linarith
      have hnn : 0 ≤ r ^ 2 - (β + (j : ℝ) * h - z 1) ^ 2 := by linarith [sq_nonneg (α + (i : ℝ) * h - z 0)]
      have hsq2 : (α + (i : ℝ) * h - z 0) ^ 2 = (Real.sqrt (r ^ 2 - (β + (j : ℝ) * h - z 1) ^ 2)) ^ 2 := by
        rw [hrem, Real.sq_sqrt hnn]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
      · exact hα_av (z 0 + Real.sqrt (r ^ 2 - (β + (j : ℝ) * h - z 1) ^ 2))
          (by simp [Fx]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩)))) i (by linarith)
      · exact hα_av (z 0 - Real.sqrt (r ^ 2 - (β + (j : ℝ) * h - z 1) ^ 2))
          (by simp [Fx]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inl rfl)⟩)))) i (by linarith)
    · intro hdw
      have hsq : (α + (i : ℝ) * h - w 0) ^ 2 + (β + (j : ℝ) * h - w 1) ^ 2 = r ^ 2 := by
        rw [← hdw, dist_sq_eq_coords, mkPt_zero, mkPt_one]
      have hj : j ∈ Js := hj_in w (Or.inr rfl) hsq
      have hrem : (α + (i : ℝ) * h - w 0) ^ 2 = r ^ 2 - (β + (j : ℝ) * h - w 1) ^ 2 := by linarith
      have hnn : 0 ≤ r ^ 2 - (β + (j : ℝ) * h - w 1) ^ 2 := by linarith [sq_nonneg (α + (i : ℝ) * h - w 0)]
      have hsq2 : (α + (i : ℝ) * h - w 0) ^ 2 = (Real.sqrt (r ^ 2 - (β + (j : ℝ) * h - w 1) ^ 2)) ^ 2 := by
        rw [hrem, Real.sq_sqrt hnn]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
      · exact hα_av (w 0 + Real.sqrt (r ^ 2 - (β + (j : ℝ) * h - w 1) ^ 2))
          (by simp [Fx]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩)))) i (by linarith)
      · exact hα_av (w 0 - Real.sqrt (r ^ 2 - (β + (j : ℝ) * h - w 1) ^ 2))
          (by simp [Fx]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inr rfl))⟩)))) i (by linarith)

private def GridAdj (a b : ℤ × ℤ) : Prop :=
  (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1

private lemma gridAdj_symm {a b : ℤ × ℤ} (h : GridAdj a b) : GridAdj b a := by
  unfold GridAdj at h ⊢
  omega

/-- Loop erasure: any `GridAdj` chain can be pruned to a `Nodup` `GridAdj` chain with the same
endpoints and all vertices drawn from the original chain. -/
private lemma erase_loops {P_safe : ℤ × ℤ → Prop} :
    ∀ L : List (ℤ × ℤ), L ≠ [] → (∀ g ∈ L, P_safe g) → L.IsChain GridAdj →
      ∃ L' : List (ℤ × ℤ), L' ≠ [] ∧ L'.Nodup ∧
        L'.head? = L.head? ∧ L'.getLast? = L.getLast? ∧
        (∀ g ∈ L', g ∈ L) ∧ (∀ g ∈ L', P_safe g) ∧ L'.IsChain GridAdj := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    cases L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl =>
      intro _ hsafe hch
      by_cases hmem : a ∈ tl
      · obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hmem
        have hsub_len : (a :: suf).length < n := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hsub_safe : ∀ g ∈ a :: suf, P_safe g := fun g hg =>
          hsafe g (by simp only [List.mem_cons, List.mem_append] at hg ⊢; tauto)
        have hsub_ch : (a :: suf).IsChain GridAdj := by
          have h1 : (pre ++ a :: suf).IsChain GridAdj := List.IsChain.tail hch
          exact (List.isChain_append.mp h1).2.1
        obtain ⟨L', hL'ne, hL'nd, hL'hd, hL'lt, hL'sub, hL'sf, hL'ch⟩ :=
          ih (a :: suf).length hsub_len (a :: suf) rfl (List.cons_ne_nil _ _) hsub_safe hsub_ch
        refine ⟨L', hL'ne, hL'nd, hL'hd, ?_, fun g hg => ?_, hL'sf, hL'ch⟩
        · rw [hL'lt]
          simp [List.getLast?_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a suf)]
        · have hg' := hL'sub g hg
          simp only [List.mem_cons, List.mem_append] at hg' ⊢; tauto
      · cases tl with
        | nil =>
          exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a, rfl, rfl, fun _ h => h, hsafe,
            List.isChain_singleton a⟩
        | cons b tl' =>
          have hsub_len : (b :: tl').length < n := by simp at hlen ⊢; omega
          have hsub_safe : ∀ g ∈ b :: tl', P_safe g := fun g hg => hsafe g (List.mem_cons_of_mem a hg)
          have hsub_ch : (b :: tl').IsChain GridAdj := List.IsChain.tail hch
          have hab : GridAdj a b := List.IsChain.rel hch
          obtain ⟨L', hL'ne, hL'nd, hL'hd, hL'lt, hL'sub, hL'sf, hL'ch⟩ :=
            ih (b :: tl').length hsub_len (b :: tl') rfl (List.cons_ne_nil _ _) hsub_safe hsub_ch
          cases L' with
          | nil => exact absurd rfl hL'ne
          | cons b' tl'' =>
            have hb_eq : b' = b := Option.some.inj hL'hd
            subst hb_eq
            have ha_not : a ∉ b' :: tl'' := fun ha => hmem (hL'sub a ha)
            exact ⟨a :: b' :: tl'', List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not, hL'nd⟩,
              rfl, by simp [hL'lt], fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem a (hL'sub g hg'),
              fun g hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact hsafe g (List.mem_cons_self ..)
                · exact hL'sf g hg',
              List.IsChain.cons_cons hab hL'ch⟩

/-- Two vertex-disjoint edges of the `h`-grid have `L^∞` distance at least `h`. -/
private lemma grid_seg_linf_dist_ge {α β h : ℝ} (hh : 0 < h)
    {a b c d : ℤ × ℤ} (hab : GridAdj a b) (hcd : GridAdj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {p q : P}
    (hp : p ∈ segment ℝ (mkPt (α + a.1 * h) (β + a.2 * h)) (mkPt (α + b.1 * h) (β + b.2 * h)))
    (hq : q ∈ segment ℝ (mkPt (α + c.1 * h) (β + c.2 * h)) (mkPt (α + d.1 * h) (β + d.2 * h))) :
    h ≤ max |p 0 - q 0| |p 1 - q 1| := by
  rw [segment_eq_image] at hp hq
  rcases hp with ⟨s, hs, rfl⟩
  rcases hq with ⟨t, ht, rfl⟩
  have hp0 : ((1 - s) • mkPt (α + a.1 * h) (β + a.2 * h) +
      s • mkPt (α + b.1 * h) (β + b.2 * h)) 0 = α + ((1 - s) * a.1 + s * b.1) * h := by
    simp [mkPt]; ring
  have hp1 : ((1 - s) • mkPt (α + a.1 * h) (β + a.2 * h) +
      s • mkPt (α + b.1 * h) (β + b.2 * h)) 1 = β + ((1 - s) * a.2 + s * b.2) * h := by
    simp [mkPt]; ring
  have hq0 : ((1 - t) • mkPt (α + c.1 * h) (β + c.2 * h) +
      t • mkPt (α + d.1 * h) (β + d.2 * h)) 0 = α + ((1 - t) * c.1 + t * d.1) * h := by
    simp [mkPt]; ring
  have hq1 : ((1 - t) • mkPt (α + c.1 * h) (β + c.2 * h) +
      t • mkPt (α + d.1 * h) (β + d.2 * h)) 1 = β + ((1 - t) * c.2 + t * d.2) * h := by
    simp [mkPt]; ring
  rw [hp0, hp1, hq0, hq1]
  have hsub0 : α + ((1 - s) * a.1 + s * b.1) * h - (α + ((1 - t) * c.1 + t * d.1) * h) =
      (((1 - s) * a.1 + s * b.1) - ((1 - t) * c.1 + t * d.1)) * h := by ring
  have hsub1 : β + ((1 - s) * a.2 + s * b.2) * h - (β + ((1 - t) * c.2 + t * d.2) * h) =
      (((1 - s) * a.2 + s * b.2) - ((1 - t) * c.2 + t * d.2)) * h := by ring
  rw [hsub0, hsub1, abs_mul, abs_mul, abs_of_pos hh]
  suffices h1 : 1 ≤ max |((1 - s) * a.1 + s * b.1) - ((1 - t) * c.1 + t * d.1)|
      |((1 - s) * a.2 + s * b.2) - ((1 - t) * c.2 + t * d.2)| by
    have := mul_le_mul_of_nonneg_right h1 hh.le
    rw [one_mul] at this
    rcases le_max_iff.mp h1 with hL | hR
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  -- Pure integer case split on horizontal/vertical edges ab and cd!
  unfold GridAdj at hab hcd
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  -- Notice: either a.1 = b.1 (vertical) or a.2 = b.2 (horizontal), same for c, d
  have hab_cases : (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨
      (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1)) := by omega
  have hcd_cases : (c.1 = d.1 ∧ (c.2 = d.2 + 1 ∨ d.2 = c.2 + 1)) ∨
      (c.2 = d.2 ∧ (c.1 = d.1 + 1 ∨ d.1 = c.1 + 1)) := by omega
  have hne_int : ∀ x y : ℤ, x ≠ y → (1 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
    intro x y hxy
    have h1 : (1 : ℤ) ≤ |x - y| := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have h2 : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hconv_in : ∀ (x y : ℤ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → (x = y + 1 ∨ y = x + 1) →
      ((min x y : ℤ) : ℝ) ≤ (1 - θ) * (x : ℝ) + θ * (y : ℝ) ∧
      (1 - θ) * (x : ℝ) + θ * (y : ℝ) ≤ ((min x y : ℤ) : ℝ) + 1 := by
    intro x y θ h0 h1 hxy
    rcases hxy with rfl | rfl
    · have hm : min (y + 1) y = y := by omega
      rw [hm]; push_cast; constructor <;> linarith
    · have hm : min x (x + 1) = x := by omega
      rw [hm]; push_cast; constructor <;> linarith
  have hsep_seg : ∀ (x y u v : ℤ) (α' β' : ℝ),
      (x = y + 1 ∨ y = x + 1) → (u = v + 1 ∨ v = u + 1) →
      x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      0 ≤ α' → α' ≤ 1 → 0 ≤ β' → β' ≤ 1 →
      1 ≤ |((1 - α') * (x : ℝ) + α' * (y : ℝ)) - ((1 - β') * (u : ℝ) + β' * (v : ℝ))| := by
    intro x y u v α' β' hxy huv hxu hxv hyu hyv hα0 hα1 hβ0 hβ1
    obtain ⟨ha1, ha2⟩ := hconv_in x y α' hα0 hα1 hxy
    obtain ⟨hb1, hb2⟩ := hconv_in u v β' hβ0 hβ1 huv
    have hdisj : min x y + 2 ≤ min u v ∨ min u v + 2 ≤ min x y := by omega
    rcases hdisj with hlt | hgt
    · have hlt' : ((min x y : ℤ) : ℝ) + 2 ≤ ((min u v : ℤ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hgt' : ((min u v : ℤ) : ℝ) + 2 ≤ ((min x y : ℤ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hsep_pt : ∀ (p0 x y : ℤ) (θ : ℝ),
      (x = y + 1 ∨ y = x + 1) → p0 ≠ x → p0 ≠ y → 0 ≤ θ → θ ≤ 1 →
      1 ≤ |(p0 : ℝ) - ((1 - θ) * (x : ℝ) + θ * (y : ℝ))| := by
    intro p0 x y θ hxy hpx hpy h0 h1
    obtain ⟨ha1, ha2⟩ := hconv_in x y θ h0 h1 hxy
    have hdisj : p0 + 1 ≤ min x y ∨ min x y + 2 ≤ p0 := by omega
    rcases hdisj with hlt | hgt
    · have hlt' : (p0 : ℝ) + 1 ≤ ((min x y : ℤ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hgt' : ((min x y : ℤ) : ℝ) + 2 ≤ (p0 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [le_max_iff]
  rcases hab_cases with ⟨hxab, hyab⟩ | ⟨hyab, hxab⟩
  · rcases hcd_cases with ⟨hxcd, hycd⟩ | ⟨hycd, hxcd⟩
    · by_cases hxx : a.1 = c.1
      · right
        exact hsep_seg a.2 b.2 c.2 d.2 s t hyab hycd
          (fun h => hac (Prod.ext hxx h))
          (fun h => had (Prod.ext (hxx.trans hxcd) h))
          (fun h => hbc (Prod.ext (hxab.symm.trans hxx) h))
          (fun h => hbd (Prod.ext (hxab.symm.trans (hxx.trans hxcd)) h))
          hs0 hs1 ht0 ht1
      · left
        have heq1 : (1 - s) * (a.1 : ℝ) + s * (b.1 : ℝ) = (a.1 : ℝ) := by rw [hxab]; ring
        have heq2 : (1 - t) * (c.1 : ℝ) + t * (d.1 : ℝ) = (c.1 : ℝ) := by rw [hxcd]; ring
        rw [heq1, heq2]; exact hne_int a.1 c.1 hxx
    · by_cases h1 : a.1 ≠ c.1 ∧ a.1 ≠ d.1
      · left
        have heq1 : (1 - s) * (a.1 : ℝ) + s * (b.1 : ℝ) = (a.1 : ℝ) := by rw [hxab]; ring
        rw [heq1]; exact hsep_pt a.1 c.1 d.1 t hxcd h1.1 h1.2 ht0 ht1
      · right
        have h2 : c.2 ≠ a.2 ∧ c.2 ≠ b.2 := by
          push Not at h1
          constructor
          · intro hca
            by_cases h1c : a.1 = c.1
            · exact hac (Prod.ext h1c hca.symm)
            · exact had (Prod.ext (h1 h1c) (hycd.symm.trans hca).symm)
          · intro hcb
            by_cases h1c : a.1 = c.1
            · exact hbc (Prod.ext (hxab.symm.trans h1c) hcb.symm)
            · exact hbd (Prod.ext (hxab.symm.trans (h1 h1c)) (hycd.symm.trans hcb).symm)
        have heq2 : (1 - t) * (c.2 : ℝ) + t * (d.2 : ℝ) = (c.2 : ℝ) := by rw [hycd]; ring
        rw [heq2, abs_sub_comm]; exact hsep_pt c.2 a.2 b.2 s hyab h2.1 h2.2 hs0 hs1
  · rcases hcd_cases with ⟨hxcd, hycd⟩ | ⟨hycd, hxcd⟩
    · by_cases h1 : c.1 ≠ a.1 ∧ c.1 ≠ b.1
      · left
        have heq2 : (1 - t) * (c.1 : ℝ) + t * (d.1 : ℝ) = (c.1 : ℝ) := by rw [hxcd]; ring
        rw [heq2, abs_sub_comm]; exact hsep_pt c.1 a.1 b.1 s hxab h1.1 h1.2 hs0 hs1
      · right
        have h2 : a.2 ≠ c.2 ∧ a.2 ≠ d.2 := by
          push Not at h1
          constructor
          · intro hac2
            by_cases h1a : c.1 = a.1
            · exact hac (Prod.ext h1a.symm hac2)
            · exact hbc (Prod.ext (h1 h1a).symm (hyab.symm.trans hac2))
          · intro had2
            by_cases h1a : c.1 = a.1
            · exact had (Prod.ext (h1a.symm.trans hxcd) had2)
            · exact hbd (Prod.ext ((h1 h1a).symm.trans hxcd) (hyab.symm.trans had2))
        have heq1 : (1 - s) * (a.2 : ℝ) + s * (b.2 : ℝ) = (a.2 : ℝ) := by rw [hyab]; ring
        rw [heq1]; exact hsep_pt a.2 c.2 d.2 t hycd h2.1 h2.2 ht0 ht1
    · by_cases hyy : a.2 = c.2
      · left
        exact hsep_seg a.1 b.1 c.1 d.1 s t hxab hxcd
          (fun h => hac (Prod.ext h hyy))
          (fun h => had (Prod.ext h (hyy.trans hycd)))
          (fun h => hbc (Prod.ext h (hyab.symm.trans hyy)))
          (fun h => hbd (Prod.ext h (hyab.symm.trans (hyy.trans hycd))))
          hs0 hs1 ht0 ht1
      · right
        have heq1 : (1 - s) * (a.2 : ℝ) + s * (b.2 : ℝ) = (a.2 : ℝ) := by rw [hyab]; ring
        have heq2 : (1 - t) * (c.2 : ℝ) + t * (d.2 : ℝ) = (c.2 : ℝ) := by rw [hycd]; ring
        rw [heq1, heq2]; exact hne_int a.2 c.2 hyy

/-- Convert a list of vertices whose consecutive segments form a simple polyline into an
injective `Path` from the first vertex to the last vertex. -/
private lemma polylinePath :
    ∀ (ps : List P) (hlen : 2 ≤ ps.length),
      (∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] ≠ ps[i + 1]) →
      (∀ (i : ℕ) (hi : i + 2 < ps.length),
        ∀ w ∈ segment ℝ ps[i] ps[i + 1], w ∈ segment ℝ ps[i + 1] ps[i + 2] → w = ps[i + 1]) →
      (∀ (i j : ℕ) (hi : i + 1 < ps.length) (hj : j + 1 < ps.length), i + 2 ≤ j →
        Disjoint (segment ℝ ps[i] ps[i + 1]) (segment ℝ ps[j] ps[j + 1])) →
      ∃ p : Path ps[0] ps[ps.length - 1],
        Function.Injective p ∧
        range p = ⋃ (i : ℕ) (hi : i + 1 < ps.length), segment ℝ ps[i] ps[i + 1] := by
  intro ps
  induction ps with
  | nil => intro hlen; simp at hlen
  | cons a tl ih =>
    cases tl with
    | nil => intro hlen; simp at hlen
    | cons b tl' =>
      cases tl' with
      | nil =>
        intro _ hne _ _
        refine ⟨segPath a b, segPath_inj (hne 0 (by simp)), ?_⟩
        rw [segPath_range]
        ext w
        simp only [List.length_cons, List.length_nil, mem_iUnion]
        constructor
        · intro hw; exact ⟨0, by omega, hw⟩
        · rintro ⟨i, hi, hw⟩
          have hi0 : i = 0 := by omega
          subst hi0; exact hw
      | cons c rest =>
        intro _ hne hadj hdisj
        have hlen' : 2 ≤ (b :: c :: rest).length := by simp
        obtain ⟨q, hq_inj, hq_rng⟩ := ih hlen'
          (fun i hi => hne (i + 1) (by simpa using hi))
          (fun i hi => hadj (i + 1) (by simpa using hi))
          (fun i j hi hj hij => hdisj (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega))
        let f := segPath a b
        have hf_inj : Function.Injective f := segPath_inj (hne 0 (by simp))
        have hjoin : ∀ w ∈ range f, w ∈ range q → w = b := by
          intro w hwf hwq
          rw [segPath_range] at hwf
          rw [hq_rng, mem_iUnion] at hwq
          obtain ⟨i, hi⟩ := hwq
          rw [mem_iUnion] at hi
          obtain ⟨hi_lt, hw_seg⟩ := hi
          cases i with
          | zero =>
            exact hadj 0 (by simp) w hwf hw_seg
          | succ k =>
            have hd := hdisj 0 (k + 2) (by simp) (by simpa using hi_lt) (by omega)
            exact absurd hw_seg (Set.disjoint_left.mp hd hwf)
        refine ⟨f.trans q, injective_join f q hf_inj hq_inj hjoin, ?_⟩
        rw [Path.trans_range, segPath_range, hq_rng]
        ext w
        simp only [mem_union, mem_iUnion, List.length_cons]
        constructor
        · rintro (hw | ⟨i, hi, hw⟩)
          · exact ⟨0, by omega, hw⟩
          · exact ⟨i + 1, by omega, hw⟩
        · rintro ⟨i, hi, hw⟩
          cases i with
          | zero => exact Or.inl hw
          | succ k => exact Or.inr ⟨k, by omega, hw⟩

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1


/-! ### Section 2B: Grid chain existence, cardinal offsets, and sphere exit/offset -/

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

open Set Metric
open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

private def walk1D (x y : ℤ) : List ℤ :=
  if x ≤ y then (List.range ((y - x).toNat + 1)).map (fun k : ℕ => x + (k : ℤ))
  else (List.range ((x - y).toNat + 1)).map (fun k : ℕ => x - (k : ℤ))

private lemma walk1D_ne_nil (x y : ℤ) : walk1D x y ≠ [] := by
  unfold walk1D
  split_ifs <;> simp

private lemma walk1D_head? (x y : ℤ) : (walk1D x y).head? = some x := by
  unfold walk1D
  split_ifs <;> simp [List.range_succ_eq_map]

private lemma walk1D_getLast? (x y : ℤ) : (walk1D x y).getLast? = some y := by
  unfold walk1D
  split_ifs with h
  · rw [List.getLast?_map, List.getLast?_range]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Option.map_some, Option.some.injEq]
    omega
  · rw [List.getLast?_map, List.getLast?_range]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Option.map_some, Option.some.injEq]
    omega

private lemma walk1D_mem_bounds {x y u : ℤ} (hu : u ∈ walk1D x y) :
    min x y ≤ u ∧ u ≤ max x y := by
  unfold walk1D at hu
  split_ifs at hu with h
  · simp only [List.mem_map, List.mem_range] at hu
    rcases hu with ⟨k, hk, rfl⟩; omega
  · simp only [List.mem_map, List.mem_range] at hu
    rcases hu with ⟨k, hk, rfl⟩; omega

private lemma walk1D_chain (x y : ℤ) :
    (walk1D x y).IsChain (fun u v : ℤ => (u - v).natAbs = 1) := by
  unfold walk1D
  split_ifs with h
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    omega

private def walkGrid (a b : ℤ × ℤ) : List (ℤ × ℤ) :=
  (walk1D a.1 b.1).map (fun x => (x, a.2)) ++ ((walk1D a.2 b.2).tail).map (fun y => (b.1, y))

private lemma walkGrid_ne_nil (a b : ℤ × ℤ) : walkGrid a b ≠ [] := by
  unfold walkGrid
  exact List.append_ne_nil_of_left_ne_nil (by simp [walk1D_ne_nil]) _

private lemma walkGrid_head? (a b : ℤ × ℤ) : (walkGrid a b).head? = some a := by
  unfold walkGrid
  rw [List.head?_append_of_ne_nil _ (by simp [walk1D_ne_nil]), List.head?_map, walk1D_head?]
  rfl

private lemma walkGrid_getLast? (a b : ℤ × ℤ) : (walkGrid a b).getLast? = some b := by
  unfold walkGrid
  cases h : walk1D a.2 b.2 with
  | nil => exact absurd h (walk1D_ne_nil _ _)
  | cons y0 ys =>
    have hy0 : y0 = a.2 := by
      have := walk1D_head? a.2 b.2; rw [h] at this; exact Option.some.inj (by simpa using this)
    cases ys with
    | nil =>
      have hyb : y0 = b.2 := by
        have := walk1D_getLast? a.2 b.2; rw [h] at this; exact Option.some.inj (by simpa using this)
      simp only [List.tail_cons, List.map_nil, List.append_nil, List.getLast?_map, walk1D_getLast?,
        Option.map_some, Option.some.injEq]
      exact Prod.ext rfl (hy0.symm.trans hyb)
    | cons y1 ys' =>
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_map]
      have hlast := walk1D_getLast? a.2 b.2
      rw [h] at hlast
      simp only [List.tail_cons]
      have hlast' : (y1 :: ys').getLast? = some b.2 := by simpa [List.getLast?_cons] using hlast
      rw [hlast']
      rfl

private lemma walkGrid_mem_bounds {a b g : ℤ × ℤ} (hg : g ∈ walkGrid a b) :
    (min a.1 b.1 ≤ g.1 ∧ g.1 ≤ max a.1 b.1) ∧ (min a.2 b.2 ≤ g.2 ∧ g.2 ≤ max a.2 b.2) := by
  unfold walkGrid at hg
  rcases List.mem_append.mp hg with h1 | h2
  · simp only [List.mem_map] at h1
    rcases h1 with ⟨x, hx, rfl⟩
    exact ⟨walk1D_mem_bounds hx, by omega⟩
  · simp only [List.mem_map] at h2
    rcases h2 with ⟨y, hy, rfl⟩
    exact ⟨by omega, walk1D_mem_bounds (List.mem_of_mem_tail hy)⟩

private lemma walkGrid_chain (a b : ℤ × ℤ) : (walkGrid a b).IsChain GridAdj := by
  unfold walkGrid
  have hc1 : ((walk1D a.1 b.1).map (fun x => (x, a.2))).IsChain GridAdj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hc := (List.isChain_iff_getElem.mp (walk1D_chain a.1 b.1)) i (by simpa using hi)
    simp only [List.getElem_map, GridAdj]
    omega
  cases h : walk1D a.2 b.2 with
  | nil => exact absurd h (walk1D_ne_nil _ _)
  | cons y0 ys =>
    have hy0 : y0 = a.2 := by
      have := walk1D_head? a.2 b.2; rw [h] at this; exact Option.some.inj (by simpa using this)
    cases ys with
    | nil => simpa using hc1
    | cons y1 ys' =>
      have hc2_raw := walk1D_chain a.2 b.2
      rw [h] at hc2_raw
      have h01 : (y0 - y1).natAbs = 1 := (List.isChain_cons_cons.mp hc2_raw).1
      have hc2_tail : (y1 :: ys').IsChain (fun u v : ℤ => (u - v).natAbs = 1) :=
        List.IsChain.tail hc2_raw
      have hc2 : ((y1 :: ys').map (fun y => (b.1, y))).IsChain GridAdj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hc := (List.isChain_iff_getElem.mp hc2_tail) i (by simpa using hi)
        simp only [List.getElem_map, GridAdj]
        omega
      simp only [List.tail_cons]
      rw [List.isChain_append]
      refine ⟨hc1, hc2, ?_⟩
      intro x hx y hy
      rw [List.getLast?_map, walk1D_getLast?] at hx
      have hx' : x = (b.1, a.2) := Option.some.inj hx.symm
      have hy' : y = (b.1, y1) := Option.some.inj (by simpa using hy.symm)
      subst hx' hy'
      unfold GridAdj
      omega

/-- Existence of a `Nodup` `Safe` grid path from inside `ball z r` to inside `ball w r` using
a non-tangent, non-vertex grid origin. -/
private lemma exists_nodup_grid_path {z w : P} {r : ℝ} (hr : 0 < r) (hzw : 3 * r < dist z w)
    {U : Set P} (hU : IsOpen U) (hBz : ball z r ⊆ U) (hBw : ball w r ⊆ U)
    {γ : unitInterval → P} (hγc : Continuous γ) (hγ0 : γ 0 = z) (hγ1 : γ 1 = w)
    (hγU : ∀ t, γ t ∈ U) :
    ∃ (h α β : ℝ) (L : List (ℤ × ℤ)),
      0 < h ∧ 10 * h < r ∧
      (∀ i : ℤ, α + (i : ℝ) * h ≠ z 0 - r ∧ α + (i : ℝ) * h ≠ z 0 + r ∧
                α + (i : ℝ) * h ≠ w 0 - r ∧ α + (i : ℝ) * h ≠ w 0 + r) ∧
      (∀ j : ℤ, β + (j : ℝ) * h ≠ z 1 - r ∧ β + (j : ℝ) * h ≠ z 1 + r ∧
                β + (j : ℝ) * h ≠ w 1 - r ∧ β + (j : ℝ) * h ≠ w 1 + r) ∧
      (∀ g : ℤ × ℤ,
        dist (mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)) z ≠ r ∧
        dist (mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)) w ≠ r) ∧
      2 ≤ L.length ∧ L.Nodup ∧ L.IsChain GridAdj ∧
      (∀ h0 : 0 < L.length, mkPt (α + (L[0].1 : ℝ) * h) (β + (L[0].2 : ℝ) * h) ∈ ball z r) ∧
      (∀ hl : L.length - 1 < L.length,
        mkPt (α + (L[L.length - 1].1 : ℝ) * h) (β + (L[L.length - 1].2 : ℝ) * h) ∈ ball w r) ∧
      (∀ g ∈ L, closedBall (mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)) (2 * h) ⊆ U) := by
  have _ := hBz; have _ := hBw
  -- Compact image of γ inside open U has positive distance margin δ > 0
  have hcomp : IsCompact (range γ) := isCompact_range hγc
  have hsubU : range γ ⊆ U := by rintro _ ⟨t, rfl⟩; exact hγU t
  have hmargin : ∃ δ > 0, ∀ t : unitInterval, closedBall (γ t) δ ⊆ U := by
    by_cases hUc : Uᶜ = ∅
    · refine ⟨1, zero_lt_one, fun t x _ => ?_⟩
      by_contra hx
      exact Set.eq_empty_iff_forall_notMem.mp hUc x hx
    · have hne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
      have hpos : ∀ p ∈ range γ, 0 < Metric.infDist p Uᶜ := fun p hp =>
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h => h (hsubU hp))
      obtain ⟨p0, hp0, hp0_min⟩ :=
        hcomp.exists_isMinOn ⟨γ 0, mem_range_self 0⟩ (Metric.continuous_infDist_pt Uᶜ).continuousOn
      have hδ0 : 0 < Metric.infDist p0 Uᶜ := hpos p0 hp0
      refine ⟨Metric.infDist p0 Uᶜ / 2, half_pos hδ0, fun t x hx => ?_⟩
      by_contra hxU
      have h1 : Metric.infDist (γ t) Uᶜ ≤ dist (γ t) x := Metric.infDist_le_dist_of_mem hxU
      have h2 : Metric.infDist p0 Uᶜ ≤ Metric.infDist (γ t) Uᶜ := hp0_min (mem_range_self t)
      rw [mem_closedBall, dist_comm] at hx
      linarith
  obtain ⟨δ, hδ_pos, hδU⟩ := hmargin
  let h : ℝ := min (δ / 10) (r / 11)
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have hh_r : 10 * h < r := by
    have : h ≤ r / 11 := min_le_right _ _
    linarith
  have hh_δ : 10 * h ≤ δ := by
    have : h ≤ δ / 10 := min_le_left _ _
    linarith
  obtain ⟨α, β, _, _, hα_nt, hβ_nt, hnv⟩ := exists_good_grid_origin z w r h hr hh_pos
  let pt : ℤ × ℤ → P := fun g => mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)
  let snap : P → ℤ × ℤ := fun p => (⌊(p 0 - α) / h⌋, ⌊(p 1 - β) / h⌋)
  have hsnap_dist : ∀ p : P, dist (pt (snap p)) p < 2 * h := by
    intro p
    have h0a : (snap p).1 * h ≤ p 0 - α := by
      have := Int.floor_le ((p 0 - α) / h)
      exact (le_div_iff₀ hh_pos).mp this
    have h0b : p 0 - α < ((snap p).1 + 1 : ℝ) * h := by
      have := Int.lt_floor_add_one ((p 0 - α) / h)
      exact (div_lt_iff₀ hh_pos).mp this
    have h1a : (snap p).2 * h ≤ p 1 - β := by
      have := Int.floor_le ((p 1 - β) / h)
      exact (le_div_iff₀ hh_pos).mp this
    have h1b : p 1 - β < ((snap p).2 + 1 : ℝ) * h := by
      have := Int.lt_floor_add_one ((p 1 - β) / h)
      exact (div_lt_iff₀ hh_pos).mp this
    have hdx : |(pt (snap p)) 0 - p 0| ≤ h := by
      simp only [pt, mkPt_zero, abs_le]; constructor <;> linarith
    have hdy : |(pt (snap p)) 1 - p 1| ≤ h := by
      simp only [pt, mkPt_one, abs_le]; constructor <;> linarith
    have hsq : dist (pt (snap p)) p ^ 2 < (2 * h) ^ 2 := by
      rw [dist_sq_eq_coords]
      have hx2 : ((pt (snap p)) 0 - p 0) ^ 2 ≤ h ^ 2 := by nlinarith [abs_le.mp hdx]
      have hy2 : ((pt (snap p)) 1 - p 1) ^ 2 ≤ h ^ 2 := by nlinarith [abs_le.mp hdy]
      nlinarith
    nlinarith [dist_nonneg (x := pt (snap p)) (y := p)]
  -- Uniform continuity of γ on unitInterval gives N steps with step distance < h / 2
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (h / 2) (half_pos hh_pos)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0; simp only [Nat.cast_zero] at hM
    linarith [div_pos zero_lt_one hη_pos]
  let tk : ℕ → unitInterval := fun k =>
    ⟨min 1 ((k : ℝ) / (M : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have htk0 : tk 0 = 0 := Subtype.ext (by simp [tk])
  have htkM : tk M = 1 := Subtype.ext (by
    have hMnz : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    simp [tk, div_self hMnz])
  have hstep : ∀ k < M, dist (γ (tk k)) (γ (tk (k + 1))) < h / 2 := by
    intro k hk
    apply hη
    rw [Subtype.dist_eq, Real.dist_eq]
    have hk1 : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)
    have hk2 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
    simp only [tk, min_eq_right hk1, min_eq_right hk2]
    have hsub : (k : ℝ) / (M : ℝ) - ((k + 1 : ℕ) : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := by
      push_cast; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hM' : (1 : ℝ) / (M : ℝ) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hη_pos).mp hM
      linarith
    exact hM'
  -- Build concatenated Safe grid chain from snap (γ 0) to snap (γ 1)
  let Safe : ℤ × ℤ → Prop := fun g => closedBall (pt g) (2 * h) ⊆ U
  have hwalk_safe : ∀ k < M, ∀ g ∈ walkGrid (snap (γ (tk k))) (snap (γ (tk (k + 1)))), Safe g := by
    intro k hk g hg
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := walkGrid_mem_bounds hg
    set a := snap (γ (tk k))
    set b := snap (γ (tk (k + 1)))
    have hdab : dist (pt a) (pt b) < 4.5 * h := by
      have h1 := hsnap_dist (γ (tk k))
      have h2 := hsnap_dist (γ (tk (k + 1)))
      have h3 := hstep k hk
      have htri1 := dist_triangle (pt a) (γ (tk k)) (pt b)
      have htri2 := dist_triangle (γ (tk k)) (γ (tk (k + 1))) (pt b)
      rw [dist_comm (pt b) (γ (tk (k + 1)))] at h2
      linarith
    have hdg : dist (pt g) (pt a) ≤ dist (pt a) (pt b) := by
      have hsq : dist (pt g) (pt a) ^ 2 ≤ dist (pt a) (pt b) ^ 2 := by
        rw [dist_sq_eq_coords, dist_sq_eq_coords]
        simp only [pt, mkPt_zero, mkPt_one]
        have hx : |((g.1 : ℝ) - a.1)| ≤ |((b.1 : ℝ) - a.1)| := by
          have hx1' : ((min a.1 b.1 : ℤ) : ℝ) ≤ g.1 := by exact_mod_cast hx1
          have hx2' : (g.1 : ℝ) ≤ ((max a.1 b.1 : ℤ) : ℝ) := by exact_mod_cast hx2
          rcases le_total a.1 b.1 with hle | hle
          · have hmin : min a.1 b.1 = a.1 := min_eq_left hle
            have hmax : max a.1 b.1 = b.1 := max_eq_right hle
            rw [hmin] at hx1'; rw [hmax] at hx2'
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · have hmin : min a.1 b.1 = b.1 := min_eq_right hle
            have hmax : max a.1 b.1 = a.1 := max_eq_left hle
            rw [hmin] at hx1'; rw [hmax] at hx2'
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hy : |((g.2 : ℝ) - a.2)| ≤ |((b.2 : ℝ) - a.2)| := by
          have hy1' : ((min a.2 b.2 : ℤ) : ℝ) ≤ g.2 := by exact_mod_cast hy1
          have hy2' : (g.2 : ℝ) ≤ ((max a.2 b.2 : ℤ) : ℝ) := by exact_mod_cast hy2
          rcases le_total a.2 b.2 with hle | hle
          · have hmin : min a.2 b.2 = a.2 := min_eq_left hle
            have hmax : max a.2 b.2 = b.2 := max_eq_right hle
            rw [hmin] at hy1'; rw [hmax] at hy2'
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · have hmin : min a.2 b.2 = b.2 := min_eq_right hle
            have hmax : max a.2 b.2 = a.2 := max_eq_left hle
            rw [hmin] at hy1'; rw [hmax] at hy2'
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hx2' : ((α + g.1 * h) - (α + a.1 * h)) ^ 2 ≤ ((α + a.1 * h) - (α + b.1 * h)) ^ 2 := by
          have e1 : (α + g.1 * h) - (α + a.1 * h) = (g.1 - a.1) * h := by ring
          have e2 : (α + a.1 * h) - (α + b.1 * h) = -((b.1 - a.1) * h) := by ring
          rw [e1, e2, neg_sq, mul_pow, mul_pow]
          have hsqx : ((g.1 : ℝ) - a.1) ^ 2 ≤ ((b.1 : ℝ) - a.1) ^ 2 := sq_le_sq.mpr hx
          nlinarith [sq_nonneg h]
        have hy2' : ((β + g.2 * h) - (β + a.2 * h)) ^ 2 ≤ ((β + a.2 * h) - (β + b.2 * h)) ^ 2 := by
          have e1 : (β + g.2 * h) - (β + a.2 * h) = (g.2 - a.2) * h := by ring
          have e2 : (β + a.2 * h) - (β + b.2 * h) = -((b.2 - a.2) * h) := by ring
          rw [e1, e2, neg_sq, mul_pow, mul_pow]
          have hsqy : ((g.2 : ℝ) - a.2) ^ 2 ≤ ((b.2 : ℝ) - a.2) ^ 2 := sq_le_sq.mpr hy
          nlinarith [sq_nonneg h]
        linarith
      nlinarith [dist_nonneg (x := pt g) (y := pt a), dist_nonneg (x := pt a) (y := pt b)]
    intro x hx
    apply hδU (tk k)
    rw [mem_closedBall] at hx ⊢
    have htri1 := dist_triangle x (pt g) (γ (tk k))
    have htri2 := dist_triangle (pt g) (pt a) (γ (tk k))
    have ha_dist := hsnap_dist (γ (tk k))
    linarith
  -- Inductively glue walkGrid segments for k = 0..M
  have hchain_ex : ∀ m ≤ M, ∃ C : List (ℤ × ℤ), C ≠ [] ∧
      C.head? = some (snap (γ (tk 0))) ∧ C.getLast? = some (snap (γ (tk m))) ∧
      (∀ g ∈ C, Safe g) ∧ C.IsChain GridAdj := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[snap (γ (tk 0))], List.cons_ne_nil _ _, rfl, rfl, ?_, List.isChain_singleton _⟩
      intro g hg
      have hge : g = snap (γ (tk 0)) := List.mem_singleton.mp hg
      subst hge
      intro x hx
      apply hδU (tk 0)
      rw [mem_closedBall] at hx ⊢
      have := hsnap_dist (γ (tk 0))
      have := dist_triangle x (pt (snap (γ (tk 0)))) (γ (tk 0))
      linarith
    | succ m ih =>
      intro hm
      obtain ⟨C, hCne, hChd, hClt, hCsf, hCch⟩ := ih (by omega)
      set W := walkGrid (snap (γ (tk m))) (snap (γ (tk (m + 1))))
      have hWne : W ≠ [] := walkGrid_ne_nil _ _
      have hWhd : W.head? = some (snap (γ (tk m))) := walkGrid_head? _ _
      have hWlt : W.getLast? = some (snap (γ (tk (m + 1)))) := walkGrid_getLast? _ _
      have hWch : W.IsChain GridAdj := walkGrid_chain _ _
      cases hW : W with
      | nil => exact absurd hW hWne
      | cons w0 ws =>
        have hw0 : w0 = snap (γ (tk m)) := by rw [hW] at hWhd; exact Option.some.inj (by simpa using hWhd)
        cases ws with
        | nil =>
          have hwm : snap (γ (tk (m + 1))) = snap (γ (tk m)) := by
            rw [hW] at hWlt; exact (Option.some.inj (by simpa using hWlt)).symm.trans hw0
          exact ⟨C, hCne, hChd, by rw [hClt, hwm], hCsf, hCch⟩
        | cons w1 ws' =>
          refine ⟨C ++ w1 :: ws', List.append_ne_nil_of_left_ne_nil hCne _, ?_, ?_, ?_, ?_⟩
          · rw [List.head?_append_of_ne_nil _ hCne]; exact hChd
          · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rw [hW] at hWlt; simpa [List.getLast?_cons] using hWlt
          · intro g hg
            rcases List.mem_append.mp hg with hgC | hgW
            · exact hCsf g hgC
            · exact hwalk_safe m (by omega) g (by change g ∈ W; rw [hW]; exact List.mem_cons_of_mem w0 hgW)
          · rw [List.isChain_append]
            rw [hW] at hWch
            refine ⟨hCch, List.IsChain.tail hWch, ?_⟩
            intro x hx y hy
            rw [hClt] at hx
            have hx' : x = w0 := (Option.some.inj hx).symm.trans hw0.symm
            have hy' : y = w1 := Option.some.inj (by simpa using hy.symm)
            subst hx' hy'
            exact (List.isChain_cons_cons.mp hWch).1
  obtain ⟨C, hCne, hChd, hClt, hCsf, hCch⟩ := hchain_ex M le_rfl
  obtain ⟨L, hLne, hLnd, hLhd, hLlt, _, hLsf, hLch⟩ := erase_loops C hCne hCsf hCch
  rw [hChd, htk0, hγ0] at hLhd
  rw [hClt, htkM, hγ1] at hLlt
  have hL_ge2 : 2 ≤ L.length := by
    by_contra hlt
    have h1 : L.length = 1 := by
      have : L.length ≠ 0 := by simp [hLne]
      omega
    cases L with
    | nil => exact absurd rfl hLne
    | cons a tl =>
      cases tl with
      | nil =>
        have ha1 : a = snap z := Option.some.inj (by simpa using hLhd)
        have ha2 : a = snap w := Option.some.inj (by simpa using hLlt)
        have hdz := hsnap_dist z
        have hdw := hsnap_dist w
        rw [← ha1] at hdz; rw [← ha2] at hdw
        have htri := dist_triangle z (pt a) w
        rw [dist_comm z (pt a)] at htri
        linarith
      | cons _ _ => simp at h1
  refine ⟨h, α, β, L, hh_pos, hh_r, hα_nt, hβ_nt, hnv, hL_ge2, hLnd, hLch, ?_, ?_, hLsf⟩
  · intro h0
    have hL0 : L[0] = snap z := by
      have := List.head?_eq_getElem? (l := L)
      rw [hLhd, List.getElem?_eq_getElem h0] at this
      exact Option.some.inj this.symm
    rw [hL0, mem_ball]
    have := hsnap_dist z; linarith
  · intro hl
    have hLl : L[L.length - 1] = snap w := by
      have := List.getLast?_eq_getElem? (l := L)
      rw [hLlt, List.getElem?_eq_getElem hl] at this
      exact Option.some.inj this.symm
    rw [hLl, mem_ball]
    have := hsnap_dist w; linarith

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1


/-! ### Section 2C: Cardinal corner offsets, transverse sphere exit, and sphere offset -/

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

open Set Metric
open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

private def IsCardinal (d : P) : Prop :=
  d = mkPt 1 0 ∨ d = mkPt (-1) 0 ∨ d = mkPt 0 1 ∨ d = mkPt 0 (-1)

private noncomputable def cornerOff (d1 d2 : P) : P :=
  if d1 = d2 then rotL d2 else rotL d1 + rotL d2

private lemma cardinal_of_gridAdj {a b : ℤ × ℤ} (h : GridAdj a b) :
    IsCardinal (mkPt ((b.1 - a.1 : ℤ) : ℝ) ((b.2 - a.2 : ℤ) : ℝ)) := by
  unfold GridAdj at h
  have hc : (b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) ∨ (b.1 - a.1 = -1 ∧ b.2 - a.2 = 0) ∨
      (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = 0 ∧ b.2 - a.2 = -1) := by omega
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; simp
  · right; left; rw [h1, h2]; simp
  · right; right; left; rw [h1, h2]; simp
  · right; right; right; rw [h1, h2]; simp

private lemma cardinal_neg {d : P} (h : IsCardinal d) : IsCardinal (-d) := by
  rcases h with rfl | rfl | rfl | rfl
  · right; left; apply ext_coords <;> simp [mkPt]
  · left; apply ext_coords <;> simp [mkPt]
  · right; right; right; apply ext_coords <;> simp [mkPt]
  · right; right; left; apply ext_coords <;> simp [mkPt]

private lemma cardinal_ortho_basis {d : P} (hd : IsCardinal d) (v : P) :
    v = inner ℝ d v • d + inner ℝ (rotL d) v • rotL d ∧
    ‖v‖ ^ 2 = inner ℝ d v ^ 2 + inner ℝ (rotL d) v ^ 2 := by
  rcases hd with rfl | rfl | rfl | rfl <;>
  · constructor
    · apply ext_coords <;> simp [inner_eq_coords, rotL, mkPt]
    · rw [norm_sq_eq_coords]; simp [inner_eq_coords, rotL, mkPt]; try ring

private lemma cardinal_offset_lemma {v d1 d2 : P} {σ ε len1 len2 a_len c_len : ℝ}
    (hd1 : IsCardinal d1) (hd2 : IsCardinal d2) (hnback : d1 + d2 ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε)
    (hlen1 : 0 < len1) (hlen2 : 0 < len2) (ha : ε < a_len) (hc : ε < c_len) :
    let A := v - len1 • d1
    let B := v
    let C := v + len2 • d2
    let B' := v + (σ * ε) • cornerOff d1 d2
    let A' := v + (σ * ε) • rotL d1 - a_len • d1
    let C' := v + (σ * ε) • rotL d2 + c_len • d2
    (∀ p ∈ segment ℝ A B, p ∈ segment ℝ B C → p = B) ∧
    (∀ p ∈ segment ℝ A' B', p ∈ segment ℝ B' C' → p = B') ∧
    Disjoint (segment ℝ A B) (segment ℝ A' B') ∧
    Disjoint (segment ℝ A B) (segment ℝ B' C') ∧
    Disjoint (segment ℝ B C) (segment ℝ A' B') ∧
    Disjoint (segment ℝ B C) (segment ℝ B' C') ∧
    A' ≠ B' ∧ B' ≠ C' := by
  classical
  -- Work in orthonormal coordinates u(p) = ⟨d1, p - v⟩, w(p) = σ * ⟨rotL d1, p - v⟩
  let u : P → ℝ := fun p => inner ℝ d1 (p - v)
  let w : P → ℝ := fun p => σ * inner ℝ (rotL d1) (p - v)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have huw_inj : ∀ p q : P, u p = u q → w p = w q → p = q := by
    intro p q hu hw
    have hu' : inner ℝ d1 (p - v) = inner ℝ d1 (q - v) := hu
    have hw' : inner ℝ (rotL d1) (p - v) = inner ℝ (rotL d1) (q - v) := by
      have : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact mul_left_cancel₀ this hw
    have hp := (cardinal_ortho_basis hd1 (p - v)).1
    have hq := (cardinal_ortho_basis hd1 (q - v)).1
    have hsub : p - v = q - v := by rw [hp, hq, hu', hw']
    exact sub_left_inj.mp hsub
  have hu_seg : ∀ (p q x : P), x ∈ segment ℝ p q →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u x = (1 - t) * u p + t * u q ∧ w x = (1 - t) * w p + t * w q := by
    intro p q x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    refine ⟨t, ht.1, ht.2, ?_, ?_⟩
    · have hsub : (1 - t) • p + t • q - v = (1 - t) • (p - v) + t • (q - v) := by module
      simp only [u, hsub, inner_add_right, real_inner_smul_right]
    · have hsub : (1 - t) • p + t • q - v = (1 - t) • (p - v) + t • (q - v) := by module
      simp only [w, hsub, inner_add_right, real_inner_smul_right]; ring
  have hdd : inner ℝ d1 d1 = 1 ∧ inner ℝ d1 (rotL d1) = 0 ∧
      inner ℝ (rotL d1) d1 = 0 ∧ inner ℝ (rotL d1) (rotL d1) = 1 := by
    rcases hd1 with rfl | rfl | rfl | rfl <;>
      (simp only [inner_eq_coords, rotL, mkPt_zero, mkPt_one]; norm_num)
  have hd2_cases : d2 = d1 ∨ d2 = σ • rotL d1 ∨ d2 = (-σ) • rotL d1 := by
    rcases hσ with rfl | rfl <;>
    rcases hd1 with rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl
    all_goals
      try (exfalso; apply hnback; apply ext_coords <;>
        (simp only [PiLp.add_apply, PiLp.zero_apply, mkPt_zero, mkPt_one]; norm_num); done)
    all_goals
      first
      | (left; rfl)
      | (right; left; apply ext_coords <;> (simp only [PiLp.smul_apply, smul_eq_mul, rotL, mkPt_zero, mkPt_one]; norm_num); done)
      | (right; right; apply ext_coords <;> (simp only [PiLp.smul_apply, smul_eq_mul, rotL, mkPt_zero, mkPt_one]; norm_num))
  have hrot_smul : ∀ c : ℝ, rotL (c • rotL d1) = (-c) • d1 := by
    intro c
    rcases hd1 with rfl | rfl | rfl | rfl <;>
      (apply ext_coords <;> (simp only [PiLp.smul_apply, smul_eq_mul, rotL, mkPt_zero, mkPt_one]; ring))
  have hdisj_by : ∀ (p q r s : P),
      (∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
        (1 - t1) * u p + t1 * u q = (1 - t2) * u r + t2 * u s →
        (1 - t1) * w p + t1 * w q = (1 - t2) * w r + t2 * w s → False) →
      Disjoint (segment ℝ p q) (segment ℝ r s) := by
    intro p q r s h
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨t1, h1a, h1b, hu1, hw1⟩ := hu_seg p q x hx1
    obtain ⟨t2, h2a, h2b, hu2, hw2⟩ := hu_seg r s x hx2
    exact h t1 t2 h1a h1b h2a h2b (hu1.symm.trans hu2) (hw1.symm.trans hw2)
  have hmeet_by : ∀ (p q r : P),
      (∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
        (1 - t1) * u p + t1 * u q = (1 - t2) * u q + t2 * u r →
        (1 - t1) * w p + t1 * w q = (1 - t2) * w q + t2 * w r → t1 = 1) →
      ∀ x ∈ segment ℝ p q, x ∈ segment ℝ q r → x = q := by
    intro p q r h x hx1 hx2
    obtain ⟨t1, h1a, h1b, hu1, hw1⟩ := hu_seg p q x hx1
    obtain ⟨t2, h2a, h2b, hu2, hw2⟩ := hu_seg q r x hx2
    have ht1 := h t1 t2 h1a h1b h2a h2b (hu1.symm.trans hu2) (hw1.symm.trans hw2)
    subst ht1
    exact huw_inj x q (by linarith) (by linarith)
  have hne_u : ∀ p q : P, u p ≠ u q → p ≠ q := fun p q h heq => h (congrArg u heq)
  have hne_w : ∀ p q : P, w p ≠ w q → p ≠ q := fun p q h heq => h (congrArg w heq)
  -- Coordinates of A, B, A'
  have huA : u (v - len1 • d1) = -len1 := by
    have hsub : v - len1 • d1 - v = -(len1 • d1) := by abel
    simp only [u, hsub, inner_neg_right, real_inner_smul_right, hdd.1, mul_one]
  have hwA : w (v - len1 • d1) = 0 := by
    have hsub : v - len1 • d1 - v = -(len1 • d1) := by abel
    simp only [w, hsub, inner_neg_right, real_inner_smul_right, hdd.2.2.1, mul_zero, neg_zero]
  have huB : u v = 0 := by simp [u]
  have hwB : w v = 0 := by simp [w]
  have huA' : u (v + (σ * ε) • rotL d1 - a_len • d1) = -a_len := by
    have hsub : v + (σ * ε) • rotL d1 - a_len • d1 - v = (σ * ε) • rotL d1 - a_len • d1 := by abel
    dsimp only [u]; rw [hsub]
    simp only [inner_sub_right, real_inner_smul_right, hdd.1, hdd.2.1, mul_zero, mul_one, zero_sub]
  have hwA' : w (v + (σ * ε) • rotL d1 - a_len • d1) = ε := by
    have hsub : v + (σ * ε) • rotL d1 - a_len • d1 - v = (σ * ε) • rotL d1 - a_len • d1 := by abel
    dsimp only [w]; rw [hsub]
    simp only [inner_sub_right, real_inner_smul_right, hdd.2.2.1, hdd.2.2.2, mul_zero, mul_one, sub_zero]
    calc σ * (σ * ε) = σ ^ 2 * ε := by ring
      _ = ε := by rw [hσ2, one_mul]
  rcases hd2_cases with hd2_eq | rfl | rfl
  · -- Case 1: straight (d2 = d1)
    rw [hd2_eq]
    have hco : cornerOff d1 d1 = rotL d1 := by simp [cornerOff]
    have huC : u (v + len2 • d1) = len2 := by
      dsimp only [u]; rw [add_sub_cancel_left]
      simp only [real_inner_smul_right, hdd.1, mul_one]
    have hwC : w (v + len2 • d1) = 0 := by
      dsimp only [w]; rw [add_sub_cancel_left]
      simp only [real_inner_smul_right, hdd.2.2.1, mul_zero]
    have huB' : u (v + (σ * ε) • cornerOff d1 d1) = 0 := by
      dsimp only [u]; rw [hco, add_sub_cancel_left]
      simp only [real_inner_smul_right, hdd.2.1, mul_zero]
    have hwB' : w (v + (σ * ε) • cornerOff d1 d1) = ε := by
      dsimp only [w]; rw [hco, add_sub_cancel_left]
      simp only [real_inner_smul_right, hdd.2.2.2, mul_one]
      calc σ * (σ * ε) = σ ^ 2 * ε := by ring
        _ = ε := by rw [hσ2, one_mul]
    have huC' : u (v + (σ * ε) • rotL d1 + c_len • d1) = c_len := by
      have hsub : v + (σ * ε) • rotL d1 + c_len • d1 - v = (σ * ε) • rotL d1 + c_len • d1 := by abel
      dsimp only [u]; rw [hsub]
      simp only [inner_add_right, real_inner_smul_right, hdd.1, hdd.2.1, mul_zero, mul_one, zero_add]
    have hwC' : w (v + (σ * ε) • rotL d1 + c_len • d1) = ε := by
      have hsub : v + (σ * ε) • rotL d1 + c_len • d1 - v = (σ * ε) • rotL d1 + c_len • d1 := by abel
      dsimp only [w]; rw [hsub]
      simp only [inner_add_right, real_inner_smul_right, hdd.2.2.1, hdd.2.2.2, mul_zero, mul_one, add_zero]
      calc σ * (σ * ε) = σ ^ 2 * ε := by ring
        _ = ε := by rw [hσ2, one_mul]
    refine ⟨hmeet_by _ _ _ (fun t1 t2 h1a h1b h2a h2b e0 _ => by
              rw [huA, huB, huC] at e0
              have : (1 - t1) * len1 + t2 * len2 = 0 := by linarith
              have h1 : 0 ≤ (1 - t1) * len1 := mul_nonneg (by linarith) hlen1.le
              have h2 : 0 ≤ t2 * len2 := mul_nonneg h2a hlen2.le
              have h10 : (1 - t1) * len1 = 0 := by linarith
              rcases mul_eq_zero.mp h10 with h | h <;> linarith),
            hmeet_by _ _ _ (fun t1 t2 h1a h1b h2a h2b e0 _ => by
              rw [huA', huB', huC'] at e0
              have : (1 - t1) * a_len + t2 * c_len = 0 := by linarith
              have h1 : 0 ≤ (1 - t1) * a_len := mul_nonneg (by linarith) (by linarith)
              have h2 : 0 ≤ t2 * c_len := mul_nonneg h2a (by linarith)
              have h10 : (1 - t1) * a_len = 0 := by linarith
              rcases mul_eq_zero.mp h10 with h | h <;> linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ _ e1 => by rw [hwA, hwB, hwA', hwB'] at e1; linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ _ e1 => by rw [hwA, hwB, hwB', hwC'] at e1; linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ _ e1 => by rw [hwB, hwC, hwA', hwB'] at e1; linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ _ e1 => by rw [hwB, hwC, hwB', hwC'] at e1; linarith),
            hne_u _ _ (by rw [huA', huB']; linarith), hne_u _ _ (by rw [huB', huC']; linarith)⟩
  · -- Case 2: turn toward +w (d2 = σ • rotL d1, inside corner)
    have hne_d : d1 ≠ σ • rotL d1 := by
      intro heq
      have := congrArg (inner ℝ d1) heq
      rw [hdd.1, real_inner_smul_right, hdd.2.1, mul_zero] at this
      norm_num at this
    have hco : cornerOff d1 (σ • rotL d1) = rotL d1 + (-σ) • d1 := by
      simp [cornerOff, hne_d, hrot_smul]
    have huC : u (v + len2 • (σ • rotL d1)) = 0 := by
      simp only [u, add_sub_cancel_left, real_inner_smul_right, hdd.2.1, mul_zero]
    have hwC : w (v + len2 • (σ • rotL d1)) = len2 := by
      simp only [w, add_sub_cancel_left, real_inner_smul_right, hdd.2.2.2, mul_one]
      calc σ * (len2 * σ) = σ ^ 2 * len2 := by ring
        _ = len2 := by rw [hσ2, one_mul]
    have huB' : u (v + (σ * ε) • cornerOff d1 (σ • rotL d1)) = -ε := by
      simp only [u, hco, add_sub_cancel_left, smul_add, inner_add_right, real_inner_smul_right,
        hdd.1, hdd.2.1, mul_zero, mul_one, zero_add]
      calc σ * ε * -σ = -(σ ^ 2 * ε) := by ring
        _ = -ε := by rw [hσ2, one_mul]
    have hwB' : w (v + (σ * ε) • cornerOff d1 (σ • rotL d1)) = ε := by
      simp only [w, hco, add_sub_cancel_left, smul_add, inner_add_right, real_inner_smul_right,
        hdd.2.2.1, hdd.2.2.2, mul_zero, mul_one, add_zero]
      calc σ * (σ * ε) = σ ^ 2 * ε := by ring
        _ = ε := by rw [hσ2, one_mul]
    have huC' : u (v + (σ * ε) • rotL (σ • rotL d1) + c_len • (σ • rotL d1)) = -ε := by
      have hsub : v + (σ * ε) • rotL (σ • rotL d1) + c_len • (σ • rotL d1) - v =
          (σ * ε) • ((-σ) • d1) + c_len • (σ • rotL d1) := by rw [hrot_smul]; abel
      simp only [u, hsub, inner_add_right, real_inner_smul_right, hdd.1, hdd.2.1, mul_zero, mul_one, add_zero]
      calc σ * ε * -σ = -(σ ^ 2 * ε) := by ring
        _ = -ε := by rw [hσ2, one_mul]
    have hwC' : w (v + (σ * ε) • rotL (σ • rotL d1) + c_len • (σ • rotL d1)) = c_len := by
      have hsub : v + (σ * ε) • rotL (σ • rotL d1) + c_len • (σ • rotL d1) - v =
          (σ * ε) • ((-σ) • d1) + c_len • (σ • rotL d1) := by rw [hrot_smul]; abel
      simp only [w, hsub, inner_add_right, real_inner_smul_right, hdd.2.2.1, hdd.2.2.2, mul_zero, mul_one, zero_add]
      calc σ * (c_len * σ) = σ ^ 2 * c_len := by ring
        _ = c_len := by rw [hσ2, one_mul]
    refine ⟨hmeet_by _ _ _ (fun t1 t2 _ _ _ _ e0 _ => by
              rw [huA, huB, huC] at e0
              have h10 : (1 - t1) * len1 = 0 := by linarith
              rcases mul_eq_zero.mp h10 with h | h <;> linarith),
            hmeet_by _ _ _ (fun t1 t2 _ _ _ _ e0 _ => by
              rw [huA', huB', huC'] at e0
              have h10 : (1 - t1) * (a_len - ε) = 0 := by linarith
              rcases mul_eq_zero.mp h10 with h | h <;> linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ _ e1 => by rw [hwA, hwB, hwA', hwB'] at e1; linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ h2a _ _ e1 => by
              rw [hwA, hwB, hwB', hwC'] at e1
              have : 0 ≤ t2 * (c_len - ε) := mul_nonneg h2a (by linarith)
              linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ h2a h2b e0 _ => by
              rw [huB, huC, huA', huB'] at e0
              have : 0 ≤ (1 - t2) * (a_len - ε) := mul_nonneg (by linarith) (by linarith)
              linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ e0 _ => by rw [huB, huC, huB', huC'] at e0; linarith),
            hne_u _ _ (by rw [huA', huB']; linarith), hne_w _ _ (by rw [hwB', hwC']; linarith)⟩
  · -- Case 3: turn toward -w (d2 = (-σ) • rotL d1, outside corner)
    have hne_d : d1 ≠ (-σ) • rotL d1 := by
      intro heq
      have := congrArg (inner ℝ d1) heq
      rw [hdd.1, real_inner_smul_right, hdd.2.1, mul_zero] at this
      norm_num at this
    have hco : cornerOff d1 ((-σ) • rotL d1) = rotL d1 + σ • d1 := by
      simp only [cornerOff, hne_d, ↓reduceIte, hrot_smul, neg_neg]
    have huC : u (v + len2 • ((-σ) • rotL d1)) = 0 := by
      simp only [u, add_sub_cancel_left, real_inner_smul_right, hdd.2.1, mul_zero]
    have hwC : w (v + len2 • ((-σ) • rotL d1)) = -len2 := by
      simp only [w, add_sub_cancel_left, real_inner_smul_right, hdd.2.2.2, mul_one]
      calc σ * (len2 * -σ) = -(σ ^ 2 * len2) := by ring
        _ = -len2 := by rw [hσ2, one_mul]
    have huB' : u (v + (σ * ε) • cornerOff d1 ((-σ) • rotL d1)) = ε := by
      simp only [u, hco, add_sub_cancel_left, smul_add, inner_add_right, real_inner_smul_right,
        hdd.1, hdd.2.1, mul_zero, mul_one, zero_add]
      calc σ * ε * σ = σ ^ 2 * ε := by ring
        _ = ε := by rw [hσ2, one_mul]
    have hwB' : w (v + (σ * ε) • cornerOff d1 ((-σ) • rotL d1)) = ε := by
      simp only [w, hco, add_sub_cancel_left, smul_add, inner_add_right, real_inner_smul_right,
        hdd.2.2.1, hdd.2.2.2, mul_zero, mul_one, add_zero]
      calc σ * (σ * ε) = σ ^ 2 * ε := by ring
        _ = ε := by rw [hσ2, one_mul]
    have huC' : u (v + (σ * ε) • rotL ((-σ) • rotL d1) + c_len • ((-σ) • rotL d1)) = ε := by
      have hsub : v + (σ * ε) • rotL ((-σ) • rotL d1) + c_len • ((-σ) • rotL d1) - v =
          (σ * ε) • (σ • d1) + c_len • ((-σ) • rotL d1) := by rw [hrot_smul, neg_neg]; abel
      simp only [u, hsub, inner_add_right, real_inner_smul_right, hdd.1, hdd.2.1, mul_zero, mul_one, add_zero]
      calc σ * ε * σ = σ ^ 2 * ε := by ring
        _ = ε := by rw [hσ2, one_mul]
    have hwC' : w (v + (σ * ε) • rotL ((-σ) • rotL d1) + c_len • ((-σ) • rotL d1)) = -c_len := by
      have hsub : v + (σ * ε) • rotL ((-σ) • rotL d1) + c_len • ((-σ) • rotL d1) - v =
          (σ * ε) • (σ • d1) + c_len • ((-σ) • rotL d1) := by rw [hrot_smul, neg_neg]; abel
      simp only [w, hsub, inner_add_right, real_inner_smul_right, hdd.2.2.1, hdd.2.2.2, mul_zero, mul_one, zero_add]
      calc σ * (c_len * -σ) = -(σ ^ 2 * c_len) := by ring
        _ = -c_len := by rw [hσ2, one_mul]
    refine ⟨hmeet_by _ _ _ (fun t1 t2 _ _ _ _ e0 _ => by
              rw [huA, huB, huC] at e0
              have h10 : (1 - t1) * len1 = 0 := by linarith
              rcases mul_eq_zero.mp h10 with h | h <;> linarith),
            hmeet_by _ _ _ (fun t1 t2 _ _ _ _ e0 _ => by
              rw [huA', huB', huC'] at e0
              have h10 : (1 - t1) * (a_len + ε) = 0 := by linarith
              rcases mul_eq_zero.mp h10 with h | h <;> linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ _ e1 => by rw [hwA, hwB, hwA', hwB'] at e1; linarith),
            hdisj_by _ _ _ _ (fun t1 t2 h1a h1b _ _ e0 _ => by
              rw [huA, huB, huB', huC'] at e0
              have : 0 ≤ (1 - t1) * len1 := mul_nonneg (by linarith) hlen1.le
              linarith),
            hdisj_by _ _ _ _ (fun t1 t2 h1a _ _ _ _ e1 => by
              rw [hwB, hwC, hwA', hwB'] at e1
              have : 0 ≤ t1 * len2 := mul_nonneg h1a hlen2.le
              linarith),
            hdisj_by _ _ _ _ (fun t1 t2 _ _ _ _ e0 _ => by rw [huB, huC, huB', huC'] at e0; linarith),
            hne_u _ _ (by rw [huA', huB']; linarith), hne_w _ _ (by rw [hwB', hwC']; linarith)⟩

/-- Transverse last exit of an axis-aligned grid segment from a closed ball. -/
private lemma sphere_transverse_exit {p q d c : P} {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hd : IsCardinal d) (hq_eq : q = p + h • d)
    (hp_ne : dist p c ≠ r) (hq_out : r < dist q c)
    (hnt : (d 0 ≠ 0 → p 1 ≠ c 1 - r ∧ p 1 ≠ c 1 + r) ∧
           (d 1 ≠ 0 → p 0 ≠ c 0 - r ∧ p 0 ≠ c 0 + r))
    (hmeet : (segment ℝ p q ∩ closedBall c r).Nonempty) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      let x := (1 - s) • p + s • q
      dist x c = r ∧
      (∀ t ∈ Ioc s 1, r < dist ((1 - t) • p + t • q) c) ∧
      0 < inner ℝ d (x - c) := by
  let S : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (1 - t) • p + t • q ∈ closedBall c r}
  have hSne : S.Nonempty := by
    rcases hmeet with ⟨x, hx1, hx2⟩
    rw [segment_eq_image] at hx1
    rcases hx1 with ⟨t, ht, rfl⟩
    exact ⟨t, ht, hx2⟩
  have hScl : IsClosed S :=
    isClosed_Icc.inter (isClosed_closedBall.preimage (by fun_prop))
  have hScmp : IsCompact S := isCompact_Icc.of_isClosed_subset hScl (fun _ ht => ht.1)
  obtain ⟨s, hsS, hs_max⟩ := hScmp.exists_isMaxOn hSne continuousOn_id
  have hs01 : s ∈ Icc (0 : ℝ) 1 := hsS.1
  set x := (1 - s) • p + s • q
  have hx_in : dist x c ≤ r := mem_closedBall.mp hsS.2
  have hs_lt1 : s < 1 := by
    rcases hs01.2.eq_or_lt with rfl | hlt
    · exfalso
      have hxq : x = q := by simp [x]
      rw [hxq] at hx_in; linarith
    · exact hlt
  have hs_pos : 0 < s := by
    rcases hs01.1.eq_or_lt with rfl | hlt
    · exfalso
      have hxp : x = p := by simp [x]
      rw [hxp] at hx_in
      have hp_lt : dist p c < r := lt_of_le_of_ne hx_in hp_ne
      have hcont : Continuous (fun t : ℝ => dist ((1 - t) • p + t • q) c) := by fun_prop
      have h0 : dist ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) c < r := by simpa using hp_lt
      have hev := (hcont.continuousAt.eventually (gt_mem_nhds h0))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let t1 := min (δ / 2) (1 / 2)
      have ht1_pos : 0 < t1 := lt_min (by positivity) (by positivity)
      have ht1_mem : t1 ∈ S := by
        refine ⟨⟨ht1_pos.le, le_trans (min_le_right _ _) (by norm_num)⟩, mem_closedBall.mpr (le_of_lt (hδ ?_))⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos ht1_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have : t1 ≤ 0 := hs_max ht1_mem
      linarith
    · exact hlt
  have hout : ∀ t ∈ Ioc s 1, r < dist ((1 - t) • p + t • q) c := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨le_trans hs01.1 ht.1.le, ht.2⟩, mem_closedBall.mpr hle⟩
    have : t ≤ s := hs_max htS
    linarith [ht.1]
  have hx_eq : dist x c = r := by
    rcases hx_in.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      have hcont : Continuous (fun t : ℝ => dist ((1 - t) • p + t • q) c) := by fun_prop
      have hev := hcont.continuousAt (x := s) |>.eventually (gt_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let t1 := min (s + δ / 2) 1
      have ht1_gt : s < t1 := lt_min (by linarith) hs_lt1
      have ht1_le : t1 ≤ 1 := min_le_right _ _
      have hdist_lt : dist ((1 - t1) • p + t1 • q) c < r := by
        apply hδ
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : t1 ≤ s + δ / 2 := min_le_left _ _
        linarith
      linarith [hout t1 ⟨ht1_gt, ht1_le⟩]
  -- Compute ‖(1-t)p + t q - c‖^2 = r^2 + 2(t-s)h ⟨d, x-c⟩ + (t-s)^2 h^2
  have hstep_vec : ∀ t : ℝ, (1 - t) • p + t • q - c = (x - c) + ((t - s) * h) • d := by
    intro t
    have hqp : q - p = h • d := by rw [hq_eq]; abel
    have h1 : (1 - t) • p + t • q - x = (t - s) • (q - p) := by dsimp only [x]; module
    calc (1 - t) • p + t • q - c = (x - c) + ((1 - t) • p + t • q - x) := by abel
      _ = (x - c) + (t - s) • (h • d) := by rw [h1, hqp]
      _ = (x - c) + ((t - s) * h) • d := by rw [smul_smul]
  have hnorm_d : ‖d‖ ^ 2 = 1 := by
    rcases hd with rfl | rfl | rfl | rfl <;> (rw [norm_sq_eq_coords]; simp [mkPt])
  have hquad : ∀ t : ℝ, dist ((1 - t) • p + t • q) c ^ 2 =
      r ^ 2 + 2 * ((t - s) * h) * inner ℝ d (x - c) + ((t - s) * h) ^ 2 := by
    intro t
    rw [dist_eq_norm, hstep_vec t, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hnorm_d, mul_one, real_inner_smul_right, real_inner_comm (x - c) d]
    have hxr : ‖x - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx_eq]
    rw [hxr]; ring
  have hge0 : 0 ≤ inner ℝ d (x - c) := by
    by_contra hneg
    push Not at hneg
    set t1 : ℝ := min 1 (s + (-inner ℝ d (x - c)) / h)
    have ht1_gt : s < t1 := lt_min hs_lt1 (by
      have : 0 < (-inner ℝ d (x - c)) / h := div_pos (by linarith) hh
      linarith)
    have ht1_le : t1 ≤ 1 := min_le_left _ _
    have hgt := hout t1 ⟨ht1_gt, ht1_le⟩
    have hsq_gt : r ^ 2 < dist ((1 - t1) • p + t1 • q) c ^ 2 := by nlinarith
    rw [hquad t1] at hsq_gt
    have hdt_pos : 0 < (t1 - s) * h := mul_pos (by linarith) hh
    have hdt_le : (t1 - s) * h ≤ -inner ℝ d (x - c) := by
      have : t1 ≤ s + (-inner ℝ d (x - c)) / h := min_le_right _ _
      have : t1 - s ≤ (-inner ℝ d (x - c)) / h := by linarith
      exact (le_div_iff₀ hh).mp this
    nlinarith
  have hne0 : inner ℝ d (x - c) ≠ 0 := by
    intro h0
    have hxq : x = p + (s * h) • d := by
      have hqp : q - p = h • d := by rw [hq_eq]; abel
      have : x - p = s • (q - p) := by dsimp only [x]; module
      calc x = p + (x - p) := by abel
        _ = p + s • (h • d) := by rw [this, hqp]
        _ = p + (s * h) • d := by rw [smul_smul]
    have hxsq : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq_coords, hx_eq]
    rcases hd with rfl | rfl | rfl | rfl
    · have h0' : x 0 - c 0 = 0 := by simpa [inner_eq_coords, mkPt] using h0
      have hx1 : x 1 = p 1 := by rw [hxq]; simp [mkPt]
      rw [h0', zero_pow (by norm_num), zero_add, hx1] at hxsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hpos | hneg
      · exact (hnt.1 (by simp [mkPt])).2 (by linarith)
      · exact (hnt.1 (by simp [mkPt])).1 (by linarith)
    · have h0' : x 0 - c 0 = 0 := by
        have : -(x 0 - c 0) = 0 := by simpa [inner_eq_coords, mkPt] using h0
        linarith
      have hx1 : x 1 = p 1 := by rw [hxq]; simp [mkPt]
      rw [h0', zero_pow (by norm_num), zero_add, hx1] at hxsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hpos | hneg
      · exact (hnt.1 (by simp [mkPt])).2 (by linarith)
      · exact (hnt.1 (by simp [mkPt])).1 (by linarith)
    · have h0' : x 1 - c 1 = 0 := by simpa [inner_eq_coords, mkPt] using h0
      have hx0 : x 0 = p 0 := by rw [hxq]; simp [mkPt]
      rw [h0', zero_pow (by norm_num), add_zero, hx0] at hxsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hpos | hneg
      · exact (hnt.2 (by simp [mkPt])).2 (by linarith)
      · exact (hnt.2 (by simp [mkPt])).1 (by linarith)
    · have h0' : x 1 - c 1 = 0 := by
        have : -(x 1 - c 1) = 0 := by simpa [inner_eq_coords, mkPt] using h0
        linarith
      have hx0 : x 0 = p 0 := by rw [hxq]; simp [mkPt]
      rw [h0', zero_pow (by norm_num), add_zero, hx0] at hxsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hpos | hneg
      · exact (hnt.2 (by simp [mkPt])).2 (by linarith)
      · exact (hnt.2 (by simp [mkPt])).1 (by linarith)
  exact ⟨s, ⟨hs_pos, hs_lt1⟩, hx_eq, hout, lt_of_le_of_ne hge0 hne0.symm⟩

/-- Exact closed-form parallel-line intersection with a sphere near a transverse exit point `x`. -/
private lemma sphere_offset_point {x v c d : P} {r σ ε : ℝ}
    (hr : 0 < r) (hd : IsCardinal d) (hσ : σ = 1 ∨ σ = -1)
    (hx : dist x c = r) (hv : dist v c = r) (hxv : x ≠ v)
    (hc0 : 0 < inner ℝ d (x - c)) (hε : 0 < ε)
    (hε1 : ε < inner ℝ d (x - c) ^ 2 / (8 * r + 1))
    (hε2 : ε < inner ℝ d (x - c) ^ 2 * ‖x - v‖ ^ 2 / (36 * (r + 1) ^ 3)) :
    let c0 := inner ℝ d (x - c)
    let b0 := inner ℝ (rotL d) (x - c)
    let t0 := Real.sqrt (r ^ 2 - (b0 + σ * ε) ^ 2) - c0
    let x' := x + (σ * ε) • rotL d + t0 • d
    dist x' c = r ∧ x' ≠ x ∧
    |t0| ≤ 4 * r * ε / c0 ∧
    (∀ lam : ℝ, 0 < lam → r < dist (x' + lam • d) c) ∧
    0 < σ * det2 (x - v) (x' - v) := by
  set c0 := inner ℝ d (x - c)
  set b0 := inner ℝ (rotL d) (x - c)
  have hbasis := cardinal_ortho_basis hd (x - c)
  have hcb_sq : c0 ^ 2 + b0 ^ 2 = r ^ 2 := by
    have : ‖x - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx]
    linarith [hbasis.2]
  have hb0_abs : |b0| ≤ r := by
    have : b0 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg c0]
    rw [abs_le]; constructor <;> nlinarith
  have hc0_le : c0 ≤ r := by
    have : c0 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b0]
    nlinarith
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε_lt_c0 : ε < c0 / 4 := by
    have h1 : ε * (8 * r + 1) < c0 ^ 2 := (lt_div_iff₀ (by positivity)).mp hε1
    nlinarith
  have hrad_pos : c0 ^ 2 / 2 < r ^ 2 - (b0 + σ * ε) ^ 2 := by
    have h1 : ε * (8 * r + 1) < c0 ^ 2 := (lt_div_iff₀ (by positivity)).mp hε1
    have h2 : (b0 + σ * ε) ^ 2 = b0 ^ 2 + 2 * σ * ε * b0 + ε ^ 2 := by
      calc (b0 + σ * ε) ^ 2 = b0 ^ 2 + 2 * σ * ε * b0 + σ ^ 2 * ε ^ 2 := by ring
        _ = b0 ^ 2 + 2 * σ * ε * b0 + ε ^ 2 := by rw [hσ2, one_mul]
    have h3 : |2 * σ * ε * b0| ≤ 2 * r * ε := by
      have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs,
        abs_of_pos hε, mul_one]
      nlinarith
    have h4 : 2 * σ * ε * b0 ≤ 2 * r * ε := le_trans (le_abs_self _) h3
    have h5 : ε ^ 2 ≤ c0 ^ 2 / 16 := by nlinarith
    nlinarith
  have hrad_nn : 0 ≤ r ^ 2 - (b0 + σ * ε) ^ 2 := by linarith [sq_nonneg c0]
  set rad := Real.sqrt (r ^ 2 - (b0 + σ * ε) ^ 2)
  have hrad_sq : rad ^ 2 = r ^ 2 - (b0 + σ * ε) ^ 2 := Real.sq_sqrt hrad_nn
  have hrad_gt : c0 / 2 < rad := by
    have hsq : (c0 / 2) ^ 2 < rad ^ 2 := by
      have : (c0 / 2) ^ 2 = c0 ^ 2 / 4 := by ring
      linarith [sq_nonneg c0]
    exact (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
  set t0 := rad - c0
  set x' := x + (σ * ε) • rotL d + t0 • d
  have hcoord : ∀ lam : ℝ,
      inner ℝ d ((x' + lam • d) - c) = rad + lam ∧
      inner ℝ (rotL d) ((x' + lam • d) - c) = b0 + σ * ε := by
    intro lam
    have hsub : (x' + lam • d) - c = (x - c) + (σ * ε) • rotL d + (t0 + lam) • d := by
      dsimp only [x']; module
    rw [hsub]
    rcases hd with rfl | rfl | rfl | rfl <;>
    · constructor <;> (simp [c0, b0, t0, inner_eq_coords, rotL, mkPt]; try ring)
  have hx'_dist : dist x' c = r := by
    have h0 := hcoord 0
    simp only [zero_smul, add_zero] at h0
    have hnorm := (cardinal_ortho_basis hd (x' - c)).2
    rw [h0.1, h0.2, hrad_sq, ← dist_eq_norm] at hnorm
    have hsq : dist x' c ^ 2 = r ^ 2 := by linarith
    exact (sq_eq_sq₀ dist_nonneg hr.le).mp hsq
  have hx'_ne : x' ≠ x := by
    intro heq
    have h0 := (hcoord 0).2
    simp only [zero_smul, add_zero, heq] at h0
    have : σ * ε = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · rcases hσ with rfl | rfl <;> norm_num at h1
    · linarith
  have ht0_eq : t0 * (rad + c0) = -(2 * σ * ε * b0 + ε ^ 2) := by
    calc t0 * (rad + c0) = rad ^ 2 - c0 ^ 2 := by dsimp only [t0]; ring
      _ = r ^ 2 - (b0 + σ * ε) ^ 2 - c0 ^ 2 := by rw [hrad_sq]
      _ = -(2 * σ * ε * b0 + σ ^ 2 * ε ^ 2) := by linarith [hcb_sq]
      _ = -(2 * σ * ε * b0 + ε ^ 2) := by rw [hσ2, one_mul]
  have ht0_abs : |t0| ≤ 4 * r * ε / c0 := by
    have hden : c0 < rad + c0 := by linarith
    have hnum : |2 * σ * ε * b0 + ε ^ 2| ≤ 4 * r * ε := by
      have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      have h1 : |2 * σ * ε * b0| ≤ 2 * r * ε := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs,
          abs_of_pos hε, mul_one]
        have hm := mul_le_mul_of_nonneg_left hb0_abs (by positivity : 0 ≤ 2 * ε)
        linarith
      have h2 : ε ^ 2 ≤ 2 * r * ε := by
        have hle : ε ≤ 2 * r := by linarith
        have hm := mul_le_mul_of_nonneg_right hle hε.le
        linarith [sq ε]
      calc |2 * σ * ε * b0 + ε ^ 2| ≤ |2 * σ * ε * b0| + |ε ^ 2| := abs_add_le _ _
        _ = |2 * σ * ε * b0| + ε ^ 2 := by rw [abs_of_nonneg (sq_nonneg ε)]
        _ ≤ 4 * r * ε := by linarith
    have hmul : |t0| * (rad + c0) ≤ 4 * r * ε := by
      have := congrArg abs ht0_eq
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < rad + c0)] at this
      linarith
    rw [le_div_iff₀ hc0]
    have hm := mul_le_mul_of_nonneg_left hden.le (abs_nonneg t0)
    linarith
  have hray : ∀ lam : ℝ, 0 < lam → r < dist (x' + lam • d) c := by
    intro lam hlam
    have h0 := hcoord lam
    have hnorm := (cardinal_ortho_basis hd ((x' + lam • d) - c)).2
    rw [h0.1, h0.2, ← dist_eq_norm] at hnorm
    have hpos1 : 0 < 2 * rad * lam := mul_pos (mul_pos two_pos (by linarith : 0 < rad)) hlam
    have hpos2 : 0 < lam ^ 2 := by positivity
    have hsq_gt : r ^ 2 < dist (x' + lam • d) c ^ 2 := by
      have : (rad + lam) ^ 2 = rad ^ 2 + 2 * rad * lam + lam ^ 2 := by ring
      linarith
    exact (sq_lt_sq₀ hr.le dist_nonneg).mp hsq_gt
  have hdet_pos : 0 < σ * det2 (x - v) (x' - v) := by
    have hx'v : x' - v = (x - v) + ((σ * ε) • rotL d + t0 • d) := by dsimp only [x']; abel
    have hdet1 : det2 (x - v) (x' - v) =
        (σ * ε) * det2 (x - v) (rotL d) + t0 * det2 (x - v) d := by
      rw [hx'v, det2_add_right, det2_self, zero_add, det2_add_right, det2_smul_right, det2_smul_right]
    have hdet_id : c0 * det2 (x - v) (rotL d) - b0 * det2 (x - v) d = inner ℝ (x - v) (x - c) := by
      rcases hd with rfl | rfl | rfl | rfl <;>
      · simp [c0, b0, det2, inner_eq_coords, rotL, mkPt]; ring
    have hxv_inner : inner ℝ (x - v) (x - c) = ‖x - v‖ ^ 2 / 2 := by
      have h1 : ‖x - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx]
      have h2 : ‖v - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hv]
      have hsub : v - c = (x - c) - (x - v) := by abel
      rw [hsub, norm_sub_sq_real, h1] at h2
      linarith [real_inner_comm (x - c) (x - v)]
    have hct0 : c0 * t0 = -(σ * ε * b0) - (t0 ^ 2 + ε ^ 2) / 2 := by
      have hsum_sq : (c0 + t0) ^ 2 + (b0 + σ * ε) ^ 2 = r ^ 2 := by
        have : c0 + t0 = rad := by dsimp only [t0]; ring
        rw [this, hrad_sq]; ring
      linear_combination (hsum_sq - hcb_sq) / 2 - (ε ^ 2 / 2) * hσ2
    have hmain : c0 * (σ * det2 (x - v) (x' - v)) =
        ε * (‖x - v‖ ^ 2 / 2) - σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d := by
      rw [hdet1]
      calc c0 * (σ * (σ * ε * det2 (x - v) (rotL d) + t0 * det2 (x - v) d))
          = σ ^ 2 * ε * (c0 * det2 (x - v) (rotL d)) + σ * (c0 * t0) * det2 (x - v) d := by ring
        _ = ε * (c0 * det2 (x - v) (rotL d)) +
              σ * (-(σ * ε * b0) - (t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d := by rw [hσ2, one_mul, hct0]
        _ = ε * (c0 * det2 (x - v) (rotL d) - σ ^ 2 * b0 * det2 (x - v) d) -
              σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d := by ring
        _ = ε * (c0 * det2 (x - v) (rotL d) - b0 * det2 (x - v) d) -
              σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d := by rw [hσ2, one_mul]
        _ = ε * (‖x - v‖ ^ 2 / 2) - σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d := by
            rw [hdet_id, hxv_inner]
    have hdet_bnd : |det2 (x - v) d| ≤ 2 * r := by
      have hxv_le : ‖x - v‖ ≤ 2 * r := by
        rw [← dist_eq_norm]
        have := dist_triangle x c v
        rw [dist_comm c v] at this
        linarith
      have hcoord_le : ∀ i : Fin 2, |(x - v) i| ≤ 2 * r := by
        intro i
        have hsq : |(x - v) i| ^ 2 ≤ ‖x - v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq (x - v), Fin.sum_univ_two]
          fin_cases i <;> simp only [Real.norm_eq_abs]
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        have h1 : |(x - v) i| ≤ ‖x - v‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
        linarith
      rcases hd with rfl | rfl | rfl | rfl <;>
        (simp only [det2, mkPt_zero, mkPt_one, mul_one, mul_zero, mul_neg, sub_zero, zero_sub,
          abs_neg]; exact hcoord_le _)
    have ht0_sq : t0 ^ 2 ≤ 16 * r ^ 2 * ε ^ 2 / c0 ^ 2 := by
      have h1 : |t0| ^ 2 ≤ (4 * r * ε / c0) ^ 2 := (sq_le_sq₀ (abs_nonneg t0) (by positivity)).mpr ht0_abs
      rw [sq_abs] at h1
      linarith [show (4 * r * ε / c0) ^ 2 = 16 * r ^ 2 * ε ^ 2 / c0 ^ 2 by ring]
    have herr_bnd : |σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d| ≤
        (16 * r ^ 2 / c0 ^ 2 + 1) * r * ε ^ 2 := by
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg (by positivity : 0 ≤ (t0 ^ 2 + ε ^ 2) / 2)]
      have hsum : t0 ^ 2 + ε ^ 2 ≤ (16 * r ^ 2 / c0 ^ 2 + 1) * ε ^ 2 := by
        have : 16 * r ^ 2 * ε ^ 2 / c0 ^ 2 = (16 * r ^ 2 / c0 ^ 2) * ε ^ 2 := by ring
        linarith
      have hm1 := mul_le_mul_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hm2 := mul_le_mul_of_nonneg_left hdet_bnd (by positivity : 0 ≤ (t0 ^ 2 + ε ^ 2) / 2)
      have hm3 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 2 * r)
      linarith
    have hxv_pos : 0 < ‖x - v‖ ^ 2 := by
      have : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv)
      positivity
    have hε2' : ε * (36 * (r + 1) ^ 3) < c0 ^ 2 * ‖x - v‖ ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp hε2
    have hcoeff : (16 * r ^ 2 + c0 ^ 2) * r * ε < c0 ^ 2 * (‖x - v‖ ^ 2 / 2) := by
      have hc02 : c0 ^ 2 ≤ r ^ 2 := by exact (sq_le_sq₀ hc0.le hr.le).mpr hc0_le
      have h1 : 16 * r ^ 2 + c0 ^ 2 ≤ 17 * (r + 1) ^ 2 := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by exact (sq_le_sq₀ hr.le (by linarith)).mpr (by linarith)
        linarith
      have h2 : (16 * r ^ 2 + c0 ^ 2) * r ≤ 17 * (r + 1) ^ 3 := by
        have hm1 := mul_le_mul_of_nonneg_right h1 hr.le
        have hm2 := mul_le_mul_of_nonneg_left (show r ≤ r + 1 by linarith) (by positivity : 0 ≤ 17 * (r + 1) ^ 2)
        have h3 : 17 * (r + 1) ^ 2 * (r + 1) = 17 * (r + 1) ^ 3 := by ring
        linarith
      have hm3 := mul_le_mul_of_nonneg_right h2 hε.le
      have h4 : 17 * (r + 1) ^ 3 * ε ≤ ε * (36 * (r + 1) ^ 3) / 2 := by
        have hpos : 0 ≤ (r + 1) ^ 3 * ε := by positivity
        linarith [show ε * (36 * (r + 1) ^ 3) / 2 - 17 * (r + 1) ^ 3 * ε = (r + 1) ^ 3 * ε by ring]
      linarith
    have hfrac : (16 * r ^ 2 / c0 ^ 2 + 1) * r * ε < ‖x - v‖ ^ 2 / 2 := by
      have hrew : (16 * r ^ 2 / c0 ^ 2 + 1) * r * ε = (16 * r ^ 2 + c0 ^ 2) * r * ε / c0 ^ 2 := by
        field_simp [hc0.ne']
      rw [hrew, div_lt_iff₀ (by positivity)]
      linarith
    have herr_lt : σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d < ε * (‖x - v‖ ^ 2 / 2) := by
      have h1 : σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d ≤
          |σ * ((t0 ^ 2 + ε ^ 2) / 2) * det2 (x - v) d| := le_abs_self _
      have hm := mul_lt_mul_of_pos_right hfrac hε
      have heq : (16 * r ^ 2 / c0 ^ 2 + 1) * r * ε * ε = (16 * r ^ 2 / c0 ^ 2 + 1) * r * ε ^ 2 := by ring
      linarith
    have hmul_pos : 0 < c0 * (σ * det2 (x - v) (x' - v)) := by linarith [hmain]
    exact pos_of_mul_pos_right hmul_pos hc0.le
  exact ⟨hx'_dist, hx'_ne, ht0_abs, hray, hdet_pos⟩

private lemma cardinal_norm {d : P} (hd : IsCardinal d) : ‖d‖ = 1 := by
  have hsq : ‖d‖ ^ 2 = 1 ^ 2 := by
    rcases hd with rfl | rfl | rfl | rfl <;> (rw [norm_sq_eq_coords]; simp [mkPt])
  exact (sq_eq_sq₀ (norm_nonneg d) zero_le_one).mp hsq

private lemma cardinal_rotL {d : P} (hd : IsCardinal d) : IsCardinal (rotL d) := by
  rcases hd with rfl | rfl | rfl | rfl
  · right; right; left; apply ext_coords <;> simp [rotL, mkPt]
  · right; right; right; apply ext_coords <;> simp [rotL, mkPt]
  · right; left; apply ext_coords <;> simp [rotL, mkPt]
  · left; apply ext_coords <;> simp [rotL, mkPt]

private lemma rotL_neg (v : P) : rotL (-v) = -rotL v := by
  apply ext_coords <;> simp [rotL, mkPt]

private lemma cornerOff_norm_le {d1 d2 : P} (hd1 : IsCardinal d1) (hd2 : IsCardinal d2) :
    ‖cornerOff d1 d2‖ ≤ 2 := by
  unfold cornerOff
  split_ifs
  · rw [cardinal_norm (cardinal_rotL hd2)]; norm_num
  · calc ‖rotL d1 + rotL d2‖ ≤ ‖rotL d1‖ + ‖rotL d2‖ := norm_add_le _ _
      _ = 1 + 1 := by rw [cardinal_norm (cardinal_rotL hd1), cardinal_norm (cardinal_rotL hd2)]
      _ = 2 := by norm_num

private lemma cornerOff_as_d1 {d1 d2 : P} {σ : ℝ}
    (hd1 : IsCardinal d1) (hd2 : IsCardinal d2) (hnback : d1 + d2 ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    ∃ s : ℝ, (s = 0 ∨ s = 1 ∨ s = -1) ∧
      σ • cornerOff d1 d2 = σ • rotL d1 + s • d1 := by
  by_cases heq : d1 = d2
  · subst heq
    exact ⟨0, Or.inl rfl, by simp [cornerOff]⟩
  · have hrot : rotL d2 = d1 ∨ rotL d2 = -d1 := by
      rcases hd1 with rfl | rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl heq
      all_goals try (exfalso; apply hnback; apply ext_coords <;>
        (simp only [PiLp.add_apply, PiLp.zero_apply, mkPt_zero, mkPt_one]; norm_num); done)
      all_goals first
        | (left; apply ext_coords <;> simp [rotL, mkPt]; done)
        | (right; apply ext_coords <;> simp [rotL, mkPt])
    rcases hrot with h | h
    · refine ⟨σ, by rcases hσ with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl), ?_⟩
      simp [cornerOff, heq, h, smul_add]
    · refine ⟨-σ, by rcases hσ with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl (by norm_num)), ?_⟩
      simp [cornerOff, heq, h, smul_add, smul_neg, neg_smul]

private lemma cornerOff_as_d2 {d1 d2 : P} {σ : ℝ}
    (hd1 : IsCardinal d1) (hd2 : IsCardinal d2) (hnback : d1 + d2 ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    ∃ s : ℝ, (s = 0 ∨ s = 1 ∨ s = -1) ∧
      σ • cornerOff d1 d2 = σ • rotL d2 + s • d2 := by
  by_cases heq : d1 = d2
  · subst heq
    exact ⟨0, Or.inl rfl, by simp [cornerOff]⟩
  · have hrot : rotL d1 = d2 ∨ rotL d1 = -d2 := by
      rcases hd1 with rfl | rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl heq
      all_goals try (exfalso; apply hnback; apply ext_coords <;>
        (simp only [PiLp.add_apply, PiLp.zero_apply, mkPt_zero, mkPt_one]; norm_num); done)
      all_goals first
        | (left; apply ext_coords <;> simp [rotL, mkPt]; done)
        | (right; apply ext_coords <;> simp [rotL, mkPt])
    rcases hrot with h | h
    · refine ⟨σ, by rcases hσ with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl), ?_⟩
      simp [cornerOff, heq, h, smul_add, add_comm]
    · refine ⟨-σ, by rcases hσ with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl (by norm_num)), ?_⟩
      simp [cornerOff, heq, h, smul_add, smul_neg, neg_smul, add_comm]

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1


/-! ### Section 2D: Parallel disjoint paths between two spheres inside an open tube -/

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

open Set Metric
open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

private def gridPt (α β h : ℝ) (g : ℤ × ℤ) : P :=
  mkPt (α + (g.1 : ℝ) * h) (β + (g.2 : ℝ) * h)

private lemma gridPt_inj {α β h : ℝ} (hh : 0 < h) : Function.Injective (gridPt α β h) := by
  intro g1 g2 heq
  have h0 := congrArg (fun p : P => p 0) heq
  have h1 := congrArg (fun p : P => p 1) heq
  simp only [gridPt, mkPt_zero, mkPt_one] at h0 h1
  have hg1 : (g1.1 : ℝ) = (g2.1 : ℝ) := mul_right_cancel₀ hh.ne' (by linarith)
  have hg2 : (g1.2 : ℝ) = (g2.2 : ℝ) := mul_right_cancel₀ hh.ne' (by linarith)
  exact Prod.ext (by exact_mod_cast hg1) (by exact_mod_cast hg2)

private lemma grid_seg_diam {α β h : ℝ} (hh : 0 < h) {a b : ℤ × ℤ} (hab : GridAdj a b)
    {p q : P} (hp : p ∈ segment ℝ (gridPt α β h a) (gridPt α β h b))
    (hq : q ∈ segment ℝ (gridPt α β h a) (gridPt α β h b)) :
    dist p q ≤ h := by
  have hlen : dist (gridPt α β h a) (gridPt α β h b) = h := by
    have hsq : dist (gridPt α β h a) (gridPt α β h b) ^ 2 = h ^ 2 := by
      rw [dist_sq_eq_coords]
      simp only [gridPt, mkPt_zero, mkPt_one]
      unfold GridAdj at hab
      have hcases : (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨ (b.1 = a.1 + 1 ∧ a.2 = b.2) ∨
          (a.1 = b.1 ∧ a.2 = b.2 + 1) ∨ (a.1 = b.1 ∧ b.2 = a.2 + 1) := by omega
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hx' : (a.1 : ℝ) = (b.1 : ℝ) + 1 := by exact_mod_cast hx
        rw [hx', hy]; ring
      · have hx' : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast hx
        rw [hx', hy]; ring
      · have hy' : (a.2 : ℝ) = (b.2 : ℝ) + 1 := by exact_mod_cast hy
        rw [hy', hx]; ring
      · have hy' : (b.2 : ℝ) = (a.2 : ℝ) + 1 := by exact_mod_cast hy
        rw [hy', hx]; ring
    exact (sq_eq_sq₀ dist_nonneg hh.le).mp hsq
  rw [segment_eq_image] at hp hq
  rcases hp with ⟨s, hs, rfl⟩
  rcases hq with ⟨t, ht, rfl⟩
  dsimp only
  rw [dist_eq_norm]
  have hsub : ((1 - s) • gridPt α β h a + s • gridPt α β h b) -
      ((1 - t) • gridPt α β h a + t • gridPt α β h b) =
      (s - t) • (gridPt α β h b - gridPt α β h a) := by
    apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  rw [hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm, hlen]
  have habs : |s - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have := mul_le_mul_of_nonneg_right habs hh.le
  linarith

private lemma isCompact_seg (a b : P) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- Trim a grid chain from `ball z r` to `ball w r` at the last edge hitting `closedBall z r`
and the first subsequent edge hitting `closedBall w r`, also providing a positive ball margin
for all strictly intermediate edges. -/
private lemma grid_trim_indices {z w : P} {r h α β : ℝ} (hh : 0 < h) (hhr : 10 * h < r)
    (hzw : 3 * r < dist z w) {L : List (ℤ × ℤ)} (hL2 : 2 ≤ L.length) (hLch : L.IsChain GridAdj)
    (hL0 : ∀ h0 : 0 < L.length, gridPt α β h L[0] ∈ ball z r)
    (hLlast : ∀ hl : L.length - 1 < L.length, gridPt α β h L[L.length - 1] ∈ ball w r) :
    ∃ (k0 k1 : ℕ) (hk0 : k0 + 1 < L.length) (hk1 : k1 + 1 < L.length) (δ_ball : ℝ),
      k0 < k1 ∧ 0 < δ_ball ∧
      (segment ℝ (gridPt α β h L[k0]) (gridPt α β h L[k0 + 1]) ∩ closedBall z r).Nonempty ∧
      (segment ℝ (gridPt α β h L[k1]) (gridPt α β h L[k1 + 1]) ∩ closedBall w r).Nonempty ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), k0 < i →
        Disjoint (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1])) (closedBall z r)) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), k0 ≤ i → i < k1 →
        Disjoint (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1])) (closedBall w r)) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), k0 < i → i < k1 →
        ∀ p ∈ segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1]),
          r + δ_ball ≤ dist p z ∧ r + δ_ball ≤ dist p w) := by
  classical
  have hnot_both : ∀ (i : ℕ) (hi : i + 1 < L.length),
      ¬ ((segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1]) ∩ closedBall z r).Nonempty ∧
         (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1]) ∩ closedBall w r).Nonempty) := by
    rintro i hi ⟨⟨p, hp1, hp2⟩, ⟨q, hq1, hq2⟩⟩
    have hadj := (List.isChain_iff_getElem.mp hLch) i hi
    have h1 : dist p z ≤ r := mem_closedBall.mp hp2
    have h2 : dist q w ≤ r := mem_closedBall.mp hq2
    have h3 : dist p q ≤ h := grid_seg_diam hh hadj hp1 hq1
    have htri1 := dist_triangle z p w
    have htri2 := dist_triangle p q w
    rw [dist_comm z p] at htri1
    linarith
  have hk0_ex : ∃ k0 : ℕ, ∃ hk0 : k0 + 1 < L.length,
      (segment ℝ (gridPt α β h L[k0]) (gridPt α β h L[k0 + 1]) ∩ closedBall z r).Nonempty ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), k0 < i →
        Disjoint (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1])) (closedBall z r)) := by
    let S0 : Finset ℕ := (Finset.range (L.length - 1)).filter
      (fun i => ∃ hi : i + 1 < L.length,
        (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1]) ∩ closedBall z r).Nonempty)
    have h0_mem : 0 ∈ S0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, gridPt α β h L[0], left_mem_segment ℝ _ _,
        ball_subset_closedBall (hL0 (by omega))⟩
    let k0 := S0.max' ⟨0, h0_mem⟩
    have hk0_mem := Finset.max'_mem S0 ⟨0, h0_mem⟩
    have hk0_lt : k0 + 1 < L.length := by
      have := (Finset.mem_filter.mp hk0_mem).1; rw [Finset.mem_range] at this; omega
    refine ⟨k0, hk0_lt, (Finset.mem_filter.mp hk0_mem).2.2, fun i hi hgt => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hiS0 : i ∈ S0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hi, p, hp⟩
    have hle : i ≤ k0 := Finset.le_max' S0 i hiS0
    omega
  obtain ⟨k0, hk0, hk0_meet, hk0_after⟩ := hk0_ex
  have hk0_last_ne : k0 ≠ L.length - 2 := by
    intro heq
    have hlast_meet : (segment ℝ (gridPt α β h L[L.length - 2])
        (gridPt α β h L[L.length - 2 + 1]) ∩ closedBall w r).Nonempty := by
      have hidx : L.length - 2 + 1 = L.length - 1 := by omega
      refine ⟨gridPt α β h L[L.length - 1], ?_, ball_subset_closedBall (hLlast (by omega))⟩
      simpa only [hidx] using right_mem_segment ℝ (gridPt α β h L[L.length - 2])
        (gridPt α β h L[L.length - 1])
    have hk0_m' : (segment ℝ (gridPt α β h L[L.length - 2])
        (gridPt α β h L[L.length - 2 + 1]) ∩ closedBall z r).Nonempty := by
      subst heq; exact hk0_meet
    exact hnot_both (L.length - 2) (by omega) ⟨hk0_m', hlast_meet⟩
  have hk1_ex : ∃ k1 : ℕ, k0 < k1 ∧ ∃ hk1 : k1 + 1 < L.length,
      (segment ℝ (gridPt α β h L[k1]) (gridPt α β h L[k1 + 1]) ∩ closedBall w r).Nonempty ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), k0 ≤ i → i < k1 →
        Disjoint (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1])) (closedBall w r)) := by
    let S1 : Finset ℕ := (Finset.Ico (k0 + 1) (L.length - 1)).filter
      (fun i => ∃ hi : i + 1 < L.length,
        (segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1]) ∩ closedBall w r).Nonempty)
    have hlast_mem : L.length - 2 ∈ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_Ico]
      have hidx : L.length - 2 + 1 = L.length - 1 := by omega
      refine ⟨⟨by omega, by omega⟩, by omega, gridPt α β h L[L.length - 1], ?_,
        ball_subset_closedBall (hLlast (by omega))⟩
      simpa only [hidx] using right_mem_segment ℝ (gridPt α β h L[L.length - 2])
        (gridPt α β h L[L.length - 1])
    let k1 := S1.min' ⟨L.length - 2, hlast_mem⟩
    have hk1_mem := Finset.min'_mem S1 ⟨L.length - 2, hlast_mem⟩
    have hk1_ico := (Finset.mem_filter.mp hk1_mem).1
    rw [Finset.mem_Ico] at hk1_ico
    refine ⟨k1, by omega, by omega, (Finset.mem_filter.mp hk1_mem).2.2, fun i hi hge hlt => ?_⟩
    rcases hge.eq_or_lt with rfl | hgt
    · rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro p hp
      exact hnot_both k0 hk0 ⟨hk0_meet, p, hp⟩
    · rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro p hp
      have hiS1 : i ∈ S1 := by
        simp only [S1, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hi, p, hp⟩
      have hle : k1 ≤ i := Finset.min'_le S1 i hiS1
      omega
  obtain ⟨k1, hk0_lt_k1, hk1, hk1_meet, hk1_before⟩ := hk1_ex
  let mids : Finset (Fin (L.length - 1)) :=
    Finset.univ.filter (fun i : Fin (L.length - 1) => k0 < i.1 ∧ i.1 < k1)
  let Kmid : Set P :=
    ⋃ i ∈ mids, segment ℝ (gridPt α β h L[i.1]) (gridPt α β h L[i.1 + 1])
  have hKmid_cmp : IsCompact Kmid := mids.isCompact_biUnion (fun _ _ => isCompact_seg _ _)
  have hKmid_out : ∀ p ∈ Kmid, r < dist p z ∧ r < dist p w := by
    intro p hp
    simp only [Kmid, mem_iUnion] at hp
    rcases hp with ⟨i, hi, hpi⟩
    have hib := (Finset.mem_filter.mp hi).2
    have hpz : p ∉ closedBall z r := Set.disjoint_left.mp (hk0_after i.1 (by omega) hib.1) hpi
    have hpw : p ∉ closedBall w r := Set.disjoint_left.mp (hk1_before i.1 (by omega) (by omega) hib.2) hpi
    rw [mem_closedBall, not_le] at hpz hpw
    exact ⟨hpz, hpw⟩
  have hδ_ex : ∃ δ_ball > 0, ∀ (i : ℕ) (hi : i + 1 < L.length), k0 < i → i < k1 →
      ∀ p ∈ segment ℝ (gridPt α β h L[i]) (gridPt α β h L[i + 1]),
        r + δ_ball ≤ dist p z ∧ r + δ_ball ≤ dist p w := by
    rcases Kmid.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun i hi h1 h2 p hp => ?_⟩
      have hmem : p ∈ Kmid := by
        simp only [Kmid, mem_iUnion]
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, hp⟩
      rw [hemp] at hmem; exact hmem.elim
    · have hcont : Continuous (fun p : P => min (dist p z - r) (dist p w - r)) := by fun_prop
      obtain ⟨p0, hp0, hmin⟩ := hKmid_cmp.exists_isMinOn hne hcont.continuousOn
      have hpos : 0 < min (dist p0 z - r) (dist p0 w - r) :=
        lt_min (by linarith [(hKmid_out p0 hp0).1]) (by linarith [(hKmid_out p0 hp0).2])
      refine ⟨min (dist p0 z - r) (dist p0 w - r), hpos, fun i hi h1 h2 p hp => ?_⟩
      have hmem : p ∈ Kmid := by
        simp only [Kmid, mem_iUnion]
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, hp⟩
      have hle := hmin hmem
      have h1' : min (dist p0 z - r) (dist p0 w - r) ≤ dist p z - r := le_trans hle (min_le_left _ _)
      have h2' : min (dist p0 z - r) (dist p0 w - r) ≤ dist p w - r := le_trans hle (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨δ_ball, hδ_pos, hδ⟩ := hδ_ex
  exact ⟨k0, k1, hk0, hk1, δ_ball, hk0_lt_k1, hδ_pos, hk0_meet, hk1_meet, hk0_after, hk1_before, hδ⟩

/-- Local corner verification at interior vertex `k` (`1 ≤ k < m`) using plain `ℕ`-indexed maps. -/
private lemma grid_corner_prop {α β h σ ε len0 len1 t0 t1 : ℝ} {m : ℕ}
    {g : ℕ → ℤ × ℤ} {d : ℕ → P} {x0 y0 x0' y0' : P}
    (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_h : ε < h / 16)
    (hlen0 : 0 < len0) (hlen1 : 0 < len1)
    (hε_len0 : ε < len0 / 4) (hε_len1 : ε < len1 / 4)
    (ht0_len : |t0| < len0 / 2) (ht1_len : |t1| < len1 / 2)
    (hd_card : ∀ j < m, IsCardinal (d j))
    (hd_step : ∀ j < m, gridPt α β h (g (j + 1)) = gridPt α β h (g j) + h • d j)
    (hd_nback : ∀ k, 1 ≤ k → k < m → d (k - 1) + d k ≠ 0)
    (hx0_eq : x0 = gridPt α β h (g 1) - len0 • d 0)
    (hy0_eq : y0 = gridPt α β h (g (m - 1)) + len1 • d (m - 1))
    (hx0'_eq : x0' = x0 + (σ * ε) • rotL (d 0) + t0 • d 0)
    (hy0'_eq : y0' = y0 + (σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1))
    (vPt wPt : ℕ → P)
    (hv0 : vPt 0 = x0) (hvm : vPt m = y0)
    (hvmid : ∀ j, 1 ≤ j → j < m → vPt j = gridPt α β h (g j))
    (hw0 : wPt 0 = x0') (hwm : wPt m = y0')
    (hwmid : ∀ j, 1 ≤ j → j < m → wPt j = gridPt α β h (g j) + (σ * ε) • cornerOff (d (j - 1)) (d j))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < m) :
    (∀ p ∈ segment ℝ (vPt (k - 1)) (vPt k), p ∈ segment ℝ (vPt k) (vPt (k + 1)) → p = vPt k) ∧
    (∀ p ∈ segment ℝ (wPt (k - 1)) (wPt k), p ∈ segment ℝ (wPt k) (wPt (k + 1)) → p = wPt k) ∧
    Disjoint (segment ℝ (vPt (k - 1)) (vPt k)) (segment ℝ (wPt (k - 1)) (wPt k)) ∧
    Disjoint (segment ℝ (vPt (k - 1)) (vPt k)) (segment ℝ (wPt k) (wPt (k + 1))) ∧
    Disjoint (segment ℝ (vPt k) (vPt (k + 1))) (segment ℝ (wPt (k - 1)) (wPt k)) ∧
    Disjoint (segment ℝ (vPt k) (vPt (k + 1))) (segment ℝ (wPt k) (wPt (k + 1))) ∧
    wPt (k - 1) ≠ wPt k ∧ wPt k ≠ wPt (k + 1) := by
  set d1 := d (k - 1)
  set d2 := d k
  set v := gridPt α β h (g k)
  have hvk : vPt k = v := hvmid k hk1 hk2
  have hwk : wPt k = v + (σ * ε) • cornerOff d1 d2 := hwmid k hk1 hk2
  have hv_prev : ∃ l1 : ℝ, 0 < l1 ∧ vPt (k - 1) = v - l1 • d1 := by
    by_cases hk : k = 1
    · subst hk; exact ⟨len0, hlen0, by rw [hv0]; exact hx0_eq⟩
    · refine ⟨h, hh, ?_⟩
      rw [hvmid (k - 1) (by omega) (by omega)]
      have hst := hd_step (k - 1) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      rw [hidx] at hst
      dsimp only [v, d1]; rw [hst]; abel
  have hv_next : ∃ l2 : ℝ, 0 < l2 ∧ vPt (k + 1) = v + l2 • d2 := by
    by_cases hk : k + 1 = m
    · have hk' : k = m - 1 := by omega
      subst hk'
      rw [hk, hvm]; exact ⟨len1, hlen1, hy0_eq⟩
    · refine ⟨h, hh, ?_⟩
      rw [hvmid (k + 1) (by omega) (by omega)]
      exact hd_step k hk2
  have hw_prev : ∃ a_len : ℝ, ε < a_len ∧ wPt (k - 1) = v + (σ * ε) • rotL d1 - a_len • d1 := by
    by_cases hk : k = 1
    · subst hk
      refine ⟨len0 - t0, by linarith only [(abs_le.mp ht0_len.le).2, hε_len0, hlen0], ?_⟩
      rw [hw0, hx0'_eq, hx0_eq]
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    · obtain ⟨s, hs, hco⟩ := cornerOff_as_d2 (hd_card (k - 2) (by omega))
        (hd_card (k - 1) (by omega)) (hd_nback (k - 1) (by omega) (by omega)) hσ
      have hs_le : s ≤ 1 := by rcases hs with rfl | rfl | rfl <;> norm_num
      have hse := mul_le_mul_of_nonneg_right hs_le hε.le
      refine ⟨h - s * ε, by linarith only [hse, hε_h, hε], ?_⟩
      rw [hwmid (k - 1) (by omega) (by omega)]
      have hst := hd_step (k - 1) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      rw [hidx] at hst
      have hst' : gridPt α β h (g (k - 1)) = v - h • d1 := by dsimp only [v, d1]; rw [hst]; abel
      have hidx2 : k - 1 - 1 = k - 2 := by omega
      have hco' : (σ * ε) • cornerOff (d (k - 1 - 1)) d1 = (σ * ε) • rotL d1 + (s * ε) • d1 := by
        rw [hidx2, mul_comm σ ε, mul_smul, hco, smul_add, smul_smul, smul_smul, mul_comm ε σ, mul_comm ε s]
      rw [hst', hco']
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hw_next : ∃ c_len : ℝ, ε < c_len ∧ wPt (k + 1) = v + (σ * ε) • rotL d2 + c_len • d2 := by
    by_cases hk : k + 1 = m
    · have hk' : k = m - 1 := by omega
      subst hk'
      refine ⟨len1 - t1, by linarith only [(abs_le.mp ht1_len.le).2, hε_len1, hlen1], ?_⟩
      rw [hk, hwm, hy0'_eq, hy0_eq]
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    · obtain ⟨s, hs, hco⟩ := cornerOff_as_d1 (hd_card k hk2) (hd_card (k + 1) (by omega))
        (hd_nback (k + 1) (by omega) (by omega)) hσ
      have hs_ge : -1 ≤ s := by rcases hs with rfl | rfl | rfl <;> norm_num
      have hse := mul_le_mul_of_nonneg_right hs_ge hε.le
      refine ⟨h + s * ε, by linarith only [hse, hε_h, hε], ?_⟩
      rw [hwmid (k + 1) (by omega) (by omega)]
      have hst := hd_step k hk2
      have hidx : k + 1 - 1 = k := by omega
      have hco' : (σ * ε) • cornerOff (d (k + 1 - 1)) (d (k + 1)) = (σ * ε) • rotL d2 + (s * ε) • d2 := by
        rw [hidx, mul_comm σ ε, mul_smul, hco, smul_add, smul_smul, smul_smul, mul_comm ε σ, mul_comm ε s]
      rw [hst, hco']
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  obtain ⟨l1, hl1, hvp⟩ := hv_prev
  obtain ⟨l2, hl2, hvn⟩ := hv_next
  obtain ⟨al, hal, hwp⟩ := hw_prev
  obtain ⟨cl, hcl, hwn⟩ := hw_next
  rw [hvp, hvk, hvn, hwp, hwk, hwn]
  exact cardinal_offset_lemma (hd_card (k - 1) (by omega)) (hd_card k hk2)
    (hd_nback k hk1 hk2) hσ hε hl1 hl2 hal hcl

/-- Ball avoidance for the offset polyline `qb` using plain `ℕ`-indexed maps (zero `Fin`/`omega`
overhead in the header). -/
private lemma grid_qb_ball_avoid {z w x0 y0 x0' y0' : P}
    {r h α β σ ε len0 len1 t0 t1 δ_ball : ℝ} {m : ℕ} (hm2 : 2 ≤ m)
    {g : ℕ → ℤ × ℤ} {d : ℕ → P}
    (hh : 0 < h) (hhr : 10 * h < r) (hzw : 3 * r < dist z w)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_δ : ε < δ_ball / 3)
    (hε_len0 : ε < len0 / 4) (hε_len1 : ε < len1 / 4)
    (ht0_len : |t0| < len0 / 2) (ht1_len : |t1| < len1 / 2)
    (hg_adj : ∀ j < m, GridAdj (g j) (g (j + 1)))
    (hd_card : ∀ j < m, IsCardinal (d j))
    (hd_nback : ∀ k, 1 ≤ k → k < m → d (k - 1) + d k ≠ 0)
    (hx0_mem : x0 ∈ segment ℝ (gridPt α β h (g 0)) (gridPt α β h (g 1)))
    (hy0_mem : y0 ∈ segment ℝ (gridPt α β h (g (m - 1))) (gridPt α β h (g m)))
    (hx0_dist : dist x0 z = r) (hy0_dist : dist y0 w = r)
    (hx0_eq : x0 = gridPt α β h (g 1) - len0 • d 0)
    (hy0_eq : y0 = gridPt α β h (g (m - 1)) + len1 • d (m - 1))
    (hx0'_eq : x0' = x0 + (σ * ε) • rotL (d 0) + t0 • d 0)
    (hy0'_eq : y0' = y0 + (σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1))
    (hx0'_ray : ∀ lam : ℝ, 0 < lam → r < dist (x0' + lam • d 0) z)
    (hy0'_ray : ∀ lam : ℝ, 0 < lam → r < dist (y0' + lam • (-d (m - 1))) w)
    (hmid_δ : ∀ j, 1 ≤ j → j + 1 < m → ∀ p ∈ segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1))),
      r + δ_ball ≤ dist p z ∧ r + δ_ball ≤ dist p w)
    (vPt wPt : ℕ → P)
    (hw0 : wPt 0 = x0') (hwm : wPt m = y0')
    (hwmid : ∀ j, 1 ≤ j → j < m → wPt j = gridPt α β h (g j) + (σ * ε) • cornerOff (d (j - 1)) (d j))
    (hv_sub_seg : ∀ j < m, segment ℝ (vPt j) (vPt (j + 1)) ⊆ segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1))))
    (hwv_dist_mid : ∀ j, 1 ≤ j → j < m → dist (wPt j) (vPt j) ≤ 2 * ε)
    (hw_close_v : ∀ j < m, ∀ q ∈ segment ℝ (wPt j) (wPt (j + 1)),
      ∃ p ∈ segment ℝ (vPt j) (vPt (j + 1)), dist q p < h / 4)
    {S : Set P} (hS : S = ⋃ (i : ℕ) (_ : i < m), segment ℝ (wPt i) (wPt (i + 1))) :
    (∀ q ∈ S, q ≠ x0' → q ∉ closedBall z r) ∧
    (∀ q ∈ S, q ≠ y0' → q ∉ closedBall w r) := by
  have hqb_mid_out : ∀ i, 1 ≤ i → i + 1 < m → ∀ q ∈ segment ℝ (wPt i) (wPt (i + 1)),
      q ∉ closedBall z r ∧ q ∉ closedBall w r := by
    intro i hi1 hi2 q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ht, rfl⟩
    dsimp only
    set q0 := (1 - t) • wPt i + t • wPt (i + 1)
    let p := (1 - t) • vPt i + t • vPt (i + 1)
    have hp_mem := hv_sub_seg i (by omega) (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
    obtain ⟨hdpz, hdpw⟩ := hmid_δ i hi1 hi2 p hp_mem
    have hdqp : dist q0 p ≤ 2 * ε := by
      rw [dist_eq_norm]
      have hsub : q0 - p = (1 - t) • (wPt i - vPt i) + t • (wPt (i + 1) - vPt (i + 1)) := by
        dsimp only [q0, p]
        apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hsub]
      have h1 := hwv_dist_mid i hi1 (by omega)
      have h2 := hwv_dist_mid (i + 1) (by omega) hi2
      rw [dist_eq_norm] at h1 h2
      have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith only [ht.2] : 0 ≤ 1 - t)
      have hm2 := mul_le_mul_of_nonneg_left h2 ht.1
      calc ‖(1 - t) • (wPt i - vPt i) + t • (wPt (i + 1) - vPt (i + 1))‖
          ≤ ‖(1 - t) • (wPt i - vPt i)‖ + ‖t • (wPt (i + 1) - vPt (i + 1))‖ := norm_add_le _ _
        _ = (1 - t) * ‖wPt i - vPt i‖ + t * ‖wPt (i + 1) - vPt (i + 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith only [ht.2]), abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (2 * ε) + t * (2 * ε) := by linarith only [hm1, hm2]
        _ = 2 * ε := by ring
    constructor <;> rw [mem_closedBall, not_le]
    · have htri := dist_triangle p q0 z; rw [dist_comm p q0] at htri
      linarith only [hdpz, hdqp, htri, hε_δ, hε]
    · have htri := dist_triangle p q0 w; rw [dist_comm p q0] at htri
      linarith only [hdpw, hdqp, htri, hε_δ, hε]
  constructor
  · intro q hq hne
    rw [hS, mem_iUnion] at hq; rcases hq with ⟨i, hq⟩; rw [mem_iUnion] at hq; rcases hq with ⟨hi, hq⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [hw0, hwmid 1 (by omega) (by omega)] at hq
      obtain ⟨s, hs, hco⟩ := cornerOff_as_d1 (hd_card 0 (by omega)) (hd_card 1 (by omega))
        (hd_nback 1 (by omega) (by omega)) hσ
      have hs_ge : -1 ≤ s := by rcases hs with rfl | rfl | rfl <;> norm_num
      have hse := mul_le_mul_of_nonneg_right hs_ge hε.le
      have ht0_le := (abs_le.mp ht0_len.le).2
      have hlam_pos : 0 < len0 - t0 + s * ε := by linarith only [hse, ht0_le, hε_len0, hε]
      have hw1_eq : gridPt α β h (g 1) + (σ * ε) • cornerOff (d 0) (d 1) =
          x0' + (len0 - t0 + s * ε) • d 0 := by
        have hco' : (σ * ε) • cornerOff (d 0) (d 1) = (σ * ε) • rotL (d 0) + (s * ε) • d 0 := by
          rw [mul_comm σ ε, mul_smul, hco, smul_add, smul_smul, smul_smul, mul_comm ε σ, mul_comm ε s]
        calc gridPt α β h (g 1) + (σ * ε) • cornerOff (d 0) (d 1)
            = gridPt α β h (g 1) + ((σ * ε) • rotL (d 0) + (s * ε) • d 0) := by rw [hco']
          _ = (gridPt α β h (g 1) - len0 • d 0 + (σ * ε) • rotL (d 0) + t0 • d 0) +
              (len0 - t0 + s * ε) • d 0 := by
              apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          _ = x0' + (len0 - t0 + s * ε) • d 0 := by rw [← hx0_eq, ← hx0'_eq]
      have hq' : q ∈ segment ℝ x0' (x0' + (len0 - t0 + s * ε) • d 0) := by
        simpa only [hw1_eq] using hq
      rw [segment_eq_image] at hq'
      rcases hq' with ⟨θ, hθ, rfl⟩; dsimp only
      have hθ_pos : 0 < θ := by
        rcases hθ.1.eq_or_lt with rfl | hpos
        · exfalso; apply hne; simp only [sub_zero, one_smul, zero_smul, add_zero]
        · exact hpos
      have hrew : (1 - θ) • x0' + θ • (x0' + (len0 - t0 + s * ε) • d 0) =
          x0' + (θ * (len0 - t0 + s * ε)) • d 0 := by
        apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hrew, mem_closedBall, not_le]
      exact hx0'_ray (θ * (len0 - t0 + s * ε)) (mul_pos hθ_pos hlam_pos)
    · by_cases him : i = m - 1
      · subst him
        obtain ⟨p, hp, hdqp⟩ := hw_close_v (m - 1) hi q hq
        have hp_seg := hv_sub_seg (m - 1) hi hp
        have hidx : m - 1 + 1 = m := by omega
        rw [hidx] at hp_seg
        have hp_y0 : dist p y0 ≤ h :=
          grid_seg_diam hh (by simpa only [hidx] using hg_adj (m - 1) hi) hp_seg hy0_mem
        rw [mem_closedBall, not_le]
        have htri1 := dist_triangle z q w
        have htri2 := dist_triangle q p w
        have htri3 := dist_triangle p y0 w
        rw [dist_comm z q] at htri1
        linarith only [htri1, htri2, htri3, hzw, hhr, hh, hdqp, hp_y0, hy0_dist]
      · exact (hqb_mid_out i (by omega) (by omega) q hq).1
  · intro q hq hne
    rw [hS, mem_iUnion] at hq; rcases hq with ⟨i, hq⟩; rw [mem_iUnion] at hq; rcases hq with ⟨hi, hq⟩
    by_cases him : i = m - 1
    · subst him
      have hidx : m - 1 + 1 = m := by omega
      rw [hidx, hwmid (m - 1) (by omega) (by omega), hwm] at hq
      obtain ⟨s, hs, hco⟩ := cornerOff_as_d2 (hd_card (m - 1 - 1) (by omega))
        (hd_card (m - 1) (by omega)) (hd_nback (m - 1) (by omega) (by omega)) hσ
      have hs_le : s ≤ 1 := by rcases hs with rfl | rfl | rfl <;> norm_num
      have hse := mul_le_mul_of_nonneg_right hs_le hε.le
      have ht1_le := (abs_le.mp ht1_len.le).2
      have hlam_pos : 0 < len1 - t1 - s * ε := by linarith only [hse, ht1_le, hε_len1, hε]
      have hwm1_eq : gridPt α β h (g (m - 1)) + (σ * ε) • cornerOff (d (m - 1 - 1)) (d (m - 1)) =
          y0' + (len1 - t1 - s * ε) • (-d (m - 1)) := by
        have hco' : (σ * ε) • cornerOff (d (m - 1 - 1)) (d (m - 1)) =
            (σ * ε) • rotL (d (m - 1)) + (s * ε) • d (m - 1) := by
          rw [mul_comm σ ε, mul_smul, hco, smul_add, smul_smul, smul_smul, mul_comm ε σ, mul_comm ε s]
        calc gridPt α β h (g (m - 1)) + (σ * ε) • cornerOff (d (m - 1 - 1)) (d (m - 1))
            = gridPt α β h (g (m - 1)) + ((σ * ε) • rotL (d (m - 1)) + (s * ε) • d (m - 1)) := by rw [hco']
          _ = (gridPt α β h (g (m - 1)) + len1 • d (m - 1) + (σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1)) +
              (len1 - t1 - s * ε) • (-d (m - 1)) := by
              apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          _ = y0' + (len1 - t1 - s * ε) • (-d (m - 1)) := by rw [← hy0_eq, ← hy0'_eq]
      have hq' : q ∈ segment ℝ (y0' + (len1 - t1 - s * ε) • (-d (m - 1))) y0' := by
        simpa only [hwm1_eq] using hq
      rw [segment_eq_image] at hq'
      rcases hq' with ⟨θ, hθ, rfl⟩; dsimp only
      have hθ_lt : θ < 1 := by
        rcases hθ.2.eq_or_lt with rfl | hlt
        · exfalso; apply hne; simp only [sub_self, zero_smul, one_smul, zero_add]
        · exact hlt
      have hrew : (1 - θ) • (y0' + (len1 - t1 - s * ε) • (-d (m - 1))) + θ • y0' =
          y0' + ((1 - θ) * (len1 - t1 - s * ε)) • (-d (m - 1)) := by
        apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hrew, mem_closedBall, not_le]
      exact hy0'_ray ((1 - θ) * (len1 - t1 - s * ε)) (mul_pos (by linarith only [hθ_lt]) hlam_pos)
    · by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨p, hp, hdqp⟩ := hw_close_v 0 hi q hq
        have hp_seg := hv_sub_seg 0 hi hp
        have hp_x0 : dist p x0 ≤ h := grid_seg_diam hh (hg_adj 0 hi) hp_seg hx0_mem
        rw [mem_closedBall, not_le]
        have htri1 := dist_triangle z q w
        have htri2 := dist_triangle q p z
        have htri3 := dist_triangle p x0 z
        rw [dist_comm z q] at htri1
        linarith only [htri1, htri2, htri3, hzw, hhr, hh, hdqp, hp_x0, hx0_dist]
      · exact (hqb_mid_out i (by omega) (by omega) q hq).2

/-- Build the trimmed polyline `qa` and parallel offset polyline `qb` using plain `ℕ`-indexed maps. -/
private lemma grid_build_polylines {z w x0 y0 x0' y0' : P}
    {r h α β σ ε len0 len1 t0 t1 δ_ball : ℝ} {U : Set P} {m : ℕ} (hm2 : 2 ≤ m)
    {g : ℕ → ℤ × ℤ} {d : ℕ → P}
    (hh : 0 < h) (hhr : 10 * h < r) (hzw : 3 * r < dist z w)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_h : ε < h / 16) (hε_δ : ε < δ_ball / 3)
    (hlen0 : 0 < len0) (hlen1 : 0 < len1)
    (hε_len0 : ε < len0 / 4) (hε_len1 : ε < len1 / 4)
    (ht0_h : |t0| < h / 16) (ht0_len : |t0| < len0 / 2)
    (ht1_h : |t1| < h / 16) (ht1_len : |t1| < len1 / 2)
    (hg_inj : ∀ i ≤ m, ∀ j ≤ m, g i = g j → i = j)
    (hg_adj : ∀ j < m, GridAdj (g j) (g (j + 1)))
    (hg_safe : ∀ j ≤ m, closedBall (gridPt α β h (g j)) (2 * h) ⊆ U)
    (hd_card : ∀ j < m, IsCardinal (d j))
    (hd_step : ∀ j < m, gridPt α β h (g (j + 1)) = gridPt α β h (g j) + h • d j)
    (hd_nback : ∀ k, 1 ≤ k → k < m → d (k - 1) + d k ≠ 0)
    (hx0_mem : x0 ∈ segment ℝ (gridPt α β h (g 0)) (gridPt α β h (g 1)))
    (hy0_mem : y0 ∈ segment ℝ (gridPt α β h (g (m - 1))) (gridPt α β h (g m)))
    (hx0_dist : dist x0 z = r) (hy0_dist : dist y0 w = r)
    (hx0_eq : x0 = gridPt α β h (g 1) - len0 • d 0)
    (hy0_eq : y0 = gridPt α β h (g (m - 1)) + len1 • d (m - 1))
    (hx0'_eq : x0' = x0 + (σ * ε) • rotL (d 0) + t0 • d 0)
    (hy0'_eq : y0' = y0 + (σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1))
    (hx0_seg_out : ∀ p ∈ segment ℝ x0 (gridPt α β h (g 1)), p ≠ x0 → p ∉ closedBall z r)
    (hy0_seg_out : ∀ p ∈ segment ℝ (gridPt α β h (g (m - 1))) y0, p ≠ y0 → p ∉ closedBall w r)
    (hx0'_ray : ∀ lam : ℝ, 0 < lam → r < dist (x0' + lam • d 0) z)
    (hy0'_ray : ∀ lam : ℝ, 0 < lam → r < dist (y0' + lam • (-d (m - 1))) w)
    (hseg_out_z : ∀ j, 1 ≤ j → j < m → Disjoint (segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1)))) (closedBall z r))
    (hseg_out_w : ∀ j, j + 1 < m → Disjoint (segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1)))) (closedBall w r))
    (hmid_δ : ∀ j, 1 ≤ j → j + 1 < m → ∀ p ∈ segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1))),
      r + δ_ball ≤ dist p z ∧ r + δ_ball ≤ dist p w) :
    ∃ (qa : Path x0 y0) (qb : Path x0' y0'),
      Function.Injective qa ∧ Function.Injective qb ∧
      Disjoint (range qa) (range qb) ∧
      range qa ⊆ U ∧ range qb ⊆ U ∧
      (∀ p ∈ range qa, p ≠ x0 → p ∉ closedBall z r) ∧
      (∀ p ∈ range qa, p ≠ y0 → p ∉ closedBall w r) ∧
      (∀ p ∈ range qb, p ≠ x0' → p ∉ closedBall z r) ∧
      (∀ p ∈ range qb, p ≠ y0' → p ∉ closedBall w r) := by
  let vPt : ℕ → P := fun j => if j = 0 then x0 else if j = m then y0 else gridPt α β h (g j)
  let wPt : ℕ → P := fun j =>
    if j = 0 then x0' else if j = m then y0'
    else gridPt α β h (g j) + (σ * ε) • cornerOff (d (j - 1)) (d j)
  have hv0 : vPt 0 = x0 := by simp [vPt]
  have hvm : vPt m = y0 := by
    have hm0 : m ≠ 0 := by omega
    simp [vPt, hm0]
  have hvmid : ∀ j, 1 ≤ j → j < m → vPt j = gridPt α β h (g j) := by
    intro j hj1 hj2
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ m := by omega
    simp [vPt, h1, h2]
  have hw0 : wPt 0 = x0' := by simp [wPt]
  have hwm : wPt m = y0' := by
    have hm0 : m ≠ 0 := by omega
    simp [wPt, hm0]
  have hwmid : ∀ j, 1 ≤ j → j < m → wPt j = gridPt α β h (g j) + (σ * ε) • cornerOff (d (j - 1)) (d j) := by
    intro j hj1 hj2
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ m := by omega
    simp [wPt, h1, h2]
  have hcorner := fun {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < m) =>
    grid_corner_prop hh hσ hε hε_h hlen0 hlen1 hε_len0 hε_len1
      ht0_len ht1_len hd_card hd_step hd_nback hx0_eq hy0_eq hx0'_eq hy0'_eq vPt wPt
      hv0 hvm hvmid hw0 hwm hwmid (k := k) hk1 hk2
  have hv_sub_seg : ∀ j < m, segment ℝ (vPt j) (vPt (j + 1)) ⊆ segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1))) := by
    intro j hj
    apply (convex_segment _ _).segment_subset
    · by_cases hj0 : j = 0
      · subst hj0; rw [hv0]; exact hx0_mem
      · rw [hvmid j (by omega) hj]; exact left_mem_segment ℝ _ _
    · by_cases hjm : j + 1 = m
      · have hj' : j = m - 1 := by omega
        subst hj'; rw [hjm, hvm]; exact hy0_mem
      · rw [hvmid (j + 1) (by omega) (by omega)]; exact right_mem_segment ℝ _ _
  have hwv_dist_mid : ∀ j, 1 ≤ j → j < m → dist (wPt j) (vPt j) ≤ 2 * ε := by
    intro j hj1 hj2
    rw [hwmid j hj1 hj2, hvmid j hj1 hj2, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have hσ_abs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [hσ_abs, one_mul]
    have hc := cornerOff_norm_le (hd_card (j - 1) (by omega)) (hd_card j hj2)
    have := mul_le_mul_of_nonneg_left hc hε.le
    linarith only [this]
  have hwv_dist : ∀ j ≤ m, dist (wPt j) (vPt j) < h / 4 := by
    intro j hjm
    by_cases h0 : j = 0
    · subst h0; rw [hw0, hv0, dist_eq_norm]
      have hsub : x0' - x0 = (σ * ε) • rotL (d 0) + t0 • d 0 := by rw [hx0'_eq]; abel
      rw [hsub]
      have h1 : ‖(σ * ε) • rotL (d 0)‖ = ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, cardinal_norm (cardinal_rotL (hd_card 0 (by omega))),
          mul_one, abs_of_pos hε]
        rcases hσ with h | h <;> simp [h]
      have h2 : ‖t0 • d 0‖ = |t0| := by
        rw [norm_smul, Real.norm_eq_abs, cardinal_norm (hd_card 0 (by omega)), mul_one]
      calc ‖(σ * ε) • rotL (d 0) + t0 • d 0‖
          ≤ ‖(σ * ε) • rotL (d 0)‖ + ‖t0 • d 0‖ := norm_add_le _ _
        _ = ε + |t0| := by rw [h1, h2]
        _ < h / 4 := by linarith only [hε_h, ht0_h, hh]
    · by_cases hm : j = m
      · rw [hm, hwm, hvm, dist_eq_norm]
        have hsub : y0' - y0 = (σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1) := by rw [hy0'_eq]; abel
        rw [hsub]
        have h1 : ‖(σ * ε) • rotL (d (m - 1))‖ = ε := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            cardinal_norm (cardinal_rotL (hd_card (m - 1) (by omega))), mul_one, abs_of_pos hε]
          rcases hσ with h | h <;> simp [h]
        have h2 : ‖t1 • d (m - 1)‖ = |t1| := by
          rw [norm_smul, Real.norm_eq_abs, cardinal_norm (hd_card (m - 1) (by omega)), mul_one]
        calc ‖(σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1)‖
            ≤ ‖(σ * ε) • rotL (d (m - 1))‖ + ‖t1 • d (m - 1)‖ := norm_sub_le _ _
          _ = ε + |t1| := by rw [h1, h2]
          _ < h / 4 := by linarith only [hε_h, ht1_h, hh]
      · exact lt_of_le_of_lt (hwv_dist_mid j (by omega) (by omega)) (by linarith only [hε_h, hε])
  have hw_close_v : ∀ j < m, ∀ q ∈ segment ℝ (wPt j) (wPt (j + 1)),
      ∃ p ∈ segment ℝ (vPt j) (vPt (j + 1)), dist q p < h / 4 := by
    intro j hj q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ht, rfl⟩; dsimp only
    refine ⟨(1 - t) • vPt j + t • vPt (j + 1), by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : ((1 - t) • wPt j + t • wPt (j + 1)) - ((1 - t) • vPt j + t • vPt (j + 1)) =
        (1 - t) • (wPt j - vPt j) + t • (wPt (j + 1) - vPt (j + 1)) := by
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    rw [hsub]
    have h1 := hwv_dist j (by omega)
    have h2 := hwv_dist (j + 1) (by omega)
    rw [dist_eq_norm] at h1 h2
    calc ‖(1 - t) • (wPt j - vPt j) + t • (wPt (j + 1) - vPt (j + 1))‖
        ≤ ‖(1 - t) • (wPt j - vPt j)‖ + ‖t • (wPt (j + 1) - vPt (j + 1))‖ := norm_add_le _ _
      _ = (1 - t) * ‖wPt j - vPt j‖ + t * ‖wPt (j + 1) - vPt (j + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith only [ht.2]), abs_of_nonneg ht.1]
      _ < (1 - t) * (h / 4) + t * (h / 4) := by
          rcases ht.1.eq_or_lt with rfl | ht0
          · linarith only [h1]
          · rcases ht.2.eq_or_lt with rfl | ht1
            · linarith only [h2]
            · have hm1 := mul_lt_mul_of_pos_left h1 (by linarith only [ht1] : 0 < 1 - t)
              have hm2 := mul_lt_mul_of_pos_left h2 ht0
              linarith only [hm1, hm2]
      _ = h / 4 := by ring
  have hnonadj_dist : ∀ i < m, ∀ j < m, i + 2 ≤ j →
      ∀ p ∈ segment ℝ (vPt i) (vPt (i + 1)), ∀ q ∈ segment ℝ (vPt j) (vPt (j + 1)), h ≤ dist p q := by
    intro i hi j hj hij p hp q hq
    have hlinf := grid_seg_linf_dist_ge hh (hg_adj i hi) (hg_adj j hj)
      (fun he => by have := hg_inj i (by omega) j (by omega) he; omega)
      (fun he => by have := hg_inj i (by omega) (j + 1) (by omega) he; omega)
      (fun he => by have := hg_inj (i + 1) (by omega) j (by omega) he; omega)
      (fun he => by have := hg_inj (i + 1) (by omega) (j + 1) (by omega) he; omega)
      (hv_sub_seg i hi hp) (hv_sub_seg j hj hq)
    have hsq : (max |p 0 - q 0| |p 1 - q 1|) ^ 2 ≤ dist p q ^ 2 := by
      rw [dist_sq_eq_coords]
      rcases max_cases |p 0 - q 0| |p 1 - q 1| with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, sq_abs]; linarith only [sq_nonneg (p 1 - q 1)]
      · rw [hm, sq_abs]; linarith only [sq_nonneg (p 0 - q 0)]
    have hle : max |p 0 - q 0| |p 1 - q 1| ≤ dist p q :=
      (sq_le_sq₀ (le_max_of_le_left (abs_nonneg _)) dist_nonneg).mp hsq
    linarith only [hlinf, hle]
  have hv_ne : ∀ i < m, vPt i ≠ vPt (i + 1) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [hv0, hvmid 1 (by omega) (by omega), hx0_eq]
      intro heq
      have : len0 • d 0 = 0 := by
        have := congrArg (fun p => gridPt α β h (g 1) - p) heq; simpa using this
      rcases smul_eq_zero.mp this with h1 | h2
      · linarith only [hlen0, h1]
      · have := cardinal_norm (hd_card 0 (by omega)); rw [h2, norm_zero] at this; norm_num at this
    · by_cases him : i + 1 = m
      · have hi' : i = m - 1 := by omega
        subst hi'; rw [hvmid (m - 1) (by omega) (by omega), him, hvm, hy0_eq]
        intro heq
        have : len1 • d (m - 1) = 0 := by
          have := congrArg (fun p => p - gridPt α β h (g (m - 1))) heq.symm; simpa using this
        rcases smul_eq_zero.mp this with h1 | h2
        · linarith only [hlen1, h1]
        · have := cardinal_norm (hd_card (m - 1) (by omega)); rw [h2, norm_zero] at this; norm_num at this
      · rw [hvmid i (by omega) hi, hvmid (i + 1) (by omega) (by omega)]
        intro heq
        have := hg_inj i (by omega) (i + 1) (by omega) (gridPt_inj hh heq)
        omega
  let Vs : List P := (List.range (m + 1)).map vPt
  let Ws : List P := (List.range (m + 1)).map wPt
  have hVs_len : Vs.length = m + 1 := by simp [Vs]
  have hWs_len : Ws.length = m + 1 := by simp [Ws]
  obtain ⟨qa_raw, hqa_inj, hqa_rng⟩ := polylinePath Vs (by omega)
    (fun i hi => by
      simp only [Vs, List.getElem_map, List.getElem_range]
      exact hv_ne i (by rw [hVs_len] at hi; omega))
    (fun i hi => by
      simp only [Vs, List.getElem_map, List.getElem_range]
      have hk := (hcorner (k := i + 1) (by omega) (by rw [hVs_len] at hi; omega)).1
      simpa only [Nat.add_sub_cancel] using hk)
    (fun i j hi hj hij => by
      simp only [Vs, List.getElem_map, List.getElem_range]
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have h12 := hnonadj_dist i (by rw [hVs_len] at hi; omega) j (by rw [hVs_len] at hj; omega) hij p hp1 p hp2
      rw [dist_self] at h12; linarith only [hh, h12])
  obtain ⟨qb_raw, hqb_inj, hqb_rng⟩ := polylinePath Ws (by omega)
    (fun i hi => by
      simp only [Ws, List.getElem_map, List.getElem_range]
      have hi' : i < m := by rw [hWs_len] at hi; omega
      by_cases hi0 : i = 0
      · subst hi0; exact (hcorner (k := 1) (by omega) (by omega)).2.2.2.2.2.2.1
      · exact (hcorner (k := i) (by omega) hi').2.2.2.2.2.2.2)
    (fun i hi => by
      simp only [Ws, List.getElem_map, List.getElem_range]
      have hk := (hcorner (k := i + 1) (by omega) (by rw [hWs_len] at hi; omega)).2.1
      simpa only [Nat.add_sub_cancel] using hk)
    (fun i j hi hj hij => by
      simp only [Ws, List.getElem_map, List.getElem_range]
      rw [Set.disjoint_left]
      intro q hq1 hq2
      obtain ⟨p1, hp1, hd1⟩ := hw_close_v i (by rw [hWs_len] at hi; omega) q hq1
      obtain ⟨p2, hp2, hd2⟩ := hw_close_v j (by rw [hWs_len] at hj; omega) q hq2
      have h12 := hnonadj_dist i (by rw [hWs_len] at hi; omega) j (by rw [hWs_len] at hj; omega) hij p1 hp1 p2 hp2
      have htri := dist_triangle p1 q p2; rw [dist_comm p1 q] at htri
      linarith only [h12, hd1, hd2, htri, hh])
  have hVs0 : Vs[0]'(by rw [hVs_len]; omega) = x0 := by simp [Vs, hv0]
  have hVsm : Vs[Vs.length - 1]'(by rw [hVs_len]; omega) = y0 := by
    simp only [Vs, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      Nat.add_sub_cancel]; exact hvm
  have hWs0 : Ws[0]'(by rw [hWs_len]; omega) = x0' := by simp [Ws, hw0]
  have hWsm : Ws[Ws.length - 1]'(by rw [hWs_len]; omega) = y0' := by
    simp only [Ws, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      Nat.add_sub_cancel]; exact hwm
  let qa : Path x0 y0 := qa_raw.cast hVs0.symm hVsm.symm
  let qb : Path x0' y0' := qb_raw.cast hWs0.symm hWsm.symm
  have hqa_rng' : range qa = ⋃ (i : ℕ) (_ : i < m), segment ℝ (vPt i) (vPt (i + 1)) := by
    change range qa_raw = _
    rw [hqa_rng]
    ext p; simp only [mem_iUnion, hVs_len, Vs, List.getElem_map, List.getElem_range]
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, by omega, hp⟩, fun ⟨i, hi, hp⟩ => ⟨i, by omega, hp⟩⟩
  have hqb_rng' : range qb = ⋃ (i : ℕ) (_ : i < m), segment ℝ (wPt i) (wPt (i + 1)) := by
    change range qb_raw = _
    rw [hqb_rng]
    ext p; simp only [mem_iUnion, hWs_len, Ws, List.getElem_map, List.getElem_range]
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, by omega, hp⟩, fun ⟨i, hi, hp⟩ => ⟨i, by omega, hp⟩⟩
  have hseg_in_U : ∀ j < m, ∀ p ∈ segment ℝ (gridPt α β h (g j)) (gridPt α β h (g (j + 1))),
      closedBall p (h / 2) ⊆ U := by
    intro j hj p hp q hq
    apply hg_safe j (by omega)
    rw [mem_closedBall] at hq ⊢
    have hdp := grid_seg_diam hh (hg_adj j hj) hp (left_mem_segment ℝ _ _)
    have htri := dist_triangle q p (gridPt α β h (g j))
    linarith only [hq, hdp, htri, hh]
  have hqa_U : range qa ⊆ U := by
    intro p hp
    rw [hqa_rng', mem_iUnion] at hp; rcases hp with ⟨i, hp⟩; rw [mem_iUnion] at hp; rcases hp with ⟨hi, hp⟩
    exact hseg_in_U i hi p (hv_sub_seg i hi hp) (mem_closedBall_self (by positivity))
  have hqb_U : range qb ⊆ U := by
    intro q hq
    rw [hqb_rng', mem_iUnion] at hq; rcases hq with ⟨i, hq⟩; rw [mem_iUnion] at hq; rcases hq with ⟨hi, hq⟩
    obtain ⟨p, hp, hd⟩ := hw_close_v i hi q hq
    exact hseg_in_U i hi p (hv_sub_seg i hi hp) (mem_closedBall.mpr (by linarith only [hd, hh]))
  have hdisj_ab : Disjoint (range qa) (range qb) := by
    rw [Set.disjoint_left]
    intro p hpa hpb
    rw [hqa_rng', mem_iUnion] at hpa; rcases hpa with ⟨i, hpa⟩; rw [mem_iUnion] at hpa; rcases hpa with ⟨hi, hpa⟩
    rw [hqb_rng', mem_iUnion] at hpb; rcases hpb with ⟨j, hpb⟩; rw [mem_iUnion] at hpb; rcases hpb with ⟨hj, hpb⟩
    by_cases hfar : i + 2 ≤ j ∨ j + 2 ≤ i
    · rcases hfar with hij | hji
      · obtain ⟨p2, hp2, hd2⟩ := hw_close_v j hj p hpb
        have h12 := hnonadj_dist i hi j hj hij p hpa p2 hp2
        linarith only [h12, hd2, hh]
      · obtain ⟨p2, hp2, hd2⟩ := hw_close_v j hj p hpb
        have h12 := hnonadj_dist j hj i hi hji p2 hp2 p hpa
        rw [dist_comm] at h12; linarith only [h12, hd2, hh]
    · have hcases : i = j ∨ j = i + 1 ∨ i = j + 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · by_cases hi0 : i = 0
        · subst hi0; exact Set.disjoint_left.mp (hcorner (k := 1) (by omega) (by omega)).2.2.1 hpa hpb
        · exact Set.disjoint_left.mp (hcorner (k := i) (by omega) hi).2.2.2.2.2.1 hpa hpb
      · exact Set.disjoint_left.mp (hcorner (k := i + 1) (by omega) hj).2.2.2.1 hpa hpb
      · exact Set.disjoint_left.mp (hcorner (k := j + 1) (by omega) hi).2.2.2.2.1 hpa hpb
  have hqa_out_z : ∀ p ∈ range qa, p ≠ x0 → p ∉ closedBall z r := by
    intro p hp hne
    rw [hqa_rng', mem_iUnion] at hp; rcases hp with ⟨i, hp⟩; rw [mem_iUnion] at hp; rcases hp with ⟨hi, hp⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [hv0, hvmid 1 (by omega) (by omega)] at hp; exact hx0_seg_out p hp hne
    · exact Set.disjoint_left.mp (hseg_out_z i (by omega) hi) (hv_sub_seg i hi hp)
  have hqa_out_w : ∀ p ∈ range qa, p ≠ y0 → p ∉ closedBall w r := by
    intro p hp hne
    rw [hqa_rng', mem_iUnion] at hp; rcases hp with ⟨i, hp⟩; rw [mem_iUnion] at hp; rcases hp with ⟨hi, hp⟩
    by_cases him : i = m - 1
    · subst him
      have hidx : m - 1 + 1 = m := by omega
      rw [hvmid (m - 1) (by omega) (by omega), hidx, hvm] at hp
      exact hy0_seg_out p hp hne
    · exact Set.disjoint_left.mp (hseg_out_w i (by omega)) (hv_sub_seg i hi hp)
  obtain ⟨hqb_out_z, hqb_out_w⟩ := grid_qb_ball_avoid hm2 hh hhr hzw hσ hε hε_δ hε_len0 hε_len1
    ht0_len ht1_len hg_adj hd_card hd_nback hx0_mem hy0_mem hx0_dist hy0_dist
    hx0_eq hy0_eq hx0'_eq hy0'_eq hx0'_ray hy0'_ray hmid_δ vPt wPt hw0 hwm hwmid
    hv_sub_seg hwv_dist_mid hw_close_v hqb_rng'
  exact ⟨qa, qb, hqa_inj, hqb_inj, hdisj_ab, hqa_U, hqb_U, hqa_out_z, hqa_out_w, hqb_out_z, hqb_out_w⟩

/-- Given two disjoint spheres `S(z, r)` and `S(w, r)` connected by a continuous curve inside an
open set `U` containing both open balls and avoiding boundary points `v0, u0 ∈ S(z, r)` and
`v1, u1 ∈ S(w, r)`, there exist two disjoint simple paths `qa` (from `x0` to `y0`) and `qb`
(from `x0'` to `y0'`) inside `U` avoiding the closed balls except at their endpoints, such that
`u0` and `x0'` lie on the same side of the chord `[v0, x0]`. -/
private lemma exists_parallel_paths_between_spheres
    {z w v0 u0 v1 u1 : P} {r : ℝ} (hr : 0 < r) (hzw : 3 * r < dist z w)
    (hv0 : dist v0 z = r) (hu0 : dist u0 z = r) (hvu0 : v0 ≠ u0)
    (hv1 : dist v1 w = r) (hu1 : dist u1 w = r) (hvu1 : v1 ≠ u1)
    {U : Set P} (hU : IsOpen U) (hBz : ball z r ⊆ U) (hBw : ball w r ⊆ U)
    (hv0_out : v0 ∉ U) (hu0_out : u0 ∉ U) (hv1_out : v1 ∉ U) (hu1_out : u1 ∉ U)
    {γ : unitInterval → P} (hγc : Continuous γ) (hγ0 : γ 0 = z) (hγ1 : γ 1 = w)
    (hγU : ∀ t, γ t ∈ U) :
    ∃ (x0 x0' y0 y0' : P) (qa : Path x0 y0) (qb : Path x0' y0'),
      dist x0 z = r ∧ dist x0' z = r ∧ dist y0 w = r ∧ dist y0' w = r ∧
      x0 ≠ v0 ∧ x0 ≠ u0 ∧ x0' ≠ v0 ∧ x0' ≠ u0 ∧ x0 ≠ x0' ∧
      y0 ≠ v1 ∧ y0 ≠ u1 ∧ y0' ≠ v1 ∧ y0' ≠ u1 ∧ y0 ≠ y0' ∧
      0 < det2 (x0 - v0) (u0 - v0) * det2 (x0 - v0) (x0' - v0) ∧
      Function.Injective qa ∧ Function.Injective qb ∧
      Disjoint (range qa) (range qb) ∧
      range qa ⊆ U ∧ range qb ⊆ U ∧
      (∀ p ∈ range qa, p ≠ x0 → p ∉ closedBall z r) ∧
      (∀ p ∈ range qa, p ≠ y0 → p ∉ closedBall w r) ∧
      (∀ p ∈ range qb, p ≠ x0' → p ∉ closedBall z r) ∧
      (∀ p ∈ range qb, p ≠ y0' → p ∉ closedBall w r) := by
  have _ := hu1; have _ := hvu1
  obtain ⟨h, α, β, L, hh_pos, hh_r, hα_nt, hβ_nt, hnv, hL_ge2, hLnd, hLch, hL0, hLlast, hLsf⟩ :=
    exists_nodup_grid_path hr hzw hU hBz hBw hγc hγ0 hγ1 hγU
  obtain ⟨k0, k1, hk0, hk1, δ_ball, hk0_lt_k1, hδ_ball_pos, hk0_meet, hk1_meet,
      hk0_after, hk1_before, hmid_δ_raw⟩ :=
    grid_trim_indices hh_pos hh_r hzw hL_ge2 hLch hL0 hLlast
  set m : ℕ := k1 - k0 + 1
  have hm2 : 2 ≤ m := by omega
  let g : ℕ → ℤ × ℤ := fun j => L.getD (k0 + j) (0, 0)
  have hg_eq : ∀ (j : ℕ) (hj : j ≤ m), g j = L[k0 + j]'(by omega) :=
    fun j hj => List.getD_eq_getElem L (0, 0) (by omega)
  let d : ℕ → P := fun j => mkPt (((g (j + 1)).1 - (g j).1 : ℤ) : ℝ) (((g (j + 1)).2 - (g j).2 : ℤ) : ℝ)
  have hg_inj : ∀ i ≤ m, ∀ j ≤ m, g i = g j → i = j := by
    intro i hi j hj heq
    rw [hg_eq i hi, hg_eq j hj] at heq
    have := (List.Nodup.getElem_inj_iff hLnd).mp heq
    omega
  have hg_adj : ∀ j < m, GridAdj (g j) (g (j + 1)) := by
    intro j hj
    rw [hg_eq j (by omega), hg_eq (j + 1) (by omega)]
    exact (List.isChain_iff_getElem.mp hLch) (k0 + j) (by omega)
  have hg_safe : ∀ j ≤ m, closedBall (gridPt α β h (g j)) (2 * h) ⊆ U := by
    intro j hj
    rw [hg_eq j hj]
    exact hLsf L[k0 + j] (List.getElem_mem _)
  have hd_card : ∀ j < m, IsCardinal (d j) := fun j hj => cardinal_of_gridAdj (hg_adj j hj)
  have hd_step : ∀ j < m, gridPt α β h (g (j + 1)) = gridPt α β h (g j) + h • d j := by
    intro j _
    apply ext_coords
    · simp only [gridPt, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, Int.cast_sub]; ring
    · simp only [gridPt, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, Int.cast_sub]; ring
  have hd_nback : ∀ k, 1 ≤ k → k < m → d (k - 1) + d k ≠ 0 := by
    intro k hk1 hk2 h0
    have hst1 := hd_step (k - 1) (by omega)
    have hst2 := hd_step k hk2
    have hidx : k - 1 + 1 = k := by omega
    rw [hidx] at hst1
    have hpt_eq : gridPt α β h (g (k + 1)) = gridPt α β h (g (k - 1)) := by
      rw [hst2, hst1, add_assoc, ← smul_add, h0, smul_zero, add_zero]
    have := hg_inj (k + 1) (by omega) (k - 1) (by omega) (gridPt_inj hh_pos hpt_eq)
    omega
  have hnt_z : ∀ (q : ℤ × ℤ) (v : P),
      (v 0 ≠ 0 → (gridPt α β h q) 1 ≠ z 1 - r ∧ (gridPt α β h q) 1 ≠ z 1 + r) ∧
      (v 1 ≠ 0 → (gridPt α β h q) 0 ≠ z 0 - r ∧ (gridPt α β h q) 0 ≠ z 0 + r) :=
    fun q _ => ⟨fun _ => ⟨(hβ_nt q.2).1, (hβ_nt q.2).2.1⟩, fun _ => ⟨(hα_nt q.1).1, (hα_nt q.1).2.1⟩⟩
  have hnt_w : ∀ (q : ℤ × ℤ) (v : P),
      (v 0 ≠ 0 → (gridPt α β h q) 1 ≠ w 1 - r ∧ (gridPt α β h q) 1 ≠ w 1 + r) ∧
      (v 1 ≠ 0 → (gridPt α β h q) 0 ≠ w 0 - r ∧ (gridPt α β h q) 0 ≠ w 0 + r) :=
    fun q _ => ⟨fun _ => ⟨(hβ_nt q.2).2.2.1, (hβ_nt q.2).2.2.2⟩, fun _ => ⟨(hα_nt q.1).2.2.1, (hα_nt q.1).2.2.2⟩⟩
  -- Transverse exit x0 on segment 0
  have hq0_out : r < dist (gridPt α β h (g 1)) z := by
    rw [hg_eq 1 (by omega)]
    have hnot : gridPt α β h L[k0 + 1] ∉ closedBall z r :=
      Set.disjoint_left.mp (hk0_after (k0 + 1) (by omega) (by omega)) (left_mem_segment ℝ _ _)
    rw [mem_closedBall, not_le] at hnot; exact hnot
  have hmeet0 : (segment ℝ (gridPt α β h (g 0)) (gridPt α β h (g 1)) ∩ closedBall z r).Nonempty := by
    rw [hg_eq 0 (by omega), hg_eq 1 (by omega)]; simpa using hk0_meet
  obtain ⟨s0, hs0_Ioo, hx0_dist, hx0_out, hc0_pos⟩ :=
    sphere_transverse_exit hr hh_pos (hd_card 0 (by omega)) (hd_step 0 (by omega))
      (hnv (g 0)).1 hq0_out (hnt_z (g 0) (d 0)) hmeet0
  set x0 : P := (1 - s0) • gridPt α β h (g 0) + s0 • gridPt α β h (g 1)
  set len0 : ℝ := (1 - s0) * h
  have hlen0_pos : 0 < len0 := mul_pos (by linarith only [hs0_Ioo.2]) hh_pos
  have hx0_eq : x0 = gridPt α β h (g 1) - len0 • d 0 := by
    have hst := hd_step 0 (by omega); dsimp only [x0, len0]; rw [hst]
    apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hx0_mem : x0 ∈ segment ℝ (gridPt α β h (g 0)) (gridPt α β h (g 1)) := by
    rw [segment_eq_image]; exact ⟨s0, ⟨hs0_Ioo.1.le, hs0_Ioo.2.le⟩, rfl⟩
  have hx0_seg_out : ∀ p ∈ segment ℝ x0 (gridPt α β h (g 1)), p ≠ x0 → p ∉ closedBall z r := by
    intro p hp hne
    rw [segment_eq_image] at hp; rcases hp with ⟨θ, hθ, rfl⟩; dsimp only
    have hθ_pos : 0 < θ := by rcases hθ.1.eq_or_lt with rfl | hpos; exact absurd (by simp) hne; exact hpos
    have hrew : (1 - θ) • x0 + θ • gridPt α β h (g 1) =
        (1 - (s0 + θ * (1 - s0))) • gridPt α β h (g 0) + (s0 + θ * (1 - s0)) • gridPt α β h (g 1) := by
      dsimp only [x0]
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    rw [hrew, mem_closedBall, not_le]
    have h1 : 0 < θ * (1 - s0) := mul_pos hθ_pos (by linarith only [hs0_Ioo.2])
    have h2 : θ * (1 - s0) ≤ 1 - s0 := by
      have := mul_le_mul_of_nonneg_right hθ.2 (by linarith only [hs0_Ioo.2] : 0 ≤ 1 - s0); linarith only [this]
    exact hx0_out (s0 + θ * (1 - s0)) ⟨by linarith only [h1], by linarith only [h2]⟩
  -- Transverse entry y0 on reversed segment m - 1
  have hidx_m : k0 + (m - 1) = k1 := by omega
  have hidx_m1 : k0 + m = k1 + 1 := by omega
  have hq1_out : r < dist (gridPt α β h (g (m - 1))) w := by
    rw [hg_eq (m - 1) (by omega)]
    have h1 : k1 - 1 + 1 = k1 := by omega
    have hmem : gridPt α β h L[k0 + (m - 1)] ∈
        segment ℝ (gridPt α β h L[k1 - 1]) (gridPt α β h L[k1 - 1 + 1]) := by
      simpa only [hidx_m, h1] using right_mem_segment ℝ (gridPt α β h L[k1 - 1]) (gridPt α β h L[k1])
    have hnot := Set.disjoint_left.mp (hk1_before (k1 - 1) (by omega) (by omega) (by omega)) hmem
    rw [mem_closedBall, not_le] at hnot; exact hnot
  have hstep_rev : gridPt α β h (g (m - 1)) = gridPt α β h (g m) + h • (-d (m - 1)) := by
    have hst := hd_step (m - 1) (by omega)
    have hidx : m - 1 + 1 = m := by omega
    rw [hidx] at hst; rw [hst, smul_neg]; abel
  have hmeet_rev : (segment ℝ (gridPt α β h (g m)) (gridPt α β h (g (m - 1))) ∩ closedBall w r).Nonempty := by
    rw [segment_symm, hg_eq (m - 1) (by omega), hg_eq m le_rfl]
    simpa only [hidx_m, hidx_m1] using hk1_meet
  obtain ⟨s1', hs1'_Ioo, hy0_dist, hy0_out, hc1_pos⟩ :=
    sphere_transverse_exit hr hh_pos (cardinal_neg (hd_card (m - 1) (by omega))) hstep_rev
      (hnv (g m)).2 hq1_out (hnt_w (g m) (-d (m - 1))) hmeet_rev
  set y0 : P := (1 - s1') • gridPt α β h (g m) + s1' • gridPt α β h (g (m - 1))
  set len1 : ℝ := (1 - s1') * h
  have hlen1_pos : 0 < len1 := mul_pos (by linarith only [hs1'_Ioo.2]) hh_pos
  have hy0_eq : y0 = gridPt α β h (g (m - 1)) + len1 • d (m - 1) := by
    have hst := hd_step (m - 1) (by omega)
    have hidx : m - 1 + 1 = m := by omega
    rw [hidx] at hst; dsimp only [y0, len1]; rw [hst]
    apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hy0_mem : y0 ∈ segment ℝ (gridPt α β h (g (m - 1))) (gridPt α β h (g m)) := by
    rw [segment_symm, segment_eq_image]
    exact ⟨s1', ⟨hs1'_Ioo.1.le, hs1'_Ioo.2.le⟩, rfl⟩
  have hy0_seg_out : ∀ p ∈ segment ℝ (gridPt α β h (g (m - 1))) y0, p ≠ y0 → p ∉ closedBall w r := by
    intro p hp hne
    rw [segment_eq_image] at hp; rcases hp with ⟨θ, hθ, rfl⟩; dsimp only
    have hθ_lt : θ < 1 := by rcases hθ.2.eq_or_lt with rfl | hlt; exact absurd (by simp) hne; exact hlt
    have hrew : (1 - θ) • gridPt α β h (g (m - 1)) + θ • y0 =
        (1 - (s1' + (1 - θ) * (1 - s1'))) • gridPt α β h (g m) +
        (s1' + (1 - θ) * (1 - s1')) • gridPt α β h (g (m - 1)) := by
      dsimp only [y0]
      apply ext_coords <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    rw [hrew, mem_closedBall, not_le]
    have h1 : 0 < (1 - θ) * (1 - s1') := mul_pos (by linarith only [hθ_lt]) (by linarith only [hs1'_Ioo.2])
    have h2 : (1 - θ) * (1 - s1') ≤ 1 - s1' := by
      have := mul_le_mul_of_nonneg_right (show 1 - θ ≤ 1 by linarith only [hθ.1])
        (by linarith only [hs1'_Ioo.2] : 0 ≤ 1 - s1')
      linarith only [this]
    exact hy0_out (s1' + (1 - θ) * (1 - s1')) ⟨by linarith only [h1], by linarith only [h2]⟩
  -- x0, y0 ∈ U hence distinct from v0, u0, v1, u1
  have hx0_U : x0 ∈ U := hg_safe 0 (by omega) (mem_closedBall.mpr (by
    have := grid_seg_diam hh_pos (hg_adj 0 (by omega)) hx0_mem (left_mem_segment ℝ _ _)
    linarith only [this, hh_pos]))
  have hy0_U : y0 ∈ U := hg_safe (m - 1) (by omega) (mem_closedBall.mpr (by
    have hidx : m - 1 + 1 = m := by omega
    have := grid_seg_diam hh_pos (by simpa only [hidx] using hg_adj (m - 1) (by omega))
      hy0_mem (left_mem_segment ℝ _ _)
    linarith only [this, hh_pos]))
  have hx0_ne_v0 : x0 ≠ v0 := fun h => hv0_out (h ▸ hx0_U)
  have hx0_ne_u0 : x0 ≠ u0 := fun h => hu0_out (h ▸ hx0_U)
  have hy0_ne_v1 : y0 ≠ v1 := fun h => hv1_out (h ▸ hy0_U)
  have hy0_ne_u1 : y0 ≠ u1 := fun h => hu1_out (h ▸ hy0_U)
  -- Side σ ∈ {1, -1}
  have hdet_ne : det2 (x0 - v0) (u0 - v0) ≠ 0 :=
    det2_ne_zero_of_sphere hv0 hx0_dist hu0 hx0_ne_v0.symm hvu0 hx0_ne_u0
  obtain ⟨σ, hσ, hσ_det⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * det2 (x0 - v0) (u0 - v0) := by
    rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith only [hlt]⟩
    · exact ⟨1, Or.inl rfl, by linarith only [hgt]⟩
  have hσ_neg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  -- Choose ε > 0 opaquely
  set c0 := inner ℝ (d 0) (x0 - z)
  set c1 := inner ℝ (-d (m - 1)) (y0 - w)
  have hxv0_pos : 0 < ‖x0 - v0‖ ^ 2 := by
    have : 0 < ‖x0 - v0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0_ne_v0); positivity
  have hyv1_pos : 0 < ‖y0 - v1‖ ^ 2 := by
    have : 0 < ‖y0 - v1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0_ne_v1); positivity
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < h / 16 ∧ ε < len0 / 4 ∧ ε < len1 / 4 ∧ ε < δ_ball / 3 ∧
      ε < c0 ^ 2 / (8 * r + 1) ∧ ε < c1 ^ 2 / (8 * r + 1) ∧
      ε < c0 ^ 2 * ‖x0 - v0‖ ^ 2 / (36 * (r + 1) ^ 3) ∧
      ε < c1 ^ 2 * ‖y0 - v1‖ ^ 2 / (36 * (r + 1) ^ 3) ∧
      ε < c0 * min (h / 16) (len0 / 2) / (4 * r + 1) ∧
      ε < c1 * min (h / 16) (len1 / 2) / (4 * r + 1) := by
    let B1 := min (h / 16) (min (len0 / 4) (len1 / 4))
    let B2 := min (δ_ball / 3) (min (c0 ^ 2 / (8 * r + 1)) (c1 ^ 2 / (8 * r + 1)))
    let B3 := min (c0 ^ 2 * ‖x0 - v0‖ ^ 2 / (36 * (r + 1) ^ 3))
                  (c1 ^ 2 * ‖y0 - v1‖ ^ 2 / (36 * (r + 1) ^ 3))
    let B4 := min (c0 * min (h / 16) (len0 / 2) / (4 * r + 1))
                  (c1 * min (h / 16) (len1 / 2) / (4 * r + 1))
    have hB1 : 0 < B1 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hB2 : 0 < B2 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hB3 : 0 < B3 := lt_min (by positivity) (by positivity)
    have hB4 : 0 < B4 := lt_min (div_pos (mul_pos hc0_pos (lt_min (by positivity) (by positivity))) (by positivity))
                                (div_pos (mul_pos hc1_pos (lt_min (by positivity) (by positivity))) (by positivity))
    have hB : 0 < min (min B1 B2) (min B3 B4) := lt_min (lt_min hB1 hB2) (lt_min hB3 hB4)
    have hh2 := half_lt_self hB
    refine ⟨min (min B1 B2) (min B3 B4) / 2, half_pos hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_right _ _) (min_le_right _ _)))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_left _ _))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans (min_le_right _ _) (min_le_right _ _)))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (min_le_left _ _))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (min_le_right _ _))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (min_le_left _ _))
    · exact lt_of_lt_of_le hh2 (le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (min_le_right _ _))
  obtain ⟨ε, hε_pos, hε_h, hε_len0, hε_len1, hε_δ, hε_c0a, hε_c1a, hε_c0b, hε_c1b, hε_t0, hε_t1⟩ := hε_ex
  have hsp0 := sphere_offset_point hr (hd_card 0 (by omega)) hσ hx0_dist hv0 hx0_ne_v0 hc0_pos hε_pos hε_c0a hε_c0b
  have hsp1 := sphere_offset_point hr (cardinal_neg (hd_card (m - 1) (by omega))) hσ_neg
    hy0_dist hv1 hy0_ne_v1 hc1_pos hε_pos hε_c1a hε_c1b
  obtain ⟨t0, x0', hx0'_eq, hx0'_dist, hx0'_ne_x0, ht0_abs, hx0'_ray, hx0'_det⟩ :
      ∃ (t0 : ℝ) (x0' : P),
        x0' = x0 + (σ * ε) • rotL (d 0) + t0 • d 0 ∧
        dist x0' z = r ∧ x0' ≠ x0 ∧ |t0| ≤ 4 * r * ε / c0 ∧
        (∀ lam : ℝ, 0 < lam → r < dist (x0' + lam • d 0) z) ∧
        0 < σ * det2 (x0 - v0) (x0' - v0) :=
    ⟨_, _, rfl, hsp0.1, hsp0.2.1, hsp0.2.2.1, hsp0.2.2.2.1, hsp0.2.2.2.2⟩
  obtain ⟨t1, y0', hy0'_raw, hy0'_dist, hy0'_ne_y0, ht1_abs, hy0'_ray⟩ :
      ∃ (t1 : ℝ) (y0' : P),
        y0' = y0 + ((-σ) * ε) • rotL (-d (m - 1)) + t1 • (-d (m - 1)) ∧
        dist y0' w = r ∧ y0' ≠ y0 ∧ |t1| ≤ 4 * r * ε / c1 ∧
        (∀ lam : ℝ, 0 < lam → r < dist (y0' + lam • (-d (m - 1))) w) :=
    ⟨_, _, rfl, hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1⟩
  have hy0'_eq : y0' = y0 + (σ * ε) • rotL (d (m - 1)) - t1 • d (m - 1) := by
    rw [hy0'_raw, rotL_neg, smul_neg, neg_mul, neg_smul, neg_neg, smul_neg]; abel
  have ht0_lt : |t0| < min (h / 16) (len0 / 2) := by
    have h1 : ε * (4 * r + 1) < c0 * min (h / 16) (len0 / 2) := (lt_div_iff₀ (by positivity)).mp hε_t0
    have h2 : 4 * r * ε / c0 < min (h / 16) (len0 / 2) := (div_lt_iff₀ hc0_pos).mpr (by linarith only [h1, hε_pos])
    linarith only [ht0_abs, h2]
  have ht1_lt : |t1| < min (h / 16) (len1 / 2) := by
    have h1 : ε * (4 * r + 1) < c1 * min (h / 16) (len1 / 2) := (lt_div_iff₀ (by positivity)).mp hε_t1
    have h2 : 4 * r * ε / c1 < min (h / 16) (len1 / 2) := (div_lt_iff₀ hc1_pos).mpr (by linarith only [h1, hε_pos])
    linarith only [ht1_abs, h2]
  obtain ⟨qa, qb, hqa_inj, hqb_inj, hdisj_ab, hqa_U, hqb_U, hqa_out_z, hqa_out_w, hqb_out_z, hqb_out_w⟩ :=
    grid_build_polylines hm2 hh_pos hh_r hzw hσ hε_pos hε_h hε_δ hlen0_pos hlen1_pos hε_len0 hε_len1
      (lt_of_lt_of_le ht0_lt (min_le_left _ _)) (lt_of_lt_of_le ht0_lt (min_le_right _ _))
      (lt_of_lt_of_le ht1_lt (min_le_left _ _)) (lt_of_lt_of_le ht1_lt (min_le_right _ _))
      hg_inj hg_adj hg_safe hd_card hd_step hd_nback hx0_mem hy0_mem hx0_dist hy0_dist
      hx0_eq hy0_eq hx0'_eq hy0'_eq hx0_seg_out hy0_seg_out hx0'_ray hy0'_ray
      (fun j hj1 hj2 => by
        rw [hg_eq j (by omega), hg_eq (j + 1) (by omega)]
        exact hk0_after (k0 + j) (by omega) (by omega))
      (fun j hj => by
        rw [hg_eq j (by omega), hg_eq (j + 1) (by omega)]
        exact hk1_before (k0 + j) (by omega) (by omega) (by omega))
      (fun j hj1 hj2 p hp => by
        rw [hg_eq j (by omega), hg_eq (j + 1) (by omega)] at hp
        exact hmid_δ_raw (k0 + j) (by omega) (by omega) (by omega) p hp)
  have hx0'_U : x0' ∈ U := hqb_U ⟨0, qb.source⟩
  have hy0'_U : y0' ∈ U := hqb_U ⟨1, qb.target⟩
  have hprod_pos : 0 < det2 (x0 - v0) (u0 - v0) * det2 (x0 - v0) (x0' - v0) := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hmul := mul_pos hσ_det hx0'_det
    have heq : (σ * det2 (x0 - v0) (u0 - v0)) * (σ * det2 (x0 - v0) (x0' - v0)) =
        σ ^ 2 * (det2 (x0 - v0) (u0 - v0) * det2 (x0 - v0) (x0' - v0)) := by ring
    rw [heq, hσ2, one_mul] at hmul; exact hmul
  exact ⟨x0, x0', y0, y0', qa, qb,
    hx0_dist, hx0'_dist, hy0_dist, hy0'_dist,
    hx0_ne_v0, hx0_ne_u0, fun h => hv0_out (h ▸ hx0'_U), fun h => hu0_out (h ▸ hx0'_U), hx0'_ne_x0.symm,
    hy0_ne_v1, hy0_ne_u1, fun h => hv1_out (h ▸ hy0'_U), fun h => hu1_out (h ▸ hy0'_U), hy0'_ne_y0.symm,
    hprod_pos, hqa_inj, hqb_inj, hdisj_ab, hqa_U, hqb_U, hqa_out_z, hqa_out_w, hqb_out_z, hqb_out_w⟩

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1



/-! ### Section 3: Crossing extraction, sphere hitting times, and 5-piece arc rerouting -/

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

open Set Metric
open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

private lemma mem_segment_sphere_cases {c p q x : P} {r : ℝ}
    (hp : dist p c = r) (hq : dist q c = r) (hpq : p ≠ q) (hx : x ∈ segment ℝ p q) :
    x = p ∨ x = q ∨ x ∈ ball c r := by
  rw [← segPath_range] at hx
  rcases hx with ⟨t, rfl⟩
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with h0 | h0
  · left; rw [← h0, Path.source]
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with h1 | h1
  · right; left; rw [h1, Path.target]
  right; right
  exact segPath_mem_ball_of_sphere hp hq hpq ⟨h0, h1⟩

private lemma inner_eq_arc_image {V : Type} {G : SimpleGraph V} (D : Drawing G) (d : G.Dart) :
    D.inner d.edge = (D.arc d) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  ext p
  simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨d', hd', t, ht, rfl⟩
    have hcases : d' = d ∨ d' = d.symm := by
      have h := Sym2.eq_iff.mp hd'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
    rcases hcases with rfl | rfl
    · exact ⟨t, ht, rfl⟩
    · refine ⟨unitInterval.symm t, ?_, ?_⟩
      · simp only [unitInterval.coe_symm_eq, mem_Ioo]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · rw [D.arc_symm]; rfl
  · rintro ⟨t, ht, rfl⟩
    exact ⟨d, rfl, t, ht, rfl⟩

private lemma first_hit_ball {p0 p1 c : P} {r : ℝ} (hr : 0 < r)
    (γ : Path p0 p1) (h0 : γ 0 ∉ closedBall c r) {t0 : unitInterval} (ht0 : γ t0 = c) :
    ∃ t' : unitInterval, 0 < t' ∧ t' < t0 ∧ dist (γ t') c = r ∧
      ∀ t : unitInterval, t < t' → γ t ∉ closedBall c r := by
  let S : Set unitInterval := γ ⁻¹' closedBall c r
  have hScl : IsClosed S := isClosed_closedBall.preimage γ.continuous
  have hSne : S.Nonempty := ⟨t0, by simp [S, ht0, hr.le]⟩
  obtain ⟨t', ht'S, ht'min⟩ := hScl.isCompact.exists_isLeast hSne
  have ht'0 : 0 < t' := lt_of_le_of_ne unitInterval.nonneg' (by
    intro heq; subst heq; exact h0 ht'S)
  have ht'_le : t' ≤ t0 := ht'min (by simp [S, ht0, hr.le])
  have hbefore : ∀ t : unitInterval, t < t' → γ t ∉ closedBall c r := by
    intro t hlt hmem
    have : t' ≤ t := ht'min hmem
    exact not_lt_of_ge this hlt
  have hdist_eq : dist (γ t') c = r := by
    have hle : dist (γ t') c ≤ r := mem_closedBall.mp ht'S
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      have hcont : Continuous (fun t : unitInterval => dist (γ t) c) := by fun_prop
      have hev := (hcont.continuousAt (x := t')).eventually (gt_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      have ht'v : (0 : ℝ) < (t' : ℝ) := ht'0
      let uval : ℝ := max 0 ((t' : ℝ) - min (δ / 2) ((t' : ℝ) / 2))
      have hu_mem : uval ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_max_left _ _
        · exact max_le zero_le_one (by linarith [le_min (half_pos hδ_pos).le (half_pos ht'v).le, t'.2.2])
      let u : unitInterval := ⟨uval, hu_mem⟩
      have hu_lt : u < t' := by
        change uval < (t' : ℝ)
        exact max_lt ht'v (by linarith [lt_min (half_pos hδ_pos) (half_pos ht'v)])
      have hu_dist : dist u t' < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have h1 : (t' : ℝ) - min (δ / 2) ((t' : ℝ) / 2) ≤ uval := le_max_right _ _
        have h2 : uval < (t' : ℝ) := hu_lt
        rw [abs_of_neg (by linarith)]
        have h3 : min (δ / 2) ((t' : ℝ) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hbu : dist (γ u) c < r := hδ hu_dist
      exact hbefore u hu_lt (mem_closedBall.mpr hbu.le)
  have ht'_lt : t' < t0 := lt_of_le_of_ne ht'_le (by
    intro heq; subst heq; rw [ht0, dist_self] at hdist_eq; linarith)
  exact ⟨t', ht'0, ht'_lt, hdist_eq, hbefore⟩

private lemma last_hit_ball {p0 p1 c : P} {r : ℝ} (hr : 0 < r)
    (γ : Path p0 p1) (h1 : γ 1 ∉ closedBall c r) {t0 : unitInterval} (ht0 : γ t0 = c) :
    ∃ t'' : unitInterval, t0 < t'' ∧ t'' < 1 ∧ dist (γ t'') c = r ∧
      ∀ t : unitInterval, t'' < t → γ t ∉ closedBall c r := by
  have h0s : γ.symm 0 ∉ closedBall c r := by simpa using h1
  have ht0s : γ.symm (unitInterval.symm t0) = c := by
    change γ (unitInterval.symm (unitInterval.symm t0)) = c
    rw [unitInterval.symm_symm]; exact ht0
  obtain ⟨s', hs'0, hs'lt, hs'dist, hs'bef⟩ := first_hit_ball hr γ.symm h0s ht0s
  refine ⟨unitInterval.symm s', ?_, ?_, ?_, ?_⟩
  · change (t0 : ℝ) < 1 - (s' : ℝ)
    have : (s' : ℝ) < 1 - (t0 : ℝ) := hs'lt
    linarith
  · change 1 - (s' : ℝ) < (1 : ℝ)
    have : (0 : ℝ) < (s' : ℝ) := hs'0
    linarith
  · exact hs'dist
  · intro t hlt
    have hlt' : unitInterval.symm t < s' := by
      change 1 - (t : ℝ) < (s' : ℝ)
      have : 1 - (s' : ℝ) < (t : ℝ) := hlt
      linarith
    have h := hs'bef (unitInterval.symm t) hlt'
    simpa [Path.symm_apply, unitInterval.symm_symm] using h

/-- Glue five pieces: prefix of `γ`, chord `[v0, x]`, tube path `q`, chord `[y, v1]`, suffix of `γ`. -/
private lemma glue_five_pieces {p0 p1 z w x y : P} {r : ℝ} (hr : 0 < r) (hzw : 3 * r < dist z w)
    (γ : Path p0 p1) (hγ : Function.Injective γ)
    {t1' t2'' : unitInterval} (ht1'0 : 0 < t1') (ht1'2 : t1' < t2'') (ht2''1 : t2'' < 1)
    (hv0 : dist (γ t1') z = r) (hv1 : dist (γ t2'') w = r)
    (hx : dist x z = r) (hx_ne : x ≠ γ t1') (hy : dist y w = r) (hy_ne : y ≠ γ t2'')
    {U : Set P} (hBz : ball z r ⊆ U) (hBw : ball w r ⊆ U)
    (hhead_out : ∀ t ≤ t1', γ t ∉ U) (htail_out : ∀ t ≥ t2'', γ t ∉ U)
    (htail_not_Bz : ∀ t ≥ t2'', γ t ∉ closedBall z r)
    (q : Path x y) (hq_inj : Function.Injective q) (hq_U : range q ⊆ U)
    (hq_out_z : ∀ p ∈ range q, p ≠ x → p ∉ closedBall z r)
    (hq_out_w : ∀ p ∈ range q, p ≠ y → p ∉ closedBall w r) :
    ∃ Pnew : Path p0 p1, Function.Injective Pnew ∧
      range Pnew = γ '' Icc 0 t1' ∪ segment ℝ (γ t1') x ∪ range q ∪
        segment ℝ y (γ t2'') ∪ γ '' Icc t2'' 1 := by
  have hx_U : x ∈ U := hq_U ⟨0, q.source⟩
  have hy_U : y ∈ U := hq_U ⟨1, q.target⟩
  have hB_disj : Disjoint (closedBall z r) (closedBall w r) := by
    rw [Set.disjoint_left]
    intro p hpz hpw
    rw [mem_closedBall] at hpz hpw
    have htri := dist_triangle z p w
    rw [dist_comm z p] at htri
    linarith
  have hseg1_sub : segment ℝ (γ t1') x ⊆ closedBall z r :=
    (convex_closedBall z r).segment_subset (mem_closedBall.mpr hv0.le) (mem_closedBall.mpr hx.le)
  have hseg2_sub : segment ℝ y (γ t2'') ⊆ closedBall w r :=
    (convex_closedBall w r).segment_subset (mem_closedBall.mpr hy.le) (mem_closedBall.mpr hv1.le)
  -- Piece 1: γ|_{[0, t1']}
  obtain ⟨P1, hP1_inj, hP1_rng⟩ := initial γ hγ t1' ht1'0
  -- Piece 2: segPath (γ t1') x
  let P2 : Path (γ t1') x := segPath (γ t1') x
  have hP2_inj : Function.Injective P2 := segPath_inj hx_ne.symm
  have hP2_rng : range P2 = segment ℝ (γ t1') x := segPath_range _ _
  have h12 : ∀ p ∈ range P1, p ∈ range P2 → p = γ t1' := by
    intro p hp1 hp2
    rw [hP1_rng] at hp1; rcases hp1 with ⟨t, ht, rfl⟩
    rw [hP2_rng] at hp2
    rcases mem_segment_sphere_cases hv0 hx hx_ne.symm hp2 with heq | heq | hball
    · exact heq
    · exact absurd (heq ▸ hx_U) (hhead_out t ht.2)
    · exact absurd (hBz hball) (hhead_out t ht.2)
  let P12 : Path p0 x := P1.trans P2
  have hP12_inj : Function.Injective P12 := injective_join P1 P2 hP1_inj hP2_inj h12
  have hP12_rng : range P12 = γ '' Icc 0 t1' ∪ segment ℝ (γ t1') x := by
    rw [Path.trans_range, hP1_rng, hP2_rng]
  -- Piece 3: q
  have h123 : ∀ p ∈ range P12, p ∈ range q → p = x := by
    intro p hp12 hpq
    rw [hP12_rng] at hp12
    rcases hp12 with ⟨t, ht, rfl⟩ | hseg
    · exact absurd (hq_U hpq) (hhead_out t ht.2)
    · by_contra hne
      exact hq_out_z p hpq hne (hseg1_sub hseg)
  let P123 : Path p0 y := P12.trans q
  have hP123_inj : Function.Injective P123 := injective_join P12 q hP12_inj hq_inj h123
  have hP123_rng : range P123 = γ '' Icc 0 t1' ∪ segment ℝ (γ t1') x ∪ range q := by
    rw [Path.trans_range, hP12_rng]
  -- Piece 4: segPath y (γ t2'')
  let P4 : Path y (γ t2'') := segPath y (γ t2'')
  have hP4_inj : Function.Injective P4 := segPath_inj hy_ne
  have hP4_rng : range P4 = segment ℝ y (γ t2'') := segPath_range _ _
  have h1234 : ∀ p ∈ range P123, p ∈ range P4 → p = y := by
    intro p hp123 hp4
    rw [hP123_rng] at hp123; rw [hP4_rng] at hp4
    rcases hp123 with (⟨t, ht, rfl⟩ | hseg1) | hpq
    · rcases mem_segment_sphere_cases hy hv1 hy_ne hp4 with heq | heq | hball
      · exact absurd (heq ▸ hy_U) (hhead_out t ht.2)
      · have : t = t2'' := hγ heq
        exact absurd (this ▸ ht.2) (not_le_of_gt ht1'2)
      · exact absurd (hBw hball) (hhead_out t ht.2)
    · exact absurd (hseg2_sub hp4) (Set.disjoint_left.mp hB_disj (hseg1_sub hseg1))
    · by_contra hne
      exact hq_out_w p hpq hne (hseg2_sub hp4)
  let P1234 : Path p0 (γ t2'') := P123.trans P4
  have hP1234_inj : Function.Injective P1234 := injective_join P123 P4 hP123_inj hP4_inj h1234
  have hP1234_rng : range P1234 = γ '' Icc 0 t1' ∪ segment ℝ (γ t1') x ∪ range q ∪ segment ℝ y (γ t2'') := by
    rw [Path.trans_range, hP123_rng, hP4_rng]
  -- Piece 5: γ|_{[t2'', 1]} via initial on γ.symm
  have hs2''_pos : 0 < unitInterval.symm t2'' := by
    change (0 : ℝ) < 1 - (t2'' : ℝ)
    have : (t2'' : ℝ) < 1 := ht2''1
    linarith
  obtain ⟨P5_rev, hP5_rev_inj, hP5_rev_rng⟩ := initial γ.symm (reverse_inj γ hγ) (unitInterval.symm t2'') hs2''_pos
  have hsrc5 : γ.symm (unitInterval.symm t2'') = γ t2'' := by
    change γ (unitInterval.symm (unitInterval.symm t2'')) = γ t2''
    rw [unitInterval.symm_symm]
  let P5 : Path (γ t2'') p1 := P5_rev.symm.cast hsrc5.symm rfl
  have hP5_inj : Function.Injective P5 := reverse_inj P5_rev hP5_rev_inj
  have hP5_rng : range P5 = γ '' Icc t2'' 1 := by
    change range P5_rev.symm = _
    rw [Path.symm_range, hP5_rev_rng]
    ext p; simp only [mem_image, mem_Icc, Path.symm_apply]
    constructor
    · rintro ⟨s, ⟨_, hs2⟩, rfl⟩
      refine ⟨unitInterval.symm s, ⟨?_, unitInterval.le_one'⟩, rfl⟩
      change (t2'' : ℝ) ≤ 1 - (s : ℝ)
      have : (s : ℝ) ≤ 1 - (t2'' : ℝ) := hs2
      linarith
    · rintro ⟨t, ⟨ht1, _⟩, rfl⟩
      refine ⟨unitInterval.symm t, ⟨unitInterval.nonneg', ?_⟩,
        by change γ (unitInterval.symm (unitInterval.symm t)) = γ t; rw [unitInterval.symm_symm]⟩
      change 1 - (t : ℝ) ≤ 1 - (t2'' : ℝ)
      have : (t2'' : ℝ) ≤ (t : ℝ) := ht1
      linarith
  have h12345 : ∀ p ∈ range P1234, p ∈ range P5 → p = γ t2'' := by
    intro p hp1234 hp5
    rw [hP1234_rng] at hp1234; rw [hP5_rng] at hp5
    rcases hp5 with ⟨t, ht, rfl⟩
    rcases hp1234 with ((⟨s, hs, heq⟩ | hseg1) | hpq) | hseg2
    · have : s = t := hγ heq
      have hle : s ≤ t1' := hs.2
      have hge : t2'' ≤ t := ht.1
      exact absurd (le_trans hge (this ▸ hle)) (not_le_of_gt ht1'2)
    · exact absurd (hseg1_sub hseg1) (htail_not_Bz t ht.1)
    · exact absurd (hq_U hpq) (htail_out t ht.1)
    · rcases mem_segment_sphere_cases hy hv1 hy_ne hseg2 with heq | heq | hball
      · exact absurd (heq ▸ hy_U) (htail_out t ht.1)
      · exact heq
      · exact absurd (hBw hball) (htail_out t ht.1)
  refine ⟨P1234.trans P5, injective_join P1234 P5 hP1234_inj hP5_inj h12345, ?_⟩
  rw [Path.trans_range, hP1234_rng, hP5_rng]

/-- Extract two consecutive crossing points along `a` and orient `b` so they appear in order. -/
private lemma extract_consecutive_crossings {W : Type} {K : SimpleGraph W}
    (F : Drawing K) (hF : F.Good) {a b : Sym2 W}
    (hab : (a, b) ∈ F.crossingPairs)
    (htwo : ∃ z w : P, z ≠ w ∧ (a, b, z) ∈ F.crossings ∧ (a, b, w) ∈ F.crossings) :
    ∃ (da db : K.Dart) (t1 t2 s1 s2 : unitInterval),
      da.edge = a ∧ db.edge = b ∧
      0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧ 0 < s1 ∧ s1 < s2 ∧ s2 < 1 ∧
      F.arc da t1 = F.arc db s1 ∧ F.arc da t2 = F.arc db s2 ∧
      (∀ t : unitInterval, t1 < t → t < t2 → F.arc da t ∉ F.inner b) := by
  classical
  have ha_mem : a ∈ K.edgeSet := hab.1
  have hb_mem : b ∈ K.edgeSet := hab.2.1
  have hab_ne : a ≠ b := hab.2.2.1
  -- Pick darts da for a and db0 for b
  obtain ⟨da, hda⟩ : ∃ d : K.Dart, d.edge = a := by
    induction a using Sym2.ind with
    | _ x y => exact ⟨⟨(x, y), ha_mem⟩, rfl⟩
  obtain ⟨db0, hdb0⟩ : ∃ d : K.Dart, d.edge = b := by
    induction b using Sym2.ind with
    | _ x y => exact ⟨⟨(x, y), hb_mem⟩, rfl⟩
  -- Ta = {t ∈ (0,1) | F.arc da t ∈ F.inner b} is finite with ≥ 2 elements
  let Ta : Set unitInterval := {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ F.arc da t ∈ F.inner b}
  have hTa_fin : Ta.Finite := by
    have hfin_cr : F.crossings.Finite := hF
    have hinj : InjOn (fun t : unitInterval => (a, b, F.arc da t)) Ta := by
      intro u _ v _ heq
      have h1 : F.arc da u = F.arc da v := congrArg (fun x => x.2.2) heq
      exact F.arc_inj da h1
    have hmap : MapsTo (fun t : unitInterval => (a, b, F.arc da t)) Ta F.crossings := by
      intro t ht
      refine ⟨ha_mem, hb_mem, hab_ne, ?_, ht.2⟩
      rw [← hda, inner_eq_arc_image]; exact ⟨t, ht.1, rfl⟩
    exact hfin_cr.of_injOn hmap hinj
  rcases htwo with ⟨z0, w0, hzw0, hz0, hw0⟩
  have hz0a : z0 ∈ F.inner a := hz0.2.2.2.1
  have hz0b : z0 ∈ F.inner b := hz0.2.2.2.2
  have hw0a : w0 ∈ F.inner a := hw0.2.2.2.1
  have hw0b : w0 ∈ F.inner b := hw0.2.2.2.2
  rw [← hda, inner_eq_arc_image] at hz0a hw0a
  rcases hz0a with ⟨tz, htz_ioo, htz_eq⟩
  rcases hw0a with ⟨tw, htw_ioo, htw_eq⟩
  have htz_mem : tz ∈ Ta := ⟨htz_ioo, htz_eq.symm ▸ hz0b⟩
  have htw_mem : tw ∈ Ta := ⟨htw_ioo, htw_eq.symm ▸ hw0b⟩
  have htz_ne : tz ≠ tw := fun h => hzw0 (htz_eq.symm.trans ((congrArg (F.arc da) h).trans htw_eq))
  let FTa : Finset unitInterval := hTa_fin.toFinset
  have htz_F : tz ∈ FTa := hTa_fin.mem_toFinset.mpr htz_mem
  have htw_F : tw ∈ FTa := hTa_fin.mem_toFinset.mpr htw_mem
  let t1 : unitInterval := FTa.min' ⟨tz, htz_F⟩
  have ht1_mem : t1 ∈ Ta := hTa_fin.mem_toFinset.mp (Finset.min'_mem FTa ⟨tz, htz_F⟩)
  let FTa_gt : Finset unitInterval := FTa.filter (fun t => t1 < t)
  have hgt_ne : FTa_gt.Nonempty := by
    by_cases h1 : t1 = tz
    · refine ⟨tw, Finset.mem_filter.mpr ⟨htw_F, ?_⟩⟩
      exact lt_of_le_of_ne (Finset.min'_le FTa tw htw_F) (fun h => htz_ne (h1.symm.trans h))
    · refine ⟨tz, Finset.mem_filter.mpr ⟨htz_F, ?_⟩⟩
      exact lt_of_le_of_ne (Finset.min'_le FTa tz htz_F) h1
  let t2 : unitInterval := FTa_gt.min' hgt_ne
  have ht2_filt := Finset.mem_filter.mp (Finset.min'_mem FTa_gt hgt_ne)
  have ht2_mem : t2 ∈ Ta := hTa_fin.mem_toFinset.mp ht2_filt.1
  have ht1_lt_t2 : t1 < t2 := ht2_filt.2
  have hno_between : ∀ t : unitInterval, t1 < t → t < t2 → F.arc da t ∉ F.inner b := by
    intro t h1 h2 hmem
    have ht_ioo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ht1_mem.1.1 h1, lt_trans h2 ht2_mem.1.2⟩
    have ht_F : t ∈ FTa_gt := Finset.mem_filter.mpr ⟨hTa_fin.mem_toFinset.mpr ⟨ht_ioo, hmem⟩, h1⟩
    exact not_lt_of_ge (Finset.min'_le FTa_gt t ht_F) h2
  -- Locate z = F.arc da t1 and w = F.arc da t2 along db0, flipping if needed
  have hz_b : F.arc da t1 ∈ F.inner b := ht1_mem.2
  have hw_b : F.arc da t2 ∈ F.inner b := ht2_mem.2
  rw [← hdb0, inner_eq_arc_image] at hz_b hw_b
  rcases hz_b with ⟨s10, hs10_ioo, hs10_eq⟩
  rcases hw_b with ⟨s20, hs20_ioo, hs20_eq⟩
  have hs_ne : s10 ≠ s20 := by
    intro heq
    have : F.arc da t1 = F.arc da t2 := hs10_eq.symm.trans ((congrArg (F.arc db0) heq).trans hs20_eq)
    exact ht1_lt_t2.ne (F.arc_inj da this)
  rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
  · exact ⟨da, db0, t1, t2, s10, s20, hda, hdb0, ht1_mem.1.1, ht1_lt_t2, ht2_mem.1.2,
      hs10_ioo.1, hslt, hs20_ioo.2, hs10_eq.symm, hs20_eq.symm, hno_between⟩
  · refine ⟨da, db0.symm, t1, t2, unitInterval.symm s10, unitInterval.symm s20,
      hda, db0.edge_symm.trans hdb0, ht1_mem.1.1, ht1_lt_t2, ht2_mem.1.2, ?_, ?_, ?_, ?_, ?_, hno_between⟩
    · change (0 : ℝ) < 1 - (s10 : ℝ); linarith [hs10_ioo.2]
    · change 1 - (s10 : ℝ) < 1 - (s20 : ℝ); have : (s20 : ℝ) < (s10 : ℝ) := hsgt; linarith
    · change 1 - (s20 : ℝ) < 1; linarith [hs20_ioo.1]
    · rw [F.arc_symm]; change F.arc da t1 = F.arc db0 (unitInterval.symm (unitInterval.symm s10))
      rw [unitInterval.symm_symm]; exact hs10_eq.symm
    · rw [F.arc_symm]; change F.arc da t2 = F.arc db0 (unitInterval.symm (unitInterval.symm s20))
      rw [unitInterval.symm_symm]; exact hs20_eq.symm

/-- Crossing-count drop lemma once the new drawing `E` has interiors bounded by `A`. -/
private lemma reroute_count_drop {W : Type} {K : SimpleGraph W}
    (F E : Drawing K) (hF : F.Good) {a b : Sym2 W} {z w : P}
    (hab : (a, b) ∈ F.crossingPairs) (hzw_ne : z ≠ w)
    (hz_in : z ∈ F.inner a ∩ F.inner b) (hw_in : w ∈ F.inner a ∩ F.inner b)
    {S_new : Set P} (hS_sub : S_new.Subsingleton)
    (hcross : ∀ e1 e2 p, (e1, e2, p) ∈ E.crossings →
      ((e1, e2, p) ∈ F.crossings ∧
        (e1, e2, p) ≠ (a, b, z) ∧ (e1, e2, p) ≠ (b, a, z) ∧
        (e1, e2, p) ≠ (a, b, w) ∧ (e1, e2, p) ≠ (b, a, w)) ∨
      (((e1 = a ∧ e2 = b) ∨ (e1 = b ∧ e2 = a)) ∧ p ∈ S_new)) :
    E.Good ∧ E.crossingPairs.ncard ≤ F.crossingPairs.ncard ∧
      E.crossings.ncard < F.crossings.ncard := by
  have ha_mem : a ∈ K.edgeSet := hab.1
  have hb_mem : b ∈ K.edgeSet := hab.2.1
  have hab_ne : a ≠ b := hab.2.2.1
  let Rem : Set (Sym2 W × Sym2 W × P) := {(a, b, z), (b, a, z), (a, b, w), (b, a, w)}
  let Add : Set (Sym2 W × Sym2 W × P) :=
    ((fun p => (a, b, p)) '' S_new) ∪ ((fun p => (b, a, p)) '' S_new)
  have hSub : E.crossings ⊆ (F.crossings \ Rem) ∪ Add := by
    rintro ⟨e1, e2, p⟩ hp
    rcases hcross e1 e2 p hp with ⟨h1, h2, h3, h4, h5⟩ | ⟨hpair, hpS⟩
    · left; refine ⟨h1, ?_⟩
      simp only [Rem, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h2, h3, h4, h5⟩
    · right
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨p, hpS, rfl⟩
      · exact Or.inr ⟨p, hpS, rfl⟩
  have hS_fin : S_new.Finite := hS_sub.finite
  have hAdd_fin : Add.Finite := (hS_fin.image _).union (hS_fin.image _)
  have hE_fin : E.crossings.Finite := (hF.sdiff.union hAdd_fin).subset hSub
  have hS_le : S_new.ncard ≤ 1 := by
    rcases hS_sub.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
    · simp
    · rw [ncard_singleton]
  have hAdd_card : Add.ncard ≤ 2 := by
    have h1 : ((fun p => (a, b, p)) '' S_new).ncard ≤ 1 :=
      le_trans (ncard_image_le hS_fin) hS_le
    have h2 : ((fun p => (b, a, p)) '' S_new).ncard ≤ 1 :=
      le_trans (ncard_image_le hS_fin) hS_le
    exact le_trans (ncard_union_le _ _) (by omega)
  have hRem_sub : Rem ⊆ F.crossings := by
    intro t ht
    simp only [Rem, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨ha_mem, hb_mem, hab_ne, hz_in⟩
    · exact ⟨hb_mem, ha_mem, hab_ne.symm, hz_in.2, hz_in.1⟩
    · exact ⟨ha_mem, hb_mem, hab_ne, hw_in⟩
    · exact ⟨hb_mem, ha_mem, hab_ne.symm, hw_in.2, hw_in.1⟩
  have hRem_card : Rem.ncard = 4 := by
    have h1 : (a, b, z) ∉ ({(b, a, z), (a, b, w), (b, a, w)} : Set (Sym2 W × Sym2 W × P)) := by
      simp [hab_ne, hzw_ne]
    have h2 : (b, a, z) ∉ ({(a, b, w), (b, a, w)} : Set (Sym2 W × Sym2 W × P)) := by
      simp [hab_ne.symm, hzw_ne]
    have h3 : (a, b, w) ∉ ({(b, a, w)} : Set (Sym2 W × Sym2 W × P)) := by
      simp [hab_ne]
    have hf3 : ({(b, a, w)} : Set (Sym2 W × Sym2 W × P)).Finite := finite_singleton _
    have hf2 : ({(a, b, w), (b, a, w)} : Set (Sym2 W × Sym2 W × P)).Finite := hf3.insert _
    have hf1 : ({(b, a, z), (a, b, w), (b, a, w)} : Set (Sym2 W × Sym2 W × P)).Finite := hf2.insert _
    change ({(a, b, z), (b, a, z), (a, b, w), (b, a, w)} : Set (Sym2 W × Sym2 W × P)).ncard = 4
    rw [ncard_insert_of_notMem h1 hf1, ncard_insert_of_notMem h2 hf2,
      ncard_insert_of_notMem h3 hf3, ncard_singleton]
  have hRem_le : 4 ≤ F.crossings.ncard := by
    rw [← hRem_card]; exact ncard_le_ncard hRem_sub hF
  have hE_lt : E.crossings.ncard < F.crossings.ncard := by
    have h1 : E.crossings.ncard ≤ ((F.crossings \ Rem) ∪ Add).ncard :=
      ncard_le_ncard hSub (hF.sdiff.union hAdd_fin)
    have h2 : ((F.crossings \ Rem) ∪ Add).ncard ≤ (F.crossings \ Rem).ncard + Add.ncard :=
      ncard_union_le _ _
    have h3 : (F.crossings \ Rem).ncard + Rem.ncard = F.crossings.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_self_left hF.sdiff (hF.subset hRem_sub),
        sdiff_union_of_subset hRem_sub]
    omega
  -- Crossing pairs: E.crossingPairs ⊆ F.crossingPairs
  have hFpairs_fin : F.crossingPairs.Finite := by
    apply (hF.image (fun t => (t.1, t.2.1))).subset
    rintro ⟨e1, e2⟩ ⟨h1, h2, hne, p, hp⟩
    exact ⟨(e1, e2, p), ⟨h1, h2, hne, hp⟩, rfl⟩
  have hPairs_sub : E.crossingPairs ⊆ F.crossingPairs := by
    rintro ⟨e1, e2⟩ ⟨h1, h2, hne, p, hp⟩
    rcases hcross e1 e2 p ⟨h1, h2, hne, hp⟩ with ⟨hFcr, _⟩ | ⟨hpair, _⟩
    · exact ⟨hFcr.1, hFcr.2.1, hFcr.2.2.1, p, hFcr.2.2.2⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact ⟨hb_mem, ha_mem, hab_ne.symm, z, hz_in.2, hz_in.1⟩
  exact ⟨hE_fin, ncard_le_ncard hPairs_sub hFpairs_fin, hE_lt⟩

/-- Main rerouting theorem: if `a` crosses `b` at least twice and crosses no third edge, we can
reroute `a` and `b` between two consecutive crossings to strictly reduce `crossings.ncard`
without increasing `crossingPairs.ncard`. -/
private lemma crossing_reroute_step {W : Type} [Fintype W] (K : SimpleGraph W)
    (F : Drawing K) (hF : F.Good) {a b : Sym2 W}
    (hab : (a, b) ∈ F.crossingPairs)
    (ha_only : ∀ c, (a, c) ∈ F.crossingPairs → c = b)
    (htwo : ∃ z w : P, z ≠ w ∧ (a, b, z) ∈ F.crossings ∧ (a, b, w) ∈ F.crossings) :
    ∃ E : Drawing K, E.Good ∧ E.crossingPairs.ncard ≤ F.crossingPairs.ncard ∧
      E.crossings.ncard < F.crossings.ncard := by
  classical
  have ha_mem : a ∈ K.edgeSet := hab.1
  have hb_mem : b ∈ K.edgeSet := hab.2.1
  have hab_ne : a ≠ b := hab.2.2.1
  obtain ⟨da, db, t1, t2, s1, s2, hda, hdb, ht1_pos, ht12, ht2_lt1, hs1_pos, hs12, hs2_lt1,
      hz_eq, hw_eq, hno_mid⟩ := extract_consecutive_crossings F hF hab htwo
  let γa := F.arc da
  let γb := F.arc db
  set z : P := γa t1
  set w : P := γa t2
  have hzw_ne : z ≠ w := fun h => ht12.ne (F.arc_inj da h)
  have hz_in : z ∈ F.inner a ∩ F.inner b := by
    refine ⟨?_, ?_⟩
    · rw [← hda, inner_eq_arc_image]; exact ⟨t1, ⟨ht1_pos, lt_trans ht12 ht2_lt1⟩, rfl⟩
    · rw [← hdb, inner_eq_arc_image]; exact ⟨s1, ⟨hs1_pos, lt_trans hs12 hs2_lt1⟩, hz_eq.symm⟩
  have hw_in : w ∈ F.inner a ∩ F.inner b := by
    refine ⟨?_, ?_⟩
    · rw [← hda, inner_eq_arc_image]; exact ⟨t2, ⟨lt_trans ht1_pos ht12, ht2_lt1⟩, rfl⟩
    · rw [← hdb, inner_eq_arc_image]; exact ⟨s2, ⟨lt_trans hs1_pos hs12, hs2_lt1⟩, hw_eq.symm⟩
  -- Compact background K_bg and finite Iab
  let K_bg : Set P := range F.pos ∪ ⋃ (d : K.Dart) (_ : d.edge ≠ a ∧ d.edge ≠ b), range (F.arc d)
  have hKbg_cmp : IsCompact K_bg :=
    (Set.finite_range F.pos).isCompact.union
      (Set.Finite.isCompact_biUnion (Set.toFinite _) fun d _ => isCompact_range (F.arc d).continuous)
  have hmid_disj_bg : Disjoint (γa '' Icc t1 t2) K_bg := by
    rw [Set.disjoint_left]
    rintro p ⟨t, ht, rfl⟩ hbg
    have ht_ioo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le ht1_pos ht.1, lt_of_le_of_lt ht.2 ht2_lt1⟩
    have hpa : γa t ∈ F.inner a := by
      rw [← hda, inner_eq_arc_image]; exact ⟨t, ht_ioo, rfl⟩
    rcases hbg with hpos | hother
    · exact not_pos F hpa hpos
    · simp only [mem_iUnion] at hother
      rcases hother with ⟨d, ⟨hnda, hndb⟩, hpd⟩
      rcases arc_parts F d (γa t) hpd with h1 | h2 | h3
      · exact not_pos F hpa ⟨d.fst, h1.symm⟩
      · exact not_pos F hpa ⟨d.snd, h2.symm⟩
      · have hpair : (a, d.edge) ∈ F.crossingPairs :=
          ⟨ha_mem, d.edge_mem, hnda.symm, γa t, hpa, h3⟩
        exact hndb (ha_only d.edge hpair)
  have hIab_fin : (F.inner a ∩ F.inner b).Finite := by
    have hinj : InjOn (fun p : P => (a, b, p)) (F.inner a ∩ F.inner b) :=
      fun _ _ _ _ h => congrArg (fun x => x.2.2) h
    have hmap : MapsTo (fun p : P => (a, b, p)) (F.inner a ∩ F.inner b) F.crossings :=
      fun p hp => ⟨ha_mem, hb_mem, hab_ne, hp⟩
    exact hF.of_injOn hmap hinj
  -- Separating radius r > 0 around z and w
  let Cz : Set P := K_bg ∪ γa '' Icc t2 1 ∪ γb '' Icc s2 1 ∪ ((F.inner a ∩ F.inner b) \ {z})
  let Cw : Set P := K_bg ∪ γa '' Icc 0 t1 ∪ γb '' Icc 0 s1 ∪ ((F.inner a ∩ F.inner b) \ {w})
  have hCz_cl : IsClosed Cz :=
    ((hKbg_cmp.isClosed.union (isCompact_Icc.image γa.continuous).isClosed).union
      (isCompact_Icc.image γb.continuous).isClosed).union (hIab_fin.sdiff.isClosed)
  have hCw_cl : IsClosed Cw :=
    ((hKbg_cmp.isClosed.union (isCompact_Icc.image γa.continuous).isClosed).union
      (isCompact_Icc.image γb.continuous).isClosed).union (hIab_fin.sdiff.isClosed)
  have hz_not_Cz : z ∉ Cz := by
    rintro (((h1 | ⟨t, ht, heq⟩) | ⟨s, hs, heq⟩) | h4)
    · exact Set.disjoint_left.mp hmid_disj_bg ⟨t1, ⟨le_rfl, ht12.le⟩, rfl⟩ h1
    · exact not_lt_of_ge ht.1 ((F.arc_inj da heq).symm ▸ ht12)
    · exact not_lt_of_ge hs.1 ((F.arc_inj db (heq.trans hz_eq)).symm ▸ hs12)
    · exact h4.2 rfl
  have hw_not_Cw : w ∉ Cw := by
    rintro (((h1 | ⟨t, ht, heq⟩) | ⟨s, hs, heq⟩) | h4)
    · exact Set.disjoint_left.mp hmid_disj_bg ⟨t2, ⟨ht12.le, le_rfl⟩, rfl⟩ h1
    · exact not_lt_of_ge ht.2 ((F.arc_inj da heq).symm ▸ ht12)
    · exact not_lt_of_ge hs.2 ((F.arc_inj db (heq.trans hw_eq)).symm ▸ hs12)
    · exact h4.2 rfl
  obtain ⟨rz, hrz_pos, hrz⟩ := Metric.isOpen_iff.mp hCz_cl.isOpen_compl z hz_not_Cz
  obtain ⟨rw_, hrw_pos, hrw⟩ := Metric.isOpen_iff.mp hCw_cl.isOpen_compl w hw_not_Cw
  have hdzw_pos : 0 < dist z w := dist_pos.mpr hzw_ne
  obtain ⟨r, hr_pos, hzw_3r, hBz_Cz, hBw_Cw⟩ :
      ∃ r : ℝ, 0 < r ∧ 3 * r < dist z w ∧
        Disjoint (closedBall z r) Cz ∧ Disjoint (closedBall w r) Cw := by
    let r0 := min (min (rz / 2) (rw_ / 2)) (dist z w / 4)
    have hr0_pos : 0 < r0 := lt_min (lt_min (half_pos hrz_pos) (half_pos hrw_pos)) (by positivity)
    refine ⟨r0, hr0_pos, ?_, ?_, ?_⟩
    · have : r0 ≤ dist z w / 4 := min_le_right _ _; linarith
    · rw [Set.disjoint_left]
      intro p hp
      have h1 : p ∈ ball z rz := by
        rw [mem_closedBall] at hp; rw [mem_ball]
        have : r0 ≤ rz / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact hrz h1
    · rw [Set.disjoint_left]
      intro p hp
      have h1 : p ∈ ball w rw_ := by
        rw [mem_closedBall] at hp; rw [mem_ball]
        have : r0 ≤ rw_ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      exact hrw h1
  -- First entry into closedBall z r and last exit from closedBall w r for γa and γb
  have hγa0_out : γa 0 ∉ closedBall z r := fun h =>
    Set.disjoint_left.mp hBz_Cz h (Or.inl (Or.inl (Or.inl (Or.inl ⟨da.fst, γa.source.symm⟩))))
  have hγb0_out : γb 0 ∉ closedBall z r := fun h =>
    Set.disjoint_left.mp hBz_Cz h (Or.inl (Or.inl (Or.inl (Or.inl ⟨db.fst, γb.source.symm⟩))))
  have hγa1_out : γa 1 ∉ closedBall w r := fun h =>
    Set.disjoint_left.mp hBw_Cw h (Or.inl (Or.inl (Or.inl (Or.inl ⟨da.snd, γa.target.symm⟩))))
  have hγb1_out : γb 1 ∉ closedBall w r := fun h =>
    Set.disjoint_left.mp hBw_Cw h (Or.inl (Or.inl (Or.inl (Or.inl ⟨db.snd, γb.target.symm⟩))))
  obtain ⟨t1', ht1'_pos, ht1'_lt, hv0_dist, ha_bef⟩ := first_hit_ball hr_pos γa hγa0_out (t0 := t1) rfl
  obtain ⟨s1', hs1'_pos, hs1'_lt, hu0_dist, hb_bef⟩ := first_hit_ball hr_pos γb hγb0_out hz_eq.symm
  obtain ⟨t2'', ht2''_gt, ht2''_lt1, hv1_dist, ha_aft⟩ := last_hit_ball hr_pos γa hγa1_out (t0 := t2) rfl
  obtain ⟨s2'', hs2''_gt, hs2''_lt1, hu1_dist, hb_aft⟩ := last_hit_ball hr_pos γb hγb1_out hw_eq.symm
  set v0 : P := γa t1'
  set u0 : P := γb s1'
  set v1 : P := γa t2''
  set u1 : P := γb s2''
  have hvu0 : v0 ≠ u0 := by
    intro heq
    have hv0a : v0 ∈ F.inner a := by
      rw [← hda, inner_eq_arc_image]
      exact ⟨t1', ⟨ht1'_pos, lt_trans (lt_trans ht1'_lt ht12) ht2_lt1⟩, rfl⟩
    have hv0b : v0 ∈ F.inner b := by
      rw [heq, ← hdb, inner_eq_arc_image]
      exact ⟨s1', ⟨hs1'_pos, lt_trans (lt_trans hs1'_lt hs12) hs2_lt1⟩, rfl⟩
    have hv0_nez : v0 ≠ z := by intro h; rw [h, dist_self] at hv0_dist; linarith
    exact Set.disjoint_left.mp hBz_Cz (mem_closedBall.mpr hv0_dist.le) (Or.inr ⟨⟨hv0a, hv0b⟩, hv0_nez⟩)
  have hvu1 : v1 ≠ u1 := by
    intro heq
    have hv1a : v1 ∈ F.inner a := by
      rw [← hda, inner_eq_arc_image]
      exact ⟨t2'', ⟨lt_trans (lt_trans ht1_pos ht12) ht2''_gt, ht2''_lt1⟩, rfl⟩
    have hv1b : v1 ∈ F.inner b := by
      rw [heq, ← hdb, inner_eq_arc_image]
      exact ⟨s2'', ⟨lt_trans (lt_trans hs1_pos hs12) hs2''_gt, hs2''_lt1⟩, rfl⟩
    have hv1_new : v1 ≠ w := by intro h; rw [h, dist_self] at hv1_dist; linarith
    exact Set.disjoint_left.mp hBw_Cw (mem_closedBall.mpr hv1_dist.le) (Or.inr ⟨⟨hv1a, hv1b⟩, hv1_new⟩)
  -- Open tube U_tube = K_avoidᶜ
  let K_avoid : Set P :=
    K_bg ∪ γa '' Icc 0 t1' ∪ γa '' Icc t2'' 1 ∪ γb '' Icc 0 s1' ∪ γb '' Icc s2'' 1
  let U_tube : Set P := K_avoidᶜ
  have hU_open : IsOpen U_tube :=
    ((((hKbg_cmp.isClosed.union (isCompact_Icc.image γa.continuous).isClosed).union
      (isCompact_Icc.image γa.continuous).isClosed).union
      (isCompact_Icc.image γb.continuous).isClosed).union
      (isCompact_Icc.image γb.continuous).isClosed).isOpen_compl
  have hBz_U : ball z r ⊆ U_tube := by
    intro p hp hmem
    rcases hmem with ((((hbg | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact Set.disjoint_left.mp hBz_Cz (ball_subset_closedBall hp) (Or.inl (Or.inl (Or.inl hbg)))
    · rcases ht.2.eq_or_lt with rfl | hlt
      · rw [mem_ball] at hp; linarith
      · exact ha_bef t hlt (ball_subset_closedBall hp)
    · exact Set.disjoint_left.mp hBz_Cz (ball_subset_closedBall hp)
        (Or.inl (Or.inl (Or.inr ⟨t, ⟨le_trans ht2''_gt.le ht.1, ht.2⟩, rfl⟩)))
    · rcases hs.2.eq_or_lt with rfl | hlt
      · rw [mem_ball] at hp; linarith
      · exact hb_bef s hlt (ball_subset_closedBall hp)
    · exact Set.disjoint_left.mp hBz_Cz (ball_subset_closedBall hp)
        (Or.inl (Or.inr ⟨s, ⟨le_trans hs2''_gt.le hs.1, hs.2⟩, rfl⟩))
  have hBw_U : ball w r ⊆ U_tube := by
    intro p hp hmem
    rcases hmem with ((((hbg | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact Set.disjoint_left.mp hBw_Cw (ball_subset_closedBall hp) (Or.inl (Or.inl (Or.inl hbg)))
    · exact Set.disjoint_left.mp hBw_Cw (ball_subset_closedBall hp)
        (Or.inl (Or.inl (Or.inr ⟨t, ⟨ht.1, le_trans ht.2 ht1'_lt.le⟩, rfl⟩)))
    · rcases ht.1.eq_or_lt with rfl | hlt
      · rw [mem_ball] at hp; linarith
      · exact ha_aft t hlt (ball_subset_closedBall hp)
    · exact Set.disjoint_left.mp hBw_Cw (ball_subset_closedBall hp)
        (Or.inl (Or.inr ⟨s, ⟨hs.1, le_trans hs.2 hs1'_lt.le⟩, rfl⟩))
    · rcases hs.1.eq_or_lt with rfl | hlt
      · rw [mem_ball] at hp; linarith
      · exact hb_aft s hlt (ball_subset_closedBall hp)
  -- Subpath γ from z to w inside U_tube
  let γmid : unitInterval → P := fun θ => γa (Icc.convexComb t1 t2 θ)
  have hγmid_cont : Continuous γmid := γa.continuous.comp (by fun_prop)
  have hγmid_0 : γmid 0 = z := by simp [γmid, Icc.convexComb, z]
  have hγmid_1 : γmid 1 = w := by simp [γmid, Icc.convexComb, w]
  have hγmid_U : ∀ θ, γmid θ ∈ U_tube := by
    intro θ hmem
    set t : unitInterval := Icc.convexComb t1 t2 θ
    have ht_icc : t ∈ Icc t1 t2 := by
      constructor
      · change (t1 : ℝ) ≤ (1 - (θ : ℝ)) * (t1 : ℝ) + (θ : ℝ) * (t2 : ℝ)
        have hm := mul_le_mul_of_nonneg_left (show (t1 : ℝ) ≤ (t2 : ℝ) from ht12.le) θ.2.1
        linarith
      · change (1 - (θ : ℝ)) * (t1 : ℝ) + (θ : ℝ) * (t2 : ℝ) ≤ (t2 : ℝ)
        have hm := mul_le_mul_of_nonneg_left (show (t1 : ℝ) ≤ (t2 : ℝ) from ht12.le) (show 0 ≤ 1 - (θ : ℝ) by linarith [θ.2.2])
        linarith
    have ht_ioo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le ht1_pos ht_icc.1, lt_of_le_of_lt ht_icc.2 ht2_lt1⟩
    have hta : γa t ∈ F.inner a := by rw [← hda, inner_eq_arc_image]; exact ⟨t, ht_ioo, rfl⟩
    rcases hmem with ((((hbg | ⟨t', ht', heq⟩) | ⟨t', ht', heq⟩) | ⟨s', hs', heq⟩) | ⟨s', hs', heq⟩)
    · exact Set.disjoint_left.mp hmid_disj_bg ⟨t, ht_icc, rfl⟩ hbg
    · have : t' = t := F.arc_inj da heq
      exact not_lt_of_ge (le_trans ht_icc.1 (this ▸ ht'.2)) ht1'_lt
    · have : t' = t := F.arc_inj da heq
      exact not_lt_of_ge (le_trans (this ▸ ht'.1) ht_icc.2) ht2''_gt
    · have hs'_pos : (0 : ℝ) < (s' : ℝ) := by
        rcases (unitInterval.nonneg' (t := s')).eq_or_lt with h0 | hpos
        · exfalso; rw [← h0, Path.source] at heq; exact not_pos F hta ⟨db.fst, heq⟩
        · exact hpos
      have hs'_lt1 : (s' : ℝ) < 1 := lt_of_le_of_lt hs'.2 (lt_trans (lt_trans hs1'_lt hs12) hs2_lt1)
      have htb : γa t ∈ F.inner b := by
        rw [← hdb, inner_eq_arc_image]; exact ⟨s', ⟨hs'_pos, hs'_lt1⟩, heq⟩
      rcases ht_icc.1.eq_or_lt with h1 | h1
      · have : s' = s1 := F.arc_inj db (heq.trans ((congrArg γa h1.symm).trans hz_eq))
        exact not_lt_of_ge (this ▸ hs'.2) hs1'_lt
      · rcases ht_icc.2.eq_or_lt with h2 | h2
        · have : s' = s2 := F.arc_inj db (heq.trans ((congrArg γa h2).trans hw_eq))
          exact not_lt_of_ge (this ▸ hs'.2) (lt_trans hs1'_lt hs12)
        · exact hno_mid t h1 h2 htb
    · have hs'_lt1 : (s' : ℝ) < 1 := by
        rcases (unitInterval.le_one' (t := s')).eq_or_lt with h1 | hlt
        · exfalso; rw [h1, Path.target] at heq; exact not_pos F hta ⟨db.snd, heq⟩
        · exact hlt
      have hs'_pos : (0 : ℝ) < (s' : ℝ) := lt_of_lt_of_le (lt_trans (lt_trans hs1_pos hs12) hs2''_gt) hs'.1
      have htb : γa t ∈ F.inner b := by
        rw [← hdb, inner_eq_arc_image]; exact ⟨s', ⟨hs'_pos, hs'_lt1⟩, heq⟩
      rcases ht_icc.1.eq_or_lt with h1 | h1
      · have : s' = s1 := F.arc_inj db (heq.trans ((congrArg γa h1.symm).trans hz_eq))
        exact not_lt_of_ge (this ▸ hs'.1) (lt_trans hs12 hs2''_gt)
      · rcases ht_icc.2.eq_or_lt with h2 | h2
        · have : s' = s2 := F.arc_inj db (heq.trans ((congrArg γa h2).trans hw_eq))
          exact not_lt_of_ge (this ▸ hs'.1) hs2''_gt
        · exact hno_mid t h1 h2 htb
  -- Obtain parallel disjoint tube paths qa and qb
  obtain ⟨x0, x0', y0, y0', qa, qb, hx0_d, hx0'_d, hy0_d, hy0'_d,
      hx0_v0, hx0_u0, hx0'_v0, hx0'_u0, hx0_ne, hy0_v1, hy0_u1, hy0'_v1, hy0'_u1, hy0_ne,
      hside, hqa_inj, hqb_inj, hdisj_q, hqa_U, hqb_U, hqa_z, hqa_w, hqb_z, hqb_w⟩ :=
    exists_parallel_paths_between_spheres hr_pos hzw_3r hv0_dist hu0_dist hvu0 hv1_dist hu1_dist hvu1
      hU_open hBz_U hBw_U
      (fun h => h (Or.inl (Or.inl (Or.inl (Or.inr ⟨t1', ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩)))))
      (fun h => h (Or.inl (Or.inr ⟨s1', ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩)))
      (fun h => h (Or.inl (Or.inl (Or.inr ⟨t2'', ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩))))
      (fun h => h (Or.inr ⟨s2'', ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩))
      hγmid_cont hγmid_0 hγmid_1 hγmid_U
  -- Build rerouted 5-piece paths Pa and Pb
  obtain ⟨Pa, hPa_inj, hPa_rng⟩ := glue_five_pieces hr_pos hzw_3r γa (F.arc_inj da)
    ht1'_pos (lt_trans (lt_trans ht1'_lt ht12) ht2''_gt) ht2''_lt1
    hv0_dist hv1_dist hx0_d hx0_v0 hy0_d hy0_v1 hBz_U hBw_U
    (fun t ht h => h (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ⟨unitInterval.nonneg', ht⟩, rfl⟩)))))
    (fun t ht h => h (Or.inl (Or.inl (Or.inr ⟨t, ⟨ht, unitInterval.le_one'⟩, rfl⟩))))
    (fun t ht h => Set.disjoint_left.mp hBz_Cz h
      (Or.inl (Or.inl (Or.inr ⟨t, ⟨le_trans ht2''_gt.le ht, unitInterval.le_one'⟩, rfl⟩))))
    qa hqa_inj hqa_U hqa_z hqa_w
  obtain ⟨Pb, hPb_inj, hPb_rng⟩ := glue_five_pieces hr_pos hzw_3r γb (F.arc_inj db)
    hs1'_pos (lt_trans (lt_trans hs1'_lt hs12) hs2''_gt) hs2''_lt1
    hu0_dist hu1_dist hx0'_d hx0'_u0 hy0'_d hy0'_u1 hBz_U hBw_U
    (fun s hs h => h (Or.inl (Or.inr ⟨s, ⟨unitInterval.nonneg', hs⟩, rfl⟩)))
    (fun s hs h => h (Or.inr ⟨s, ⟨hs, unitInterval.le_one'⟩, rfl⟩))
    (fun s hs h => Set.disjoint_left.mp hBz_Cz h
      (Or.inl (Or.inr ⟨s, ⟨le_trans hs2''_gt.le hs, unitInterval.le_one'⟩, rfl⟩)))
    qb hqb_inj hqb_U hqb_z hqb_w
  -- Realize new drawing E with interiors bounded by A
  let Aa : Set P := γa '' Ioc 0 t1' ∪ segment ℝ v0 x0 ∪ range qa ∪ segment ℝ y0 v1 ∪ γa '' Ico t2'' 1
  let Ab : Set P := γb '' Ioc 0 s1' ∪ segment ℝ u0 x0' ∪ range qb ∪ segment ℝ y0' u1 ∪ γb '' Ico s2'' 1
  let A : Sym2 W → Set P := fun e => if e = a then Aa else if e = b then Ab else F.inner e
  have hPa_ok : ∀ p ∈ range Pa, p ≠ F.pos da.fst → p ≠ F.pos da.snd → p ∈ Aa ∧ p ∉ range F.pos := by
    intro p hp hne1 hne2
    rw [hPa_rng] at hp
    rcases hp with (((⟨t, ht, rfl⟩ | hseg1) | hpq) | hseg2) | ⟨t, ht, rfl⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne unitInterval.nonneg' (by intro h; rw [← h, γa.source] at hne1; exact hne1 rfl)
      have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (lt_trans (lt_trans ht1'_lt ht12) ht2_lt1)
      have hin : γa t ∈ F.inner a := by rw [← hda, inner_eq_arc_image]; exact ⟨t, ⟨ht_pos, ht_lt1⟩, rfl⟩
      refine ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ⟨ht_pos, ht.2⟩, rfl⟩))), not_pos F hin⟩
    · have hB := (convex_closedBall z r).segment_subset (mem_closedBall.mpr hv0_dist.le) (mem_closedBall.mpr hx0_d.le) hseg1
      exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hseg1))),
        fun hpos => Set.disjoint_left.mp hBz_Cz hB (Or.inl (Or.inl (Or.inl (Or.inl hpos))))⟩
    · exact ⟨Or.inl (Or.inl (Or.inr hpq)),
        fun hpos => hqa_U hpq (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hpos)))))⟩
    · have hB := (convex_closedBall w r).segment_subset (mem_closedBall.mpr hy0_d.le) (mem_closedBall.mpr hv1_dist.le) hseg2
      exact ⟨Or.inl (Or.inr hseg2),
        fun hpos => Set.disjoint_left.mp hBw_Cw hB (Or.inl (Or.inl (Or.inl (Or.inl hpos))))⟩
    · have ht_lt1 : t < 1 := lt_of_le_of_ne unitInterval.le_one' (by intro h; rw [h, γa.target] at hne2; exact hne2 rfl)
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans (lt_trans ht1_pos ht12) ht2''_gt) ht.1
      have hin : γa t ∈ F.inner a := by rw [← hda, inner_eq_arc_image]; exact ⟨t, ⟨ht_pos, ht_lt1⟩, rfl⟩
      refine ⟨Or.inr ⟨t, ⟨ht.1, ht_lt1⟩, rfl⟩, not_pos F hin⟩
  have hPb_ok : ∀ p ∈ range Pb, p ≠ F.pos db.fst → p ≠ F.pos db.snd → p ∈ Ab ∧ p ∉ range F.pos := by
    intro p hp hne1 hne2
    rw [hPb_rng] at hp
    rcases hp with (((⟨s, hs, rfl⟩ | hseg1) | hpq) | hseg2) | ⟨s, hs, rfl⟩
    · have hs_pos : 0 < s := lt_of_le_of_ne unitInterval.nonneg' (by intro h; rw [← h, γb.source] at hne1; exact hne1 rfl)
      have hs_lt1 : s < 1 := lt_of_le_of_lt hs.2 (lt_trans (lt_trans hs1'_lt hs12) hs2_lt1)
      have hin : γb s ∈ F.inner b := by rw [← hdb, inner_eq_arc_image]; exact ⟨s, ⟨hs_pos, hs_lt1⟩, rfl⟩
      refine ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨s, ⟨hs_pos, hs.2⟩, rfl⟩))), not_pos F hin⟩
    · have hB := (convex_closedBall z r).segment_subset (mem_closedBall.mpr hu0_dist.le) (mem_closedBall.mpr hx0'_d.le) hseg1
      exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hseg1))),
        fun hpos => Set.disjoint_left.mp hBz_Cz hB (Or.inl (Or.inl (Or.inl (Or.inl hpos))))⟩
    · exact ⟨Or.inl (Or.inl (Or.inr hpq)),
        fun hpos => hqb_U hpq (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hpos)))))⟩
    · have hB := (convex_closedBall w r).segment_subset (mem_closedBall.mpr hy0'_d.le) (mem_closedBall.mpr hu1_dist.le) hseg2
      exact ⟨Or.inl (Or.inr hseg2),
        fun hpos => Set.disjoint_left.mp hBw_Cw hB (Or.inl (Or.inl (Or.inl (Or.inl hpos))))⟩
    · have hs_lt1 : s < 1 := lt_of_le_of_ne unitInterval.le_one' (by intro h; rw [h, γb.target] at hne2; exact hne2 rfl)
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_trans (lt_trans hs1_pos hs12) hs2''_gt) hs.1
      have hin : γb s ∈ F.inner b := by rw [← hdb, inner_eq_arc_image]; exact ⟨s, ⟨hs_pos, hs_lt1⟩, rfl⟩
      refine ⟨Or.inr ⟨s, ⟨hs.1, hs_lt1⟩, rfl⟩, not_pos F hin⟩
  obtain ⟨E, _, hE_in⟩ := realize K F.pos F.pos_inj A (by
    intro d
    by_cases h1 : d.edge = a
    · have hd_cases : d = da ∨ d = da.symm := by
        rcases Sym2.eq_iff.mp (h1.trans hda.symm) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1a h1b)
        · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1a h1b)
      rcases hd_cases with rfl | rfl
      · exact ⟨Pa, hPa_inj, fun p hp hn1 hn2 => by
          simpa [A, hda] using hPa_ok p hp hn1 hn2⟩
      · exact ⟨Pa.symm, reverse_inj Pa hPa_inj, fun p hp hn1 hn2 => by
          have hp' : p ∈ range Pa := by rcases hp with ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩
          simpa [A, hda] using hPa_ok p hp' hn2 hn1⟩
    · by_cases h2 : d.edge = b
      · have hd_cases : d = db ∨ d = db.symm := by
          rcases Sym2.eq_iff.mp (h2.trans hdb.symm) with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h2a h2b)
          · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h2a h2b)
        rcases hd_cases with rfl | rfl
        · exact ⟨Pb, hPb_inj, fun p hp hn1 hn2 => by
            simpa [A, hab_ne.symm, hdb] using hPb_ok p hp hn1 hn2⟩
        · exact ⟨Pb.symm, reverse_inj Pb hPb_inj, fun p hp hn1 hn2 => by
            have hp' : p ∈ range Pb := by rcases hp with ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩
            simpa [A, hab_ne.symm, hdb] using hPb_ok p hp' hn2 hn1⟩
      · refine ⟨F.arc d, F.arc_inj d, fun p hp hn1 hn2 => ?_⟩
        rcases arc_parts F d p hp with he | he | he
        · exact (hn1 he).elim
        · exact (hn2 he).elim
        · exact ⟨by simp [A, h1, h2, he], not_pos F he⟩)
  -- Helper properties for the crossing classification
  have hB_disj : Disjoint (closedBall z r) (closedBall w r) := by
    rw [Set.disjoint_left]; intro p hpz hpw; rw [mem_closedBall] at hpz hpw
    have htri := dist_triangle z p w; rw [dist_comm z p] at htri; linarith
  have hseg_va_B : segment ℝ v0 x0 ⊆ closedBall z r :=
    (convex_closedBall z r).segment_subset (mem_closedBall.mpr hv0_dist.le) (mem_closedBall.mpr hx0_d.le)
  have hseg_ub_B : segment ℝ u0 x0' ⊆ closedBall z r :=
    (convex_closedBall z r).segment_subset (mem_closedBall.mpr hu0_dist.le) (mem_closedBall.mpr hx0'_d.le)
  have hseg_ya_B : segment ℝ y0 v1 ⊆ closedBall w r :=
    (convex_closedBall w r).segment_subset (mem_closedBall.mpr hy0_d.le) (mem_closedBall.mpr hv1_dist.le)
  have hseg_yb_B : segment ℝ y0' u1 ⊆ closedBall w r :=
    (convex_closedBall w r).segment_subset (mem_closedBall.mpr hy0'_d.le) (mem_closedBall.mpr hu1_dist.le)
  have hchords_z_disj : Disjoint (segment ℝ v0 x0) (segment ℝ u0 x0') :=
    seg_disjoint_of_same_side hside
  have hSnew_sub : (segment ℝ y0 v1 ∩ segment ℝ y0' u1).Subsingleton :=
    sphere_chords_subsingleton hy0_d hv1_dist hy0'_d hy0_v1 hy0_ne hy0'_v1.symm hy0'_u1
  have hother_bg : ∀ e ∈ K.edgeSet, e ≠ a → e ≠ b → F.inner e ⊆ K_bg := by
    intro e he hna hnb p hp
    obtain ⟨d, hd⟩ := mem_iUnion.mp hp
    obtain ⟨hde, t, _, rfl⟩ := mem_iUnion.mp hd
    exact Or.inr (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨hde.symm ▸ hna, hde.symm ▸ hnb⟩, t, rfl⟩⟩)
  have hAa_other : ∀ e ∈ K.edgeSet, e ≠ a → e ≠ b → Disjoint Aa (F.inner e) := by
    intro e he hna hnb
    rw [Set.disjoint_left]
    intro p hpa hpe
    have hpbg : p ∈ K_bg := hother_bg e he hna hnb hpe
    rcases hpa with (((⟨t, ht, rfl⟩ | hseg1) | hpq) | hseg2) | ⟨t, ht, rfl⟩
    · have h1 : γa t ∈ F.inner a := by
        rw [← hda, inner_eq_arc_image]; exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 (lt_trans (lt_trans ht1'_lt ht12) ht2_lt1)⟩, rfl⟩
      exact hnb (ha_only e ⟨ha_mem, he, hna.symm, γa t, h1, hpe⟩)
    · exact Set.disjoint_left.mp hBz_Cz (hseg_va_B hseg1) (Or.inl (Or.inl (Or.inl hpbg)))
    · exact hqa_U hpq (Or.inl (Or.inl (Or.inl (Or.inl hpbg))))
    · exact Set.disjoint_left.mp hBw_Cw (hseg_ya_B hseg2) (Or.inl (Or.inl (Or.inl hpbg)))
    · have h1 : γa t ∈ F.inner a := by
        rw [← hda, inner_eq_arc_image]; exact ⟨t, ⟨lt_of_lt_of_le (lt_trans (lt_trans ht1_pos ht12) ht2''_gt) ht.1, ht.2⟩, rfl⟩
      exact hnb (ha_only e ⟨ha_mem, he, hna.symm, γa t, h1, hpe⟩)
  have hAb_other : ∀ e ∈ K.edgeSet, e ≠ a → e ≠ b → ∀ p ∈ Ab, p ∈ F.inner e → p ∈ F.inner b := by
    intro e he hna hnb p hpb hpe
    have hpbg : p ∈ K_bg := hother_bg e he hna hnb hpe
    rcases hpb with (((⟨s, hs, rfl⟩ | hseg1) | hpq) | hseg2) | ⟨s, hs, rfl⟩
    · rw [← hdb, inner_eq_arc_image]
      exact ⟨s, ⟨hs.1, lt_of_le_of_lt hs.2 (lt_trans (lt_trans hs1'_lt hs12) hs2_lt1)⟩, rfl⟩
    · exact absurd (Or.inl (Or.inl (Or.inl hpbg))) (Set.disjoint_left.mp hBz_Cz (hseg_ub_B hseg1))
    · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl hpbg)))) (hqb_U hpq)
    · exact absurd (Or.inl (Or.inl (Or.inl hpbg))) (Set.disjoint_left.mp hBw_Cw (hseg_yb_B hseg2))
    · rw [← hdb, inner_eq_arc_image]
      exact ⟨s, ⟨lt_of_lt_of_le (lt_trans (lt_trans hs1_pos hs12) hs2''_gt) hs.1, hs.2⟩, rfl⟩
  have hAa_Ab : ∀ p ∈ Aa, p ∈ Ab →
      (p ∈ F.inner a ∩ F.inner b ∧ p ≠ z ∧ p ≠ w) ∨ p ∈ segment ℝ y0 v1 ∩ segment ℝ y0' u1 := by
    intro p hpa hpb
    have hta_in : ∀ t, (t ∈ Ioc 0 t1' ∨ t ∈ Ico t2'' 1) →
        γa t ∈ F.inner a ∧ γa t ≠ z ∧ γa t ≠ w := by
      intro t ht
      rcases ht with h1 | h2
      · refine ⟨by rw [← hda, inner_eq_arc_image]; exact ⟨t, ⟨h1.1, lt_of_le_of_lt h1.2 (lt_trans (lt_trans ht1'_lt ht12) ht2_lt1)⟩, rfl⟩,
          fun heq => not_lt_of_ge h1.2 ((F.arc_inj da heq).symm ▸ ht1'_lt),
          fun heq => not_lt_of_ge h1.2 ((F.arc_inj da heq).symm ▸ lt_trans ht1'_lt ht12)⟩
      · refine ⟨by rw [← hda, inner_eq_arc_image]; exact ⟨t, ⟨lt_of_lt_of_le (lt_trans (lt_trans ht1_pos ht12) ht2''_gt) h2.1, h2.2⟩, rfl⟩,
          fun heq => not_lt_of_ge h2.1 ((F.arc_inj da heq).symm ▸ lt_trans ht12 ht2''_gt),
          fun heq => not_lt_of_ge h2.1 ((F.arc_inj da heq).symm ▸ ht2''_gt)⟩
    have hsb_in : ∀ s, (s ∈ Ioc 0 s1' ∨ s ∈ Ico s2'' 1) → γb s ∈ F.inner b := by
      intro s hs
      rcases hs with h1 | h2
      · rw [← hdb, inner_eq_arc_image]; exact ⟨s, ⟨h1.1, lt_of_le_of_lt h1.2 (lt_trans (lt_trans hs1'_lt hs12) hs2_lt1)⟩, rfl⟩
      · rw [← hdb, inner_eq_arc_image]; exact ⟨s, ⟨lt_of_lt_of_le (lt_trans (lt_trans hs1_pos hs12) hs2''_gt) h2.1, h2.2⟩, rfl⟩
    have hK_a1 : ∀ t ∈ Ioc 0 t1', γa t ∈ K_avoid := fun t ht =>
      Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)))
    have hK_a2 : ∀ t ∈ Ico t2'' 1, γa t ∈ K_avoid := fun t ht =>
      Or.inl (Or.inl (Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩))
    have hK_b1 : ∀ s ∈ Ioc 0 s1', γb s ∈ K_avoid := fun s hs =>
      Or.inl (Or.inr ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)
    have hK_b2 : ∀ s ∈ Ico s2'' 1, γb s ∈ K_avoid := fun s hs =>
      Or.inr ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    rcases hpa with (((⟨t, ht, rfl⟩ | hseg1) | hpq) | hseg2) | ⟨t, ht, rfl⟩
    · rcases hpb with (((⟨s, hs, heq⟩ | hsb1) | hqb) | hsb2) | ⟨s, hs, heq⟩
      · obtain ⟨h1, h2, h3⟩ := hta_in t (Or.inl ht)
        exact Or.inl ⟨⟨h1, heq ▸ hsb_in s (Or.inl hs)⟩, h2, h3⟩
      · rcases mem_segment_sphere_cases hu0_dist hx0'_d hx0'_u0.symm hsb1 with heq | heq | hball
        · rcases ht.2.eq_or_lt with rfl | hlt
          · exact absurd heq hvu0
          · exact absurd (heq ▸ mem_closedBall.mpr hu0_dist.le) (ha_bef t hlt)
        · exact absurd (hK_a1 t ht) (heq ▸ hqb_U ⟨0, qb.source⟩)
        · exact absurd (hK_a1 t ht) (hBz_U hball)
      · exact absurd (hK_a1 t ht) (hqb_U hqb)
      · exact absurd (Or.inl (Or.inl (Or.inr ⟨t, ⟨ht.1.le, le_trans ht.2 ht1'_lt.le⟩, rfl⟩)))
          (Set.disjoint_left.mp hBw_Cw (hseg_yb_B hsb2))
      · obtain ⟨h1, h2, h3⟩ := hta_in t (Or.inl ht)
        exact Or.inl ⟨⟨h1, heq ▸ hsb_in s (Or.inr hs)⟩, h2, h3⟩
    · rcases hpb with (((⟨s, hs, rfl⟩ | hsb1) | hqb) | hsb2) | ⟨s, hs, rfl⟩
      · rcases mem_segment_sphere_cases hv0_dist hx0_d hx0_v0.symm hseg1 with heq | heq | hball
        · rcases hs.2.eq_or_lt with rfl | hlt
          · exact absurd heq.symm hvu0
          · exact absurd (heq ▸ mem_closedBall.mpr hv0_dist.le) (hb_bef s hlt)
        · exact absurd (hK_b1 s hs) (heq ▸ hqa_U ⟨0, qa.source⟩)
        · exact absurd (hK_b1 s hs) (hBz_U hball)
      · exact absurd hsb1 (Set.disjoint_left.mp hchords_z_disj hseg1)
      · by_cases hx' : p = x0'
        · exact absurd (hx' ▸ right_mem_segment ℝ u0 x0') (Set.disjoint_left.mp hchords_z_disj hseg1)
        · exact absurd (hseg_va_B hseg1) (hqb_z p hqb hx')
      · exact absurd (hseg_yb_B hsb2) (Set.disjoint_left.mp hB_disj (hseg_va_B hseg1))
      · exact absurd (Or.inl (Or.inr ⟨s, ⟨le_trans hs2''_gt.le hs.1, hs.2.le⟩, rfl⟩))
          (Set.disjoint_left.mp hBz_Cz (hseg_va_B hseg1))
    · rcases hpb with (((⟨s, hs, rfl⟩ | hsb1) | hqb) | hsb2) | ⟨s, hs, rfl⟩
      · exact absurd (hK_b1 s hs) (hqa_U hpq)
      · by_cases hx : p = x0
        · exact absurd hsb1 (Set.disjoint_left.mp hchords_z_disj (hx ▸ right_mem_segment ℝ v0 x0))
        · exact absurd (hseg_ub_B hsb1) (hqa_z p hpq hx)
      · exact absurd hqb (Set.disjoint_left.mp hdisj_q hpq)
      · by_cases hy : p = y0
        · rcases mem_segment_sphere_cases hy0'_d hu1_dist hy0'_u1 (hy ▸ hsb2) with heq | heq | hball
          · exact absurd heq hy0_ne
          · exact absurd heq hy0_u1
          · rw [mem_ball] at hball; linarith
        · exact absurd (hseg_yb_B hsb2) (hqa_w p hpq hy)
      · exact absurd (hK_b2 s hs) (hqa_U hpq)
    · rcases hpb with (((⟨s, hs, rfl⟩ | hsb1) | hqb) | hsb2) | ⟨s, hs, rfl⟩
      · exact absurd (Or.inl (Or.inr ⟨s, ⟨hs.1.le, le_trans hs.2 hs1'_lt.le⟩, rfl⟩))
          (Set.disjoint_left.mp hBw_Cw (hseg_ya_B hseg2))
      · exact absurd (hseg_ya_B hseg2) (Set.disjoint_left.mp hB_disj (hseg_ub_B hsb1))
      · by_cases hy' : p = y0'
        · rcases mem_segment_sphere_cases hy0_d hv1_dist hy0_v1 (hy' ▸ hseg2) with heq | heq | hball
          · exact absurd heq.symm hy0_ne
          · exact absurd heq hy0'_v1
          · rw [mem_ball] at hball; linarith
        · exact absurd (hseg_ya_B hseg2) (hqb_w p hqb hy')
      · exact Or.inr ⟨hseg2, hsb2⟩
      · rcases mem_segment_sphere_cases hy0_d hv1_dist hy0_v1 hseg2 with heq | heq | hball
        · exact absurd (hK_b2 s hs) (heq ▸ hqa_U ⟨1, qa.target⟩)
        · rcases hs.1.eq_or_lt with rfl | hlt
          · exact absurd heq.symm hvu1
          · exact absurd (heq ▸ mem_closedBall.mpr hv1_dist.le) (hb_aft s hlt)
        · exact absurd (hK_b2 s hs) (hBw_U hball)
    · rcases hpb with (((⟨s, hs, heq⟩ | hsb1) | hqb) | hsb2) | ⟨s, hs, heq⟩
      · obtain ⟨h1, h2, h3⟩ := hta_in t (Or.inr ht)
        exact Or.inl ⟨⟨h1, heq ▸ hsb_in s (Or.inl hs)⟩, h2, h3⟩
      · exact absurd (Or.inl (Or.inl (Or.inr ⟨t, ⟨le_trans ht2''_gt.le ht.1, ht.2.le⟩, rfl⟩)))
          (Set.disjoint_left.mp hBz_Cz (hseg_ub_B hsb1))
      · exact absurd (hK_a2 t ht) (hqb_U hqb)
      · rcases mem_segment_sphere_cases hy0'_d hu1_dist hy0'_u1 hsb2 with heq | heq | hball
        · exact absurd (hK_a2 t ht) (heq ▸ hqb_U ⟨1, qb.target⟩)
        · rcases ht.1.eq_or_lt with rfl | hlt
          · exact absurd heq hvu1
          · exact absurd (heq ▸ mem_closedBall.mpr hu1_dist.le) (ha_aft t hlt)
        · exact absurd (hK_a2 t ht) (hBw_U hball)
      · obtain ⟨h1, h2, h3⟩ := hta_in t (Or.inr ht)
        exact Or.inl ⟨⟨h1, heq ▸ hsb_in s (Or.inr hs)⟩, h2, h3⟩
  -- Apply reroute_count_drop
  refine ⟨E, reroute_count_drop F E hF hab hzw_ne hz_in hw_in hSnew_sub ?_⟩
  intro e1 e2 p ⟨he1, he2, hne, hp1, hp2⟩
  have hA1 : p ∈ A e1 := hE_in e1 hp1
  have hA2 : p ∈ A e2 := hE_in e2 hp2
  by_cases h1a : e1 = a
  · subst h1a
    by_cases h2b : e2 = b
    · subst h2b
      simp only [A, ↓reduceIte, hab_ne.symm] at hA1 hA2
      rcases hAa_Ab p hA1 hA2 with ⟨hFab, hne_z, hne_w⟩ | hpS
      · left; exact ⟨⟨he1, he2, hne, hFab⟩, fun h => hne_z (congrArg (fun x => x.2.2) h),
          fun h => hab_ne (congrArg Prod.fst h), fun h => hne_w (congrArg (fun x => x.2.2) h),
          fun h => hab_ne (congrArg Prod.fst h)⟩
      · right; exact ⟨Or.inl ⟨rfl, rfl⟩, hpS⟩
    · simp only [A, ↓reduceIte, hne.symm, h2b] at hA1 hA2
      exact absurd hA2 (Set.disjoint_left.mp (hAa_other e2 he2 hne.symm h2b) hA1)
  · by_cases h1b : e1 = b
    · subst h1b
      by_cases h2a : e2 = a
      · subst h2a
        simp only [A, ↓reduceIte, hab_ne.symm] at hA1 hA2
        rcases hAa_Ab p hA2 hA1 with ⟨hFab, hne_z, hne_w⟩ | hpS
        · left; exact ⟨⟨he1, he2, hne, hFab.2, hFab.1⟩, fun h => hab_ne.symm (congrArg Prod.fst h),
            fun h => hne_z (congrArg (fun x => x.2.2) h), fun h => hab_ne.symm (congrArg Prod.fst h),
            fun h => hne_w (congrArg (fun x => x.2.2) h)⟩
        · right; exact ⟨Or.inr ⟨rfl, rfl⟩, hpS⟩
      · simp only [A, ↓reduceIte, hab_ne.symm, h2a, hne.symm] at hA1 hA2
        have hpb := hAb_other e2 he2 h2a hne.symm p hA1 hA2
        left; exact ⟨⟨he1, he2, hne, hpb, hA2⟩, fun h => hab_ne.symm (congrArg Prod.fst h),
          fun h => h2a (congrArg (fun x => x.2.1) h), fun h => hab_ne.symm (congrArg Prod.fst h),
          fun h => h2a (congrArg (fun x => x.2.1) h)⟩
    · by_cases h2a : e2 = a
      · subst h2a
        simp only [A, ↓reduceIte, h1a, h1b] at hA1 hA2
        exact absurd hA1 (Set.disjoint_left.mp (hAa_other e1 he1 h1a h1b) hA2)
      · by_cases h2b : e2 = b
        · subst h2b
          simp only [A, ↓reduceIte, h1a, h1b, hab_ne.symm] at hA1 hA2
          have hpb := hAb_other e1 he1 h1a h1b p hA2 hA1
          left; exact ⟨⟨he1, he2, hne, hA1, hpb⟩, fun h => h1a (congrArg Prod.fst h),
            fun h => h1b (congrArg Prod.fst h), fun h => h1a (congrArg Prod.fst h),
            fun h => h1b (congrArg Prod.fst h)⟩
        · simp only [A, h1a, h1b, h2a, h2b, ↓reduceIte] at hA1 hA2
          left; exact ⟨⟨he1, he2, hne, hA1, hA2⟩, fun h => h1a (congrArg Prod.fst h),
            fun h => h1b (congrArg Prod.fst h), fun h => h1a (congrArg Prod.fst h),
            fun h => h1b (congrArg Prod.fst h)⟩

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1

theorem OMA.solution : OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2.H1 := by
  classical
  intro V _ G J _ K _ F hF _ _ _ hrep
  rcases hrep with ⟨a, b, hab, ha_only, htwo⟩
  exact OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2_H1.crossing_reroute_step K F hF hab ha_only htwo
