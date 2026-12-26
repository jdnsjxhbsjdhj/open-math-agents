import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H2

open Set Topology AffineMap

abbrev Disc := Metric.closedBall (0 : ℂ) 1

noncomputable def point (t : ℝ) : Disc := ⟨t.fourierChar, t.fourierChar.2.le⟩

def polygonRel {n : ℕ} (partner : Fin n → Fin n) (u v : Disc) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧ v = point (((partner i).val + 1 - t.val) / n)

noncomputable def midpoint {n : ℕ} (i : Fin n) : Disc := point ((i.val + 1 / 2 : ℝ) / n)

private theorem point_injOn : InjOn point (Ico (0 : ℝ) 1) := by
  intro s hs t ht h
  have hp : 0 < 2 * Real.pi := by positivity
  have hh : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
    Subtype.ext (congrArg (fun z : Disc => (z : ℂ)) h)
  have hm (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      2 * Real.pi * r ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨mul_nonneg hp.le hr.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 hp⟩
  exact mul_left_cancel₀ hp.ne' (Circle.exp_injOn_Ico (by simp) (hm s hs) (hm t ht) hh)

private theorem point_eq_one : point 1 = point 0 := by
  apply Subtype.ext
  change (Circle.exp (2 * Real.pi * 1) : ℂ) = (Circle.exp (2 * Real.pi * 0) : ℂ)
  simp

private theorem polygonRel_symm {n : ℕ} {p : Fin n → Fin n} (hp : Function.Involutive p) :
    ∀ ⦃a b : Disc⦄, polygonRel p a b → polygonRel p b a := by
  rintro _ _ ⟨i, t, rfl, rfl⟩
  refine ⟨p i, ⟨1 - t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩, ?_, ?_⟩
  · congr 1
    dsimp
    ring
  · rw [hp i]
    congr 1
    dsimp
    ring

private theorem polygonRel_midpoint {n : ℕ} {p : Fin n → Fin n} {i : Fin n} {v : Disc}
    (h : polygonRel p (midpoint i) v) : v = midpoint (p i) := by
  obtain ⟨j, t, heq, hv⟩ := h
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have him : ((i.val + 1 / 2 : ℝ) / n) ∈ Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_lt_iff₀ hn).mpr ?_⟩
    linarith
  have hjm : ((j.val + t.val) / n) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hn.le,
      (div_le_iff₀ hn).mpr (by linarith [t.property.2])⟩
  change point ((i.val + 1 / 2 : ℝ) / n) = point ((j.val + t.val) / n) at heq
  have hjlt : ((j.val + t.val) / n) < 1 := by
    rcases lt_or_eq_of_le hjm.2 with h | h
    · exact h
    · rw [h, point_eq_one] at heq
      have hz := point_injOn him ⟨le_rfl, zero_lt_one⟩ heq
      have hpos : 0 < (i.val + 1 / 2 : ℝ) / n := by positivity
      exact (hpos.ne' hz).elim
  have heq' := point_injOn him ⟨hjm.1, hjlt⟩ heq
  have hnum : (i.val : ℝ) + 1 / 2 = j.val + t.val := by
    simpa [div_eq_div_iff hn.ne' hn.ne', mul_left_inj' hn.ne', mul_right_inj' hn.ne'] using heq'
  have hij : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      linarith [t.property.1]
    · exact h
    · have hcast : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      linarith [t.property.2]
  subst j
  have ht : t.val = 1 / 2 := by linarith
  rw [hv, ht, midpoint]
  congr 1
  ring

/-- The quotient fiber over an edge midpoint consists of that midpoint and its partner. -/
theorem midpoint_quot_fiber {n : ℕ} {p : Fin n → Fin n} (hp : Function.Involutive p)
    (i : Fin n) (v : Disc) :
    Quot.mk (polygonRel p) v = Quot.mk (polygonRel p) (midpoint i) ↔
      v = midpoint i ∨ v = midpoint (p i) := by
  have closed_under {a b : Disc} (hr : polygonRel p a b) :
      (a = midpoint i ∨ a = midpoint (p i)) → (b = midpoint i ∨ b = midpoint (p i)) := by
    rintro (rfl | rfl)
    · exact Or.inr (polygonRel_midpoint hr)
    · exact Or.inl ((polygonRel_midpoint hr).trans (congrArg midpoint (hp i)))
  have step {a b : Disc} (h : Relation.EqvGen (polygonRel p) a b) :
      (a = midpoint i ∨ a = midpoint (p i)) ↔ (b = midpoint i ∨ b = midpoint (p i)) := by
    induction h with
    | rel _ _ hr => exact ⟨closed_under hr, closed_under (polygonRel_symm hp hr)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun h => (step (Quot.eqvGen_exact h)).mpr (Or.inl rfl), ?_⟩
  rintro (rfl | rfl)
  · rfl
  · symm
    apply Quot.sound
    refine ⟨i, ⟨1 / 2, by norm_num⟩, rfl, ?_⟩
    unfold midpoint
    congr 1
    dsimp
    ring


def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private theorem cross_circle_sub (a b c : ℝ) :
    cross ((Circle.exp b : ℂ) - Circle.exp a) ((Circle.exp c : ℂ) - Circle.exp a) =
      Real.sin (c - b) + Real.sin (b - a) - Real.sin (c - a) := by
  simp only [cross, Complex.sub_re, Complex.sub_im, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
  ring

private theorem sin_sum_gap (x y : ℝ) :
    Real.sin x + Real.sin y - Real.sin (x + y) =
      4 * Real.sin (x / 2) * Real.sin (y / 2) * Real.sin ((x + y) / 2) := by
  have hs : Real.sin (x + y) =
      2 * Real.sin ((x + y) / 2) * Real.cos ((x + y) / 2) := by
    rw [← Real.sin_two_mul, show 2 * ((x + y) / 2) = x + y by ring]
  have hc : Real.cos ((x - y) / 2) - Real.cos ((x + y) / 2) =
      2 * Real.sin (x / 2) * Real.sin (y / 2) := by
    rw [Real.cos_sub_cos, show (((x - y) / 2 + (x + y) / 2) / 2) = x / 2 by ring,
      show (((x - y) / 2 - (x + y) / 2) / 2) = -(y / 2) by ring, Real.sin_neg]
    ring
  rw [Real.sin_add_sin, hs]
  calc
    _ = 2 * Real.sin ((x + y) / 2) *
        (Real.cos ((x - y) / 2) - Real.cos ((x + y) / 2)) := by ring
    _ = _ := by rw [hc]; ring

/-- Three points in counterclockwise order have positive signed area. -/
theorem circle_triple_positive (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hca : c < a + 2 * Real.pi) :
    0 < cross ((Circle.exp b : ℂ) - Circle.exp a) ((Circle.exp c : ℂ) - Circle.exp a) := by
  rw [cross_circle_sub, show c - a = (c - b) + (b - a) by ring, sin_sum_gap]
  have hs₁ : 0 < Real.sin ((c - b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₂ : 0 < Real.sin ((b - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₃ : 0 < Real.sin (((c - b) + (b - a)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Interlaced endpoints lie on opposite sides of either chord. -/
theorem circle_chord_opposite_sides (a b c d : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * Real.pi) :
    cross ((Circle.exp c : ℂ) - Circle.exp a) ((Circle.exp b : ℂ) - Circle.exp a) < 0 ∧
    0 < cross ((Circle.exp c : ℂ) - Circle.exp a) ((Circle.exp d : ℂ) - Circle.exp a) := by
  refine ⟨?_, circle_triple_positive a c d (hab.trans hbc) hcd hda⟩
  have h := circle_triple_positive a b c hab hbc (hcd.trans hda)
  have hswap (u v : ℂ) : cross u v = -cross v u := by unfold cross; ring
  rw [hswap]
  exact neg_lt_zero.mpr h


def seam (a b : unitInterval) : Prop :=
  a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

private theorem exp_eq_iff_seam (a b : unitInterval) :
    Circle.exp (2 * Real.pi * a.val) = Circle.exp (2 * Real.pi * b.val) ↔ seam a b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
    have hπ : 0 < 2 * Real.pi := by positivity
    have hlin : a.val = b.val + (k : ℝ) := by nlinarith
    have hbdd : (-1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 := by
      have ha := a.property
      have hb := b.property
      exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have hkCases : k = -1 ∨ k = 0 ∨ k = 1 := by
      have hlo : (-1 : ℤ) ≤ k := by exact_mod_cast hbdd.1
      have hhi : k ≤ 1 := by exact_mod_cast hbdd.2
      omega
    rcases hkCases with rfl | rfl | rfl
    · right; left
      norm_num at hlin
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change a.val = 0
        linarith [a.property.1, b.property.2]
      · change b.val = 1
        linarith [a.property.1, b.property.2]
    · left
      apply Subtype.ext
      simpa using hlin
    · right; right
      norm_num at hlin
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change a.val = 1
        linarith [a.property.2, b.property.1]
      · change b.val = 0
        linarith [a.property.2, b.property.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private theorem exp_unitInterval_surjective :
    Function.Surjective (fun a : unitInterval => Circle.exp (2 * Real.pi * a.val)) := by
  intro z
  obtain ⟨t, ht, htz⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  have hπ : 0 < 2 * Real.pi := by positivity
  have harg : -Real.pi < t ∧ t ≤ Real.pi := ht
  by_cases h : 0 ≤ t
  · refine ⟨⟨t / (2 * Real.pi), div_nonneg h hπ.le, ?_⟩, ?_⟩
    · exact (div_le_iff₀ hπ).mpr (by linarith [harg.2, Real.pi_pos])
    · change Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = z
      rw [mul_div_cancel₀ t hπ.ne']
      exact htz
  · refine ⟨⟨(t + 2 * Real.pi) / (2 * Real.pi), ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [harg.1, Real.pi_pos]) hπ.le
    · exact (div_le_iff₀ hπ).mpr (by linarith)
    · change Circle.exp (2 * Real.pi * ((t + 2 * Real.pi) / (2 * Real.pi))) = z
      rw [mul_div_cancel₀ (t + 2 * Real.pi) hπ.ne', Circle.exp_add_two_pi]
      exact htz

private theorem norm_point (t : ℝ) : ‖(point t : ℂ)‖ = 1 :=
  Circle.norm_coe t.fourierChar

private theorem interior_fiber {n : ℕ} {p : Fin n → Fin n} {v x : Disc} (hv : ‖(v : ℂ)‖ < 1)
    (h : Quot.mk (polygonRel p) x = Quot.mk (polygonRel p) v) : x = v := by
  have step {a b : Disc} (hr : Relation.EqvGen (polygonRel p) a b) : a = v ↔ b = v := by
    induction hr with
    | rel _ _ hr =>
      obtain ⟨i, t, rfl, rfl⟩ := hr
      constructor <;> intro heq <;>
        have hnorm := congrArg (fun z : Disc => ‖(z : ℂ)‖) heq <;>
        rw [norm_point] at hnorm <;> linarith
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (step (Quot.eqvGen_exact h)).mpr rfl

private theorem cross_vanishes_on_lineMap (a b : ℂ) (t : ℝ) :
    cross (b - a) (lineMap a b t - a) = 0 := by
  simp only [lineMap_apply_module', cross, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im]
  ring

private theorem chord_from_line {a b x : ℂ} (hab : a ≠ b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ ≤ 1)
    (hz : cross (b - a) (x - a) = 0) :
    ∃ t : unitInterval, lineMap a b t.val = x := by
  have hn : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm := Complex.normSq_pos.mpr hn
  let w := (x - a) / (b - a)
  have hwi : w.im = 0 := by
    dsimp [w]
    rw [Complex.div_im, ← sub_div]
    have hnum : (x - a).im * (b - a).re - (x - a).re * (b - a).im = 0 := by
      simpa [cross, mul_comm] using hz
    rw [hnum, zero_div]
  have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hwi)
  have hx' : lineMap a b w.re = x := by
    rw [lineMap_apply_module']
    change (w.re : ℂ) * (b - a) + a = x
    rw [← hw, div_mul_cancel₀ _ hn, sub_add_cancel]
  let t := w.re
  have hnsq :
      Complex.normSq (lineMap a b t) =
        (1 - t) * Complex.normSq a + t * Complex.normSq b -
          t * (1 - t) * Complex.normSq (b - a) := by
    simp only [lineMap_apply_module', Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im]
    ring
  have hnx : Complex.normSq x ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg x]
  rw [Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq b, ha, hb, one_pow, hx'] at hnsq
  have ht : 0 ≤ t * (1 - t) := by
    by_contra! hneg
    have hm := mul_neg_of_neg_of_pos hneg hnorm
    linarith
  have hlo : 0 ≤ t := by
    by_contra! hneg
    exact (mul_neg_of_neg_of_pos hneg (by linarith : 0 < 1 - t)).not_ge ht
  have hhi : t ≤ 1 := by
    by_contra! hgt
    exact (mul_neg_of_pos_of_neg (by linarith : 0 < t) (by linarith : 1 - t < 0)).not_ge ht
  exact ⟨⟨t, hlo, hhi⟩, hx'⟩

private theorem convex_chord_side (a b : ℂ) (sgn : ℝ) :
    Convex ℝ ({x : ℂ | sgn * cross (b - a) (x - a) < 0}) := by
  intro x hx y hy u v hu hv huv
  have hlin :
      sgn * cross (b - a) (u • x + v • y - a) =
        u * (sgn * cross (b - a) (x - a)) + v * (sgn * cross (b - a) (y - a)) := by
    simp only [cross, Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
      Complex.sub_im, Complex.sub_re]
    linear_combination (sgn * ((b.re - a.re) * a.im - (b.im - a.im) * a.re)) * huv
  change sgn * cross (b - a) (x - a) < 0 at hx
  change sgn * cross (b - a) (y - a) < 0 at hy
  change sgn * cross (b - a) (u • x + v • y - a) < 0
  rw [hlin]
  rcases lt_or_eq_of_le hu with hp | hz
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp hx) (mul_nonpos_of_nonneg_of_nonpos hv hy.le)
  · have hv' : 0 < v := by linarith
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu hx.le) (mul_neg_of_pos_of_neg hv' hy)

private theorem side_connected {a b : ℂ} {sgn : ℝ} (w : Disc)
    (hw : sgn * cross (b - a) ((w : ℂ) - a) < 0) :
    IsConnected {z : Disc | sgn * cross (b - a) ((z : ℂ) - a) < 0} := by
  let W := Metric.closedBall (0 : ℂ) 1 ∩ {z | sgn * cross (b - a) (z - a) < 0}
  have hc : Convex ℝ W := (convex_closedBall _ _).inter (convex_chord_side a b sgn)
  have hn : W.Nonempty := ⟨w, w.property, hw⟩
  have h := (hc.isConnected hn).preimage_of_isClosedMap
    Subtype.val_injective Metric.isClosed_closedBall.isClosedMap_subtype_val
    (fun z hz => ⟨⟨z, hz.1⟩, rfl⟩)
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨z.property, hz⟩, fun hz => hz.2⟩

/-- The image of the interlaced chord is an embedded circle with connected complement. -/
theorem nonseparating_polygon_circle {n : ℕ} (p : Fin n → Fin n)
    [T2Space (Quot (polygonRel p))] (hp : Function.Involutive p)
    (i j : Fin n) (hij : i < j) (hji' : j < p i) (hi'j' : p i < p j) :
    ∃ α : Circle → Quot (polygonRel p), IsEmbedding α ∧ IsConnected (range α)ᶜ := by
  let q := Quot.mk (polygonRel p)
  let A := midpoint i
  let B := midpoint (p i)
  let C := midpoint j
  let D := midpoint (p j)
  let a := (A : ℂ)
  let b := (B : ℂ)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let θ (k : Fin n) : ℝ := 2 * Real.pi * ((k.val + 1 / 2 : ℝ) / n)
  have θ_lt : StrictMono θ := by
    intro k l hkl
    have hh : (k.val : ℝ) < l.val := by exact_mod_cast hkl
    dsimp [θ]
    exact mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hn).mpr (by linarith)) (by positivity)
  have θ_mem (k : Fin n) : θ k ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    refine ⟨by dsimp [θ]; positivity, ?_⟩
    dsimp [θ]
    have hangle : ((k.val : ℝ) + 1 / 2) / n < 1 := (div_lt_iff₀ hn).mpr (by linarith)
    exact (mul_lt_mul_of_pos_left hangle (by positivity : 0 < 2 * Real.pi)).trans_eq (mul_one _)
  have hmid (k : Fin n) : (midpoint k : ℂ) = Circle.exp (θ k) := rfl
  have hab : a ≠ b := by
    change (midpoint i : ℂ) ≠ (midpoint (p i) : ℂ)
    rw [hmid, hmid]
    intro heq
    have hh : Circle.exp (θ i) = Circle.exp (θ (p i)) := Subtype.ext heq
    exact (θ_lt (hij.trans hji')).ne
      (Circle.exp_injOn_Ico (by simp)
        (Ioo_subset_Ico_self (θ_mem i)) (Ioo_subset_Ico_self (θ_mem (p i))) hh)
  let L (z : Disc) := cross (b - a) ((z : ℂ) - a)
  have hC : L C < 0 := by
    have h := (circle_chord_opposite_sides (θ i) (θ j) (θ (p i)) (θ (p j))
      (θ_lt hij) (θ_lt hji') (θ_lt hi'j') (by linarith [(θ_mem i).1, (θ_mem (p j)).2])).1
    simpa only [L, C, a, b, A, B, hmid] using h
  have hD : 0 < L D := by
    have h := (circle_chord_opposite_sides (θ i) (θ j) (θ (p i)) (θ (p j))
      (θ_lt hij) (θ_lt hji') (θ_lt hi'j') (by linarith [(θ_mem i).1, (θ_mem (p j)).2])).2
    simpa only [L, D, a, b, A, B, hmid] using h
  let f (t : unitInterval) : Disc := ⟨lineMap a b t.val,
    (convex_closedBall (0 : ℂ) 1).segment_subset A.property B.property
      (by rw [segment_eq_image_lineMap]; exact ⟨t.val, t.property, rfl⟩)⟩
  have f0 : f 0 = A := Subtype.ext (lineMap_apply_zero ..)
  have f1 : f 1 = B := Subtype.ext (lineMap_apply_one ..)
  have hfL (t) : L (f t) = 0 := cross_vanishes_on_lineMap a b t.val
  have hLA : L A = 0 := by rw [← f0, hfL]
  have hLB : L B = 0 := by rw [← f1, hfL]
  have hfI : Function.Injective f := fun _ _ h =>
    Subtype.ext ((lineMap_injective ℝ hab) (congrArg Subtype.val h))
  have hfin {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1) : ‖(f t : ℂ)‖ < 1 := by
    have hh : (f t : ℂ) ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨t.val, ⟨?_, ?_⟩, rfl⟩
      · exact lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm))
      · exact lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))
    simpa using openSegment_subset_ball_of_ne A.property B.property hab hh
  have hAB : q B = q A := (midpoint_quot_fiber hp i B).mpr (Or.inr rfl)
  have hCD : q D = q C := (midpoint_quot_fiber hp j D).mpr (Or.inr rfl)
  have hqf_fiber {z : Disc} {t : unitInterval} (h : q z = q (f t)) : L z = 0 := by
    by_cases ht0 : t = 0
    · subst t
      rw [f0] at h
      rcases (midpoint_quot_fiber hp i z).mp h with hz | hz
      · exact hz ▸ hLA
      · exact hz ▸ hLB
    by_cases ht1 : t = 1
    · subst t
      rw [f1] at h
      rcases (midpoint_quot_fiber hp i z).mp (h.trans hAB) with hz | hz
      · exact hz ▸ hLA
      · exact hz ▸ hLB
    exact (interior_fiber (hfin ht0 ht1) h) ▸ hfL t
  have hseam (s t : unitInterval) : q (f s) = q (f t) ↔ seam s t := by
    constructor
    · intro h
      by_cases ht0 : t = 0
      · subst t
        rw [f0] at h
        rcases (midpoint_quot_fiber hp i (f s)).mp h with h | h
        · exact Or.inl (hfI (h.trans f0.symm))
        · exact Or.inr (Or.inr ⟨hfI (h.trans f1.symm), rfl⟩)
      by_cases ht1 : t = 1
      · subst t
        rw [f1] at h
        rcases (midpoint_quot_fiber hp i (f s)).mp (h.trans hAB) with h | h
        · exact Or.inr (Or.inl ⟨hfI (h.trans f0.symm), rfl⟩)
        · exact Or.inl (hfI (h.trans f1.symm))
      exact Or.inl (hfI (interior_fiber (hfin ht0 ht1) h))
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · rw [f0, f1, hAB]
      · rw [f0, f1, hAB]
  let exp1 : C(unitInterval, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t.val),
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hExpQ : IsQuotientMap exp1 :=
    IsQuotientMap.of_surjective_continuous exp_unitInterval_surjective exp1.continuous
  have hfC : Continuous f := by
    apply Continuous.subtype_mk
    exact (Path.segment a b).continuous
  let g : C(unitInterval, Quot (polygonRel p)) :=
    ⟨q ∘ f, continuous_quot_mk.comp hfC⟩
  let hg : Function.FactorsThrough g exp1 :=
    fun _ _ h => (hseam _ _).mpr ((exp_eq_iff_seam ..).mp h)
  let α : C(Circle, Quot (polygonRel p)) := hExpQ.lift g hg
  have hα (t : unitInterval) : α (exp1 t) = q (f t) :=
    ContinuousMap.congr_fun (hExpQ.lift_comp g hg) t
  have hInj : Function.Injective α := by
    intro x y h
    obtain ⟨s, rfl⟩ := hExpQ.surjective x
    obtain ⟨t, rfl⟩ := hExpQ.surjective y
    rw [hα, hα] at h
    exact (exp_eq_iff_seam ..).mpr ((hseam _ _).mp h)
  refine ⟨α, (α.continuous.isClosedEmbedding hInj).isEmbedding, ?_⟩
  let U := {z : Disc | (-1 : ℝ) * L z < 0}
  let W := {z : Disc | (1 : ℝ) * L z < 0}
  have hU : IsConnected U := side_connected D (by simpa [L] using hD)
  have hW : IsConnected W := side_connected C (by simpa [L] using hC)
  have hUW : (q '' U ∩ q '' W).Nonempty := by
    refine ⟨q C, ⟨D, ?_, hCD⟩, ⟨C, ?_, rfl⟩⟩
    · simpa [U] using hD
    · simpa [W] using hC
  have hUnion := IsConnected.union hUW (hU.image q continuous_quot_mk.continuousOn)
    (hW.image q continuous_quot_mk.continuousOn)
  have heq : q '' U ∪ q '' W = (range α)ᶜ := by
    ext u
    obtain ⟨z, rfl⟩ := Quot.exists_rep u
    constructor
    · intro h
      rintro ⟨x, he⟩
      obtain ⟨t, rfl⟩ := hExpQ.surjective x
      rw [hα] at he
      rcases h with ⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩
      · have hz := hqf_fiber (hyz.trans he.symm)
        simp [U, hz] at hy
      · have hz := hqf_fiber (hyz.trans he.symm)
        simp [W, hz] at hy
    · intro h
      rcases lt_trichotomy (L z) 0 with hneg | hzero | hpos
      · exact Or.inr ⟨z, by simpa [W] using hneg, rfl⟩
      · obtain ⟨t, ht⟩ := chord_from_line hab (norm_point _) (norm_point _)
          (mem_closedBall_zero_iff.mp z.property) hzero
        exact (h ⟨exp1 t, (hα t).trans (congrArg q (Subtype.ext ht))⟩).elim
      · exact Or.inl ⟨z, by simpa [U] using hpos, rfl⟩
  rwa [heq] at hUnion


end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro n partner hT2 hInv _ hCross
  obtain ⟨i, j, hij, hji, hjj⟩ := hCross
  exact @OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H2.nonseparating_polygon_circle n partner hT2 hInv i j hij hji hjj
