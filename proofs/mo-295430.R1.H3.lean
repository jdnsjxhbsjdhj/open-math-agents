import OMAReductions.R_mo_295430_R1
import Mathlib

-- Credit: @GusEllerm

namespace P_mo_295430_R1_H3

open OMA.S_mo_295430
open Set

private lemma mem_integers_decomp {n : ℕ} (hn : 2 ≤ n) {z w : ℂ}
    (hw : w ∈ integers n z) :
    ∃ y ∈ integers n z, ∃ d : ℕ, d < n ∧ w = z * y + d := by
  obtain ⟨_ | k, hk⟩ := mem_iUnion.1 hw
  · obtain rfl : w = 0 := hk
    exact ⟨0, mem_iUnion.2 ⟨0, rfl⟩, 0, by omega, by simp⟩
  · obtain ⟨y, hy, d, hd, rfl⟩ := hk
    exact ⟨y, mem_iUnion.2 ⟨k, hy⟩, d, hd, rfl⟩

private lemma finite_separated_inter_closedBall {S : Set ℂ} {δ R : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ ‖a - b‖) :
    (S ∩ Metric.closedBall (0 : ℂ) R).Finite := by
  obtain ⟨t, -, htfin, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) R)
    (half_pos hδ)
  have hsub : S ∩ Metric.closedBall (0 : ℂ) R ⊆ ⋃ x ∈ t, (S ∩ Metric.ball x (δ / 2)) := by
    intro y ⟨hyS, hyK⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hyK)
    exact mem_biUnion hxt ⟨hyS, hyx⟩
  refine (htfin.biUnion fun x _ => Set.Subsingleton.finite ?_).subset hsub
  intro a ⟨haS, haB⟩ b ⟨hbS, hbB⟩
  by_contra hne
  linarith [hsep a haS b hbS hne, dist_triangle_right a b x, dist_eq_norm a b,
    Metric.mem_ball.1 haB, Metric.mem_ball.1 hbB]

private noncomputable def coord (z v₀ w : ℂ) : ℝ × ℝ :=
  ((w / v₀).re - (w / v₀).im / z.im * z.re, (w / v₀).im / z.im)

private lemma coord_reconstruct {z v₀ : ℂ} (hz : z.im ≠ 0) (hv₀ : v₀ ≠ 0) (w : ℂ) :
    ((coord z v₀ w).1 : ℂ) * v₀ + ((coord z v₀ w).2 : ℂ) * (z * v₀) = w := by
  have h1 : ((coord z v₀ w).1 : ℂ) + ((coord z v₀ w).2 : ℂ) * z = w / v₀ := by
    apply Complex.ext
    · simp only [coord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    · simp only [coord, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, zero_add]
      field_simp [hz]
  linear_combination v₀ * h1 + div_mul_cancel₀ w hv₀

private lemma coord_zero (z v₀ : ℂ) : coord z v₀ 0 = (0, 0) := by
  simp [coord]

private lemma coord_v₀ {z v₀ : ℂ} (hv₀ : v₀ ≠ 0) : coord z v₀ v₀ = (1, 0) := by
  simp [coord, div_self hv₀]

private lemma coord_zv₀ {z v₀ : ℂ} (hz : z.im ≠ 0) (hv₀ : v₀ ≠ 0) :
    coord z v₀ (z * v₀) = (0, 1) := by
  have hdiv : z * v₀ / v₀ = z := mul_div_cancel_right₀ z hv₀
  simp [coord, hdiv, div_self hz]

private lemma coord_sub (z v₀ w u : ℂ) (k : ℤ) :
    coord z v₀ (w - k * u) =
      ((coord z v₀ w).1 - k * (coord z v₀ u).1, (coord z v₀ w).2 - k * (coord z v₀ u).2) := by
  have hdiv : (w - k * u) / v₀ = w / v₀ - ((k : ℝ) : ℂ) * (u / v₀) := by push_cast; ring
  simp only [coord, hdiv, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  exact Prod.ext (by ring) (by ring)

private lemma norm_le_of_coord_unit {z v₀ w : ℂ} (hz : z.im ≠ 0) (hv₀ : v₀ ≠ 0)
    (h1l : 0 ≤ (coord z v₀ w).1) (h1u : (coord z v₀ w).1 ≤ 1)
    (h2l : 0 ≤ (coord z v₀ w).2) (h2u : (coord z v₀ w).2 ≤ 1) :
    w ∈ Metric.closedBall 0 (‖v₀‖ + ‖z * v₀‖) := by
  rw [mem_closedBall_zero_iff, ← coord_reconstruct hz hv₀ w]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (by positivity) ((abs_of_nonneg h1l).trans_le h1u)
  · exact mul_le_of_le_one_left (by positivity) ((abs_of_nonneg h2l).trans_le h2u)

private lemma zsmul_mem_subgroup (P : AddSubgroup ℂ) {w : ℂ} (hw : w ∈ P) (k : ℤ) :
    (k : ℂ) * w ∈ P := by
  simpa [zsmul_eq_mul] using P.zsmul_mem hw k

end P_mo_295430_R1_H3

open OMA.S_mo_295430 Set P_mo_295430_R1_H3 in
theorem OMA.solution : OMA.R_mo_295430_R1.H3 := by
  intro n z hn hznorm _ hzim _ _ ⟨δ, hδ, hsep⟩ ⟨v₀, hv₀ne, hv₀per⟩
  -- The periods of `integers n z` form an additive monoid; their differences form a subgroup P.
  let Pset : Set ℂ := {v : ℂ | ∀ w ∈ integers n z, w + v ∈ integers n z}
  have hI0 : (0 : ℂ) ∈ integers n z := mem_iUnion.2 ⟨0, rfl⟩
  have hPzero : (0 : ℂ) ∈ Pset := fun w hw => by simpa using hw
  have hPadd : ∀ {a b : ℂ}, a ∈ Pset → b ∈ Pset → a + b ∈ Pset := fun ha hb w hw => by
    simpa [add_assoc] using hb _ (ha w hw)
  have hPmulz : ∀ {v : ℂ}, v ∈ Pset → z * v ∈ Pset := fun {v} hv w hw => by
    obtain ⟨y, hy, d, hd, rfl⟩ := mem_integers_decomp hn hw
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hv y hy)
    exact mem_iUnion.2 ⟨k + 1, y + v, hk, d, hd, by ring⟩
  let P : AddSubgroup ℂ :=
    { carrier := {x | ∃ p ∈ Pset, ∃ q ∈ Pset, x = p - q}
      zero_mem' := ⟨0, hPzero, 0, hPzero, by simp⟩
      add_mem' := fun ⟨p, hp, q, hq, e⟩ ⟨p', hp', q', hq', e'⟩ =>
        ⟨_, hPadd hp hp', _, hPadd hq hq', by rw [e, e']; ring⟩
      neg_mem' := fun ⟨p, hp, q, hq, e⟩ => ⟨q, hq, p, hp, by rw [e]; ring⟩ }
  have hPz : ∀ {v : ℂ}, v ∈ P → z * v ∈ P := fun ⟨p, hp, q, hq, e⟩ =>
    ⟨_, hPmulz hp, _, hPmulz hq, by rw [e]; ring⟩
  have hv₀P : v₀ ∈ P := ⟨v₀, hv₀per, 0, hPzero, by simp⟩
  have hzv₀P : z * v₀ ∈ P := hPz hv₀P
  -- Bounded part of P is finite.
  let S : Set ℂ := (P : Set ℂ) ∩ Metric.closedBall 0 (‖v₀‖ + ‖z * v₀‖)
  have hSfin : S.Finite := by
    refine finite_separated_inter_closedBall hδ fun a ha b hb hne => ?_
    obtain ⟨p, hp, q, hq, e⟩ := P.sub_mem ha hb
    rw [e]
    exact hsep p (by simpa using hp 0 hI0) q (by simpa using hq 0 hI0)
      fun h => hne (sub_eq_zero.1 (e.trans (sub_eq_zero.2 h)))
  -- Step 1: Minimal positive first coordinate along the second-coordinate-zero line.
  let Aset : Set ℝ := {x : ℝ | 0 < x ∧ x ≤ 1 ∧ ∃ w ∈ P, coord z v₀ w = (x, 0)}
  have hAfin : Aset.Finite := by
    refine (hSfin.image (fun w => (coord z v₀ w).1)).subset ?_
    rintro x ⟨hxpos, hxle, w, hwP, hwc⟩
    exact ⟨w, ⟨hwP, norm_le_of_coord_unit hzim hv₀ne
      (by rw [hwc]; linarith) (by rw [hwc]; exact hxle)
      (by rw [hwc]) (by rw [hwc]; norm_num)⟩, by simp [hwc]⟩
  obtain ⟨a, ⟨hapos, hale, u₁, hu₁P, hu₁c⟩, ha⟩ :=
    exists_min_image Aset id hAfin ⟨1, one_pos, le_rfl, v₀, hv₀P, coord_v₀ hv₀ne⟩
  have ha_min : ∀ w ∈ P, (coord z v₀ w).2 = 0 → 0 < (coord z v₀ w).1 →
      a ≤ (coord z v₀ w).1 := fun w hwP hw2 hw1 =>
    le_of_not_gt fun hlt => (ha _ ⟨hw1, hlt.le.trans hale, w, hwP, Prod.ext rfl hw2⟩).not_gt hlt
  -- Step 2: Minimal positive second coordinate in P.
  let Bset : Set ℝ :=
    {y : ℝ | 0 < y ∧ y ≤ 1 ∧ ∃ w ∈ P, 0 ≤ (coord z v₀ w).1 ∧ (coord z v₀ w).1 < 1 ∧
      (coord z v₀ w).2 = y}
  have hBfin : Bset.Finite := by
    refine (hSfin.image (fun w => (coord z v₀ w).2)).subset ?_
    rintro y ⟨hypos, hyle, w, hwP, hw1l, hw1u, hw2⟩
    exact ⟨w, ⟨hwP, norm_le_of_coord_unit hzim hv₀ne hw1l hw1u.le (by linarith)
      (by linarith)⟩, hw2⟩
  obtain ⟨b, ⟨hbpos, hble, u₂, hu₂P, -, -, hu₂c2⟩, hb⟩ := exists_min_image Bset id hBfin
    ⟨1, one_pos, le_rfl, z * v₀, hzv₀P, by simp [coord_zv₀ hzim hv₀ne]⟩
  have hb_min : ∀ w ∈ P, 0 < (coord z v₀ w).2 → b ≤ (coord z v₀ w).2 := by
    intro w hwP hw2
    by_contra! hlt
    have hw'c : coord z v₀ (w - ⌊(coord z v₀ w).1⌋ * v₀) =
        (Int.fract (coord z v₀ w).1, (coord z v₀ w).2) := by
      simp [coord_sub, coord_v₀ hv₀ne]
    exact (hb _ ⟨hw2, hlt.le.trans hble, _,
      P.sub_mem hwP (zsmul_mem_subgroup P hv₀P ⌊(coord z v₀ w).1⌋),
      by rw [hw'c]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _, rfl⟩⟩).not_gt hlt
  -- Step 3: Every element of P is an integer linear combination of u₁ and u₂.
  have hbasis : ∀ w ∈ P, ∃ p q : ℤ, w = (p : ℂ) * u₁ + (q : ℂ) * u₂ := by
    intro w hwP
    let q : ℤ := ⌊(coord z v₀ w).2 / b⌋
    let w₁ : ℂ := w - (q : ℂ) * u₂
    have hw₁P : w₁ ∈ P := P.sub_mem hwP (zsmul_mem_subgroup P hu₂P q)
    have hw₁c2 : (coord z v₀ w₁).2 = (coord z v₀ w).2 - q * b := by
      simp [w₁, coord_sub, hu₂c2]
    have hw₁c2_ge : 0 ≤ (coord z v₀ w₁).2 := by
      rw [hw₁c2]; exact Int.sub_floor_div_mul_nonneg _ hbpos
    have hw₁c2_lt : (coord z v₀ w₁).2 < b := by
      rw [hw₁c2]; exact Int.sub_floor_div_mul_lt _ hbpos
    have hw₁c2_eq : (coord z v₀ w₁).2 = 0 :=
      (hw₁c2_ge.lt_or_eq.resolve_left fun h => (hb_min w₁ hw₁P h).not_gt hw₁c2_lt).symm
    let p : ℤ := ⌊(coord z v₀ w₁).1 / a⌋
    let w₂ : ℂ := w₁ - (p : ℂ) * u₁
    have hw₂P : w₂ ∈ P := P.sub_mem hw₁P (zsmul_mem_subgroup P hu₁P p)
    have hw₂c1 : (coord z v₀ w₂).1 = (coord z v₀ w₁).1 - p * a := by
      simp [w₂, coord_sub, hu₁c]
    have hw₂c2 : (coord z v₀ w₂).2 = 0 := by
      simp [w₂, coord_sub, hu₁c, hw₁c2_eq]
    have hw₂c1_ge : 0 ≤ (coord z v₀ w₂).1 := by
      rw [hw₂c1]; exact Int.sub_floor_div_mul_nonneg _ hapos
    have hw₂c1_lt : (coord z v₀ w₂).1 < a := by
      rw [hw₂c1]; exact Int.sub_floor_div_mul_lt _ hapos
    have hw₂c1_eq : (coord z v₀ w₂).1 = 0 :=
      (hw₂c1_ge.lt_or_eq.resolve_left fun h =>
        (ha_min w₂ hw₂P hw₂c2 h).not_gt hw₂c1_lt).symm
    have hw₂_zero : w₂ = 0 := by
      rw [← coord_reconstruct hzim hv₀ne w₂, hw₂c1_eq, hw₂c2]
      simp
    refine ⟨p, q, ?_⟩
    linear_combination hw₂_zero
  -- Step 4: Express z * u₁ and z * u₂ in the integer basis {u₁, u₂}.
  have hu₁ne : u₁ ≠ 0 := by
    rintro rfl
    rw [coord_zero] at hu₁c
    exact hapos.ne (congrArg Prod.fst hu₁c)
  obtain ⟨p, q, hzu₁⟩ := hbasis (z * u₁) (hPz hu₁P)
  obtain ⟨r, s, hzu₂⟩ := hbasis (z * u₂) (hPz hu₂P)
  have hchar : (z - (s : ℂ)) * (z - (p : ℂ)) = (q : ℂ) * (r : ℂ) :=
    mul_right_cancel₀ hu₁ne (by linear_combination (z - (s : ℂ)) * hzu₁ + (q : ℂ) * hzu₂)
  -- Compare with z ^ 2 - 2 * Re(z) * z + ‖z‖ ^ 2 = 0 through real and imaginary parts.
  have h2 := congrArg Complex.im hchar
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.intCast_re,
    Complex.intCast_im] at h2
  rw [Complex.sq_norm, Complex.normSq_apply] at hznorm
  have ht : 2 * z.re = p + s := mul_left_cancel₀ hzim (by linear_combination h2)
  refine ⟨p + s, Complex.ext ?_ ?_⟩ <;>
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im, Int.cast_add]
  · linear_combination z.re * ht - hznorm
  · linear_combination h2
