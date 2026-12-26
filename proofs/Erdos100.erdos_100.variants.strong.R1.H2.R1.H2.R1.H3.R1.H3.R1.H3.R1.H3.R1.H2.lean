import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! A quadratic error bound for planar strips. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

open Erdos100
open OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
open scoped EuclideanGeometry

noncomputable def along (u v z : ℝ²) : ℝ :=
  ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1)) / dist u v

noncomputable def height (u v z : ℝ²) : ℝ :=
  ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) / dist u v

def stripRadius (w : ℝ) : ℝ := 4 * w ^ 2 + w + 1

lemma dist_sq_eq_coords (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma frame_sq {u v : ℝ²} (huv : u ≠ v) (p q : ℝ²) :
    dist p q ^ 2 =
      (along u v p - along u v q) ^ 2 + (height u v p - height u v q) ^ 2 := by
  have hD : dist u v ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    rw [dist_sq_eq_coords u v]
    ring
  rw [dist_sq_eq_coords p q]
  simp only [along, height, ← sub_div, div_pow, ← add_div]
  apply (eq_div_iff (pow_ne_zero 2 (dist_ne_zero.mpr huv))).2
  rw [hD]
  ring

lemma frame_at_right {u v : ℝ²} (huv : u ≠ v) :
    along u v v = dist u v := by
  have hs := dist_sq_eq_coords u v
  unfold along
  apply (div_eq_iff (dist_ne_zero.mpr huv)).2
  calc
    _ = dist u v ^ 2 := by rw [hs]; ring
    _ = _ := by ring

lemma frame_at_left (u v : ℝ²) : along u v u = 0 := by simp [along]
lemma height_at_left (u v : ℝ²) : height u v u = 0 := by simp [height]

lemma height_at_right (u v : ℝ²) : height u v v = 0 := by
  unfold height
  rw [show (v 0 - u 0) * -(v 1 - u 1) + (v 1 - u 1) * (v 0 - u 0) = 0 by ring,
    zero_div]

lemma close_eq {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {a b c d : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (h : |dist a b - dist c d| < 1) :
    dist a b = dist c d := by
  by_contra hne
  exact (not_le_of_gt h) (hsep a b c d ha hb hc hd hne)

lemma floor_eq_close {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Nat.floor a = Nat.floor b) : |a - b| < 1 := by
  have ha₁ := Nat.floor_le ha
  have ha₂ := Nat.lt_floor_add_one a
  have hb₁ := Nat.floor_le hb
  have hb₂ := Nat.lt_floor_add_one b
  rw [he] at ha₁ ha₂
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

noncomputable def stripError (w : ℝ) : ℝ :=
  18 * (stripRadius (2 * w) + 2 * w + 1)

def FitsStrip (S : Finset ℝ²) (e : ℝ²) (w : ℝ) : Prop :=
  e 0 ^ 2 + e 1 ^ 2 = 1 ∧
    ∀ p ∈ S, ∀ q ∈ S, |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ w

def SmallDiameterControl (A : Finset ℝ²) : Prop :=
  ∀ B : Finset ℝ², B ⊆ A → ∀ R : ℝ,
    (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R) →
    27 * (Nat.floor R + 1) ^ 2 < A.card → B.card < 3 * (Nat.floor R + 1)

private lemma projection_bounds {u v : ℝ²} (huv : u ≠ v) {z : ℝ²}
    (hu : dist u z ≤ dist u v) (hv : dist v z ≤ dist u v) :
    0 ≤ along u v z ∧ along u v z ≤ dist u v := by
  have hdu := frame_sq huv u z
  have hdv := frame_sq huv v z
  rw [frame_at_left, height_at_left] at hdu
  rw [frame_at_right huv, height_at_right] at hdv
  have h₁ : dist u z ^ 2 ≤ dist u v ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hu _
  have h₂ : dist v z ^ 2 ≤ dist u v ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hv _
  constructor
  · by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (sub_pos.mpr
      (show along u v z < 2 * dist u v by linarith [dist_nonneg (x := u) (y := v)]))
    nlinarith only [h₂, hdv, hm, sq_nonneg (0 - height u v z)]
  · by_contra! h
    have hm := mul_pos (sub_pos.mpr h)
      (show 0 < along u v z + dist u v by linarith [dist_nonneg (x := u) (y := v)])
    nlinarith only [h₁, hdu, hm, sq_nonneg (0 - height u v z)]

private lemma abs_le_dist_of_frame {u v : ℝ²} (huv : u ≠ v) (p q : ℝ²) :
    |along u v p - along u v q| ≤ dist p q := by
  have hs := frame_sq huv p q
  rw [← sq_abs (along u v p - along u v q)] at hs
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg
    (by linarith only [hs, sq_nonneg (height u v p - height u v q)])

private lemma separated_card {S : Finset ℝ²} {D : ℝ} (f : ℝ² → ℝ)
    (hb : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ D)
    (hs : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ |f p - f q|) (hD : 0 ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  classical
  let key : ℝ² → ℕ := fun p => Nat.floor (f p)
  have hinj : Set.InjOn key (S : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    change Nat.floor (f p) = Nat.floor (f q) at heq
    have hp₁ := Nat.floor_le (hb p hp).1
    have hp₂ := Nat.lt_floor_add_one (f p)
    have hq₁ := Nat.floor_le (hb q hq).1
    have hq₂ := Nat.lt_floor_add_one (f q)
    rw [heq] at hp₁ hp₂
    have hc : |f p - f q| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_le_of_gt hc) (hs p hp q hq hne)
  have hsub : S.image key ⊆ Finset.range (Nat.floor D + 1) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hb p hp).2))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
  have hcr : (S.card : ℝ) ≤ ((Nat.floor D + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hcr
  linarith [Nat.floor_le hD]

private lemma height_sq_le {h w : ℝ} (hh : |h| ≤ w) : h ^ 2 ≤ w ^ 2 := by
  rw [← sq_abs h]
  exact pow_le_pow_left₀ (abs_nonneg _) hh _

private lemma radial_error {r x y w : ℝ} (hw : 0 ≤ w) (hr : stripRadius w < r)
    (hx : 0 ≤ x) (hy : |y| ≤ w) (hsq : r ^ 2 = x ^ 2 + y ^ 2) :
    0 ≤ r - x ∧ r - x < 1 / 4 := by
  have hR : 0 ≤ stripRadius w := by unfold stripRadius; positivity
  have hr₀ : 0 ≤ r := (hR.trans hr.le)
  have hl : x ≤ r := le_of_pow_le_pow_left₀ two_ne_zero hr₀ (by linarith only [hsq, sq_nonneg y])
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  by_contra! hlarge
  have hm := mul_nonneg (sub_nonneg.mpr hlarge) (add_nonneg hr₀ hx)
  have hrad := height_sq_le hy
  unfold stripRadius at hr
  nlinarith only [hm, hrad, hsq, hr, hx, hw]

private lemma abs_mul_le_of_abs_le {x y w : ℝ} (hx : |x| ≤ w) (hy : |y| ≤ w) :
    |x * y| ≤ w ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma rectangle_card {G S : Finset ℝ²}
    (hSG : S ⊆ G) (hlocal : SmallDiameterControl G)
    {u v : ℝ²} (huv : u ≠ v) (a L w : ℝ) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hsize : 27 * (Nat.floor (3 * w + 1) + 1) ^ 2 < G.card)
    (hbox : ∀ z ∈ S, a ≤ along u v z ∧ along u v z ≤ a + L ∧ |height u v z| ≤ w) :
    (S.card : ℝ) ≤ 9 * (L + w + 1) := by
  classical
  have hstep : 0 < w + 1 := by linarith
  let c := fun z => (along u v z - a) / (w + 1)
  let key := fun z => Nat.floor (c z)
  let N := Nat.floor (L / (w + 1)) + 1
  let M := 3 * (Nat.floor (3 * w + 1) + 1)
  have hrange (z : ℝ²) (hz : z ∈ S) :
      0 ≤ c z ∧ c z ≤ L / (w + 1) := by
    obtain ⟨hl, hh, _⟩ := hbox z hz
    exact ⟨div_nonneg (sub_nonneg.mpr hl) hstep.le,
      div_le_div_of_nonneg_right (by linarith) hstep.le⟩
  have hmaps (z : ℝ²) (hz : z ∈ S) : key z ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hrange z hz).2))
  -- Each column has diameter at most three times the half-width plus one.
  have hfiber (k : ℕ) : (S.filter (fun z => key z = k)).card ≤ M := by
    let B := S.filter (fun z => key z = k)
    have hBG : B ⊆ G := (Finset.filter_subset _ _).trans hSG
    have hd (p : ℝ²) (hp : p ∈ B)
        (q : ℝ²) (hq : q ∈ B) : dist p q ≤ 3 * w + 1 := by
      obtain ⟨hpS, hpK⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqS, hqK⟩ := Finset.mem_filter.mp hq
      have hclose := floor_eq_close (hrange p hpS).1 (hrange q hqS).1 (hpK.trans hqK.symm)
      have hx' : |along u v p - along u v q| / (w + 1) < 1 := by
        simpa [key, c, ← sub_div, abs_div, abs_of_pos hstep] using hclose
      have hx := (div_lt_iff₀ hstep).mp hx'
      have hy : |height u v p - height u v q| ≤ 2 * w := by
        exact (abs_sub _ _).trans (by linarith [(hbox p hpS).2.2, (hbox q hqS).2.2])
      have hxy : dist p q ≤ |along u v p - along u v q| + |height u v p - height u v q| := by
        apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        rw [frame_sq huv p q]
        nlinarith only [sq_abs (along u v p - along u v q), sq_abs (height u v p - height u v q),
          mul_nonneg (abs_nonneg (along u v p - along u v q)) (abs_nonneg (height u v p - height u v q))]
      linarith
    exact (hlocal B hBG (3 * w + 1) hd hsize).le
  have hn := Finset.card_le_mul_card_image_of_maps_to hmaps M (fun k _ => hfiber k)
  rw [Finset.card_range] at hn
  have hr : (S.card : ℝ) ≤ (M : ℝ) * N := by exact_mod_cast hn
  have hM : (M : ℝ) ≤ 9 * (w + 1) := by
    dsimp [M]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 3 * w + 1 by positivity)]
  have hN : (N : ℝ) ≤ L / (w + 1) + 1 := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le (div_nonneg hL hstep.le)]
  calc
    _ ≤ (9 * (w + 1)) * (L / (w + 1) + 1) :=
      hr.trans (mul_le_mul hM hN (by positivity) (by positivity))
    _ = _ := by field_simp [hstep.ne']; ring

theorem strip_bound (G A : Finset ℝ²) (hAG : A ⊆ G)
    (hsep : DistancesSeparated A) (hlocal : SmallDiameterControl G)
    {u v : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hD : dist u v = Metric.diam (A : Set ℝ²)) (w : ℝ) (hw : 0 ≤ w)
    (hsize : 27 * (Nat.floor (3 * w + 1) + 1) ^ 2 < G.card) :
    ((A.filter (fun z => |height u v z| ≤ w)).card : ℝ) ≤
      Metric.diam (A : Set ℝ²) + 1 + 18 * (stripRadius w + w + 1) := by
  classical
  set D := dist u v
  set R := stripRadius w
  set x := along u v
  set y := height u v
  set S := A.filter (fun z => |y z| ≤ w)
  have hR : 0 ≤ R := by dsimp [R, stripRadius]; positivity
  have hD₀ : 0 ≤ D := dist_nonneg
  have hDpos : 0 < D := dist_pos.mpr huv
  have hdist : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D := by
    intro p hp q hq
    rw [hD]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have axis_bounds (z : ℝ²) (hz : z ∈ A) :
      0 ≤ x z ∧ x z ≤ D :=
    projection_bounds huv (hdist u hu z hz) (hdist v hv z hz)
  have habs_proj (p z : ℝ²) :
      |x z - x p| ≤ dist p z := by
    simpa [x, dist_comm z p] using abs_le_dist_of_frame huv z p
  have box_count {p : ℝ²} {a l : ℝ} (hl : 0 ≤ l)
      (hproj : ∀ z ∈ S, dist p z ≤ R → a ≤ x z ∧ x z ≤ a + l) :
      ((S.filter (fun z => dist p z ≤ R)).card : ℝ) ≤ 9 * (l + w + 1) := by
    apply rectangle_card (fun z hz => hAG (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
      hlocal huv a l w hl hw hsize
    intro z hz
    obtain ⟨hzS, hzp⟩ := Finset.mem_filter.mp hz
    exact ⟨(hproj z hzS hzp).1, (hproj z hzS hzp).2, (Finset.mem_filter.mp hzS).2⟩
  set B := S.filter (fun z => R < dist u z ∧ R < dist v z)
  have hB (z : ℝ²) (hz : z ∈ B) : z ∈ A ∧ |y z| ≤ w ∧ R < dist u z ∧ R < dist v z := by
    have hz₁ := Finset.mem_filter.mp hz
    have hz₂ := Finset.mem_filter.mp hz₁.1
    exact ⟨hz₂.1, hz₂.2, hz₁.2.1, hz₁.2.2⟩
  -- Outside the endpoint neighborhoods, the first radius either labels points or yields a reflection.
  by_cases hi : Set.InjOn (dist u) (B : Set ℝ²)
  · have hc : (B.card : ℝ) ≤ D + 1 := by
      apply separated_card (dist u) (fun z hz => ⟨dist_nonneg, hdist u hu z (hB z hz).1⟩) _ hD₀
      intro p hp q hq hpq
      exact hsep u p u q hu (hB p hp).1 hu (hB q hq).1 (fun h => hpq (hi hp hq h))
    set Bu := S.filter (fun z => dist u z ≤ R)
    set Bv := S.filter (fun z => dist v z ≤ R)
    have hsub : S ⊆ B ∪ (Bu ∪ Bv) := by
      intro z hz
      by_cases hzu : R < dist u z
      · by_cases hzv : R < dist v z
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hzu, hzv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hz, le_of_not_gt hzv⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hz, le_of_not_gt hzu⟩))
    have hn : S.card ≤ B.card + Bu.card + Bv.card := by
      have h₁ := Finset.card_le_card hsub
      have h₂ := Finset.card_union_le B (Bu ∪ Bv)
      have h₃ := Finset.card_union_le Bu Bv
      omega
    have hr : (S.card : ℝ) ≤ (B.card : ℝ) + Bu.card + Bv.card := by exact_mod_cast hn
    have hBu : (Bu.card : ℝ) ≤ 9 * (R + w + 1) := by
      apply box_count hR (a := 0)
      intro z hz hzu
      have hh := (abs_le.mp ((habs_proj u z).trans hzu)).2
      rw [show x u = 0 from frame_at_left u v, sub_zero] at hh
      simpa using ⟨(axis_bounds z (Finset.mem_filter.mp hz).1).1, hh⟩
    have hBv : (Bv.card : ℝ) ≤ 9 * (R + w + 1) := by
      apply box_count hR (a := D - R)
      intro z hz hzv
      have hh := (abs_le.mp ((habs_proj v z).trans hzv)).1
      rw [show x v = D from frame_at_right huv] at hh
      exact ⟨by linarith, by linarith [(axis_bounds z (Finset.mem_filter.mp hz).1).2]⟩
    change (S.card : ℝ) ≤ _ 
    rw [← hD]
    linarith
  · have hex : ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ dist u p = dist u q := by
      by_contra! h
      exact hi (fun p hp q hq heq => by_contra (fun hne => h p hp q hq hne heq))
    obtain ⟨p, hp, q, hq, hpq, hu_eq⟩ := hex
    obtain ⟨hpA, hpw, hpu, hpv⟩ := hB p hp
    obtain ⟨hqA, hqw, hqu, hqv⟩ := hB q hq
    have usq (z : ℝ²) : dist u z ^ 2 = x z ^ 2 + y z ^ 2 := by
      simpa [x, y, frame_at_left, height_at_left] using frame_sq huv u z
    have vsq (z : ℝ²) : dist v z ^ 2 = (D - x z) ^ 2 + y z ^ 2 := by
      simpa [x, y, D, frame_at_right huv, height_at_right] using frame_sq huv v z
    have hpu_err := radial_error hw hpu (axis_bounds p hpA).1 hpw (usq p)
    have hqu_err := radial_error hw hqu (axis_bounds q hqA).1 hqw (usq q)
    have hpv_err := radial_error hw hpv (sub_nonneg.mpr (axis_bounds p hpA).2) hpw (vsq p)
    have hqv_err := radial_error hw hqv (sub_nonneg.mpr (axis_bounds q hqA).2) hqw (vsq q)
    have hv_eq : dist v p = dist v q := close_eq hsep hv hpA hv hqA
      (abs_lt.mpr ⟨by linarith [hpu_err.1, hpu_err.2, hqu_err.1, hqu_err.2,
                               hpv_err.1, hpv_err.2, hqv_err.1, hqv_err.2],
                   by linarith [hpu_err.1, hpu_err.2, hqu_err.1, hqu_err.2,
                               hpv_err.1, hpv_err.2, hqv_err.1, hqv_err.2]⟩)
    have hxf : D * (x p - x q) = 0 := by
      have h₁ := usq p
      have h₂ := vsq p
      rw [hu_eq] at h₁
      rw [hv_eq] at h₂
      nlinarith only [h₁, h₂, usq q, vsq q]
    have hxeq : x p = x q :=
      sub_eq_zero.mp ((mul_eq_zero.mp hxf).resolve_left hDpos.ne')
    have hyne : y p ≠ y q := by
      intro hyeq
      have hs := frame_sq huv p q
      change dist p q ^ 2 = (x p - x q) ^ 2 + (y p - y q) ^ 2 at hs
      simp [hxeq, hyeq, dist_ne_zero.mpr hpq] at hs
    have hyf : (y p - y q) * (y p + y q) = 0 := by
      have hs := usq p
      rw [hu_eq, hxeq] at hs
      nlinarith only [hs, usq q]
    have hyneg : y q = -y p := by
      have hsum := (mul_eq_zero.mp hyf).resolve_left (sub_ne_zero.mpr hyne)
      linarith
    have hyp₀ : y p ≠ 0 := fun hz => hyne (by rw [hyneg, hz, neg_zero])
    -- Away from the reflection pair, separation forces equal distances and hence zero height.
    have hoff (z : ℝ²) (hz : z ∈ S) (hf : R < dist p z) : y z = 0 := by
      obtain ⟨hzA, hzw⟩ := Finset.mem_filter.mp hz
      have h₁ := frame_sq huv p z
      have h₂ := frame_sq huv q z
      change dist p z ^ 2 = (x p - x z) ^ 2 + (y p - y z) ^ 2 at h₁
      change dist q z ^ 2 = (x q - x z) ^ 2 + (y q - y z) ^ 2 at h₂
      rw [← hxeq, hyneg] at h₂
      have hsq : (dist p z - dist q z) * (dist p z + dist q z) = -4 * (y p * y z) := by
        nlinarith only [h₁, h₂]
      have hbound : |(dist p z - dist q z) * (dist p z + dist q z)| ≤ 4 * w ^ 2 := by
        rw [hsq, abs_mul]
        simpa using mul_le_mul_of_nonneg_left (abs_mul_le_of_abs_le hpw hzw) (by norm_num : (0 : ℝ) ≤ 4)
      have hsum : 4 * w ^ 2 < dist p z + dist q z := by
        dsimp [R, stripRadius] at hf
        linarith [dist_nonneg (x := q) (y := z)]
      have hsum₀ : 0 ≤ dist p z + dist q z := by positivity
      rw [abs_mul, abs_of_nonneg hsum₀] at hbound
      have hclose : |dist p z - dist q z| < 1 := by
        by_contra! h
        have hm := mul_le_mul_of_nonneg_right h hsum₀
        linarith
      have heq := close_eq hsep hpA hzA hqA hzA hclose
      have hyprod : y p * y z = 0 := by rw [heq, sub_self, zero_mul] at hsq; linarith
      exact (mul_eq_zero.mp hyprod).resolve_left hyp₀
    let L := S.filter (fun z => y z = 0)
    have hL (z : ℝ²) (hz : z ∈ L) : z ∈ A ∧ y z = 0 := by
      have hz₁ := Finset.mem_filter.mp hz
      exact ⟨(Finset.mem_filter.mp hz₁.1).1, hz₁.2⟩
    have hline : (L.card : ℝ) ≤ D + 1 := by
      apply separated_card x (fun z hz => axis_bounds z (hL z hz).1) _ hD₀
      intro a ha b hb hab
      have hs := frame_sq huv a b
      change dist a b ^ 2 = (x a - x b) ^ 2 + (y a - y b) ^ 2 at hs
      rw [(hL a ha).2, (hL b hb).2, sub_self, zero_pow two_ne_zero, add_zero, ← sq_abs (x a - x b)] at hs
      have heq : dist a b = |x a - x b| :=
        (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).mp hs
      have hn : dist a b ≠ dist a a := by simpa using dist_ne_zero.mpr hab
      have hsep' := hsep a b a a (hL a ha).1 (hL b hb).1 (hL a ha).1 (hL a ha).1 hn
      rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg, heq] at hsep'
    let Bp := S.filter (fun z => dist p z ≤ R)
    have hsub : S ⊆ L ∪ Bp := by
      intro z hz
      by_cases hf : R < dist p z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hoff z hz hf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hz, le_of_not_gt hf⟩)
    have hn : S.card ≤ L.card + Bp.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le L Bp)
    have hr : (S.card : ℝ) ≤ (L.card : ℝ) + Bp.card := by exact_mod_cast hn
    have hBp : (Bp.card : ℝ) ≤ 9 * (2 * R + w + 1) := by
      apply box_count (by positivity) (a := x p - R)
      intro z _ hz
      obtain ⟨hl, hh⟩ := abs_le.mp ((habs_proj p z).trans hz)
      exact ⟨by linarith, by linarith⟩
    change (S.card : ℝ) ≤ _
    rw [← hD]
    linarith

theorem arbitrary_strip_bound (A S : Finset ℝ²) (hSA : S ⊆ A)
    (hsep : DistancesSeparated S) (hlocal : SmallDiameterControl A)
    (e : ℝ²) (w : ℝ) (hw : 0 ≤ w) (hstrip : FitsStrip S e w)
    (hsize : 27 * (Nat.floor (6 * w + 1) + 1) ^ 2 < A.card) :
    (S.card : ℝ) ≤ Metric.diam (S : Set ℝ²) + 1 + stripError w := by
  classical
  by_cases hc : 1 < S.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
      Finset.exists_max_image (S ×ˢ S) (fun pq => dist pq.1 pq.2)
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv_mem
    have hmax (p : ℝ²) (hp : p ∈ S)
        (q : ℝ²) (hq : q ∈ S) : dist p q ≤ dist u v :=
      huv_max (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    have hpos : 0 < dist u v := (dist_pos.mpr hab).trans_le (hmax a ha b hb)
    have huv := dist_pos.mp hpos
    have hdiam : dist u v = Metric.diam (S : Set ℝ²) :=
      le_antisymm (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hu hv)
        (Metric.diam_le_of_forall_dist_le dist_nonneg hmax)
    obtain ⟨he, hwidth⟩ := hstrip
    let dot (p q : ℝ²) :=
      (p 0 - q 0) * e 0 + (p 1 - q 1) * e 1
    let normal (p q : ℝ²) :=
      (p 1 - q 1) * e 0 - (p 0 - q 0) * e 1
    have hnormal (p q : ℝ²) : |normal p q| ≤ dist p q := by
      have hs : dot p q ^ 2 + normal p q ^ 2 = dist p q ^ 2 := by
        rw [dist_sq_eq_coords]
        dsimp [dot, normal]
        linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * he
      rw [← sq_abs (normal p q)] at hs
      exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg
        (by linarith only [hs, sq_nonneg (dot p q)])
    have hheight (z : ℝ²) (hz : z ∈ S) :
        |height u v z| ≤ 2 * w := by
      have hdet : (z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0) =
          dot v u * normal z u - normal v u * dot z u := by
        dsimp [dot, normal]
        linear_combination
          -((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) * he
      rw [height, hdet, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have h₁ : |dot v u| ≤ w := hwidth v hv u hu
      have h₂ : |dot z u| ≤ w := hwidth z hz u hu
      have h₃ := (hnormal z u).trans (hmax z hz u hu)
      have h₄ := (hnormal v u).trans (hmax v hv u hu)
      calc
        _ ≤ |dot v u * normal z u| + |normal v u * dot z u| := abs_sub _ _
        _ ≤ w * dist u v + dist u v * w := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul h₁ h₃ (abs_nonneg _) hw)
            (mul_le_mul h₄ h₂ (abs_nonneg _) hpos.le)
        _ = _ := by ring
    have hs : 27 * (Nat.floor (3 * (2 * w) + 1) + 1) ^ 2 < A.card := by
      rwa [show 3 * (2 * w) + 1 = 6 * w + 1 by ring]
    have hbnd := strip_bound A S hSA hsep hlocal hu hv huv hdiam (2 * w) (by positivity) hs
    rw [Finset.filter_true_of_mem hheight] at hbnd
    exact hbnd
  · have hc' : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
    have he : 0 ≤ stripError w := by unfold stripError stripRadius; positivity
    linarith [Metric.diam_nonneg (s := (S : Set ℝ²))]

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
by
  intro A S hSA hsep hlocal e w hw hfit hsize
  have h := OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.arbitrary_strip_bound A S hSA hsep hlocal e w hw hfit hsize
  unfold OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.stripError OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.stripRadius at h
  convert h using 1
  ring
