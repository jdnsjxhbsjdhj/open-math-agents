import OMAStatements.S_mo_430767
open OMA.S_mo_430767
open Set

namespace Counter430767

noncomputable def profile (a x : ℝ) : ℝ :=
  3 * a * x - (9 * a - 3) * max 0 (x - 1 / 3) +
    (9 * a - 3) * max 0 (x - 2 / 3)

lemma continuous_profile (a : ℝ) : Continuous (profile a) := by
  unfold profile
  fun_prop

lemma profile_first (a x : ℝ) (hx : x ≤ 1 / 3) :
    profile a x = 3 * a * x := by
  unfold profile
  rw [max_eq_left (by linarith : x - 1 / 3 ≤ 0),
    max_eq_left (by linarith : x - 2 / 3 ≤ 0)]
  ring

lemma profile_middle (a x : ℝ) (hl : 1 / 3 ≤ x) (hr : x ≤ 2 / 3) :
    profile a x = a - (2 * a - 1) * (3 * x - 1) := by
  unfold profile
  rw [max_eq_right (by linarith : 0 ≤ x - 1 / 3),
    max_eq_left (by linarith : x - 2 / 3 ≤ 0)]
  ring

lemma profile_last (a x : ℝ) (hx : 2 / 3 ≤ x) :
    profile a x = 1 - 3 * a * (1 - x) := by
  unfold profile
  rw [max_eq_right (by linarith : 0 ≤ x - 1 / 3),
    max_eq_right (by linarith : 0 ≤ x - 2 / 3)]
  ring

lemma profile_zero (a : ℝ) : profile a 0 = 0 := by
  rw [profile_first _ _ (by norm_num)]
  ring

lemma profile_one (a : ℝ) : profile a 1 = 1 := by
  rw [profile_last _ _ (by norm_num)]
  ring

lemma profile_peak (a : ℝ) : profile a (1 / 3) = a := by
  rw [profile_first _ _ le_rfl]
  ring

lemma profile_dip (a : ℝ) : profile a (2 / 3) = 1 - a := by
  rw [profile_last _ _ le_rfl]
  ring

lemma profile_middle_bounds {a x : ℝ} (ha : 1 / 2 < a)
    (hl : 1 / 3 ≤ x) (hr : x ≤ 2 / 3) :
    1 - a ≤ profile a x ∧ profile a x ≤ a := by
  rw [profile_middle _ _ hl hr]
  have h : 0 ≤ 2 * a - 1 := by linarith
  exact ⟨by nlinarith [mul_nonneg h (show 0 ≤ 2 - 3 * x by linarith)],
    by nlinarith [mul_nonneg h (show 0 ≤ 3 * x - 1 by linarith)]⟩

lemma profile_before {a x : ℝ} (ha : 1 / 2 < a) (hx : x ≤ 2 / 3) :
    profile a x ≤ a := by
  by_cases h : x ≤ 1 / 3
  · rw [profile_first _ _ h]
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ 1 - 3 * x by linarith)]
  · exact (profile_middle_bounds ha (by linarith) hx).2

lemma profile_bounds {a x : ℝ} (ha : 1 / 2 < a) (hb : a < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    profile a x ∈ Icc (0 : ℝ) 1 ∧
      (profile a x = 0 ↔ x = 0) ∧ (profile a x = 1 ↔ x = 1) := by
  rcases hx with ⟨hx0, hx1⟩
  have ha0 : 0 < 3 * a := by linarith
  by_cases h : x ≤ 1 / 3
  · have hu := profile_before ha (show x ≤ 2 / 3 by linarith)
    rw [profile_first _ _ h] at hu ⊢
    refine ⟨⟨mul_nonneg ha0.le hx0, by linarith⟩, ?_, ?_⟩
    · simp [mul_eq_zero, ne_of_gt ha0]
    · constructor <;> intro he <;> linarith
  · by_cases h' : x ≤ 2 / 3
    · obtain ⟨hl, hu⟩ := profile_middle_bounds ha (le_of_not_ge h) h'
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨fun he => by linarith, fun he => by linarith⟩,
        ⟨fun he => by linarith, fun he => by linarith⟩⟩
    · have h'' : 2 / 3 ≤ x := le_of_not_ge h'
      have hl : 1 - a ≤ profile a x := by
        rw [profile_last _ _ h'']
        nlinarith [mul_nonneg ha0.le (show 0 ≤ x - 2 / 3 by linarith)]
      have hu : profile a x ≤ 1 := by
        rw [profile_last _ _ h'']
        nlinarith [mul_nonneg ha0.le (show 0 ≤ 1 - x by linarith)]
      refine ⟨⟨by linarith, hu⟩, ⟨fun he => by linarith, fun he => by linarith⟩, ?_⟩
      rw [profile_last _ _ h'']
      constructor
      · intro he
        have hm : 3 * a * (1 - x) = 0 := by linarith
        rcases mul_eq_zero.mp hm with hm | hm <;> linarith
      · rintro rfl
        ring

lemma ordered_values {g : ℝ → ℝ} (hg : Continuous g) {d : ℝ} (hd : 0 ≤ d)
    (h0 : g 0 = 0) (h1 : 2 / 3 ≤ g d) :
    ∃ s ∈ Icc (0 : ℝ) d, ∃ t ∈ Icc (0 : ℝ) d,
      s ≤ t ∧ g s = 1 / 3 ∧ g t = 2 / 3 := by
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hd hg.continuousOn
    (show (2 / 3 : ℝ) ∈ Icc (g 0) (g d) by rw [h0]; exact ⟨by norm_num, h1⟩)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.1 hg.continuousOn
    (show (1 / 3 : ℝ) ∈ Icc (g 0) (g t) by rw [h0, hgt]; norm_num)
  exact ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, t, ht, hs.2, hgs, hgt⟩

lemma profile_rigid {a b : ℝ} (ha : 1 / 2 < a) (hb : 1 / 2 < b)
    {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 = 1)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, profile b (g x) = profile a x) : a = b := by
  apply le_antisymm
  · by_contra! h
    have hc : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hgc : 2 / 3 < g (1 / 3) := by
      by_contra! hl
      have hh := profile_before hb hl
      rw [he _ hc, profile_peak] at hh
      linarith
    obtain ⟨s, hs, t, ht, hst, hgs, hgt⟩ :=
      ordered_values hg (show (0 : ℝ) ≤ 1 / 3 by norm_num) h0 hgc.le
    have hes := he s ⟨hs.1, by linarith [hs.2]⟩
    have het := he t ⟨ht.1, by linarith [ht.2]⟩
    rw [hgs, profile_peak, profile_first _ _ hs.2] at hes
    rw [hgt, profile_dip, profile_first _ _ ht.2] at het
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr hst)]
  · obtain ⟨s, hs, t, ht, hst, hgs, hgt⟩ :=
      ordered_values hg (show (0 : ℝ) ≤ 1 by norm_num) h0 (by rw [h1]; norm_num)
    have hes := he s hs
    have het := he t ht
    rw [hgs, profile_peak] at hes
    rw [hgt, profile_dip] at het
    by_cases h : s ≤ 2 / 3
    · rw [hes]
      exact profile_before ha h
    · have hh : 2 / 3 ≤ s := le_of_not_ge h
      rw [profile_last _ _ hh] at hes
      rw [profile_last _ _ (hh.trans hst)] at het
      nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr hst)]

abbrev Tor := AddCircle (3 : ℝ)
abbrev Cyl := Tor × unitInterval

def proj (x : ℝ) : Tor := x

lemma continuous_proj : Continuous proj := QuotientAddGroup.continuous_mk

lemma surjective_proj : Function.Surjective proj := QuotientAddGroup.mk_surjective

lemma cover_proj : IsCoveringMap proj := AddCircle.isCoveringMap_coe (3 : ℝ)

lemma proj_sub (x y : ℝ) : proj (x - y) = proj x - proj y :=
  AddCircle.coe_sub (3 : ℝ) x y

lemma proj_add (x y : ℝ) : proj (x + y) = proj x + proj y :=
  AddCircle.coe_add (3 : ℝ) x y

lemma proj_mul (n : ℤ) : proj ((n : ℝ) * 3) = 0 := by
  change (((n : ℝ) * 3 : ℝ) : Tor) = 0
  apply (AddCircle.coe_eq_zero_iff (3 : ℝ)).2
  exact ⟨n, by rw [zsmul_eq_mul]⟩

lemma proj_inj_of_dist {x y : ℝ} (h : |x - y| < 3) (he : proj x = proj y) :
    x = y := by
  have hh : proj (x - y) = 0 := by rw [proj_sub, he, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (3 : ℝ)).1 hh
  rw [zsmul_eq_mul] at hn
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hn' : (-1 : ℤ) < n ∧ n < 1 := by
    constructor
    · exact_mod_cast (show (-1 : ℝ) < (n : ℝ) from by linarith)
    · exact_mod_cast (show (n : ℝ) < 1 from by linarith)
  have hz : n = 0 := by omega
  rw [hz] at hn
  norm_num at hn
  linarith

lemma norm_proj_of_small {x : ℝ} (h : |x| < 3 / 2) : ‖proj x‖ = |x| := by
  change ‖(x : Tor)‖ = _
  rw [AddCircle.norm_eq]
  have hr : round ((3 : ℝ)⁻¹ * x) = 0 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    apply round_eq_zero_iff.mpr
    constructor <;> norm_num <;> linarith
  rw [hr]
  simp

lemma dist_proj_of_small {x c : ℝ} (h : |x - c| < 3 / 2) :
    dist (proj x) (proj c) = |x - c| := by
  rw [dist_eq_norm, ← proj_sub, norm_proj_of_small h]

lemma representative (z : Tor) (c : ℝ) :
    ∃ x : ℝ, proj x = z ∧ dist z (proj c) = |x - c| := by
  obtain ⟨y, rfl⟩ := surjective_proj z
  let n := round ((3 : ℝ)⁻¹ * (y - c))
  refine ⟨y - (n : ℝ) * 3, by rw [proj_sub, proj_mul, sub_zero], ?_⟩
  rw [dist_eq_norm, ← proj_sub]
  change ‖((y - c : ℝ) : Tor)‖ = _
  rw [AddCircle.norm_eq]
  change |y - c - (n : ℝ) * 3| = _
  congr 1
  ring

def edge (i : Fin 3) : ℝ := i.val
noncomputable def center (i : Fin 3) : ℝ := edge i + 1 / 2

lemma center_dist (i : Fin 3) (x : ℝ) (hx : x ∈ Icc (edge i) (edge i + 1)) :
    dist (proj x) (proj (center i)) = |x - center i| := by
  apply dist_proj_of_small
  obtain ⟨hl, hr⟩ := hx
  unfold center
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma open_arc (i : Fin 3) (z : Tor) :
    dist z (proj (center i)) < 1 / 2 ↔ z ∈ proj '' Ioo (edge i) (edge i + 1) := by
  constructor
  · intro h
    obtain ⟨x, hq, hd⟩ := representative z (center i)
    rw [hd, abs_lt] at h
    unfold center at h
    exact ⟨x, ⟨by linarith [h.1], by linarith [h.2]⟩, hq⟩
  · rintro ⟨x, hx, rfl⟩
    rw [center_dist i x ⟨hx.1.le, hx.2.le⟩]
    unfold center
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma closed_arc (i : Fin 3) (z : Tor) :
    dist z (proj (center i)) ≤ 1 / 2 → z ∈ proj '' Icc (edge i) (edge i + 1) := by
  intro h
  obtain ⟨x, hq, hd⟩ := representative z (center i)
  rw [hd, abs_le] at h
  unfold center at h
  exact ⟨x, ⟨by linarith [h.1], by linarith [h.2]⟩, hq⟩

lemma arcs_disjoint {i j : Fin 3} (z : Tor)
    (hi : dist z (proj (center i)) < 1 / 2)
    (hj : dist z (proj (center j)) < 1 / 2) : i = j := by
  obtain ⟨x, hx, ex⟩ := (open_arc i z).mp hi
  obtain ⟨y, hy, ey⟩ := (open_arc j z).mp hj
  have hb (k : Fin 3) : 0 ≤ edge k ∧ edge k + 1 ≤ 3 := by
    unfold edge
    constructor
    · positivity
    · have hk : k.val ≤ 2 := by omega
      exact_mod_cast (show k.val + 1 ≤ 3 by omega)
  have he : x = y := proj_inj_of_dist (abs_lt.mpr
    ⟨by linarith [hx.1, hy.2, (hb i).1, (hb j).2],
      by linarith [hx.2, hy.1, (hb i).2, (hb j).1]⟩) (ex.trans ey.symm)
  apply Fin.val_injective
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · have hh : edge i + 1 ≤ edge j := by
      unfold edge
      exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    linarith [hx.2, hy.1]
  · have hh : edge j + 1 ≤ edge i := by
      unfold edge
      exact_mod_cast (show j.val + 1 ≤ i.val by omega)
    linarith [hx.1, hy.2]

noncomputable def clip (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clip : Continuous clip := by
  unfold clip
  fun_prop

lemma clip_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clip t : ℝ) = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

noncomputable def bump (i : Fin 3) (p : Cyl) : ℝ :=
  max 0 (min (1 - 2 * dist p.1 (proj (center i))) (1 - 4 * |(p.2 : ℝ) - 1 / 4|))

lemma continuous_bump (i : Fin 3) : Continuous (bump i) := by
  unfold bump
  fun_prop

lemma bump_mem (i : Fin 3) (p : Cyl) : bump i p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num)
    ((min_le_left _ _).trans (by linarith [dist_nonneg (x := p.1) (y := proj (center i))]))⟩

lemma bump_pos (i : Fin 3) (p : Cyl) : 0 < bump i p ↔
    dist p.1 (proj (center i)) < 1 / 2 ∧ (0 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 / 2 := by
  unfold bump
  rw [lt_max_iff, or_iff_right (lt_irrefl _), lt_min_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hh : |(p.2 : ℝ) - 1 / 4| < 1 / 4 := by linarith
    exact ⟨by linarith, by linarith [(abs_lt.mp hh).1], by linarith [(abs_lt.mp hh).2]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hh : |(p.2 : ℝ) - 1 / 4| < 1 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩

lemma bump_exclusive {i j : Fin 3} {p : Cyl} (hi : 0 < bump i p) (hj : 0 < bump j p) :
    i = j :=
  arcs_disjoint p.1 ((bump_pos i p).mp hi).1 ((bump_pos j p).mp hj).1

lemma bump_center (i : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bump i (proj (center i), clip (s / 4)) = s := by
  rw [bump]
  simp only [dist_self, mul_zero, sub_zero]
  rw [clip_val (show s / 4 ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  rw [abs_of_nonpos (by linarith [hs.2])]
  have h : 1 - 4 * -(s / 4 - 1 / 4) = s := by ring
  rw [h, min_eq_right hs.2, max_eq_right hs.1]

noncomputable def peak (i : Fin 3) : ℝ := (edge i + 5) / 8

lemma peak_bounds (i : Fin 3) : 1 / 2 < peak i ∧ peak i < 1 := by
  fin_cases i <;> norm_num [peak, edge]

lemma peak_inj : Function.Injective peak := by
  intro i j h
  apply Fin.val_injective
  unfold peak edge at h
  exact_mod_cast (show (i.val : ℝ) = j.val from by linarith)

noncomputable def raw (p : Cyl) : ℝ := ∑ i : Fin 3, profile (peak i) (bump i p)

lemma continuous_raw : Continuous raw := by
  unfold raw
  exact continuous_finsetSum _ (fun i _ => (continuous_profile _).comp (continuous_bump i))

lemma raw_eq_zero {p : Cyl} (h : ∀ i, ¬ 0 < bump i p) : raw p = 0 := by
  unfold raw
  apply Finset.sum_eq_zero
  intro i _
  rw [le_antisymm (le_of_not_gt (h i)) (bump_mem i p).1, profile_zero]

lemma raw_eq_profile {i : Fin 3} {p : Cyl} (hi : 0 < bump i p) :
    raw p = profile (peak i) (bump i p) := by
  unfold raw
  apply Finset.sum_eq_single i
  · intro j _ hj
    have hh : ¬ 0 < bump j p := fun hp => hj (bump_exclusive hp hi)
    rw [le_antisymm (le_of_not_gt hh) (bump_mem j p).1, profile_zero]
  · simp

lemma raw_mem (p : Cyl) : raw p ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i, 0 < bump i p
  · obtain ⟨i, hi⟩ := h
    rw [raw_eq_profile hi]
    exact (profile_bounds (peak_bounds i).1 (peak_bounds i).2 (bump_mem i p)).1
  · rw [raw_eq_zero (fun i hi => h ⟨i, hi⟩)]
    exact ⟨le_rfl, zero_le_one⟩

noncomputable def counter (p : Cyl) : unitInterval := ⟨raw p, raw_mem p⟩

lemma continuous_counter : Continuous counter := continuous_raw.subtype_mk raw_mem

lemma raw_center (i : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    raw (proj (center i), clip (s / 4)) = profile (peak i) s := by
  by_cases hh : 0 < s
  · have hb := bump_center i hs
    rw [raw_eq_profile (show 0 < bump i (proj (center i), clip (s / 4)) by rwa [hb]), hb]
  · have he : s = 0 := le_antisymm (le_of_not_gt hh) hs.1
    rw [he, profile_zero]
    apply raw_eq_zero
    intro j hj
    have hv := ((bump_pos j _).mp hj).2.1
    change 0 < (clip ((0 : ℝ) / 4) : ℝ) at hv
    rw [clip_val (by norm_num)] at hv
    norm_num at hv

lemma surjective_counter : Function.Surjective counter := by
  intro y
  have hy : (y : ℝ) ∈ Icc (profile (peak 0) 0) (profile (peak 0) 1) := by
    rw [profile_zero, profile_one]
    exact y.property
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_profile (peak 0)).continuousOn hy
  exact ⟨(proj (center 0), clip (s / 4)), Subtype.ext ((raw_center 0 hs).trans he)⟩

def sector (i : Fin 3) : Set Cyl := {p | 0 < bump i p}

lemma sector_open (i : Fin 3) : IsOpen (sector i) :=
  isOpen_lt continuous_const (continuous_bump i)

lemma sector_positive {p : Cyl} (hp : 0 < raw p) : p ∈ ⋃ i, sector i := by
  by_contra hn
  have hz : raw p = 0 := raw_eq_zero (by
    intro i hi
    exact hn (mem_iUnion.mpr ⟨i, hi⟩))
  linarith

lemma raw_positive {p : Cyl} {i : Fin 3} (hp : 0 < bump i p) : 0 < raw p := by
  rw [raw_eq_profile hp]
  obtain ⟨hm, hz, _⟩ := profile_bounds (peak_bounds i).1 (peak_bounds i).2 (bump_mem i p)
  exact lt_of_le_of_ne hm.1 (Ne.symm (fun h => (ne_of_gt hp) (hz.mp h)))

noncomputable def point (p : ℝ × ℝ) : Cyl := (proj p.1, clip p.2)

lemma continuous_point : Continuous point :=
  (continuous_proj.comp continuous_fst).prodMk (continuous_clip.comp continuous_snd)

def rectangle (i : Fin 3) : Set (ℝ × ℝ) :=
  Ioo (edge i) (edge i + 1) ×ˢ Ioo 0 (1 / 2)

lemma rectangle_bump (i : Fin 3) {p : ℝ × ℝ} (hp : p ∈ rectangle i) :
    0 < bump i (point p) := by
  rcases hp with ⟨hx, ht⟩
  apply (bump_pos _ _).mpr
  change dist (proj p.1) (proj (center i)) < 1 / 2 ∧
    0 < (clip p.2 : ℝ) ∧ (clip p.2 : ℝ) < 1 / 2
  rw [clip_val ⟨ht.1.le, by linarith [ht.2]⟩]
  exact ⟨(open_arc i _).mpr ⟨p.1, hx, rfl⟩, ht⟩

lemma sector_image {r : Cyl → Cyl} (hr : Continuous r)
    (he : ∀ p, raw (r p) = raw p) (i : Fin 3) :
    ∃ j : Fin 3, ∀ p ∈ rectangle i, 0 < bump j (r (point p)) := by
  classical
  let s := (r ∘ point) '' rectangle i
  have hs : IsPreconnected s :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hr.comp continuous_point).continuousOn
  have hh : (center i, (1 / 4 : ℝ)) ∈ rectangle i := by
    change (_ ∈ Ioo (edge i) (edge i + 1)) ∧ (_ ∈ Ioo _ _)
    unfold center
    constructor <;> constructor <;> linarith
  have hpos : ∀ p ∈ s, p ∈ ⋃ j, sector j := by
    rintro p ⟨x, hx, rfl⟩
    exact sector_positive (by
      change 0 < raw (r (point x))
      rw [he]
      exact raw_positive (rectangle_bump _ hx))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hpos _ ⟨_, hh, rfl⟩)
  let rest := ⋃ k : {k : Fin 3 // k ≠ j}, sector k.val
  have hrest : IsOpen rest := isOpen_iUnion (fun k => sector_open k.val)
  have hd : Disjoint (sector j) rest := by
    rw [disjoint_left]
    intro x h₁ h₂
    obtain ⟨k, hk⟩ := mem_iUnion.mp h₂
    exact k.property (bump_exclusive hk h₁)
  have hu : s ⊆ sector j ∪ rest := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hpos _ hx)
    by_cases h : k = j
    · exact Or.inl (h ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
  have hj' : s ⊆ sector j :=
    hs.subset_left_of_subset_union (sector_open j) hrest hd hu
      ⟨_, ⟨_, hh, rfl⟩, hj⟩
  exact ⟨j, fun p hp => hj' ⟨p, hp, rfl⟩⟩

set_option maxHeartbeats 1500000 in
lemma preserves_sector {r : Cyl → Cyl} (hr : Continuous r)
    (he : ∀ p, raw (r p) = raw p) (i : Fin 3) :
    ∀ p ∈ rectangle i, 0 < bump i (r (point p)) := by
  obtain ⟨j, hj⟩ := sector_image hr he i
  let path : ℝ → Cyl := fun s => (proj (center i), clip (s / 4))
  have hpath : Continuous path := continuous_const.prodMk
    (continuous_clip.comp (continuous_id.div_const 4))
  let g : ℝ → ℝ := bump j ∘ r ∘ path
  have hg : Continuous g := (continuous_bump j).comp (hr.comp hpath)
  have hop : ∀ s ∈ Ioo (0 : ℝ) 1, profile (peak j) (g s) = profile (peak i) s := by
    intro s hs
    have hp : (center i, s / 4) ∈ rectangle i := by
      change center i ∈ Ioo (edge i) (edge i + 1) ∧ s / 4 ∈ Ioo (0 : ℝ) (1 / 2)
      unfold center
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hb : 0 < bump j (r (path s)) := hj (center i, s / 4) hp
    change profile (peak j) (bump j (r (path s))) = _
    rw [← raw_eq_profile hb, he]
    exact raw_center i ⟨hs.1.le, hs.2.le⟩
  have hcl : IsClosed {s | profile (peak j) (g s) = profile (peak i) s} :=
    isClosed_eq ((continuous_profile _).comp hg) (continuous_profile _)
  have hall := hcl.closure_subset_iff.mpr hop
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hall
  have h0 := hall (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have h1 := hall (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  change profile (peak j) (g 0) = profile (peak i) 0 at h0
  change profile (peak j) (g 1) = profile (peak i) 1 at h1
  rw [profile_zero] at h0
  rw [profile_one] at h1
  have gb (s : ℝ) : g s ∈ Icc (0 : ℝ) 1 := bump_mem j (r (path s))
  have g0 := (profile_bounds (peak_bounds j).1 (peak_bounds j).2 (gb 0)).2.1.mp h0
  have g1 := (profile_bounds (peak_bounds j).1 (peak_bounds j).2 (gb 1)).2.2.mp h1
  have hij := peak_inj (profile_rigid (peak_bounds i).1 (peak_bounds j).1 hg g0 g1
    (fun s hs => hall hs))
  exact hij.symm ▸ hj

lemma midline_arc {r : Cyl → Cyl} (hr : Continuous r)
    (he : ∀ p, raw (r p) = raw p) (i : Fin 3) {x : ℝ}
    (hx : x ∈ Icc (edge i) (edge i + 1)) :
    (r (proj x, clip (1 / 4))).1 ∈ proj '' Icc (edge i) (edge i + 1) := by
  let d : ℝ → ℝ := fun y => dist (r (proj y, clip (1 / 4))).1 (proj (center i))
  have hd : Continuous d :=
    (continuous_fst.comp (hr.comp (continuous_proj.prodMk continuous_const))).dist continuous_const
  have hc : IsClosed {y | d y ≤ 1 / 2} := isClosed_le hd continuous_const
  have hsub : Ioo (edge i) (edge i + 1) ⊆ {y | d y ≤ 1 / 2} := by
    intro y hy
    have hh : (y, (1 / 4 : ℝ)) ∈ rectangle i := ⟨hy, by norm_num⟩
    exact ((bump_pos i _).mp (preserves_sector hr he i _ hh)).1.le
  have hh := hc.closure_subset_iff.mpr hsub
  rw [closure_Ioo (by linarith : edge i ≠ edge i + 1)] at hh
  exact closed_arc i _ (hh hx)

lemma edge_cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 3) :
    ∃ i : Fin 3, x ∈ Icc (edge i) (edge i + 1) := by
  by_cases h₁ : x ≤ 1
  · exact ⟨0, by simpa [edge] using (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1, h₁⟩)⟩
  · by_cases h₂ : x ≤ 2
    · exact ⟨1, by norm_num [edge]; exact ⟨le_of_not_ge h₁, h₂⟩⟩
    · exact ⟨2, by norm_num [edge]; exact ⟨le_of_not_ge h₂, hx.2⟩⟩

lemma winding_obstruction {L : ℝ → ℝ} (hL : Continuous L) (hp : L 0 = L 3)
    (ha : ∀ x ∈ Icc (0 : ℝ) 3, ‖proj (L x - x)‖ ≤ 1) : False := by
  let g : ℝ → ℝ := fun x => L x - x
  have hg : Continuous g := hL.sub continuous_id
  have hg3 : g 3 = g 0 - 3 := by dsimp [g]; linarith
  let n := round ((3 : ℝ)⁻¹ * g 0)
  have hn : |g 0 - (n : ℝ) * 3| ≤ 1 := by
    have h := ha 0 (by norm_num)
    change ‖((g 0 : ℝ) : Tor)‖ ≤ 1 at h
    rw [AddCircle.norm_eq] at h
    exact h
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 3 by norm_num)
    hg.continuousOn (show (n : ℝ) * 3 - 3 / 2 ∈ Icc (g 3) (g 0) by
      rw [hg3]
      exact ⟨by linarith [(abs_le.mp hn).2], by linarith [(abs_le.mp hn).1]⟩)
  have hb := ha x hx
  change ‖proj (g x)‖ ≤ 1 at hb
  rw [he, proj_sub, proj_mul, zero_sub, norm_neg] at hb
  have hn' : ‖proj (3 / 2)‖ = 3 / 2 := by
    change ‖(((3 / 2 : ℝ)) : Tor)‖ = _
    rw [AddCircle.norm_eq]
    norm_num [round]
  rw [hn'] at hb
  norm_num at hb

set_option maxHeartbeats 2000000 in
lemma no_retraction {r : Cyl → Cyl} (hr : Continuous r)
    (he : ∀ p, raw (r p) = raw p) (q : Cyl) (ht : ∀ z, r (z, 1) = q) : False := by
  let height : unitInterval → unitInterval := fun t => clip (1 - 3 * (t : ℝ) / 4)
  have hh : Continuous height := by
    apply continuous_clip.comp
    fun_prop
  have hh₀ : height 0 = 1 := by
    apply Subtype.ext
    change (clip (1 - 3 * (0 : ℝ) / 4) : ℝ) = 1
    norm_num [clip]
  have hh₁ : height 1 = clip (1 / 4) := by
    change clip (1 - 3 * (1 : ℝ) / 4) = clip (1 / 4)
    congr 1
    norm_num
  let H : C(unitInterval × ℝ, Tor) :=
    ⟨fun p => (r (proj p.2, height p.1)).1,
      continuous_fst.comp (hr.comp ((continuous_proj.comp continuous_snd).prodMk
        (hh.comp continuous_fst)))⟩
  obtain ⟨e, heq⟩ := surjective_proj q.1
  let c : C(ℝ, ℝ) := ⟨fun _ => e, continuous_const⟩
  have H₀ (x : ℝ) : H (0, x) = proj (c x) := by
    change (r (proj x, height 0)).1 = proj e
    rw [hh₀, ht, heq]
  let lift := cover_proj.liftHomotopy H c H₀
  have hl (t : unitInterval) (x : ℝ) : proj (lift (t, x)) = H (t, x) :=
    congrFun (cover_proj.liftHomotopy_lifts H c H₀) (t, x)
  have h0 (x : ℝ) : lift (0, x) = e := cover_proj.liftHomotopy_zero H c H₀ x
  have h03 : proj 0 = proj 3 := by
    change (0 : Tor) = ((3 : ℝ) : Tor)
    exact (AddCircle.coe_period (3 : ℝ)).symm
  have hpaths : (fun t : unitInterval => lift (t, (0 : ℝ))) =
      (fun t : unitInterval => lift (t, (3 : ℝ))) := by
    apply cover_proj.eq_of_comp_eq
      (lift.continuous.comp (continuous_id.prodMk continuous_const))
      (lift.continuous.comp (continuous_id.prodMk continuous_const)) _ 0
    · exact (h0 0).trans (h0 3).symm
    · funext t
      change proj (lift (t, 0)) = proj (lift (t, 3))
      rw [hl, hl]
      change (r (proj 0, height t)).1 = (r (proj 3, height t)).1
      rw [h03]
  let L : ℝ → ℝ := fun x => lift (1, x)
  apply winding_obstruction (L := L)
    (lift.continuous.comp (continuous_const.prodMk continuous_id)) (congrFun hpaths 1)
  intro x hx
  obtain ⟨i, hi⟩ := edge_cover hx
  obtain ⟨y, hy, ey⟩ := midline_arc hr he i hi
  have hp : proj (L x) = proj y := by
    change proj (lift (1, x)) = proj y
    rw [hl]
    change (r (proj x, height 1)).1 = proj y
    rw [hh₁, ey]
  have hxy : |y - x| ≤ 1 := abs_le.mpr
    ⟨by linarith [hi.2, hy.1], by linarith [hy.2, hi.1]⟩
  rw [proj_sub, hp, ← proj_sub, norm_proj_of_small (by linarith : |y - x| < 3 / 2)]
  exact hxy

end Counter430767

open Counter430767

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_430767.main := by
  intro h
  let e : Cyl ≃ₜ Circle × unitInterval :=
    (AddCircle.homeomorphCircle (T := (3 : ℝ)) (by norm_num)).prodCongr (Homeomorph.refl _)
  let f : Circle × unitInterval → unitInterval := counter ∘ e.symm
  have hf : Continuous f := continuous_counter.comp e.symm.continuous
  have hs : Function.Surjective f := surjective_counter.comp e.symm.surjective
  let U : Set (Circle × unitInterval) := {p | (1 / 2 : ℝ) < (p.2 : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have ht : (Set.univ ×ˢ ({(1 : unitInterval)} : Set unitInterval)) ⊆ U := by
    rintro ⟨z, t⟩ ⟨_, ht⟩
    have ht' : t = 1 := ht
    subst t
    change (1 / 2 : ℝ) < 1
    norm_num
  have hz : ∀ p ∈ U, f p = 0 := by
    intro p hp
    apply Subtype.ext
    change raw (e.symm p) = (0 : ℝ)
    apply raw_eq_zero
    intro i hi
    have hh := ((bump_pos i (e.symm p)).mp hi).2.2
    change (p.2 : ℝ) < 1 / 2 at hh
    exact (not_lt_of_ge (le_of_lt hp)) hh
  obtain ⟨r, hr, ⟨q, hq⟩, hfr⟩ := h f hf hs ⟨U, hU, ht, 0, hz⟩
  let R : Cyl → Cyl := e.symm ∘ r ∘ e
  have hR : Continuous R := e.symm.continuous.comp (hr.comp e.continuous)
  have hRraw (p : Cyl) : raw (R p) = raw p := by
    have hfp : f (r (e p)) = f (e p) := congrFun hfr (e p)
    change counter (R p) = counter (e.symm (e p)) at hfp
    rw [e.symm_apply_apply] at hfp
    exact congrArg Subtype.val hfp
  apply no_retraction hR hRraw (e.symm q)
  intro z
  change e.symm (r (e (z, 1))) = e.symm q
  have htop : r (e (z, 1)) = q := hq (e (z, 1)).1
  rw [htop]
