import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Roth differencing attaches two integer labels to each pair of nearby divisors.
-- Small gaps are counted by rectangles in label space. For larger gaps, fixing the
-- Roth label places the other label near an inverse power curve. A determinant
-- bound forces collinearity on short pieces, where curvature bounds occupancy.
-- The sorted gaps then bound the size of the original block.

open Filter Finset
open scoped Topology

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

noncomputable def block (m D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc D (2 * D)).filter fun d =>
    ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊

noncomputable def pairs (s : Finset ℕ) (lo hi : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (s ×ˢ s).filter fun p => p.1 < p.2 ∧ lo < (p.2 : ℝ) - p.1 ∧
    (p.2 : ℝ) - p.1 ≤ hi


noncomputable def F (X a d : ℝ) : ℝ := X / d ^ 2 - X / (d + a) ^ 2

noncomputable def R (X a d : ℝ) : ℝ := X * a ^ 3 / (d ^ 2 * (d + a) ^ 2)

theorem F_eq (X a d : ℝ) (hd : 0 < d) (hda : 0 < d + a) :
    F X a d = X * a * (1 / d / (d + a) ^ 2 + 1 / d ^ 2 / (d + a)) := by
  unfold F
  field_simp [hd.ne', hda.ne']
  <;> ring

theorem R_eq (X a d : ℝ) (hd : 0 < d) (hda : 0 < d + a) :
    R X a d = (2 * d + 3 * a) * (X / (d + a) ^ 2) -
      (2 * d - a) * (X / d ^ 2) := by
  unfold R
  field_simp [hd.ne', hda.ne']
  <;> ring

theorem F_eq_R (X a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    F X a d = R X a d * (2 * d + a) / a ^ 2 := by
  have hda : 0 < d + a := by positivity
  unfold F R
  field_simp [ha.ne', hd.ne', hda.ne']
  <;> ring

theorem witness_error {X H d q D : ℝ} (hH : 0 ≤ H) (hD : 0 < D) (hd : D ≤ d)
    (hq1 : X ≤ q * d ^ 2) (hq2 : q * d ^ 2 ≤ X + H) :
    0 ≤ q - X / d ^ 2 ∧ q - X / d ^ 2 ≤ H / D ^ 2 := by
  have hd0 : 0 < d := hD.trans_le hd
  have h1 := (div_le_iff₀ (sq_pos_of_pos hd0)).mpr hq1
  have h2 := (le_div_iff₀ (sq_pos_of_pos hd0)).mpr hq2
  rw [add_div] at h2
  have h3 : H / d ^ 2 ≤ H / D ^ 2 := by gcongr
  exact ⟨by linarith, by linarith⟩

theorem label_errors {X H a d u v D : ℝ}
    (hH : 0 ≤ H) (hD : 0 < D) (hd : D ≤ d) (ha : 0 < a) (hda : d + a ≤ 2 * D)
    (hu : 0 ≤ u - X / d ^ 2 ∧ u - X / d ^ 2 ≤ H / D ^ 2)
    (hv : 0 ≤ v - X / (d + a) ^ 2 ∧ v - X / (d + a) ^ 2 ≤ H / D ^ 2) :
    |(u - v) - F X a d| ≤ H / D ^ 2 ∧
      |((2 * d + 3 * a) * v - (2 * d - a) * u) - R X a d| ≤ 8 * H / D := by
  have hd0 : 0 < d := hD.trans_le hd
  have hda0 : 0 < d + a := by positivity
  have hL : 0 ≤ 2 * d - a := by linarith
  have hL' : 2 * d - a ≤ 8 * D := by linarith
  have hU : 0 ≤ 2 * d + 3 * a := by positivity
  have hU' : 2 * d + 3 * a ≤ 8 * D := by linarith
  have hH' : 0 ≤ H / D ^ 2 := by positivity
  have hprod1 := mul_le_mul hL' hu.2 hu.1 (by positivity : 0 ≤ 8 * D)
  have hprod2 := mul_le_mul hU' hv.2 hv.1 (by positivity : 0 ≤ 8 * D)
  have hscale : 8 * D * (H / D ^ 2) = 8 * H / D := by field_simp
  rw [hscale] at hprod1 hprod2
  constructor
  · rw [F, abs_le]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  · rw [R_eq X a d hd0 hda0, abs_le]
    constructor <;> nlinarith [mul_nonneg hL hu.1, mul_nonneg hU hv.1]

theorem R_le {X a d D : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hD : 0 < D) (hd : D ≤ d) :
    R X a d ≤ X * a ^ 3 / D ^ 4 := by
  unfold R
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    D ^ 4 = D ^ 2 * D ^ 2 := by ring
    _ ≤ d ^ 2 * (d + a) ^ 2 := by
      have hd0 : 0 ≤ d := hD.le.trans hd
      have hda : D ≤ d + a := by linarith
      gcongr

theorem R_lower {X a d D : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hD : 0 < D)
    (hd : D ≤ d) (hda : d + a ≤ 2 * D) :
    X * a ^ 3 / (16 * D ^ 4) ≤ R X a d := by
  unfold R
  have hd0 := hD.trans_le hd
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    d ^ 2 * (d + a) ^ 2 ≤ (2 * D) ^ 2 * (2 * D) ^ 2 := by
      have hd0 : 0 ≤ d := hD.le.trans hd
      have hd' : d ≤ 2 * D := by linarith
      gcongr
    _ = 16 * D ^ 4 := by ring

theorem F_le {X a d D : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hD : 0 < D) (hd : D ≤ d) :
    F X a d ≤ 2 * X * a / D ^ 3 := by
  have hd0 : 0 < d := hD.trans_le hd
  have hda0 : 0 < d + a := by positivity
  have hda : D ≤ d + a := by linarith
  rw [F_eq X a d hd0 hda0]
  have h1 : 1 / d / (d + a) ^ 2 ≤ 1 / D ^ 3 := by
    rw [div_div]
    gcongr
    calc
      D ^ 3 = D * D ^ 2 := by ring
      _ ≤ d * (d + a) ^ 2 := by gcongr
  have h2 : 1 / d ^ 2 / (d + a) ≤ 1 / D ^ 3 := by
    rw [div_div]
    gcongr
    calc
      D ^ 3 = D ^ 2 * D := by ring
      _ ≤ d ^ 2 * (d + a) := by gcongr
  calc
    X * a * (1 / d / (d + a) ^ 2 + 1 / d ^ 2 / (d + a)) ≤
      X * a * (1 / D ^ 3 + 1 / D ^ 3) := by gcongr
    _ = _ := by ring

theorem F_lower {X a d D : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hD : 0 < D)
    (hd : D ≤ d) (hda : d + a ≤ 2 * D) :
    X * a / (8 * D ^ 3) ≤ F X a d := by
  have hd0 : 0 < d := hD.trans_le hd
  have hda0 : 0 < d + a := by positivity
  rw [F_eq X a d hd0 hda0]
  have h1 : 1 / (8 * D ^ 3) ≤ 1 / d / (d + a) ^ 2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      d * (d + a) ^ 2 ≤ (2 * D) * (2 * D) ^ 2 := by
        have hd' : d ≤ 2 * D := by linarith
        gcongr
      _ = _ := by ring
  rw [div_eq_mul_inv, ← one_div]
  gcongr
  exact h1.trans (le_add_of_nonneg_right (by positivity))

theorem F_sep {X a d e D : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hD : 0 < D)
    (hd : D ≤ d) (hde : d + 1 ≤ e) (hea : e + a ≤ 2 * D) :
    X * a / (16 * D ^ 4) ≤ F X a d - F X a e := by
  have hd0 : 0 < d := hD.trans_le hd
  have he0 : 0 < e := by linarith
  have hda0 : 0 < d + a := by positivity
  have hea0 : 0 < e + a := by positivity
  have hdle : d ≤ e := by linarith
  have hda : d + a ≤ e + a := by linarith
  rw [F_eq X a d hd0 hda0, F_eq X a e he0 hea0, ← mul_sub]
  have h1 : 1 / d ^ 2 / (d + a) ≥ 1 / e ^ 2 / (e + a) := by
    simp only [div_div]
    gcongr
  have h2 : 1 / d / (e+a)^2 ≤ 1 / d / (d+a)^2 := by gcongr
  have h3 : 1 / (16 * D ^ 4) ≤ (1 / d - 1 / e) / (e + a) ^ 2 := by
    rw [show 1 / d - 1 / e = (e - d) / (d * e) by field_simp [hd0.ne', he0.ne'] <;> ring,
      div_div]
    calc
      1 / (16 * D ^ 4) ≤ 1 / (d * e * (e + a) ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        calc
          d * e * (e + a) ^ 2 ≤ (2 * D) * (2 * D) * (2 * D) ^ 2 := by
            have he' : e ≤ 2 * D := by linarith
            have hd' := hdle.trans he'
            gcongr
          _ = _ := by ring
      _ ≤ _ := by gcongr; linarith
  rw [sub_div] at h3
  rw [div_eq_mul_inv, ← one_div]
  gcongr
  linarith

theorem F_diff_le {X a d e D : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (hD : 0 < D)
    (hd : D ≤ d) (hde : d ≤ e) (hea : e + a ≤ 2 * D) :
    F X a d - F X a e ≤ (R X a d - R X a e) * (4 * D) / a ^ 2 := by
  have hd0 : 0 < d := hD.trans_le hd
  have he0 := hd0.trans_le hde
  have hRap : 0 ≤ R X a e := by unfold R; positivity
  have hRmono : R X a e ≤ R X a d := by
    unfold R
    gcongr <;> linarith
  rw [F_eq_R X a d ha hd0, F_eq_R X a e ha he0, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    R X a d * (2 * d + a) - R X a e * (2 * e + a) ≤
      (R X a d - R X a e) * (2 * d + a) := by
        have h := mul_le_mul_of_nonneg_left (by linarith : 2*d+a ≤ 2*e+a) hRap
        linarith
    _ ≤ _ := by gcongr; linarith


def gap (p : ℕ × ℕ) : ℕ := p.2 - p.1

noncomputable def cofactor (m d : ℕ) : ℕ := by
  classical
  exact if h : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊
    then Classical.choose h else 0

noncomputable def diff (m : ℕ) (p : ℕ × ℕ) : ℤ :=
  (cofactor m p.1 : ℤ) - cofactor m p.2

noncomputable def roth (m : ℕ) (p : ℕ × ℕ) : ℤ :=
  (2 * (p.1 : ℤ) + 3 * (gap p : ℤ)) * (cofactor m p.2 : ℤ) -
    (2 * (p.1 : ℤ) - (gap p : ℤ)) * (cofactor m p.1 : ℤ)

theorem mem_block {m D d : ℕ} (hd : d ∈ block m D) :
    D ≤ d ∧ d ≤ 2 * D ∧
      m ≤ cofactor m d * d ^ 2 ∧
      cofactor m d * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
  classical
  unfold block at hd
  obtain ⟨hI, hq⟩ := Finset.mem_filter.mp hd
  obtain ⟨hL,hU⟩ := Finset.mem_Icc.mp hI
  refine ⟨hL, hU, ?_⟩
  have hex : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := hq
  rw [cofactor, dif_pos hex]
  exact Classical.choose_spec hex

theorem pair_data {m D : ℕ} {lo hi : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ pairs (block m D) lo hi) (hD : 0 < D) :
    (D : ℝ) ≤ p.1 ∧ 1 ≤ (gap p : ℝ) ∧ (p.1 : ℝ) + gap p ≤ 2 * D ∧
    lo < (gap p : ℝ) ∧ (gap p : ℝ) ≤ hi ∧
    |(diff m p : ℝ) - F m (gap p) p.1| ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2 ∧
    |(roth m p : ℝ) - R m (gap p) p.1| ≤ 8 * (m : ℝ) ^ ((1 : ℝ) / 5) / D := by
  unfold pairs at hp
  obtain ⟨hmem, hlt, hlow, hhigh⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
  obtain ⟨h1L, h1U, h1M, h1H⟩ := mem_block h1
  obtain ⟨h2L, h2U, h2M, h2H⟩ := mem_block h2
  set H := (m : ℝ) ^ ((1 : ℝ) / 5)
  have hH : 0 ≤ H := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : (p.1 : ℝ) + (gap p : ℝ) = p.2 := by rw [gap, Nat.cast_sub hlt.le]; ring
  have hgap : (1 : ℝ) ≤ gap p := by
    have h : 1 ≤ gap p := by unfold gap; omega
    exact_mod_cast h
  have hfloor : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH
  have h1MR : (m : ℝ) ≤ (cofactor m p.1 : ℝ) * (p.1 : ℝ) ^ 2 := by exact_mod_cast h1M
  have h2MR : (m : ℝ) ≤ (cofactor m p.2 : ℝ) * (p.2 : ℝ) ^ 2 := by exact_mod_cast h2M
  have h1HR : (cofactor m p.1 : ℝ) * (p.1 : ℝ) ^ 2 ≤ (m : ℝ) + (⌊H⌋₊ : ℝ) := by
    exact_mod_cast h1H
  have h2HR : (cofactor m p.2 : ℝ) * (p.2 : ℝ) ^ 2 ≤ (m : ℝ) + (⌊H⌋₊ : ℝ) := by
    exact_mod_cast h2H
  have hd1 : (D : ℝ) ≤ p.1 := by exact_mod_cast h1L
  have hd2 : (D : ℝ) ≤ p.2 := by exact_mod_cast h2L
  have h12 : (p.1 : ℝ) + gap p ≤ 2 * (D : ℝ) := by rw [hs]; exact_mod_cast h2U
  have he1 := witness_error hH hD' hd1 h1MR (h1HR.trans (by gcongr))
  have he2 := witness_error hH hD' hd2 h2MR (h2HR.trans (by gcongr))
  rw [← hs] at he2
  have h := label_errors hH hD' hd1 (by linarith : (0 : ℝ) < gap p) h12 he1 he2
  refine ⟨hd1, hgap, h12, by linarith, by linarith, ?_, ?_⟩
  · simpa [diff] using h.1
  · simpa [roth] using h.2

theorem pair_eq {p q : ℕ × ℕ} (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (ha : gap p = gap q) (hd : p.1 = q.1) : p = q := by
  apply Prod.ext hd
  dsimp [gap] at ha
  omega

theorem pos_diff_nonneg_roth {m D : ℕ} {lo hi : ℝ} {p : ℕ × ℕ}
    (hD : 0 < D) (hp : p ∈ pairs (block m D) lo hi)
    (hstrong : 2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2) <
      (m : ℝ) / (16 * (D : ℝ) ^ 4))
    (hnoise : 8 * (m : ℝ) ^ ((1 : ℝ) / 5) / D < 1) :
    0 < diff m p ∧ 0 ≤ roth m p := by
  obtain ⟨hd, ha, hda, _, _, hb, hr⟩ := pair_data hp hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hF := F_lower (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ gap p) hD' hd hda
  have h' : (m : ℝ) / (16 * (D : ℝ) ^ 4) ≤ m * (gap p : ℝ) / (8 * (D : ℝ) ^ 3) := by
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hm' : (m : ℝ) ≤ m * (gap p : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)
    refine div_le_div₀ (by positivity) hm' (by positivity) ?_
    calc
      8 * (D : ℝ) ^ 3 ≤ 16 * (D : ℝ) ^ 3 * D := by
        calc
          8 * (D : ℝ) ^ 3 ≤ 16 * (D : ℝ) ^ 3 := by gcongr <;> norm_num
          _ ≤ 16 * (D : ℝ) ^ 3 * D := le_mul_of_one_le_right (by positivity) hD1
      _ = _ := by ring
  have hR0 : 0 ≤ R m (gap p) p.1 := by unfold R; positivity
  rw [abs_le] at hb hr
  constructor
  · have hpos : (0 : ℝ) < (diff m p : ℝ) := by
      linarith [hb.1, h', hF, show (0 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ 2 by positivity]
    exact_mod_cast hpos
  · have hneg : (-1 : ℝ) < (roth m p : ℝ) := by linarith [hr.1]
    have hin : (-1 : ℤ) < roth m p := by exact_mod_cast hneg
    omega

theorem inj_gap_diff {m D : ℕ} {lo hi : ℝ}
    (hD : 0 < D) (hstrong : 2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2) <
      (m : ℝ) / (16 * (D : ℝ) ^ 4)) :
    Set.InjOn (fun p => (gap p, diff m p)) (pairs (block m D) lo hi : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  change p ∈ pairs (block m D) lo hi at hp
  change q ∈ pairs (block m D) lo hi at hq
  have ha : gap p = gap q := congrArg Prod.fst heq
  have hb : diff m p = diff m q := congrArg Prod.snd heq
  have hp' := pair_data hp hD
  have hq' := pair_data hq hD
  rw [← ha, ← hb] at hq'
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hma : (m : ℝ) ≤ m * (gap p : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hp'.2.1 (Nat.cast_nonneg m)
  have core {d e : ℕ} (hd : (D : ℝ) ≤ d) (he : (e : ℝ) + gap p ≤ 2 * D)
      (hlt : d < e)
      (hdF : |(diff m p : ℝ) - F m (gap p) d| ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ)^2)
      (heF : |(diff m p : ℝ) - F m (gap p) e| ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ)^2) :
      False := by
    have hn : d + 1 ≤ e := by omega
    have ht := F_sep (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ gap p) hD' hd
      (by exact_mod_cast hn) he
    have hl := (div_le_div_of_nonneg_right hma (by positivity : 0 ≤ 16*(D : ℝ)^4)).trans ht
    rw [abs_le] at hdF heF
    linarith [hdF.1, heF.2]
  have hd : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact (core hp'.1 hq'.2.2.1 h hp'.2.2.2.2.2.1 hq'.2.2.2.2.2.1).elim
    · exact h
    · exact (core hq'.1 hp'.2.2.1 h hq'.2.2.2.2.2.1 hp'.2.2.2.2.2.1).elim
  apply pair_eq _ _ ha hd
  · unfold pairs at hp; exact (Finset.mem_filter.mp hp).2.1.le
  · unfold pairs at hq; exact (Finset.mem_filter.mp hq).2.1.le

theorem inj_gap_roth {m D : ℕ} {lo hi : ℝ}
    (hD : 0 < D)
    (hstrong : 2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2) <
      (m : ℝ) / (16 * (D : ℝ) ^ 4))
    (hgapbig : ∀ p ∈ pairs (block m D) lo hi, 0 < roth m p →
      2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2) +
        64 * (m : ℝ) ^ ((1 : ℝ) / 5) / (gap p : ℝ) ^ 2 < 1) :
    Set.InjOn (fun p => (gap p, roth m p))
      (((pairs (block m D) lo hi).filter (fun p => 0 < roth m p)) : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  rw [Finset.mem_coe, Finset.mem_filter] at hp hq
  have ha : gap p = gap q := congrArg Prod.fst heq
  have hr : roth m p = roth m q := congrArg Prod.snd heq
  obtain ⟨hd, ha1, hda, _, _, hb, hpR⟩ := pair_data hp.1 hD
  obtain ⟨he, _, hea, _, _, hc, hqR⟩ := pair_data hq.1 hD
  rw [← ha] at hea hc hqR
  rw [← hr] at hqR
  have hg := hgapbig p hp.1 hp.2
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ha0 : (0 : ℝ) < gap p := by linarith
  have hR : R m (gap p) p.1 - R m (gap p) q.1 ≤ 16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D := by
    rw [abs_le] at hpR hqR
    simp only [mul_div_assoc] at hpR hqR ⊢
    linarith [hpR.1, hqR.2]
  have hR' : R m (gap p) q.1 - R m (gap p) p.1 ≤ 16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D := by
    rw [abs_le] at hpR hqR
    simp only [mul_div_assoc] at hpR hqR ⊢
    linarith [hpR.2, hqR.1]
  have core (x y : ℕ) (hx : (D : ℝ) ≤ x) (hy : (y : ℝ) + gap p ≤ 2 * D)
      (hle : x ≤ y) (hxyR : R m (gap p) x - R m (gap p) y ≤
        16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D) :
      F m (gap p) x - F m (gap p) y ≤ 64 * (m : ℝ) ^ ((1 : ℝ) / 5) / (gap p : ℝ) ^ 2 := by
    refine (F_diff_le (Nat.cast_nonneg m) ha0 hD' hx (by exact_mod_cast hle) hy).trans ?_
    calc
      (R m (gap p) x - R m (gap p) y) * (4 * D) / (gap p : ℝ) ^ 2 ≤
        (16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D) * (4 * D) / (gap p : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp <;> ring
  have hF : |F m (gap p) p.1 - F m (gap p) q.1| ≤
      64 * (m : ℝ) ^ ((1 : ℝ) / 5) / (gap p : ℝ) ^ 2 := by
    have hp0 : (0 : ℝ) < p.1 := hD'.trans_le hd
    have hq0 : (0 : ℝ) < q.1 := hD'.trans_le he
    rcases le_total p.1 q.1 with hh | hh
    · have hFl : F m (gap p) q.1 ≤ F m (gap p) p.1 := by
        rw [F_eq _ _ _ (hD'.trans_le he) (by positivity),
          F_eq _ _ _ (hD'.trans_le hd) (by positivity)]
        gcongr
      rw [abs_of_nonneg (sub_nonneg.mpr hFl)]
      exact core _ _ hd hea hh hR
    · have hFl : F m (gap p) p.1 ≤ F m (gap p) q.1 := by
        rw [F_eq _ _ _ (hD'.trans_le he) (by positivity),
          F_eq _ _ _ (hD'.trans_le hd) (by positivity)]
        gcongr
      rw [abs_of_nonpos (sub_nonpos.mpr hFl), neg_sub]
      exact core _ _ he hda hh hR'
  have hbq : diff m p = diff m q := by
    rw [abs_le] at hb hc hF
    have habs : |(diff m p : ℝ) - (diff m q : ℝ)| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hb.1,hc.2,hF.1], by linarith [hb.2,hc.1,hF.2]⟩
    have hI : |diff m p - diff m q| < (1 : ℤ) := by exact_mod_cast habs
    rw [abs_lt] at hI
    omega
  exact inj_gap_diff hD hstrong hp.1 hq.1 (Prod.ext ha hbq)


theorem card_rectangle {α : Type*} (s : Finset α) (f : α → ℕ × ℤ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hinj : Set.InjOn f (s : Set α))
    (hbox : ∀ p ∈ s, 1 ≤ (f p).1 ∧ ((f p).1 : ℝ) ≤ A ∧
      0 < (f p).2 ∧ ((f p).2 : ℝ) ≤ B) :
    (s.card : ℝ) ≤ A * B := by
  classical
  let t := Finset.Icc 1 ⌊A⌋₊ ×ˢ Finset.Icc 1 ⌊B⌋₊
  let g (p : α) := ((f p).1, (f p).2.toNat)
  have hmap : Set.MapsTo g (s : Set α) (t : Set (ℕ × ℕ)) := by
    intro p hp
    obtain ⟨ha, hA', hb, hB'⟩ := hbox p hp
    have hr : (0 : ℤ) ≤ (f p).2 := hb.le
    have hib : (1 : ℤ) ≤ (f p).2 := by omega
    have hnat := Int.toNat_of_nonneg hr
    have hbR : ((f p).2.toNat : ℝ) ≤ B := by
      have hcast : ((f p).2.toNat : ℝ) = ((f p).2 : ℝ) := by exact_mod_cast hnat
      rwa [hcast]
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨ha, (Nat.le_floor_iff hA).mpr hA'⟩,
      ⟨by change 1 ≤ (f p).2.toNat; omega, (Nat.le_floor_iff hB).mpr hbR⟩⟩
  have hg : Set.InjOn g (s : Set α) := by
    intro p hp q hq he
    have hp0 := (hbox p hp).2.2.1.le
    have hq0 := (hbox q hq).2.2.1.le
    apply hinj hp hq
    have hfst := congrArg Prod.fst he
    refine Prod.ext (show (f p).1 = (f q).1 from hfst) ?_
    have h := congrArg (fun z : ℕ × ℕ => (z.2 : ℤ)) he
    simpa [g, Int.toNat_of_nonneg hp0, Int.toNat_of_nonneg hq0] using h
  have hc := Finset.card_le_card_of_injOn g hmap hg
  simp only [t, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hc' : (s.card : ℝ) ≤ (⌊A⌋₊ : ℝ) * (⌊B⌋₊ : ℝ) := by exact_mod_cast hc
  exact hc'.trans (by gcongr <;> apply Nat.floor_le <;> assumption)

theorem rpow_large (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, C < (m : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C

theorem rpow_lt_of_scale {X t : ℝ} (hX : 1 ≤ X)
    (hscale : 10000000 < X ^ ((1 : ℝ) / 10000)) (ht : (1 : ℝ) / 10000 ≤ t) :
    10000000 < X ^ t :=
  hscale.trans_le (Real.rpow_le_rpow_of_exponent_le hX ht)

theorem pair_scales {m D : ℕ} (hX : (1 : ℝ) ≤ m)
    (hscale : 10000000 < (m : ℝ) ^ ((1 : ℝ) / 10000))
    (hlo : (m : ℝ) ^ ((1 : ℝ) / 3) < D)
    (hhi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    0 < D ∧
    2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2) < (m : ℝ) / (16 * (D : ℝ) ^ 4) ∧
    16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D < 1 ∧
    2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ) ^ 2) < 1 / 2 := by
  let X : ℝ := m
  have hX0 : 0 < X := by linarith
  have hD : (0 : ℝ) < D := (Real.rpow_pos_of_pos hX0 _).trans hlo
  have hDn : 0 < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDn
  have hp0 := Real.rpow_pos_of_pos hX0 ((1 : ℝ) / 5)
  have hnoise : 16 * X ^ ((1 : ℝ) / 5) < (D : ℝ) := by
    have hbig := rpow_lt_of_scale hX hscale (show (1 : ℝ) / 10000 ≤ 2 / 15 by norm_num)
    calc
      16 * X ^ ((1 : ℝ) / 5) < X ^ ((2 : ℝ) / 15) * X ^ ((1 : ℝ) / 5) :=
        mul_lt_mul_of_pos_right (by linarith) hp0
      _ = X ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hX0]; norm_num
      _ < _ := hlo
  refine ⟨hDn, ?_, (div_lt_iff₀ hD).mpr (by simpa using hnoise), ?_⟩
  · have hD2 : (D : ℝ)^2 ≤ X ^ ((74 : ℝ) / 100) := by
      have h := pow_le_pow_left₀ hD.le hhi 2
      rwa [← Real.rpow_natCast ((m : ℝ) ^ ((37 : ℝ) / 100)) 2,
        ← Real.rpow_mul hX0.le, show ((37 : ℝ) / 100) *
        (↑(2 : ℕ) : ℝ) = 74 / 100 by norm_num] at h
    have hXD : 32 * X ^ ((1 : ℝ) / 5) * (D : ℝ)^2 < X := by
      have hbig := rpow_lt_of_scale hX hscale (show (1 : ℝ) / 10000 ≤ 6 / 100 by norm_num)
      calc
        32 * X ^ ((1 : ℝ) / 5) * (D : ℝ)^2 ≤
          32 * X ^ ((1 : ℝ) / 5) * X ^ ((74 : ℝ) / 100) := by gcongr
        _ = 32 * X ^ ((94 : ℝ) / 100) := by
          rw [mul_assoc, ← Real.rpow_add hX0]; norm_num
        _ < X ^ ((6 : ℝ) / 100) * X ^ ((94 : ℝ) / 100) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = X := by rw [← Real.rpow_add hX0]; norm_num
    change 2 * (X ^ ((1 : ℝ) / 5) / (D : ℝ)^2) < X / (16 * (D : ℝ)^4)
    calc
      2 * (X ^ ((1 : ℝ) / 5) / (D : ℝ)^2) =
        (32 * X ^ ((1 : ℝ) / 5) * (D : ℝ)^2) / (16 * (D : ℝ)^4) := by field_simp <;> ring
      _ < _ := by gcongr
  · change 2 * (X ^ ((1 : ℝ) / 5) / (D : ℝ)^2) < 1 / 2
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hDD : (D : ℝ) ≤ (D : ℝ)^2 := by rw [sq]; exact le_mul_of_one_le_right hD.le hD1
    linarith

theorem roth_pos_implies_gap {m D : ℕ} {lo hi : ℝ} {p : ℕ × ℕ}
    (hX : (1 : ℝ) ≤ m) (hlo : (m : ℝ) ^ ((1 : ℝ) / 3) < D)
    (hD : 0 < D) (hp : p ∈ pairs (block m D) lo hi) (hr0 : 0 < roth m p)
    (hnoise : 16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D < 1) :
    (m : ℝ) ^ ((1 : ℝ) / 9) / 2 ≤ (gap p : ℝ) := by
  obtain ⟨hd, ha, hda, _, _, _, hr⟩ := pair_data hp hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hm0 : (0 : ℝ) < m := by linarith
  have hr1 : (1 : ℝ) ≤ (roth m p : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ roth m p)
  have hR : (1 : ℝ) / 2 ≤ R m (gap p) p.1 := by
    rw [abs_le] at hr
    simp only [mul_div_assoc] at hr hnoise
    linarith [hr.2]
  have hupper := R_le (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ gap p) hD' hd
  have hhalf : (D : ℝ) ^ 4 / 2 ≤ (m : ℝ) * (gap p : ℝ)^3 := by
    have h := (le_div_iff₀ (by positivity : 0 < (D : ℝ)^4)).mp (hR.trans hupper)
    linarith
  have hfour : (m : ℝ) * (m : ℝ)^((1 : ℝ)/3) ≤ (D : ℝ)^4 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)^((1 : ℝ)/3)) hlo.le 4
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le] at hh
    calc
      (m : ℝ) * (m : ℝ)^((1 : ℝ)/3) =
        (m : ℝ)^(((1 : ℝ)/3) * (↑(4 : ℕ) : ℝ)) := by
          conv_lhs => congr; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm0]
          norm_num
      _ ≤ _ := hh
  have hcub : (m : ℝ)^((1 : ℝ)/3) / 2 ≤ (gap p : ℝ)^3 := by
    apply le_of_mul_le_mul_left _ hm0
    linarith
  have heq : ((m : ℝ) ^ ((1 : ℝ) / 9) / 2)^3 = (m : ℝ)^((1 : ℝ)/3) / 8 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  have hnon : (0 : ℝ) ≤ (m : ℝ)^((1 : ℝ)/3) := by positivity
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp
    (by rw [heq]; linarith)

theorem positive_gap_budget {m D : ℕ} {lo hi : ℝ}
    (hX : (1 : ℝ) ≤ m)
    (hscale : 10000000 < (m : ℝ) ^ ((1 : ℝ) / 10000))
    (hlo : (m : ℝ) ^ ((1 : ℝ) / 3) < D) (hD : 0 < D)
    (hnoise : 16 * (m : ℝ) ^ ((1 : ℝ) / 5) / D < 1)
    (hhalf : 2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ)^2) < 1 / 2) :
    ∀ p ∈ pairs (block m D) lo hi, 0 < roth m p →
      2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / (D : ℝ)^2) +
        64 * (m : ℝ) ^ ((1 : ℝ) / 5) / (gap p : ℝ) ^ 2 < 1 := by
  intro p hp hr
  have hm0 : (0 : ℝ) < m := by linarith
  have hpG := roth_pos_implies_gap hX hlo hD hp hr hnoise
  have haux : (128 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 5) <
      ((m : ℝ) ^ ((1 : ℝ) / 9) / 2) ^ 2 := by
    have hbig := rpow_lt_of_scale hX hscale (show (1 : ℝ) / 10000 ≤ 1 / 45 by norm_num)
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    have hexp : ((1 : ℝ) / 9) * (↑(2 : ℕ) : ℝ) = 1 / 5 + 1 / 45 := by norm_num
    rw [hexp, Real.rpow_add hm0]
    nlinarith [mul_lt_mul_of_pos_left (show (512 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 45) by linarith)
      (Real.rpow_pos_of_pos hm0 ((1 : ℝ) / 5))]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)^((1 : ℝ)/9) / 2) hpG 2
  have hlt : 64 * (m : ℝ)^((1 : ℝ)/5) / (gap p : ℝ)^2 < 1 / 2 := by
    have ha0 : 0 < (gap p : ℝ) := (by positivity : 0 < (m : ℝ)^((1 : ℝ)/9) / 2).trans_le hpG
    rw [div_lt_iff₀ (by positivity)]
    linarith [haux.trans_le hsq]
  linarith

theorem small_pairs {m D : ℕ} (hX : (1 : ℝ) ≤ m)
    (hscale : 10000000 < (m : ℝ) ^ ((1 : ℝ) / 10000))
    (hlo : (m : ℝ) ^ ((1 : ℝ) / 3) < D)
    (hhi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    ((pairs (block m D) 0 ((D : ℝ) * (m : ℝ) ^ (-(201 : ℝ) / 1000))).card : ℝ)
      ≤ (m : ℝ) ^ ((399 : ℝ) / 2000) := by
  classical
  let X : ℝ := m
  let H := X ^ ((1 : ℝ) / 5)
  let A := (D : ℝ) * X ^ (-(201 : ℝ) / 1000)
  let S := pairs (block m D) 0 A
  let T := S.filter fun p => 0 < roth m p
  let Z := S.filter fun p => ¬ 0 < roth m p
  obtain ⟨hD, hsep, hnoise, hhalf⟩ := pair_scales hX hscale hlo hhi
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by positivity
  have hnoise' : 8 * H / D < 1 / 2 := by
    change 16 * H / D < 1 at hnoise
    simp only [mul_div_assoc] at hnoise ⊢
    linarith
  have hposR : (T.card : ℝ) ≤ 2 * X ^ ((196 : ℝ) / 1000) := by
    have hcard : (T.card : ℝ) ≤ A * (2 * X ^ ((397 : ℝ) / 1000) / D) := by
      apply card_rectangle T (fun p => (gap p, roth m p)) _ _ (by positivity) (by positivity)
        (inj_gap_roth hD hsep (positive_gap_budget hX hscale hlo hD hnoise hhalf))
      intro p hp
      obtain ⟨hpS, hpR⟩ := Finset.mem_filter.mp hp
      obtain ⟨hd, ha, _, _, hA, _, hr⟩ := pair_data hpS hD
      have hr1 : (1 : ℝ) ≤ (roth m p : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ roth m p)
      have hR := R_le (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ gap p) hD' hd
      have hR' : R m (gap p) p.1 ≤ X ^ ((397 : ℝ) / 1000) / D := by
        refine hR.trans ?_
        calc
          X * (gap p : ℝ)^3 / (D : ℝ)^4 ≤ X * A^3 / (D : ℝ)^4 := by gcongr
          _ = _ := by
            dsimp only [A]
            rw [mul_pow, ← Real.rpow_natCast (X ^ (-(201 : ℝ) / 1000)) 3,
              ← Real.rpow_mul hX0.le]
            have h1 : X * X ^ ((-(201 : ℝ) / 1000) * (↑(3 : ℕ) : ℝ)) =
              X ^ ((397 : ℝ) / 1000) := by
                conv_lhs => congr; rw [← Real.rpow_one X]
                rw [← Real.rpow_add hX0]
                congr 1
                norm_num
            rw [← mul_left_comm, h1]
            field_simp <;> ring
      rw [abs_le] at hr
      refine ⟨by exact_mod_cast ha, hA, hpR, ?_⟩
      change (roth m p : ℝ) ≤ _
      have hr' : (roth m p : ℝ) - R m (gap p) p.1 ≤ 8 * H / D := hr.2
      simp only [mul_div_assoc] at hr' hnoise' ⊢
      linarith
    refine hcard.trans_eq ?_
    calc
      A * (2 * X ^ ((397 : ℝ) / 1000) / D) =
          2 * (X ^ (-(201 : ℝ) / 1000) * X ^ ((397 : ℝ) / 1000)) := by
        dsimp only [A]
        field_simp <;> ring
      _ = _ := by rw [← Real.rpow_add hX0]; norm_num
  have hzeroR : (Z.card : ℝ) ≤ 256 * X ^ ((17 : ℝ) / 100) := by
    have hz_inj : Set.InjOn (fun p => (gap p, diff m p)) (Z : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      exact inj_gap_diff hD hsep (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
    have hcard : (Z.card : ℝ) ≤ (8 * X ^ ((31 : ℝ) / 300)) * (32 * X ^ ((1 : ℝ) / 15)) := by
      apply card_rectangle Z (fun p => (gap p, diff m p)) _ _ (by positivity) (by positivity) hz_inj
      intro p hp
      obtain ⟨hpS, hpZ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hd, ha, hda, _, _, hb, hr⟩ := pair_data hpS hD
      have ⟨hb0, hr0⟩ := pos_diff_nonneg_roth hD hpS hsep (by linarith)
      have hrZ : roth m p = 0 := by omega
      have hrZ' : (roth m p : ℝ) = 0 := by exact_mod_cast hrZ
      have hRl := R_lower (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ gap p) hD' hd hda
      have hRR : R m (gap p) p.1 ≤ 8 * H / D := by rw [hrZ', abs_le] at hr; linarith [hr.1]
      have hac : X * (gap p : ℝ)^3 ≤ 128 * H * (D : ℝ)^3 := by
        have haux := (div_le_iff₀ (by positivity : 0 < 16*(D : ℝ)^4)).mp (hRl.trans hRR)
        have hex : (8 * H / (D : ℝ)) * (16 * (D : ℝ)^4) = 128 * H * (D : ℝ)^3 := by
          field_simp <;> ring
        exact haux.trans_eq hex
      have haL : (gap p : ℝ) ≤ 8 * D * X ^ (-(4 : ℝ) / 15) := by
        have hex : X * (8 * D * X ^ (-(4 : ℝ) / 15))^3 = 512 * H * (D : ℝ)^3 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (X ^ (-(4 : ℝ) / 15)) 3,
            ← Real.rpow_mul hX0.le]
          have h1 : X * X ^ ((-(4 : ℝ) / 15) * (↑(3 : ℕ) : ℝ)) = H := by
            conv_lhs => congr; rw [← Real.rpow_one X]
            rw [← Real.rpow_add hX0]
            dsimp only [H]
            congr 1
            norm_num
          rw [← mul_left_comm, h1]
          ring
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp
        apply le_of_mul_le_mul_left _ hX0
        rw [hex]
        exact hac.trans (by gcongr <;> norm_num)
      have haU : (gap p : ℝ) ≤ 8 * X ^ ((31 : ℝ) / 300) := by
        refine haL.trans ?_
        calc
          8 * (D : ℝ) * X ^ (-(4 : ℝ) / 15) ≤
            8 * X ^ ((37 : ℝ) / 100) * X ^ (-(4 : ℝ) / 15) := by gcongr
          _ = _ := by rw [mul_assoc, ← Real.rpow_add hX0]; norm_num
      have hb1 : (1 : ℝ) ≤ (diff m p : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ diff m p)
      have hFb := F_le (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ gap p) hD' hd
      have hbU : (diff m p : ℝ) ≤ 4 * X * (gap p : ℝ) / (D : ℝ)^3 := by
        rw [abs_le] at hb
        change F m (gap p) p.1 ≤ 2 * X * (gap p : ℝ) / (D : ℝ)^3 at hFb
        change 2 * (H / (D : ℝ)^2) < 1 / 2 at hhalf
        change -(H / (D : ℝ)^2) ≤ _ ∧ _ ≤ H / (D : ℝ)^2 at hb
        rw [show 4 * X * (gap p : ℝ) / (D : ℝ)^3 =
          2 * (2 * X * (gap p : ℝ) / (D : ℝ)^3) by ring]
        linarith [hb.2]
      refine ⟨by exact_mod_cast ha, haU, hb0, hbU.trans ?_⟩
      have hDsq : X ^ ((2 : ℝ) / 3) ≤ (D : ℝ)^2 := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ X ^ ((1 : ℝ) / 3)) hlo.le 2
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hX0.le,
          show ((1 : ℝ) / 3) * (↑(2 : ℕ) : ℝ) = 2 / 3 by norm_num] at h
      calc
        4 * X * (gap p : ℝ) / (D : ℝ)^3 ≤
            4 * X * (8 * D * X ^ (-(4 : ℝ) / 15)) / (D : ℝ)^3 := by gcongr
        _ = 32 * X ^ ((11 : ℝ) / 15) / (D : ℝ)^2 := by
          have hXr : X * X ^ (-(4 : ℝ) / 15) = X ^ ((11 : ℝ) / 15) := by
            conv_lhs => congr; rw [← Real.rpow_one X]
            rw [← Real.rpow_add hX0]
            congr 1
            norm_num
          rw [← hXr]
          field_simp <;> ring
        _ ≤ 32 * X ^ ((11 : ℝ) / 15) / X ^ ((2 : ℝ) / 3) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hDsq
        _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hX0]; norm_num
    refine hcard.trans_eq ?_
    rw [show (8 * X ^ ((31 : ℝ) / 300)) * (32 * X ^ ((1 : ℝ) / 15)) =
      256 * (X ^ ((31 : ℝ) / 300) * X ^ ((1 : ℝ) / 15)) by ring, ← Real.rpow_add hX0]
    norm_num
  have hpart : (T.card : ℝ) + (Z.card : ℝ) = S.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun p => 0 < roth m p))
  change (S.card : ℝ) ≤ _
  have hpow : X ^ ((17 : ℝ) / 100) ≤ X ^ ((196 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hbig := rpow_lt_of_scale hX hscale (show (1 : ℝ) / 10000 ≤ 7 / 2000 by norm_num)
  calc
    (S.card : ℝ) ≤ 258 * X ^ ((196 : ℝ) / 1000) := by linarith
    _ ≤ X ^ ((196 : ℝ) / 1000) * X ^ ((7 : ℝ) / 2000) := by
      rw [show (258 : ℝ) * X ^ ((196 : ℝ) / 1000) =
        X ^ ((196 : ℝ) / 1000) * 258 by ring]
      exact mul_le_mul_of_nonneg_left
        ((by norm_num : (258 : ℝ) ≤ 10000000).trans hbig.le) (by positivity)
    _ = _ := by rw [← Real.rpow_add hX0]; norm_num [X]


noncomputable def phase (X r a : ℝ) : ℝ :=
  2 * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4)

theorem phase_at_R {X a d : ℝ} (hX : 0 < X) (ha : 0 < a) (hd : 0 < d) :
    phase X (R X a d) a = 2 * R X a d * Real.sqrt (d * (d+a)) / a ^ 2 := by
  have hda : 0 < d + a := by positivity
  have hR : 0 < R X a d := by unfold R; positivity
  apply (pow_left_inj₀ (by unfold phase; positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp
  have h1 : (X ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
    norm_num
  have h2 : (R X a d ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = R X a d ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have h3 : (a ^ (-(5 : ℝ) / 4)) ^ (4 : ℕ) = 1 / a ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num [Real.rpow_neg ha.le, ← one_div]
  have h4 : (Real.sqrt (d * (d+a)))^4 = (d * (d+a))^2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  unfold phase
  simp only [mul_pow, div_pow, h1, h2, h3, h4]
  unfold R
  field_simp
  <;> ring

theorem phase_model_error {X a d D : ℝ} (hX : 0 < X) (ha : 0 < a)
    (hD : 0 < D) (hd : D ≤ d) :
    |F X a d - phase X (R X a d) a| ≤ R X a d / (2 * D) := by
  have hd0 : 0 < d := hD.trans_le hd
  let s := Real.sqrt (d * (d+a))
  have hs : s ^ 2 = d * (d+a) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hR : 0 ≤ R X a d := by unfold R; positivity
  have hsum : 0 < 2*d+a+2*s := by positivity
  have htwo : (2*d+a-2*s) = a^2 / (2*d+a+2*s) := by
    rw [eq_div_iff hsum.ne']
    nlinarith
  rw [F_eq_R X a d ha hd0, phase_at_R hX ha hd0]
  change |R X a d * (2*d+a) / a^2 - 2*R X a d*s / a^2| ≤ _
  rw [← sub_div, show R X a d * (2*d+a) - 2*R X a d*s =
    R X a d * (2*d+a-2*s) by ring, htwo]
  have hnorm : R X a d * (a^2 / (2*d+a+2*s)) / a^2 = R X a d / (2*d+a+2*s) := by
    field_simp
  rw [hnorm, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hR (by positivity) (by linarith)

theorem phase_variation {X a d D r : ℝ} (hX : 0 < X) (ha : 0 < a)
    (hD : 0 < D) (hd : D ≤ d) (hda : d + a ≤ 2 * D) (hr : 0 < r) :
    |phase X r a - phase X (R X a d) a| ≤ 4 * D * |r - R X a d| / a ^ 2 := by
  have hd0 : 0 < d := hD.trans_le hd
  let R0 := R X a d
  have hR : 0 < R0 := by dsimp [R0,R]; positivity
  let t := r / R0
  have ht : 0 < t := by dsimp [t]; positivity
  have htR : t * R0 = r := by simp [t, div_mul_cancel₀, hR.ne']
  have htbound : |t ^ ((3 : ℝ) / 4) - 1| ≤ |t - 1| := by
    rcases le_total 1 t with h | h
    · have hlow := Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hu := Real.rpow_le_rpow_of_exponent_le h (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      rw [Real.rpow_one] at hu
      rwa [abs_of_nonneg (sub_nonneg.mpr hlow), abs_of_nonneg (sub_nonneg.mpr h), sub_le_sub_iff_right]
    · have hhigh := Real.rpow_le_one ht.le h (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hl := Real.rpow_le_rpow_of_exponent_ge ht h (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      rw [Real.rpow_one] at hl
      rwa [abs_of_nonpos (sub_nonpos.mpr hhigh), abs_of_nonpos (sub_nonpos.mpr h), neg_le_neg_iff,
        sub_le_sub_iff_right]
  have htphase : phase X r a = phase X R0 a * t ^ ((3 : ℝ) / 4) := by
    rw [← htR]
    unfold phase
    rw [Real.mul_rpow ht.le hR.le]
    ring
  have hpr : 0 ≤ phase X R0 a := by unfold phase; positivity
  have hs : Real.sqrt (d*(d+a)) ≤ 2*D := by
    rw [Real.sqrt_le_iff]
    have hd' : d ≤ 2*D := by linarith
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul hd' hda (show 0 ≤ d+a by positivity) (show 0 ≤ 2*D by positivity)
    nlinarith
  change |phase X r a - phase X R0 a| ≤ 4 * D * |r - R0| / a ^ 2
  rw [htphase, ← mul_sub_one, abs_mul, abs_of_nonneg hpr]
  calc
    phase X R0 a * |t^((3 : ℝ)/4)-1| ≤ phase X R0 a * |t-1| := by gcongr
    _ = (2 * Real.sqrt (d*(d+a)) / a^2) * |r-R0| := by
      have htr : t - 1 = (r - R0) / R0 := by dsimp [t]; field_simp
      rw [htr, abs_div, abs_of_pos hR]
      change phase X (R X a d) a * (|r-R0| / R0) = _
      rw [phase_at_R hX ha hd0]
      change (2 * R0 * Real.sqrt (d * (d + a)) / a ^ 2) * (|r - R0| / R0) = _
      field_simp <;> ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem phase_derivative {X r x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase X r) ((2 * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4)) *
      (-(5 : ℝ) / 4) * x ^ (-(9 : ℝ) / 4)) x := by
  let C := 2 * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4)
  let e : ℝ := -(5 : ℝ) / 4
  have h := (hasDerivAt_const_mul (x := x^e) C).comp x
    (Real.hasDerivAt_rpow_const (p := e) (Or.inl hx.ne'))
  have he : e - 1 = -(9 : ℝ) / 4 := by norm_num [e]
  rw [he, ← mul_assoc] at h
  exact h

theorem phase_convex_between {X r A B u v : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hX : 0 < X)
    (hu : u ≤ (45 / 8 : ℝ) * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4) * B ^ (-(13 : ℝ) / 4))
    (hv : (45 / 8 : ℝ) * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4) * A ^ (-(13 : ℝ) / 4) ≤ v) :
    ConvexOn ℝ (Set.Icc A B) (fun t => phase X r t - u / 2 * t ^ 2) ∧
      ConvexOn ℝ (Set.Icc A B) (fun t => v / 2 * t ^ 2 - phase X r t) := by
  let c := 2 * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4)
  let g (t : ℝ) := c * (-(5 : ℝ) / 4) * t ^ (-(9 : ℝ) / 4)
  let k (t : ℝ) := (45 / 8 : ℝ) * X ^ ((1 : ℝ) / 4) * r ^ ((3 : ℝ) / 4) * t ^ (-(13 : ℝ) / 4)
  have hg {t : ℝ} (ht : 0 < t) : HasDerivAt g (k t) t := by
    let C := c * (-(5 : ℝ) / 4)
    let e : ℝ := -(9 : ℝ) / 4
    have h := (hasDerivAt_const_mul (x := t^e) C).comp t
      (Real.hasDerivAt_rpow_const (p := e) (Or.inl ht.ne'))
    have he : C * (e * t ^ (e - 1)) = k t := by dsimp [k,C,c,e]; ring_nf
    rw [he] at h
    exact h
  have huv {t : ℝ} (ht : t ∈ Set.Icc A B) : u ≤ k t ∧ k t ≤ v := by
    have ht0 := hA.trans_le ht.1
    refine ⟨hu.trans ?_, le_trans ?_ hv⟩
    · unfold k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num)
    · unfold k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hA ht.1 (by norm_num)
  have hquad {d t : ℝ} : HasDerivAt (fun t : ℝ => d / 2 * t ^ 2) (d*t) t := by
    have h := (hasDerivAt_const_mul (x := t^2) (d / 2)).comp t (hasDerivAt_pow 2 t)
    have he : d / 2 * ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1)) = d*t := by norm_num; ring
    rw [he] at h
    exact h
  have hlow {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun z => phase X r z - u / 2 * z ^ 2) (g t - u*t) t :=
    (phase_derivative ht).sub hquad
  have hhigh {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun z => v / 2 * z ^ 2 - phase X r z) (v*t - g t) t :=
    hquad.sub (phase_derivative ht)
  constructor
  · apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · intro t ht
      exact (hlow (hA.trans_le ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 := hA.trans_le ht.1
      have hder : deriv (fun z => phase X r z - u / 2 * z ^ 2) =ᶠ[𝓝 t] fun z => g z - u*z :=
        (show ∀ᶠ z in 𝓝 t, z ∈ Set.Ioi (0 : ℝ) from Ioi_mem_nhds ht0).mono
          fun z hz => (hlow hz).deriv
      have hG := (hg ht0).sub ((hasDerivAt_id t).const_mul u)
      exact (hG.congr_of_eventuallyEq hder).differentiableAt.differentiableWithinAt
    · intro t ht
      have htS := ht
      have ht0 := hA.trans_le htS.1
      have hder : deriv (fun z => phase X r z - u / 2 * z ^ 2) =ᶠ[𝓝 t] fun z => g z - u*z :=
        (show ∀ᶠ z in 𝓝 t, z ∈ Set.Ioi (0 : ℝ) from Ioi_mem_nhds ht0).mono
          fun z hz => (hlow hz).deriv
      have hG := (hg ht0).sub ((hasDerivAt_id t).const_mul u)
      simpa [Function.iterate_succ_apply', (hG.congr_of_eventuallyEq hder).deriv] using
        sub_nonneg.mpr (huv htS).1
  · apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · intro t ht
      exact (hhigh (hA.trans_le ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 := hA.trans_le ht.1
      have hder : deriv (fun z => v / 2 * z ^ 2 - phase X r z) =ᶠ[𝓝 t] fun z => v*z - g z :=
        (show ∀ᶠ z in 𝓝 t, z ∈ Set.Ioi (0 : ℝ) from Ioi_mem_nhds ht0).mono
          fun z hz => (hhigh hz).deriv
      have hG := ((hasDerivAt_id t).const_mul v).sub (hg ht0)
      exact (hG.congr_of_eventuallyEq hder).differentiableAt.differentiableWithinAt
    · intro t ht
      have htS := ht
      have ht0 := hA.trans_le htS.1
      have hder : deriv (fun z => v / 2 * z ^ 2 - phase X r z) =ᶠ[𝓝 t] fun z => v*z - g z :=
        (show ∀ᶠ z in 𝓝 t, z ∈ Set.Ioi (0 : ℝ) from Ioi_mem_nhds ht0).mono
          fun z hz => (hhigh hz).deriv
      have hG := ((hasDerivAt_id t).const_mul v).sub (hg ht0)
      simpa [Function.iterate_succ_apply', (hG.congr_of_eventuallyEq hder).deriv] using
        sub_nonneg.mpr (huv htS).2

theorem scale_pow {X D : ℝ} (hX : 0 ≤ X) (s : ℝ) (n : ℕ) :
    (D * X^s)^n = D^n * X^(s*(n : ℝ)) := by
  rw [mul_pow, ← Real.rpow_natCast (X^s) n, ← Real.rpow_mul hX]

theorem R_gap_scale {X a d D t : ℝ} (hX : 0 < X) (hD : 0 < D)
    (hd : D ≤ d) (ha : 0 ≤ a) (hda : d+a ≤ 2*D) :
    (a ≤ D * X^t → R X a d ≤ X^(1+3*t) / D) ∧
    (D * X^t ≤ a → X^(1+3*t) / (16*D) ≤ R X a d) := by
  have h1 : X * X ^ (t * (↑(3 : ℕ) : ℝ)) = X ^ (1+3*t) := by
    conv_lhs => congr; rw [← Real.rpow_one X]
    rw [← Real.rpow_add hX]
    congr 1
    push_cast
    ring
  constructor
  · intro hb
    refine (R_le hX.le ha hD hd).trans ?_
    calc
      X * a^3 / D^4 ≤ X * (D * X^t)^3 / D^4 := by gcongr
      _ = _ := by rw [scale_pow hX.le t 3]; rw [← mul_left_comm, h1]; field_simp <;> ring
  · intro hb
    refine le_trans ?_ (R_lower hX.le ha hD hd hda)
    calc
      X^(1+3*t) / (16*D) = X * (D * X^t)^3 / (16*D^4) := by
        rw [scale_pow hX.le t 3, ← mul_left_comm, h1]
        field_simp <;> ring
      _ ≤ _ := by gcongr

theorem medium_pair_labels {m D : ℕ} (hX : (1 : ℝ) ≤ m)
    (hscale : 10000000 < (m : ℝ) ^ ((1 : ℝ) / 10000))
    (hlo : (m : ℝ) ^ ((1 : ℝ) / 3) < D)
    (hhi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100))
    {p : ℕ × ℕ}
    (hp : p ∈ pairs (block m D) ((D : ℝ) * (m : ℝ)^(-(201:ℝ)/1000))
      ((D : ℝ) * (m : ℝ)^(-(199:ℝ)/1000))) :
    (m : ℝ)^((397:ℝ)/1000) / (32*D) ≤ (roth m p : ℝ) ∧
    (roth m p : ℝ) ≤ 2*(m : ℝ)^((403:ℝ)/1000) / D ∧
    |(diff m p : ℝ) - phase m (roth m p : ℝ) (gap p : ℝ)| ≤
      50*(m : ℝ)^((602:ℝ)/1000) / (D : ℝ)^2 := by
  let X : ℝ := m
  let Z : ℝ := D
  let H := X^((1:ℝ)/5)
  let a : ℝ := gap p
  let d : ℝ := p.1
  let r : ℝ := roth m p
  let b : ℝ := diff m p
  have hX0 : 0 < X := by linarith
  obtain ⟨hDn, _, hnoise, _⟩ := pair_scales hX hscale hlo hhi
  have hD : 0 < Z := by dsimp [Z]; exact_mod_cast hDn
  obtain ⟨hd, ha, hda, hA, hB, hb, hr⟩ := pair_data hp hDn
  change Z ≤ d at hd
  change 1 ≤ a at ha
  have ha0 : 0 < a := by linarith
  change d+a ≤ 2*Z at hda
  change Z * X^(-(201:ℝ)/1000) < a at hA
  change a ≤ Z * X^(-(199:ℝ)/1000) at hB
  change |b - F X a d| ≤ H/Z^2 at hb
  change |r - R X a d| ≤ 8*H/Z at hr
  change 16*H/Z < 1 at hnoise
  have hRl := (R_gap_scale (t := -(201:ℝ)/1000) hX0 hD hd ha0.le hda).2 hA.le
  have hRu := (R_gap_scale (t := -(199:ℝ)/1000) hX0 hD hd ha0.le hda).1 hB
  norm_num at hRl hRu
  have hl : (1 : ℝ) ≤ R X a d := by
    have hp := rpow_lt_of_scale hX hscale (show (1:ℝ)/10000 ≤ 27/1000 by norm_num)
    have he : X^((397:ℝ)/1000) = X^((27:ℝ)/1000) * X^((37:ℝ)/100) := by
      rw [← Real.rpow_add hX0]; norm_num
    apply le_trans _ hRl
    rw [le_div_iff₀ (by positivity), one_mul, he]
    calc
      16 * Z ≤ 16 * X^((37:ℝ)/100) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        change 10000000 < X^((27:ℝ)/1000) at hp
        linarith
  have hrcomp : R X a d / 2 ≤ r ∧ r ≤ 2 * R X a d := by
    have hz := abs_le.mp hr
    simp only [mul_div_assoc] at hz hnoise
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hr0 : 0 < r := by linarith [hrcomp.1]
  refine ⟨?_, ?_, ?_⟩
  · change X^((397:ℝ)/1000) / (32*Z) ≤ r
    have h := div_le_div_of_nonneg_right hRl (by norm_num : (0:ℝ) ≤ 2)
    rw [div_div] at h
    rw [show 16*Z*2 = 32*Z by ring] at h
    exact h.trans hrcomp.1
  · change r ≤ 2*X^((403:ℝ)/1000)/Z
    exact hrcomp.2.trans (by rw [mul_div_assoc]; gcongr)
  · change |b - phase X r a| ≤ 50*X^((602:ℝ)/1000)/Z^2
    have hRsmall : R X a d / (2*Z) ≤ H/a^2 := by
      have hpow : X*a^5 ≤ H*Z^5 := by
        have hp : X^((5:ℝ)/1000) ≤ H := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
        calc
          X*a^5 ≤ X*(Z * X^(-(199:ℝ)/1000))^5 := by gcongr
          _ = X^((5:ℝ)/1000) * Z^5 := by
            rw [scale_pow hX0.le (-(199:ℝ)/1000) 5]
            have he : X * X ^ ((-(199:ℝ)/1000)*(↑(5:ℕ):ℝ)) = X ^ ((5:ℝ)/1000) := by
              conv_lhs => congr; rw [← Real.rpow_one X]
              rw [← Real.rpow_add hX0]
              congr 1
              norm_num
            rw [← mul_left_comm, he]
            ring
          _ ≤ _ := by gcongr
      refine (div_le_div_of_nonneg_right (R_le hX0.le ha0.le hD hd) (by positivity : 0 ≤ 2*Z)).trans ?_
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        X * a^3 * a^2 = X*a^5 := by ring
        _ ≤ H*Z^5 := hpow
        _ ≤ H*(Z^4*(2*Z)) := by
          have hn : 0 ≤ H*Z^5 := by positivity
          nlinarith
    have hvar := phase_variation hX0 ha0 hD hd hda hr0
    rw [abs_sub_comm (phase X r a)] at hvar
    have hmodel := phase_model_error hX0 ha0 hD hd
    have hcurve : |b - phase X r a| ≤ 34 * (H/a^2) := by
      have hDgap : a ≤ Z := by linarith
      have hb' : H/Z^2 ≤ H/a^2 := by gcongr
      have hvar' : |phase X (R X a d) a - phase X r a| ≤ 32*(H/a^2) := by
        refine hvar.trans ?_
        calc
          4*Z*|r-R X a d|/a^2 ≤ 4*Z*(8*H/Z)/a^2 := by gcongr
          _ = _ := by field_simp <;> ring
      linarith [abs_sub_le b (F X a d) (phase X r a),
        abs_sub_le (F X a d) (phase X (R X a d) a) (phase X r a)]
    refine hcurve.trans ?_
    calc
      34 * (H/a^2) ≤ 34 * (H/(Z*X^(-(201:ℝ)/1000))^2) := by gcongr
      _ ≤ 50 * (H/(Z*X^(-(201:ℝ)/1000))^2) := by gcongr <;> norm_num
      _ = _ := by
        rw [scale_pow hX0.le (-(201:ℝ)/1000) 2, ← div_div, div_right_comm H]
        have he : H / X ^ ((-(201 : ℝ) / 1000) * (↑(2 : ℕ) : ℝ)) =
            X ^ ((602 : ℝ) / 1000) := by
          dsimp only [H]
          rw [← Real.rpow_sub hX0]
          congr 1
          norm_num
        rw [← he]
        ring
theorem chord_bounds {S : Set ℝ} {f : ℝ → ℝ} {u v x y z : ℝ}
    (hu : ConvexOn ℝ S (fun t => f t - u / 2 * t ^ 2))
    (hv : ConvexOn ℝ S (fun t => v / 2 * t ^ 2 - f t))
    (hx : x ∈ S) (hz : z ∈ S) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    u / 2 * (y - x) * (z - y) * (z - x) ≤
        (z - y) * f x + (y - x) * f z - (z - x) * f y ∧
      (z - y) * f x + (y - x) * f z - (z - x) * f y ≤
        v / 2 * (y - x) * (z - y) * (z - x) := by
  have hpos : 0 < z - x := sub_pos.mpr hxz
  have hsum : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
    rw [← add_div, show z - y + (y - x) = z - x by ring, div_self hpos.ne']
  have havg : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by
    field_simp
    <;> ring
  have huc := hu.2 hx hz (div_nonneg (sub_nonneg.mpr hyz) hpos.le)
    (div_nonneg (sub_nonneg.mpr hxy) hpos.le) hsum
  have hvc := hv.2 hx hz (div_nonneg (sub_nonneg.mpr hyz) hpos.le)
    (div_nonneg (sub_nonneg.mpr hxy) hpos.le) hsum
  simp only [smul_eq_mul, havg] at huc hvc
  field_simp at huc hvc
  constructor <;> linarith

theorem lattice_chord {S : Set ℝ} {f : ℝ → ℝ} {u v E L : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hu : ConvexOn ℝ S (fun t => f t - u / 2 * t ^ 2))
    (hv : ConvexOn ℝ S (fun t => v / 2 * t ^ 2 - f t))
    (hbudget : v / 2 * L ^ 3 + 2 * E * L < 1)
    {x y z : ℕ} {p q r : ℤ}
    (hx : (x : ℝ) ∈ S) (hz : (z : ℝ) ∈ S)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) (hlen : (z : ℝ) - x ≤ L)
    (hp : |(p : ℝ) - f x| ≤ E) (hq : |(q : ℝ) - f y| ≤ E)
    (hr : |(r : ℝ) - f z| ≤ E) :
    u / 2 * ((y : ℝ) - x) * ((z : ℝ) - y) ≤ 2 * E := by
  let A : ℝ := (y : ℝ) - x
  let B : ℝ := (z : ℝ) - y
  let C : ℝ := (z : ℝ) - x
  have hA : 0 ≤ A := sub_nonneg.mpr (by exact_mod_cast hxy)
  have hB : 0 ≤ B := sub_nonneg.mpr (by exact_mod_cast hyz)
  have hC : 0 < C := sub_pos.mpr (by exact_mod_cast hxz)
  have hABC : A + B = C := by dsimp [A,B,C]; ring
  have hCL : C ≤ L := hlen
  have ⟨hl, hh⟩ := chord_bounds (y := (y : ℝ)) hu hv hx hz
    (by exact_mod_cast hxy) (by exact_mod_cast hyz) (by exact_mod_cast hxz)
  change u / 2 * A * B * C ≤ B * f x + A * f z - C * f y at hl
  change B * f x + A * f z - C * f y ≤ v / 2 * A * B * C at hh
  have he : |B * (p - f x) + A * (r - f z) - C * (q - f y)| ≤ 2 * E * C := by
    calc
      |B * (p - f x) + A * (r - f z) - C * (q - f y)| ≤
        (|B * (p - f x)| + |A * (r - f z)|) + |C * (q - f y)| :=
          by
            rw [sub_eq_add_neg]
            exact (abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
      _ ≤ B * E + A * E + C * E := by
        rw [abs_mul B, abs_mul A, abs_mul C, abs_of_nonneg hB, abs_of_nonneg hA,
          abs_of_pos hC]
        gcongr
      _ = _ := by linear_combination -E * hABC
  let n : ℤ := ((z : ℤ) - y) * p + ((y : ℤ) - x) * r - ((z : ℤ) - x) * q
  have hn : (n : ℝ) = B * p + A * r - C * q := by dsimp [n,A,B,C]; push_cast; ring
  have he' : |(n : ℝ) - (B * f x + A * f z - C * f y)| ≤ 2 * E * C := by
    rw [hn, show B * p + A * r - C * q - (B * f x + A * f z - C * f y) =
      B * (p - f x) + A * (r - f z) - C * (q - f y) by ring]
    exact he
  have hprod : v / 2 * A * B * C ≤ v / 2 * L ^ 3 := by
    have hAL : A ≤ L := by linarith
    have hBL : B ≤ L := by linarith
    calc
      v / 2 * A * B * C ≤ v / 2 * L * L * L := by gcongr
      _ = _ := by ring
  have herror : 2 * E * C ≤ 2 * E * L := by gcongr
  have hzero : n = 0 := by
    have hnn : 0 ≤ u / 2 * A * B * C := by positivity
    have hn' : |(n : ℝ)| < 1 := by
      rw [abs_le] at he'
      rw [abs_lt]
      constructor <;> linarith
    have hi : |n| < (1 : ℤ) := by exact_mod_cast hn'
    rw [abs_lt] at hi
    omega
  have hle : u / 2 * A * B * C ≤ 2 * E * C := by
    rw [hzero, Int.cast_zero, zero_sub, abs_neg] at he'
    exact hl.trans ((le_abs_self _).trans he')
  exact le_of_mul_le_mul_right hle hC

theorem card_near_curve_bin {S : Set ℝ} {f : ℝ → ℝ} {u v E L K : ℝ}
    (hu0 : 0 < u) (hv0 : 0 ≤ v) (hE : 0 ≤ E) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hu : ConvexOn ℝ S (fun t => f t - u / 2 * t ^ 2))
    (hv : ConvexOn ℝ S (fun t => v / 2 * t ^ 2 - f t))
    (hbudget : v / 2 * L ^ 3 + 2 * E * L < 1)
    (hKbound : 4 * E ≤ u * K ^ 2)
    (B : Finset ℕ) (b : ℕ → ℤ)
    (hmem : ∀ a ∈ B, (a : ℝ) ∈ S ∧ |(b a : ℝ) - f a| ≤ E)
    (hspan : ∀ x ∈ B, ∀ z ∈ B, (z : ℝ) - x ≤ L) :
    (B.card : ℝ) ≤ 2 * (K + 1) := by
  classical
  by_cases hB : B.Nonempty
  · let x := B.min' hB
    let z := B.max' hB
    have hx : x ∈ B := B.min'_mem hB
    have hz : z ∈ B := B.max'_mem hB
    have hsub : B ⊆ Finset.Icc x (x + ⌊K⌋₊) ∪ Finset.Icc (z - ⌊K⌋₊) z := by
      intro y hy
      have hxy := B.min'_le y hy
      have hyz := B.le_max' y hy
      have hgap : (y : ℝ) - x ≤ K ∨ (z : ℝ) - y ≤ K := by
        by_contra! hgap
        have hxz : x < z := by
          have hxyR : (x : ℝ) < y := by linarith [hgap.1]
          have hyzR : (y : ℝ) < z := by linarith [hgap.2]
          exact_mod_cast hxyR.trans hyzR
        have hb := lattice_chord hu0.le hv0 hE hL hu hv hbudget
          (hmem x hx).1 (hmem z hz).1 hxy hyz hxz (hspan x hx z hz)
          (hmem x hx).2 (hmem y hy).2 (hmem z hz).2
        have hprod : u * K ^ 2 < u * (((y : ℝ) - x) * ((z : ℝ) - y)) := by
          rw [sq]
          exact mul_lt_mul_of_pos_left (mul_lt_mul'' hgap.1 hgap.2 hK hK) hu0
        nlinarith
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      rcases hgap with hl | hr
      · have hcast : ((y - x : ℕ) : ℝ) ≤ K := by rwa [Nat.cast_sub hxy]
        have hf := (Nat.le_floor_iff hK).mpr hcast
        exact Or.inl ⟨hxy, by omega⟩
      · have hcast : ((z - y : ℕ) : ℝ) ≤ K := by rwa [Nat.cast_sub hyz]
        have hf := (Nat.le_floor_iff hK).mpr hcast
        exact Or.inr ⟨by omega, hyz⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc, Nat.card_Icc] at h1
    have h2 : B.card ≤ 2 * (⌊K⌋₊ + 1) := by omega
    have h2R : (B.card : ℝ) ≤ 2 * ((⌊K⌋₊ : ℕ) + (1 : ℝ)) := by exact_mod_cast h2
    linarith [Nat.floor_le hK]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero]
    positivity


theorem card_near_curve {S : Set ℝ} {f : ℝ → ℝ} {u v E L K A : ℝ}
    (hu0 : 0 < u) (hv0 : 0 ≤ v) (hE : 0 ≤ E) (hL : 0 < L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hu : ConvexOn ℝ S (fun t => f t - u / 2 * t ^ 2))
    (hv : ConvexOn ℝ S (fun t => v / 2 * t ^ 2 - f t))
    (hbudget : v / 2 * L ^ 3 + 2 * E * L < 1)
    (hKbound : 4 * E ≤ u * K ^ 2)
    (B : Finset ℕ) (b : ℕ → ℤ)
    (hmem : ∀ a ∈ B, (a : ℝ) ∈ S ∧ |(b a : ℝ) - f a| ≤ E ∧ (a : ℝ) ≤ A) :
    (B.card : ℝ) ≤ (A / L + 1) * (2 * (K + 1)) := by
  classical
  let bucket (a : ℕ) := ⌊(a : ℝ) / L⌋₊
  let J := Finset.range (⌊A / L⌋₊ + 1)
  have hb (a : ℕ) (ha : a ∈ B) : bucket a ∈ J := by
    have hb' : bucket a ≤ ⌊A / L⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (hmem a ha).2.2 hL.le)
    exact Finset.mem_range.mpr (by omega)
  have hcnt := Finset.card_eq_sum_card_fiberwise hb
  have hcntR : (B.card : ℝ) = ∑ j ∈ J, ((B.filter fun a => bucket a = j).card : ℝ) := by
    exact_mod_cast hcnt
  have hh (j : ℕ) : ((B.filter fun a => bucket a = j).card : ℝ) ≤ 2 * (K+1) := by
    apply card_near_curve_bin hu0 hv0 hE hL.le hK hu hv hbudget hKbound _ b
    · intro a ha
      have h := hmem a (Finset.mem_filter.mp ha).1
      exact ⟨h.1,h.2.1⟩
    · intro x hx z hz
      have hxj := (Finset.mem_filter.mp hx).2
      have hzj := (Finset.mem_filter.mp hz).2
      have hx0 : 0 ≤ (x : ℝ) / L := by positivity
      have hxl : (j : ℝ) ≤ (x : ℝ) / L := by rw [← hxj]; exact Nat.floor_le hx0
      have hzu : (z : ℝ) / L < (j : ℝ) + 1 := by rw [← hzj]; exact Nat.lt_floor_add_one _
      have hdiff : (z : ℝ) / L - (x : ℝ) / L ≤ 1 := by linarith
      rw [← sub_div, div_le_iff₀ hL, one_mul] at hdiff
      exact hdiff
  rw [hcntR]
  calc
    ∑ j ∈ J, ((B.filter fun a => bucket a = j).card : ℝ) ≤
      ∑ _j ∈ J, 2 * (K+1) := Finset.sum_le_sum fun j _ => hh j
    _ = (J.card : ℝ) * (2 * (K+1)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      dsimp only [J]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (show 0 ≤ A / L by positivity)) le_rfl


theorem phase_curvature_scales {X Z r : ℝ} (hX : 1 ≤ X) (hZ : 0 < Z)
    (hrl : X^((397:ℝ)/1000)/(32*Z) ≤ r) (hru : r ≤ 2*X^((403:ℝ)/1000)/Z) :
    ConvexOn ℝ (Set.Icc (Z*X^(-(201:ℝ)/1000)) (Z*X^(-(199:ℝ)/1000)))
      (fun t => phase X r t - (X^((1194:ℝ)/1000)/(100*Z^4))/2*t^2) ∧
    ConvexOn ℝ (Set.Icc (Z*X^(-(201:ℝ)/1000)) (Z*X^(-(199:ℝ)/1000)))
      (fun t => (100*X^((1206:ℝ)/1000)/Z^4)/2*t^2 - phase X r t) := by
  have hX0 : 0 < X := by linarith
  have hr : 0 < r := (by positivity : 0 < X^((397:ℝ)/1000)/(32*Z)).trans_le hrl
  apply phase_convex_between (by positivity) hr hX0
  · have hold : (1/32:ℝ) ≤ ((1/32:ℝ)^((3:ℝ)/4)) := by
      conv_lhs => rw [← Real.rpow_one (1/32:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hpl : (1/32:ℝ) * X^((1191:ℝ)/4000) / Z^((3:ℝ)/4) ≤ r^((3:ℝ)/4) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hrl (by norm_num : (0:ℝ) ≤ 3/4))
      have he : X^((397:ℝ)/1000)/(32*Z) = (1/32:ℝ) * (X^((397:ℝ)/1000)/Z) := by ring
      rw [he, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/32) (by positivity),
        Real.div_rpow (by positivity) hZ.le, ← Real.rpow_mul hX0.le,
        show ((397:ℝ)/1000)*(3/4) = 1191/4000 by norm_num, mul_div_assoc]
      gcongr
    have hcal : (45/8:ℝ)*X^((1:ℝ)/4) * ((1/32:ℝ)*X^((1191:ℝ)/4000)/Z^((3:ℝ)/4)) *
        (Z*X^(-(199:ℝ)/1000))^(-(13:ℝ)/4) =
        (45/256:ℝ)*X^((2389:ℝ)/2000)/Z^4 := by
      rw [Real.mul_rpow hZ.le (by positivity), ← Real.rpow_mul hX0.le,
        show (-(199:ℝ)/1000)*(-(13:ℝ)/4) = 2587/4000 by norm_num,
        show (-(13:ℝ)/4) = -((13:ℝ)/4) by ring, Real.rpow_neg hZ.le]
      have heX : X^((1:ℝ)/4)*X^((1191:ℝ)/4000)*X^((2587:ℝ)/4000) =
          X^((2389:ℝ)/2000) := by rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
      have heZ : Z^((3:ℝ)/4)*Z^((13:ℝ)/4) = Z^4 := by
        rw [← Real.rpow_add hZ]
        norm_num
      rw [← heX, ← heZ]
      field_simp <;> ring
    calc
      X^((1194:ℝ)/1000)/(100*Z^4) ≤ (45/256:ℝ)*X^((2389:ℝ)/2000)/Z^4 := by
        rw [show X^((1194:ℝ)/1000)/(100*Z^4) = (1/100:ℝ)*X^((1194:ℝ)/1000)/Z^4 by ring]
        have hm := Real.rpow_le_rpow_of_exponent_le hX (show (1194:ℝ)/1000 ≤ 2389/2000 by norm_num)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by norm_num) hm (by positivity) (by norm_num)
      _ = _ := hcal.symm
      _ ≤ _ := by gcongr
  · have hold : (2:ℝ)^((3:ℝ)/4) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpu : r^((3:ℝ)/4) ≤ 2 * X^((1209:ℝ)/4000) / Z^((3:ℝ)/4) := by
      refine (Real.rpow_le_rpow hr.le hru (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
      rw [mul_div_assoc, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
        Real.div_rpow (by positivity) hZ.le, ← Real.rpow_mul hX0.le,
        show ((403:ℝ)/1000)*(3/4) = 1209/4000 by norm_num, mul_div_assoc]
      gcongr
    have hcal : (45/8:ℝ)*X^((1:ℝ)/4) * (2*X^((1209:ℝ)/4000)/Z^((3:ℝ)/4)) *
        (Z*X^(-(201:ℝ)/1000))^(-(13:ℝ)/4) =
        (45/4:ℝ)*X^((2411:ℝ)/2000)/Z^4 := by
      rw [Real.mul_rpow hZ.le (by positivity), ← Real.rpow_mul hX0.le,
        show (-(201:ℝ)/1000)*(-(13:ℝ)/4) = 2613/4000 by norm_num,
        show (-(13:ℝ)/4) = -((13:ℝ)/4) by ring, Real.rpow_neg hZ.le]
      have heX : X^((1:ℝ)/4)*X^((1209:ℝ)/4000)*X^((2613:ℝ)/4000) =
          X^((2411:ℝ)/2000) := by rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
      have heZ : Z^((3:ℝ)/4)*Z^((13:ℝ)/4) = Z^4 := by
        rw [← Real.rpow_add hZ]
        norm_num
      rw [← heX, ← heZ]
      field_simp <;> ring
    calc
      _ ≤ (45/8:ℝ)*X^((1:ℝ)/4) * (2 * X^((1209:ℝ)/4000) / Z^((3:ℝ)/4)) *
          (Z*X^(-(201:ℝ)/1000))^(-(13:ℝ)/4) := by gcongr
      _ = _ := hcal
      _ ≤ _ := by
        have hm := Real.rpow_le_rpow_of_exponent_le hX (show (2411:ℝ)/2000 ≤ 1206/1000 by norm_num)
        gcongr <;> norm_num

theorem medium_pairs {m D : ℕ} (hX : (1 : ℝ) ≤ m)
    (hscale : 10000000 < (m : ℝ) ^ ((1 : ℝ) / 10000))
    (hlo : (m : ℝ) ^ ((1 : ℝ) / 3) < D)
    (hhi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    ((pairs (block m D) ((D : ℝ) * (m : ℝ)^(-(201:ℝ)/1000))
      ((D : ℝ) * (m : ℝ)^(-(199:ℝ)/1000))).card : ℝ) ≤ (m : ℝ)^((399:ℝ)/2000) := by
  classical
  let X : ℝ := m
  let Z : ℝ := D
  let A := Z * X^(-(201:ℝ)/1000)
  let B := Z * X^(-(199:ℝ)/1000)
  let S := pairs (block m D) A B
  let L := Z^((4:ℝ)/3) * X^(-(402:ℝ)/1000) / 100
  let E := 50*X^((602:ℝ)/1000)/Z^2
  let K := 200*Z*X^(-(296:ℝ)/1000)
  let u := X^((1194:ℝ)/1000)/(100*Z^4)
  let v := 100*X^((1206:ℝ)/1000)/Z^4
  let Rlo := X^((397:ℝ)/1000)/(32*Z)
  let Rhi := 2*X^((403:ℝ)/1000)/Z
  have hX0 : 0 < X := by linarith
  obtain ⟨hDn, hsep, hnoise, hhalf⟩ := pair_scales hX hscale hlo hhi
  have hD : 0 < Z := by dsimp [Z]; exact_mod_cast hDn
  have hD13 : X^((1:ℝ)/9) ≤ Z^((1:ℝ)/3) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ X^((1:ℝ)/3)) hlo.le
      (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [← Real.rpow_mul hX0.le, show ((1:ℝ)/3)*(1/3) = 1/9 by norm_num] at h
  have hD23 : X^((2:ℝ)/9) ≤ Z^((2:ℝ)/3) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ X^((1:ℝ)/3)) hlo.le
      (by norm_num : (0:ℝ) ≤ 2/3)
    rwa [← Real.rpow_mul hX0.le, show ((1:ℝ)/3)*(2/3) = 2/9 by norm_num] at h
  have hL : 0 < L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hRhi : 0 ≤ Rhi := by dsimp [Rhi]; positivity
  have hbudget : v/2*L^3 + 2*E*L < 1 := by
    have h1 : v/2*L^3 = 1/20000 := by
      dsimp only [v,L]
      rw [div_pow, mul_pow, ← Real.rpow_natCast (Z^((4:ℝ)/3)) 3,
        ← Real.rpow_natCast (X^(-(402:ℝ)/1000)) 3,
        ← Real.rpow_mul hD.le, ← Real.rpow_mul hX0.le]
      rw [show ((4:ℝ)/3)*(↑(3:ℕ):ℝ) = (↑(4:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, show (-(402:ℝ)/1000)*(↑(3:ℕ):ℝ) = -((1206:ℝ)/1000) by norm_num,
        Real.rpow_neg hX0.le]
      have hp := (Real.rpow_pos_of_pos hX0 ((1206:ℝ)/1000)).ne'
      field_simp <;> ring
    have h2 : 2*E*L = X^((1:ℝ)/5)/Z^((2:ℝ)/3) := by
      dsimp only [E,L]
      have heX : X^((602:ℝ)/1000)*X^(-(402:ℝ)/1000) = X^((1:ℝ)/5) := by
        rw [← Real.rpow_add hX0]; norm_num
      have heZ : Z^((4:ℝ)/3)*Z^((2:ℝ)/3) = Z^2 := by rw [← Real.rpow_add hD]; norm_num
      rw [← heX, ← heZ]
      field_simp <;> ring
    have h3 : X^((1:ℝ)/5)/Z^((2:ℝ)/3) < 1/2 := by
      have hp := rpow_lt_of_scale hX hscale (show (1:ℝ)/10000 ≤ 1/45 by norm_num)
      have heX : X^((1:ℝ)/5)*X^((1:ℝ)/45) = X^((2:ℝ)/9) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [div_lt_iff₀ (by positivity)]
      have hp' : (2:ℝ) < X^((1:ℝ)/45) := (by norm_num : (2:ℝ) ≤ 10000000).trans_lt hp
      linarith [mul_lt_mul_of_pos_left hp' (Real.rpow_pos_of_pos hX0 ((1:ℝ)/5)), heX]
    linarith
  have hKbound : 4*E ≤ u*K^2 := by
    have he : u*K^2 = 400*X^((602:ℝ)/1000)/Z^2 := by
      dsimp only [u,K]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (X^(-(296:ℝ)/1000)) 2, ← Real.rpow_mul hX0.le]
      have heX : X^((1194:ℝ)/1000)*X^((-(296:ℝ)/1000)*(↑(2:ℕ):ℝ)) = X^((602:ℝ)/1000) := by
        rw [← Real.rpow_add hX0]
        congr 1
        norm_num
      rw [← heX]
      field_simp <;> ring
    rw [he]
    dsimp only [E]
    have hnon : 0 ≤ X^((602:ℝ)/1000)/Z^2 := by positivity
    simp only [mul_div_assoc]
    linarith
  have hinj := inj_gap_roth (lo := A) (hi := B) hDn hsep
    (positive_gap_budget hX hscale hlo hDn hnoise hhalf)
  let idx (p : ℕ × ℕ) := (roth m p).toNat
  let J := Finset.Icc 1 ⌊Rhi⌋₊
  have hp (p : ℕ × ℕ) (hpS : p ∈ S) :
      Rlo ≤ (roth m p : ℝ) ∧ (roth m p : ℝ) ≤ Rhi ∧
      |(diff m p : ℝ) - phase X (roth m p : ℝ) (gap p : ℝ)| ≤ E :=
    medium_pair_labels hX hscale hlo hhi hpS
  have hrpos (p : ℕ × ℕ) (hpS : p ∈ S) : 0 < roth m p := by
    exact_mod_cast (show 0 < (roth m p : ℝ) from (by dsimp [Rlo]; positivity : 0 < Rlo).trans_le (hp p hpS).1)
  have hj (p : ℕ × ℕ) (hpS : p ∈ S) : idx p ∈ J := by
    have hp0 := (hrpos p hpS).le
    have hcast : (idx p : ℝ) = (roth m p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hp0
    exact Finset.mem_Icc.mpr ⟨by dsimp [idx]; have := hrpos p hpS; omega,
      (Nat.le_floor_iff hRhi).mpr (by rw [hcast]; exact (hp p hpS).2.1)⟩
  have hper (j : ℕ) :
      ((S.filter fun p => idx p = j).card : ℝ) ≤ (B/L+1)*(2*(K+1)) := by
    let P := S.filter fun p => idx p = j
    let G := P.image gap
    have hC : P.card = G.card := by
      symm
      apply Finset.card_image_of_injOn
      intro p hpP q hqP he
      obtain ⟨hpS, hpj⟩ := Finset.mem_filter.mp hpP
      obtain ⟨hqS, hqj⟩ := Finset.mem_filter.mp hqP
      have hpe : (idx p : ℤ) = roth m p := Int.toNat_of_nonneg (hrpos p hpS).le
      have hqe : (idx q : ℤ) = roth m q := Int.toNat_of_nonneg (hrpos q hqS).le
      have hrr : roth m p = roth m q := by rw [← hpe, ← hqe, hpj, hqj]
      exact hinj (Finset.mem_filter.mpr ⟨hpS, hrpos p hpS⟩)
        (Finset.mem_filter.mpr ⟨hqS, hrpos q hqS⟩) (Prod.ext he hrr)
    change (P.card : ℝ) ≤ _
    rw [hC]
    by_cases hG : G.Nonempty
    · have has_pre (a : ℕ) (ha : a ∈ G) : ∃ p ∈ P, gap p = a := Finset.mem_image.mp ha
      let b (a : ℕ) := if h : a ∈ G then diff m (Classical.choose (has_pre a h)) else 0
      have hrel (p : ℕ × ℕ) (hpP : p ∈ P) :
          Rlo ≤ (j : ℝ) ∧ (j : ℝ) ≤ Rhi ∧
          |(diff m p : ℝ) - phase X j (gap p : ℝ)| ≤ E := by
        obtain ⟨hpS, hpj⟩ := Finset.mem_filter.mp hpP
        have hcast : (idx p : ℝ) = (roth m p : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (hrpos p hpS).le
        rw [hpj] at hcast
        simpa only [← hcast] using hp p hpS
      obtain ⟨a0, ha0⟩ := hG
      obtain ⟨p0, hp0, _⟩ := has_pre a0 ha0
      have hh := hrel p0 hp0
      have hconv := phase_curvature_scales hX hD hh.1 hh.2.1
      apply card_near_curve hu hv hE hL hK hB hconv.1 hconv.2 hbudget hKbound G b
      intro a ha
      let p := Classical.choose (has_pre a ha)
      obtain ⟨hpP, hpa⟩ := Classical.choose_spec (has_pre a ha)
      have hpS := (Finset.mem_filter.mp hpP).1
      have hdata := pair_data hpS hDn
      have hre := (hrel p hpP).2.2
      have hb : b a = diff m p := dif_pos ha
      change gap p = a at hpa
      rw [hpa] at hre hdata
      rw [hb]
      exact ⟨⟨hdata.2.2.2.1.le,hdata.2.2.2.2.1⟩,hre,hdata.2.2.2.2.1⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard : (S.card : ℝ) ≤ Rhi * ((B/L+1)*(2*(K+1))) := by
    have hcnt := Finset.card_eq_sum_card_fiberwise hj
    have hcntR : (S.card : ℝ) = ∑ j ∈ J, ((S.filter fun p => idx p = j).card : ℝ) := by
      exact_mod_cast hcnt
    rw [hcntR]
    calc
      _ ≤ ∑ _j ∈ J, (B/L+1)*(2*(K+1)) := Finset.sum_le_sum fun j _ => hper j
      _ = (J.card : ℝ) * ((B/L+1)*(2*(K+1))) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        dsimp only [J]
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le hRhi
  have hBL : B/L = 100*X^((203:ℝ)/1000)/Z^((1:ℝ)/3) := by
    dsimp only [B,L]
    have hZ' : Z * Z^((1:ℝ)/3) = Z^((4:ℝ)/3) := by
      conv_lhs => congr; rw [← Real.rpow_one Z]
      rw [← Real.rpow_add hD]; norm_num
    have hX' : X^((203:ℝ)/1000)*X^(-(402:ℝ)/1000) = X^(-(199:ℝ)/1000) := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [← hZ', ← hX']
    field_simp <;> ring
  have hBL1 : 1 ≤ B/L := by
    have hDZ : Z^((1:ℝ)/3) ≤ X^((203:ℝ)/1000) := by
      calc
        Z^((1:ℝ)/3) ≤ (X^((37:ℝ)/100))^((1:ℝ)/3) :=
          Real.rpow_le_rpow hD.le hhi (by norm_num)
        _ ≤ _ := by rw [← Real.rpow_mul hX0.le]; exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    rw [hBL, le_div_iff₀ (by positivity), one_mul]
    have h0 : 0 ≤ X^((203:ℝ)/1000) := by positivity
    linarith
  have hK1 : 1 ≤ K := by
    have hh : X^((296:ℝ)/1000) ≤ Z :=
      (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)).trans hlo.le
    dsimp only [K]
    rw [neg_div, Real.rpow_neg hX0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    linarith
  have hfin : Rhi * ((B/L+1)*(2*(K+1))) ≤ 320000 * X^((31:ℝ)/100) / Z^((1:ℝ)/3) := by
    calc
      _ ≤ Rhi * ((2*(B/L))*(4*K)) := by
        apply mul_le_mul_of_nonneg_left _ hRhi
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by
        rw [hBL]
        dsimp only [Rhi,K]
        have hXX : X^((403:ℝ)/1000)*X^((203:ℝ)/1000)*X^(-(296:ℝ)/1000) = X^((31:ℝ)/100) := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
        rw [← hXX]
        field_simp <;> ring
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ 320000*X^((31:ℝ)/100)/Z^((1:ℝ)/3) := hcard.trans hfin
    _ ≤ 320000*X^((31:ℝ)/100)/X^((1:ℝ)/9) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hD13
    _ = 320000*X^((179:ℝ)/900) := by rw [mul_div_assoc, ← Real.rpow_sub hX0]; congr 1; norm_num
    _ ≤ X^((399:ℝ)/2000) := by
      have hp := rpow_lt_of_scale hX hscale (show (1:ℝ)/10000 ≤ 11/18000 by norm_num)
      have hp' : (320000:ℝ) ≤ X^((11:ℝ)/18000) := (by norm_num : (320000:ℝ) ≤ 10000000).trans hp.le
      calc
        _ ≤ X^((11:ℝ)/18000)*X^((179:ℝ)/900) := by gcongr
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num

theorem card_le_pairs (s : Finset ℕ) (D : ℕ) (hsub : s ⊆ Finset.Icc D (2 * D))
    (hi : ℝ) (hhi : 0 < hi) :
    (s.card : ℝ) ≤ 1 + D / hi + ((pairs s 0 hi).card : ℝ) := by
  classical
  by_cases hs : s.card = 0
  · rw [hs, Nat.cast_zero]
    positivity
  let e := s.orderEmbOfFin rfl
  have hpos : 0 < s.card := Nat.pos_of_ne_zero hs
  let x : ℕ → ℕ := fun i => e ⟨min i (s.card - 1), by omega⟩
  have hxmem (i : ℕ) : x i ∈ s := s.orderEmbOfFin_mem rfl _
  have hxlt (i : ℕ) (h : i < s.card - 1) : x i < x (i + 1) := by
    apply e.strictMono
    change min i (s.card - 1) < min (i + 1) (s.card - 1)
    omega
  let g (i : ℕ) : ℝ := (x (i + 1) : ℝ) - x i
  let T := Finset.range (s.card - 1)
  let A := T.filter fun i => g i ≤ hi
  let B := T.filter fun i => ¬ g i ≤ hi
  have hpart : A.card + B.card = s.card - 1 := by
    dsimp [A, B, T]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hgap_nonneg (i : ℕ) (hiT : i ∈ T) : 0 ≤ g i := by
    have hn := hxlt i (Finset.mem_range.mp hiT)
    dsimp [g]
    exact sub_nonneg.mpr (by exact_mod_cast hn.le)
  have hsmall : A.card ≤ (pairs s 0 hi).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (x i, x (i+1)))
    · intro i hI
      have hsI := Finset.mem_filter.mp hI
      have hlt := hxlt i (Finset.mem_range.mp hsI.1)
      change (x i, x (i + 1)) ∈ pairs s 0 hi
      unfold pairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hxmem i, hxmem (i+1)⟩, hlt,
        sub_pos.mpr (by exact_mod_cast hlt), hsI.2⟩
    · intro i hiA j hjA heq
      have heq' : x i = x j := congrArg Prod.fst heq
      have hiT := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
      have hjT := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
      change e ⟨min i (s.card - 1), _⟩ = e ⟨min j (s.card - 1), _⟩ at heq'
      have h := Fin.ext_iff.mp (e.injective heq')
      simpa only [Fin.val_mk, min_eq_left hiT.le, min_eq_left hjT.le] using h
  have hspan : (∑ i ∈ T, g i) ≤ (D : ℝ) := by
    change (∑ i ∈ range (s.card - 1), ((x (i + 1) : ℝ) - x i)) ≤ _
    rw [Finset.sum_range_sub (fun i : ℕ => (x i : ℝ))]
    have hlo : (D : ℝ) ≤ (x 0 : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (hsub (hxmem 0))).1
    have hlast : (x (s.card - 1) : ℝ) ≤ 2 * D := by
      exact_mod_cast (Finset.mem_Icc.mp (hsub (hxmem (s.card - 1)))).2
    linarith
  have hlarge : (B.card : ℝ) ≤ D / hi := by
    rw [le_div_iff₀ hhi]
    calc
      (B.card : ℝ) * hi = ∑ _i ∈ B, hi := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, g i := Finset.sum_le_sum fun i hI =>
        le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hI).2)
      _ ≤ ∑ i ∈ T, g i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun i hiT _ => hgap_nonneg i hiT)
      _ ≤ D := hspan
  have hsmallR : (A.card : ℝ) ≤ (pairs s 0 hi).card := by exact_mod_cast hsmall
  have hpartR : (A.card : ℝ) + B.card + 1 = s.card := by
    exact_mod_cast (by omega : A.card + B.card + 1 = s.card)
  linarith

theorem card_pairs_split (s : Finset ℕ) (lo hi : ℝ) :
    (pairs s 0 hi).card ≤ (pairs s 0 lo).card + (pairs s lo hi).card := by
  classical
  have h : pairs s 0 hi ⊆ pairs s 0 lo ∪ pairs s lo hi := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_union] at hp ⊢
    by_cases hle : (p.2 : ℝ) - p.1 ≤ lo
    · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, hle⟩
    · exact Or.inr ⟨hp.1, hp.2.1, lt_of_not_ge hle, hp.2.2.2⟩
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem eventually_absorb :
    ∀ᶠ m : ℕ in atTop,
      4 * (m : ℝ) ^ ((399 : ℝ) / 2000) ≤
        20 * (m : ℝ) ^ ((1 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2 := by
  have ht : Tendsto
      (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 4000))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 4000) (by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.mp ht).2 1 (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with m hm hm2
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hmR
  have hm0 : (0 : ℝ) < m := by linarith
  have hlogBound : (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 2000) := by
    rw [div_lt_iff₀ (by positivity), one_mul] at hm
    have h := pow_le_pow_left₀ hlog.le hm.le 2
    rwa [← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 4000)) 2, ← Real.rpow_mul hm0.le,
      show ((1 : ℝ) / 4000) * (↑(2 : ℕ) : ℝ) = 1 / 2000 by norm_num] at h
  rw [le_div_iff₀ (by positivity)]
  calc
    4 * (m : ℝ) ^ ((399 : ℝ) / 2000) * (Real.log (m : ℝ)) ^ 2 ≤
      4 * (m : ℝ) ^ ((399 : ℝ) / 2000) * (m : ℝ) ^ ((1 : ℝ) / 2000) := by gcongr
    _ = 4 * (m : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [mul_assoc, ← Real.rpow_add hm0,
        show ((399 : ℝ) / 2000) + 1 / 2000 = 1 / 5 by norm_num]
    _ ≤ _ := by gcongr <;> norm_num


private def smallGapBound : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    (m : ℝ) ^ ((1 : ℝ) / 3) < (D : ℝ) →
    (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100) →
    ((pairs (block m D) 0 ((D : ℝ) * (m : ℝ) ^ (-(201 : ℝ) / 1000))).card : ℝ)
      ≤ (m : ℝ) ^ ((399 : ℝ) / 2000)

private def mediumGapBound : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    (m : ℝ) ^ ((1 : ℝ) / 3) < (D : ℝ) →
    (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100) →
    ((pairs (block m D) ((D : ℝ) * (m : ℝ) ^ (-(201 : ℝ) / 1000))
      ((D : ℝ) * (m : ℝ) ^ (-(199 : ℝ) / 1000))).card : ℝ)
      ≤ (m : ℝ) ^ ((399 : ℝ) / 2000)

theorem close : smallGapBound → mediumGapBound → OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2
  classical
  filter_upwards [h1, h2, eventually_absorb, eventually_ge_atTop (2 : ℕ)]
    with m hm1 hm2 ha hm
  intro D hdD hD
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hd0 : (0 : ℝ) < D := (Real.rpow_pos_of_pos hm0 _).trans hdD
  let A : ℝ := (D : ℝ) * (m : ℝ) ^ (-(201 : ℝ) / 1000)
  let B : ℝ := (D : ℝ) * (m : ℝ) ^ (-(199 : ℝ) / 1000)
  have hB : 0 < B := by dsimp [B]; positivity
  have hsub : block m D ⊆ Finset.Icc D (2 * D) := by unfold block; exact Finset.filter_subset _ _
  have hset : {d : ℕ | D ≤ d ∧ d ≤ 2 * D ∧ ∃ q : ℕ, m ≤ q * d ^ 2 ∧
      q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊} = (block m D : Set ℕ) := by
    ext d
    simp only [block, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]
  have hcard := card_le_pairs (block m D) D hsub B hB
  have hsplit : ((pairs (block m D) 0 B).card : ℝ) ≤
      ((pairs (block m D) 0 A).card : ℝ) + (pairs (block m D) A B).card := by
    exact_mod_cast card_pairs_split (block m D) A B
  have hratio : (D : ℝ) / B = (m : ℝ) ^ ((199 : ℝ) / 1000) := by
    dsimp only [B]
    rw [neg_div, Real.rpow_neg hm0.le, ← div_eq_mul_inv]
    field_simp
  have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ ((399 : ℝ) / 2000) :=
    Real.one_le_rpow hmR (by norm_num)
  have hpow2 : (m : ℝ) ^ ((199 : ℝ) / 1000) ≤ (m : ℝ) ^ ((399 : ℝ) / 2000) :=
    Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)
  have hsm : ((pairs (block m D) 0 A).card : ℝ) ≤ (m : ℝ) ^ ((399 : ℝ) / 2000) :=
    hm1 D hdD hD
  have hmd : ((pairs (block m D) A B).card : ℝ) ≤ (m : ℝ) ^ ((399 : ℝ) / 2000) :=
    hm2 D hdD hD
  linarith


theorem result : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  apply close
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      rpow_large 10000000 (1 / 10000) (by norm_num)] with m hm hs
    intro D hlow hhigh
    exact small_pairs (by exact_mod_cast hm) hs hlow hhigh
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      rpow_large 10000000 (1 / 10000) (by norm_num)] with m hm hs
    intro D hlow hhigh
    exact medium_pairs (by exact_mod_cast hm) hs hlow hhigh

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.result
