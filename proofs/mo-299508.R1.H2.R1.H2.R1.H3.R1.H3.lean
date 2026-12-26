import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H3

open Filter Real
open scoped Topology

private def slopeParameters (h : ℕ) : Finset (ℕ × ℕ) :=
  let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
  (Finset.Icc 1 r).product (Finset.Icc 1 r)

private def nearSection (m h : ℕ) (uv : ℕ × ℕ) : Set ℕ :=
  {n | m ≤ n ∧ n ≤ m + h ∧
    ∃ p q : ℕ, uv.1 * uv.2 * h < p ∧ q * p ^ 2 = n ∧
      (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m)}

private def nearValues (m h : ℕ) : Set ℕ :=
  ⋃ uv ∈ slopeParameters h, nearSection m h uv


def nearPairs (m h w : ℕ) : Set (ℕ × ℕ) :=
  {a | h < a.1 ∧ m ≤ a.2 * a.1 ^ 2 ∧ a.2 * a.1 ^ 2 ≤ m + h ∧
    (2 * a.1 + a.2 - w) ^ 3 ≤ 27 * m}

def plainValues (m h w : ℕ) : Set ℕ :=
  (fun a : ℕ × ℕ => a.2 * a.1 ^ 2) '' nearPairs m h w

-- Fixing the line sum and the side of its maximum gives spacing greater than h.
private lemma same_side_gap {a b q r h m : ℕ}
    (hab : a < b) (ha : h < a)
    (hla : m ≤ q * a ^ 2) (hua : q * a ^ 2 ≤ m + h)
    (hlb : m ≤ r * b ^ 2) (hub : r * b ^ 2 ≤ m + h)
    (hs : 2 * a + q = 2 * b + r) (hside : a ≤ q ↔ b ≤ r) : False := by
  have hd : (1 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
  have hd0 : (0 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
  have hc : (a : ℤ) + (b : ℤ) ≥ 0 := by positivity
  have hsZ : 2 * (a : ℤ) + q = 2 * (b : ℤ) + r := by exact_mod_cast hs
  have hqa : (q : ℤ) * (a : ℤ)^2 = (2 * (b : ℤ) + (r : ℤ) - 2 * (a : ℤ)) * (a : ℤ)^2 := by
    congr 1
    omega
  by_cases hbr : b ≤ r
  · have hr : 0 ≤ (r : ℤ) - (b : ℤ) := by omega
    have hf : (r : ℤ) * (b : ℤ)^2 - (q : ℤ) * (a : ℤ)^2 =
        ((b : ℤ) - (a : ℤ)) ^ 2 * ((b : ℤ) + 2 * (a : ℤ)) +
        ((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ)) * ((r : ℤ) - (b : ℤ)) := by
      rw [hqa]
      ring
    have hd2 : (1 : ℤ) ≤ ((b : ℤ) - (a : ℤ)) ^ 2 := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)]
    have hterm := mul_le_mul_of_nonneg_right hd2 (show (0 : ℤ) ≤ (b : ℤ) + 2 * (a : ℤ) by positivity)
    have hn : (r : ℤ) * (b : ℤ)^2 - (q : ℤ) * (a : ℤ)^2 ≤ h := by
      have h1 : (m : ℤ) ≤ (q : ℤ) * (a : ℤ)^2 := by exact_mod_cast hla
      have h2 : (r : ℤ) * (b : ℤ)^2 ≤ (m : ℤ) + (h : ℤ) := by exact_mod_cast hub
      omega
    have haz : (h : ℤ) < (a : ℤ) := by exact_mod_cast ha
    nlinarith only [hf, hterm, hn, haz, Int.natCast_nonneg a, Int.natCast_nonneg b,
      mul_nonneg (mul_nonneg hd0 hc) hr]
  · have haq : q ≤ a := by omega
    have hqa0 : (0 : ℤ) ≤ (a : ℤ) - (q : ℤ) := by omega
    have hrb : (r : ℤ) * (b : ℤ)^2 = (2 * (a : ℤ) + (q : ℤ) - 2 * (b : ℤ)) * (b : ℤ)^2 := by
      congr 1
      omega
    have hf : (q : ℤ) * (a : ℤ)^2 - (r : ℤ) * (b : ℤ)^2 =
        ((b : ℤ) - (a : ℤ)) ^ 2 * ((a : ℤ) + 2 * (b : ℤ)) +
        ((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ)) * ((a : ℤ) - (q : ℤ)) := by
      rw [hrb]
      ring
    have hd2 : (1 : ℤ) ≤ ((b : ℤ) - (a : ℤ)) ^ 2 := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)]
    have hterm := mul_le_mul_of_nonneg_right hd2 (show (0 : ℤ) ≤ (a : ℤ) + 2 * (b : ℤ) by positivity)
    have hn : (q : ℤ) * (a : ℤ)^2 - (r : ℤ) * (b : ℤ)^2 ≤ h := by
      have h1 : (m : ℤ) ≤ (r : ℤ) * (b : ℤ)^2 := by exact_mod_cast hlb
      have h2 : (q : ℤ) * (a : ℤ)^2 ≤ (m : ℤ) + (h : ℤ) := by exact_mod_cast hua
      omega
    have haz : (h : ℤ) < (a : ℤ) := by exact_mod_cast ha
    nlinarith only [hf, hterm, hn, haz, Int.natCast_nonneg b,
      mul_nonneg (mul_nonneg hd0 hc) hqa0]

-- The cubic identity bounds the line sum from below.
private lemma amgm_cube (p q : ℕ) : 27 * (q * p ^ 2) ≤ (2 * p + q) ^ 3 := by
  have hf : ((2 * (p : ℤ) + q) ^ 3 - 27 * ((q : ℤ) * (p : ℤ) ^ 2)) =
      ((q : ℤ) - p) ^ 2 * (8 * (p : ℤ) + q) := by ring
  have hn : 0 ≤ ((q : ℤ) - p) ^ 2 * (8 * (p : ℤ) + q) := by positivity
  exact_mod_cast (show 27 * ((q : ℤ) * (p : ℤ) ^ 2) ≤ (2 * (p : ℤ) + q) ^ 3 by omega)

lemma plainValues_ncard (m h w : ℕ) : (plainValues m h w).ncard ≤ 2 * (w + 1) := by
  have hex : ∃ b : ℕ, 27 * m ≤ b ^ 3 := ⟨27 * m + 1, by
    nlinarith only [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]⟩
  let R := Nat.find hex
  let f : ℕ × ℕ → ℕ × Bool := fun a => (2 * a.1 + a.2, decide (a.1 ≤ a.2))
  let T : Set (ℕ × Bool) := Set.Icc R (R + w) ×ˢ Set.univ
  have hfin : T.Finite := (Set.finite_Icc _ _).prod (Set.toFinite _)
  have hmaps : Set.MapsTo f (nearPairs m h w) T := by
    rintro ⟨p,q⟩ ⟨_, hm, _, hnear⟩
    change (2 * p + q - w) ^ 3 ≤ 27 * m at hnear
    have hlow : 27 * m ≤ (2 * p + q) ^ 3 :=
      (Nat.mul_le_mul_left 27 hm).trans (amgm_cube p q)
    have hl : R ≤ 2 * p + q := Nat.find_min' hex hlow
    have hu : 2 * p + q - w ≤ R := by
      by_contra! hc
      have hc' := Nat.pow_lt_pow_left hc (by decide : 3 ≠ 0)
      have hR : 27 * m ≤ R ^ 3 := Nat.find_spec hex
      omega
    exact ⟨⟨hl, show 2 * p + q ≤ R + w by omega⟩, Set.mem_univ _⟩
  have hinj : Set.InjOn f (nearPairs m h w) := by
    rintro ⟨p,q⟩ ⟨hp, hpl, hpu, _⟩ ⟨r,s⟩ ⟨hr, hrl, hru, _⟩ hfr
    have hline : 2 * p + q = 2 * r + s := congrArg Prod.fst hfr
    have hbool : decide (p ≤ q) = decide (r ≤ s) := congrArg Prod.snd hfr
    have hside : p ≤ q ↔ r ≤ s := by
      simpa only [decide_eq_true_eq] using Iff.of_eq (congrArg (· = true) hbool)
    rcases lt_trichotomy p r with hlt | heq | hgt
    · exact (same_side_gap hlt hp hpl hpu hrl hru hline hside).elim
    · have hqs : q = s := by omega
      simp [heq, hqs]
    · exact (same_side_gap hgt hr hrl hru hpl hpu hline.symm hside.symm).elim
  have hpair : (nearPairs m h w).ncard ≤ T.ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hinj hfin
  have hT : T.ncard = 2 * (w + 1) := by
    dsimp only [T]
    rw [Set.ncard_prod, Set.ncard_Icc_nat]
    have hbool : (Set.univ : Set Bool).ncard = 2 := by simp
    rw [hbool, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm]
  exact (Set.ncard_image_le (Set.Finite.of_injOn hmaps hinj hfin)).trans (hpair.trans_eq hT)

private lemma plainValues_finite (m h w : ℕ) : (plainValues m h w).Finite := by
  apply (Set.finite_Icc m (m + h)).subset
  rintro n ⟨a, ⟨_, hl, hu, _⟩, rfl⟩
  exact ⟨hl, hu⟩

private lemma nearSection_ncard (m h u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (nearSection m h (u,v)).ncard ≤ 2 * (Nat.sqrt h + 1) := by
  let c : ℕ := u ^ 2 * v
  let f : ℕ → ℕ := fun n => c * n
  have hmap : Set.MapsTo f (nearSection m h (u,v)) (plainValues (c * m) (c * h) (Nat.sqrt h)) := by
    rintro n ⟨hnl, hnu, p, q, hp, hq, hnear⟩
    change u * v * h < p at hp
    have hp' : c * h < u * p := by
      calc
        c * h = u * (u * v * h) := by dsimp [c]; ring
        _ < u * p := Nat.mul_lt_mul_of_pos_left hp hu
    have hval : (v * q) * (u * p) ^ 2 = c * n := by
      rw [← hq]
      dsimp [c]
      ring
    refine ⟨(u * p, v * q), ⟨hp', ?_, ?_, ?_⟩, hval⟩
    · change c * m ≤ (v * q) * (u * p) ^ 2
      rw [hval]
      exact Nat.mul_le_mul_left _ hnl
    · change (v * q) * (u * p) ^ 2 ≤ c * m + c * h
      rw [hval, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hnu
    · change (2 * (u * p) + v * q - Nat.sqrt h) ^ 3 ≤ 27 * (c * m)
      simpa only [c, Nat.mul_assoc] using hnear
  have hinj : Set.InjOn f (nearSection m h (u,v)) :=
    fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hu _) hv) heq
  exact (Set.ncard_le_ncard_of_injOn f hmap hinj (plainValues_finite ..)).trans (plainValues_ncard ..)

private lemma weighted_count_bound (m h : ℕ) :
    (nearValues m h).ncard ≤ Nat.sqrt (Nat.sqrt h) * (2 * (Nat.sqrt h + 1)) := by
  let I := slopeParameters h
  have hI : I.card ≤ Nat.sqrt (Nat.sqrt h) := by
    dsimp only [I, slopeParameters]
    rw [Finset.product_eq_sprod, Finset.card_product, ← sq]
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Nat.sqrt_le' (Nat.sqrt (Nat.sqrt h))
  calc
    _ ≤ ∑ uv ∈ I, (nearSection m h uv).ncard := Finset.set_ncard_biUnion_le I _
    _ ≤ ∑ _uv ∈ I, 2 * (Nat.sqrt h + 1) := by
      refine Finset.sum_le_sum ?_
      rintro ⟨u,v⟩ huv
      have hp := Finset.mem_product.mp huv
      exact nearSection_ncard m h u v ((Finset.mem_Icc.mp hp.1).1) ((Finset.mem_Icc.mp hp.2).1)
    _ = I.card * (2 * (Nat.sqrt h + 1)) := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ hI

private theorem weighted_limit :
    ∀ k : ℕ, 6 ≤ k →
      Tendsto (fun m : ℕ =>
        let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
        (nearValues m ⌊M⌋₊).ncard / M) atTop (𝓝 0) := by
  intro k hk
  let M : ℕ → ℝ := fun m => (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  let R : ℕ → ℝ := fun m => Real.sqrt (Real.sqrt (M m))
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM : Tendsto M atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hkR)).comp tendsto_natCast_atTop_atTop
  have hR : Tendsto R atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hM)
  have hR3 : Tendsto (fun m => R m ^ 3) atTop atTop := tendsto_pow_atTop (by decide) |>.comp hR
  have h1 : Tendsto (fun m : ℕ => 2 / R m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  have h2 : Tendsto (fun m : ℕ => 2 / (R m ^ 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR3
  have hsum : Tendsto (fun m : ℕ => 2 / R m + 2 / (R m ^ 3)) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun m => by dsimp; positivity) ?_ hsum
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  change ((nearValues m ⌊M m⌋₊).ncard : ℝ) / M m ≤ _
  have hMpos : 0 < M m := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hsqrt : (Nat.sqrt ⌊M m⌋₊ : ℝ) ≤ Real.sqrt (M m) :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (Nat.floor_le hMpos.le))
  have hroot : (Nat.sqrt (Nat.sqrt ⌊M m⌋₊) : ℝ) ≤ R m :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hsqrt)
  have hcard : ((nearValues m ⌊M m⌋₊).ncard : ℝ) ≤
      (Nat.sqrt (Nat.sqrt ⌊M m⌋₊) : ℝ) * (2 * ((Nat.sqrt ⌊M m⌋₊ : ℝ) + 1)) := by
    exact_mod_cast weighted_count_bound m ⌊M m⌋₊
  have hupper := hcard.trans (mul_le_mul hroot
    (mul_le_mul_of_nonneg_left (add_le_add_left hsqrt 1) (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (by dsimp [R]; positivity))
  have hRpos : 0 < R m := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hMpos)
  have hR2 : R m ^ 2 = Real.sqrt (M m) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hR4 : R m ^ 4 = M m := by
    rw [show R m ^ 4 = (R m ^ 2) ^ 2 by ring, hR2, Real.sq_sqrt hMpos.le]
  calc
    _ ≤ R m * (2 * (Real.sqrt (M m) + 1)) / M m :=
      div_le_div_of_nonneg_right hupper hMpos.le
    _ = 2 / R m + 2 / (R m ^ 3) := by
      rw [← hR2, ← hR4]
      field_simp

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H3.weighted_limit
