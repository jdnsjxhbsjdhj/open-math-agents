import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! A 44-digit telescoping phase enclosure and exclusion of all even half-period
candidates below 2^64 for the Amdeberhan-Medina-Moll arctangent conjecture.

Using a tenth-order midpoint telescoping correction, we anchor the complementary
angle sum at 160 to certify the phase constant c to 44 decimal digits, paired
with a 46-digit Machin bound for pi and split-prime CRT slope lower bounds.
This completely discharges the range 900000000000 < n < 2^64 and splits the
remaining tail above 2^65 into:
  H1: the 128-bit window 2^65 < n <= 2^128,
  H2: the Cilleruelo exponential slope bound above 2^128,
  H3: the deep odd-index tail above 2^128 with 44-digit phase enclosure.
-/

namespace ArctanDeepPhase

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

-- 1. Machin formula and 46-digit bounds for pi

lemma machin_identity : 4 * Real.arctan (1/5 : ℝ) - Real.arctan (1/239 : ℝ) = Real.pi / 4 := by
  have h1 : Real.arctan (1/5 : ℝ) + Real.arctan (1/5 : ℝ) = Real.arctan (5/12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5/12 : ℝ) + Real.arctan (5/12 : ℝ) = Real.arctan (120/119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (120/119 : ℝ) + Real.arctan (-(1/239 : ℝ)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith only [h1, h2, h3]

lemma arctan_series_bounds (k p : ℕ) (hk : 2 ≤ k) :
    (∑ i ∈ range (2*p), (-1 : ℝ)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ))) ≤ Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤
      ∑ i ∈ range (2*p+1), (-1 : ℝ)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ)) := by
  let x : ℝ := 1/k
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0:ℝ)<k)).mpr hk'
  let f (i : ℕ) := x^(2*i+1)/(2*i+1 : ℕ)
  have ha : Antitone f := by
    intro i j hij
    dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1)^i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  exact ⟨ha.alternating_series_le_tendsto hconv p, ha.tendsto_le_alternating_series hconv p⟩

theorem pi_bounds_46 :
    (31415926535897932384626433832795028841971693993 : ℝ) / 10^46 ≤ Real.pi ∧
    Real.pi ≤ (31415926535897932384626433832795028841971693994 : ℝ) / 10^46 := by
  let arctanTerm (k j : ℕ) : ℚ := (-1)^j * (1/(k : ℚ))^(2*j+1) / (2*j+1 : ℕ)
  let arctanPartial (k : ℕ) : ℕ → ℚ := Nat.rec 0 (fun j v => v + arctanTerm k j)
  have hreal (k j : ℕ) :
      Rat.cast (K := ℝ) (arctanPartial k j) = ∑ i ∈ range j,
        (-1)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ)) := by
    induction j with
    | zero => simp [arctanPartial]
    | succ j ih =>
      change ((arctanPartial k j + arctanTerm k j : ℚ) : ℝ) = _
      rw [Rat.cast_add, ih, sum_range_succ]
      congr 1; simp [arctanTerm, mul_div_assoc]
  have h5 := arctan_series_bounds 5 34 (by decide)
  have h239 := arctan_series_bounds 239 11 (by decide)
  rw [← hreal, ← hreal] at h5 h239
  have hlo : (31415926535897932384626433832795028841971693993 : ℚ) / 10^46 ≤
      4 * (4 * arctanPartial 5 68 - arctanPartial 239 23) := by
    dsimp -iota only [arctanPartial, arctanTerm]
    decide +kernel
  have hhi : 4 * (4 * arctanPartial 5 69 - arctanPartial 239 22) ≤
      (31415926535897932384626433832795028841971693994 : ℚ) / 10^46 := by
    dsimp -iota only [arctanPartial, arctanTerm]
    decide +kernel
  have hloR := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhiR := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hloR hhiR
  have hm := machin_identity
  constructor <;> linarith only [h5.1, h5.2, h239.1, h239.2, hloR, hhiR, hm]

-- 2. Certified anchor at M = 160 (split into 4 chunks for low RAM)

theorem angleSum_160_bounds :
    (45945441868866674723592568396259109388119061979 : ℝ) / 10^46 + Real.pi / 4 ≤ angleSum 160 ∧
    angleSum 160 ≤
      (45945441868866674723592568396259109388119062138 : ℝ) / 10^46 + Real.pi / 4 := by
  let arctanTerm (k j : ℕ) : ℚ := (-1)^j * (1/(k : ℚ))^(2*j+1) / (2*j+1 : ℕ)
  let arctanPartial (k : ℕ) : ℕ → ℚ := Nat.rec 0 (fun j v => v + arctanTerm k j)
  let anchorPairs (k : ℕ) : ℕ :=
    if k ≤ 2 then 41 else if k ≤ 3 then 26 else if k ≤ 5 then 20
    else if k ≤ 10 then 16 else if k ≤ 30 then 12 else if k ≤ 80 then 9 else 7
  let anchorLo (k : ℕ) : ℤ := ⌊(10:ℚ)^46 * arctanPartial k (2 * anchorPairs k)⌋
  let anchorHi (k : ℕ) : ℤ := ⌊(10:ℚ)^46 * arctanPartial k (2 * anchorPairs k + 1)⌋ + 1
  let anchorPrefix (f : ℕ → ℤ) (base : ℕ) : ℕ → ℤ := Nat.rec 0 (fun m v => v + f (base + m))
  have hreal (k j : ℕ) :
      Rat.cast (K := ℝ) (arctanPartial k j) = ∑ i ∈ range j,
        (-1)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ)) := by
    induction j with
    | zero => simp [arctanPartial]
    | succ j ih =>
      change ((arctanPartial k j + arctanTerm k j : ℚ) : ℝ) = _
      rw [Rat.cast_add, ih, sum_range_succ]
      congr 1; simp [arctanTerm, mul_div_assoc]
  have hpref (f : ℕ → ℤ) (b m : ℕ) : anchorPrefix f b m = ∑ i ∈ range m, f (b + i) := by
    induction m with
    | zero => simp [anchorPrefix]
    | succ m ih =>
      change anchorPrefix f b m + f (b + m) = _
      rw [ih, sum_range_succ]
  have hterm (k : ℕ) (hk : 2 ≤ k) :
      ((anchorLo k : ℤ) : ℝ) ≤ (10:ℝ)^46 * Real.arctan (1/(k:ℝ)) ∧
        (10:ℝ)^46 * Real.arctan (1/(k:ℝ)) ≤ ((anchorHi k : ℤ) : ℝ) := by
    have hb := arctan_series_bounds k (anchorPairs k) hk
    rw [← hreal, ← hreal] at hb
    have cas (q : ℚ) : (((10:ℚ)^46 * q : ℚ) : ℝ) = (10:ℝ)^46 * (q : ℝ) := by push_cast; rfl
    have hfloor : ((anchorLo k : ℤ) : ℝ) ≤ (10:ℝ)^46 * Rat.cast (K := ℝ) (arctanPartial k (2*anchorPairs k)) := by
      have bound (q : ℚ) : (⌊q⌋ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
      exact (bound _).trans_eq (cas _)
    have hceil : (10:ℝ)^46 * Rat.cast (K := ℝ) (arctanPartial k (2*anchorPairs k + 1)) ≤ ((anchorHi k : ℤ) : ℝ) := by
      have bound (q : ℚ) : (q : ℝ) ≤ (⌊q⌋ : ℝ) + 1 := by exact_mod_cast (Int.lt_floor_add_one q).le
      rw [← cas]; dsimp only [anchorHi]; rw [Int.cast_add, Int.cast_one]; exact bound _
    exact ⟨hfloor.trans (mul_le_mul_of_nonneg_left hb.1 (by positivity)),
      (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans hceil⟩
  have lo1 : anchorPrefix anchorLo 2 40 = 32420565167533164718798226879031860535166691055 := by
    dsimp -iota only [anchorPrefix, anchorLo, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have lo2 : anchorPrefix anchorLo 42 40 = 6748200231947932223743995827140852220570407591 := by
    dsimp -iota only [anchorPrefix, anchorLo, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have lo3 : anchorPrefix anchorLo 82 40 = 3992939920216855684429744397019585489098838978 := by
    dsimp -iota only [anchorPrefix, anchorLo, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have lo4 : anchorPrefix anchorLo 122 39 = 2783736549168722096620601293066811143283124355 := by
    dsimp -iota only [anchorPrefix, anchorLo, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have hi1 : anchorPrefix anchorHi 2 40 = 32420565167533164718798226879031860535166691095 := by
    dsimp -iota only [anchorPrefix, anchorHi, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have hi2 : anchorPrefix anchorHi 42 40 = 6748200231947932223743995827140852220570407631 := by
    dsimp -iota only [anchorPrefix, anchorHi, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have hi3 : anchorPrefix anchorHi 82 40 = 3992939920216855684429744397019585489098839018 := by
    dsimp -iota only [anchorPrefix, anchorHi, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have hi4 : anchorPrefix anchorHi 122 39 = 2783736549168722096620601293066811143283124394 := by
    dsimp -iota only [anchorPrefix, anchorHi, arctanPartial, anchorPairs, arctanTerm]; decide +kernel
  have hsplit (g : ℕ → ℝ) :
      ∑ k ∈ range 159, g (2 + k) =
        (∑ k ∈ range 40, g (2 + k)) + (∑ k ∈ range 40, g (42 + k)) +
        (∑ k ∈ range 40, g (82 + k)) + (∑ k ∈ range 39, g (122 + k)) := by
    have h1 : ∑ k ∈ range 159, g (2 + k) =
        (∑ k ∈ range 40, g (2 + k)) + (∑ k ∈ range 40, g (2 + (40 + k))) +
        (∑ k ∈ range 40, g (2 + (80 + k))) + (∑ k ∈ range 39, g (2 + (120 + k))) := by
      rw [show 159 = 120 + 39 by decide, sum_range_add,
          show 120 = 80 + 40 by decide, sum_range_add,
          show 80 = 40 + 40 by decide, sum_range_add]
    have e2 : ∑ k ∈ range 40, g (2 + (40 + k)) = ∑ k ∈ range 40, g (42 + k) :=
      sum_congr rfl fun k _ => by congr 1; omega
    have e3 : ∑ k ∈ range 40, g (2 + (80 + k)) = ∑ k ∈ range 40, g (82 + k) :=
      sum_congr rfl fun k _ => by congr 1; omega
    have e4 : ∑ k ∈ range 39, g (2 + (120 + k)) = ∑ k ∈ range 39, g (122 + k) :=
      sum_congr rfl fun k _ => by congr 1; omega
    linarith only [h1, e2, e3, e4]
  have hshift : angleSum 160 = Real.pi / 4 + ∑ k ∈ range 159, Real.arctan (1/((2+k:ℕ):ℝ)) := by
    have aux (m : ℕ) : angleSum m = ∑ k ∈ range m, Real.arctan (1/((k:ℝ)+1)) := by
      induction m with
      | zero => simp [angleSum]
      | succ m ih =>
        simp only [angleSum] at ih ⊢
        rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), sum_range_succ, ih, Nat.cast_succ]
    rw [aux 160, show 160 = 159 + 1 by decide, sum_range_succ']
    have hcongr : ∑ k ∈ range 159, Real.arctan (1/(((k+1:ℕ):ℝ)+1)) =
        ∑ k ∈ range 159, Real.arctan (1/((2+k:ℕ):ℝ)) := by
      apply sum_congr rfl; intro k _; congr 2; push_cast; ring
    rw [hcongr]; norm_num [Real.arctan_one]; ring
  let s : ℝ := ∑ k ∈ range 159, Real.arctan (1/((2+k:ℕ):ℝ))
  have hlo : (45945441868866674723592568396259109388119061979 : ℝ) ≤ (10:ℝ)^46 * s := by
    have hchunk (b m : ℕ) (v : ℤ) (hv : anchorPrefix anchorLo b m = v) (hb : 2 ≤ b) :
        (v : ℝ) ≤ ∑ k ∈ range m, (10:ℝ)^46 * Real.arctan (1/((b+k:ℕ):ℝ)) := by
      calc (v : ℝ) = ∑ k ∈ range m, ((anchorLo (b+k) : ℤ) : ℝ) := by
            exact_mod_cast hv.symm.trans (hpref anchorLo b m)
        _ ≤ _ := sum_le_sum fun k _ => (hterm (b+k) (by omega)).1
    have c1 := hchunk 2 40 _ lo1 (by decide)
    have c2 := hchunk 42 40 _ lo2 (by decide)
    have c3 := hchunk 82 40 _ lo3 (by decide)
    have c4 := hchunk 122 39 _ lo4 (by decide)
    have hs : (10:ℝ)^46 * s = ∑ k ∈ range 159, (10:ℝ)^46 * Real.arctan (1/((2+k:ℕ):ℝ)) := mul_sum ..
    rw [hs, hsplit (fun j => (10:ℝ)^46 * Real.arctan (1/(j:ℝ)))]
    linarith only [c1, c2, c3, c4]
  have hhi : (10:ℝ)^46 * s ≤ (45945441868866674723592568396259109388119062138 : ℝ) := by
    have hchunk (b m : ℕ) (v : ℤ) (hv : anchorPrefix anchorHi b m = v) (hb : 2 ≤ b) :
        ∑ k ∈ range m, (10:ℝ)^46 * Real.arctan (1/((b+k:ℕ):ℝ)) ≤ (v : ℝ) := by
      calc _ ≤ ∑ k ∈ range m, ((anchorHi (b+k) : ℤ) : ℝ) :=
            sum_le_sum fun k _ => (hterm (b+k) (by omega)).2
        _ = (v : ℝ) := by exact_mod_cast (hpref anchorHi b m).symm.trans hv
    have c1 := hchunk 2 40 _ hi1 (by decide)
    have c2 := hchunk 42 40 _ hi2 (by decide)
    have c3 := hchunk 82 40 _ hi3 (by decide)
    have c4 := hchunk 122 39 _ hi4 (by decide)
    have hs : (10:ℝ)^46 * s = ∑ k ∈ range 159, (10:ℝ)^46 * Real.arctan (1/((2+k:ℕ):ℝ)) := mul_sum ..
    rw [hs, hsplit (fun j => (10:ℝ)^46 * Real.arctan (1/(j:ℝ)))]
    linarith only [c1, c2, c3, c4]
  rw [hshift]
  change _ ≤ Real.pi / 4 + s ∧ Real.pi / 4 + s ≤ _
  constructor <;> linarith only [hlo, hhi]

-- 3. Tenth-order midpoint telescoping enclosure for ALL n >= 160

private lemma nonneg_on_seg {b : ℝ} (hb0 : 0 ≤ b) {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 b from ⟨le_rfl, hb0⟩) ⟨hx, hxb⟩ hx

private lemma inv_pow_23_le (t : ℝ) (ht : 0 < t) :
    (1/(t+1))^23 ≤ 1/(22 * t^22) - 1/(22 * (t+1)^22) := by
  have ht1 : 0 < t + 1 := by linarith
  have hdiff : 22 * t^21 ≤ (t+1)^22 - t^22 := by
    have hgeom : (t+1)^22 - t^22 = ∑ i ∈ range 22, (t+1)^i * t^(21-i) := by
      have h := geom_sum₂_mul (t+1) t 22
      have hsub : (t + 1) - t = 1 := by ring
      rw [hsub, mul_one] at h
      exact h.symm
    rw [hgeom]
    calc (22 : ℝ) * t^21 = ∑ _i ∈ range 22, t^21 := by simp
      _ ≤ ∑ i ∈ range 22, (t+1)^i * t^(21-i) := by
        apply sum_le_sum
        intro i hi
        have hi' : i ≤ 21 := by have := mem_range.mp hi; omega
        have hle : t^i ≤ (t+1)^i := pow_le_pow_left₀ ht.le (by linarith) i
        calc t^21 = t^i * t^(21-i) := by rw [← pow_add, show i + (21 - i) = 21 by omega]
          _ ≤ (t+1)^i * t^(21-i) := mul_le_mul_of_nonneg_right hle (pow_nonneg ht.le _)
  have h22 : 22 * t^22 ≤ (t+1) * ((t+1)^22 - t^22) := by
    have h1 : 22 * t^21 * t ≤ 22 * t^21 * (t+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 22 * t^21 * (t+1) ≤ ((t+1)^22 - t^22) * (t+1) :=
      mul_le_mul_of_nonneg_right hdiff ht1.le
    linarith only [h1, h2, show 22 * t^22 = 22 * t^21 * t by ring,
      show (t+1) * ((t+1)^22 - t^22) = ((t+1)^22 - t^22) * (t+1) by ring]
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h22, pow_pos ht 22, pow_pos ht1 22]

private lemma logSum50_spec {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    ((2 * ∑ i ∈ range 50, x^(2*i+1) / (2*(i:ℚ)+1) : ℚ) : ℝ) ≤ Real.log ((1+(x:ℝ))/(1-x)) ∧
    Real.log ((1+(x:ℝ))/(1-x)) ≤
      ((2 * ∑ i ∈ range 50, x^(2*i+1) / (2*(i:ℚ)+1) : ℚ) : ℝ) + 1 / 10^47 := by
  have h0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h3 : (x : ℝ) ≤ 1/3 := by simpa using (Rat.cast_le (K := ℝ)).mpr hx'
  have h1 : (x : ℝ) < 1 := by linarith
  have lo := Real.sum_range_le_log_div h0 h1 50
  have hi := Real.log_div_le_sum_range_add h0 h1 50
  have den : (8:ℝ)/9 ≤ 1 - (x:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : 0 ≤ 1/3 + (x:ℝ))]
  have rem : (x:ℝ)^(2*50+1) / (1-(x:ℝ)^2) ≤ (1/3:ℝ)^101 / (8/9) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ h0 h3 _) (by norm_num) den
  have small : 2 * ((1/3:ℝ)^101 / (8/9)) ≤ 1/10^47 := by norm_num
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma logSum10_spec {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1/250) :
    ((2 * ∑ i ∈ range 10, x^(2*i+1) / (2*(i:ℚ)+1) : ℚ) : ℝ) ≤ Real.log ((1+(x:ℝ))/(1-x)) ∧
    Real.log ((1+(x:ℝ))/(1-x)) ≤
      ((2 * ∑ i ∈ range 10, x^(2*i+1) / (2*(i:ℚ)+1) : ℚ) : ℝ) + 1 / 10^47 := by
  have h0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h3 : (x : ℝ) ≤ 1/250 := by simpa using (Rat.cast_le (K := ℝ)).mpr hx'
  have h1 : (x : ℝ) < 1 := by linarith
  have lo := Real.sum_range_le_log_div h0 h1 10
  have hi := Real.log_div_le_sum_range_add h0 h1 10
  have den : (1:ℝ)/2 ≤ 1 - (x:ℝ)^2 := by nlinarith
  have rem : (x:ℝ)^(2*10+1) / (1-(x:ℝ)^2) ≤ (1/250:ℝ)^21 / (1/2) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ h0 h3 _) (by norm_num) den
  have small : 2 * ((1/250:ℝ)^21 / (1/2)) ≤ 1/10^47 := by norm_num
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma log_160_bounds_46 :
    (50782939425700705552824119324876261381351366995 : ℝ) / 10^46 ≤ Real.log ((160 : ℝ) + 1/2) ∧
    Real.log ((160 : ℝ) + 1/2) ≤ (50782939425700705552824119324876261381351366997 : ℝ) / 10^46 := by
  let logSum50 (x : ℚ) : ℚ := 2 * ∑ i ∈ range 50, x^(2*i+1) / (2*(i:ℚ)+1)
  have htwo := logSum50_spec (by norm_num : (0:ℚ) ≤ 1/3) le_rfl
  rw [show (1+((1/3:ℚ):ℝ))/(1-((1/3:ℚ):ℝ)) = 2 by norm_num] at htwo
  have hrem := logSum50_spec (by norm_num : (0:ℚ) ≤ 65/577) (by norm_num : (65/577:ℚ) ≤ 1/3)
  rw [show (1+((65/577:ℚ):ℝ))/(1-((65/577:ℚ):ℝ)) = 321/256 by norm_num] at hrem
  have h160 : ((160 : ℝ) + 1/2) = 2^7 * (321/256 : ℝ) := by norm_num
  rw [h160, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlo : (50782939425700705552824119324876261381351366995 : ℚ) / 10^46 ≤
      7 * logSum50 (1/3) + logSum50 (65/577) := by
    dsimp only [logSum50]; decide +kernel
  have hhi : 7 * logSum50 (1/3) + logSum50 (65/577) + 8 / 10^47 ≤
      (50782939425700705552824119324876261381351366997 : ℚ) / 10^46 := by
    dsimp only [logSum50]; decide +kernel
  have hloR := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhiR := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hloR hhiR
  dsimp only [logSum50] at hloR hhiR
  constructor <;> linarith only [htwo.1, htwo.2, hrem.1, hrem.2, hloR, hhiR]

set_option maxHeartbeats 2000000 in
theorem phase_window_44 (n : ℕ) (hn : 160 ≤ n) :
    (30164032046753319788753165779689654065989976 : ℝ) / 10^44 ≤
      angleSum n - Real.log ((n : ℝ) + 1/2) ∧
    angleSum n - Real.log ((n : ℝ) + 1/2) ≤
      (30164032046753319788753165779689654065989979 : ℝ) / 10^44 + 1 / (4 * (n : ℝ)^2) := by
  let polyP (u : ℝ) : ℝ :=
    (5/24)*u^2 - (19/192)*u^4 + (755/8064)*u^6 - (2537/18432)*u^8 +
    (6585/22528)*u^10 - (895973/1032192)*u^12 + (7249855/2064384)*u^14 -
    (19741633/1048576)*u^16 + (81597358195/627572736)*u^18 -
    (16380537581029/14533263360)*u^20
  let polyP' (u : ℝ) : ℝ :=
    (5/12)*u - (19/48)*u^3 + (755/1344)*u^5 - (2537/2304)*u^7 +
    (32925/11264)*u^9 - (895973/86016)*u^11 + (7249855/147456)*u^13 -
    (19741633/65536)*u^15 + (81597358195/34865152)*u^17 -
    (16380537581029/726663168)*u^19
  let qPoly (y : ℝ) : ℝ :=
    -1405686652322487352688640 - 7451719143677353887006720*y^2 -
    13927390647390484935475200*y^4 - 11537963438991373044350976*y^6 -
    3952634028455139981754368*y^8 - 103885592335092104454144*y^10 +
    239619384586263264720896*y^12 + 51321256718958204059136*y^14 +
    3926951192859008218432*y^16 + 114338038773634966224*y^18 +
    1020782200228666380*y^20 + 1213607731208355*y^22
  have hderivP (u : ℝ) : HasDerivAt polyP (polyP' u) u := by
    dsimp only [polyP, polyP']
    have hd : ∀ (c : ℝ) (k : ℕ), HasDerivAt (fun z : ℝ => c * z^k) (c * ((k : ℝ) * u^(k - 1))) u :=
      fun c k => (hasDerivAt_pow k u).const_mul c
    convert (((((((((hd (5/24) 2).sub (hd (19/192) 4)).add (hd (755/8064) 6)).sub
      (hd (2537/18432) 8)).add (hd (6585/22528) 10)).sub (hd (895973/1032192) 12)).add
      (hd (7249855/2064384) 14)).sub (hd (19741633/1048576) 16)).add
      (hd (81597358195/627572736) 18)).sub (hd (16380537581029/14533263360) 20) using 1 <;>
      first | rfl | (norm_num; ring)
  have hderiv_id (y : ℝ) (h1 : 2 - y ≠ 0) (h2 : 2 + y ≠ 0) :
      polyP' (2*y/(2-y)) * (4/(2-y)^2) - polyP' (2*y/(2+y)) * (4/(2+y)^2) -
        (4/(4 - y^2) - 1/(1 + y^2)) =
      y^22 * qPoly y / (13167 * (4 - y^2)^22 * (1 + y^2)) := by
    have h3 : 4 - y^2 ≠ 0 := by
      have : 4 - y^2 = (2 - y) * (2 + y) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have h4 : 1 + y^2 ≠ 0 := by positivity
    dsimp only [polyP', qPoly]
    field_simp [h1, h2, h3, h4]
    ring
  have hlocal {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/100) :
      -(300000 : ℝ) * x^23 ≤ (polyP (2*x/(2-x)) - polyP (2*x/(2+x))) -
        (Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) ∧
      (polyP (2*x/(2-x)) - polyP (2*x/(2+x))) -
        (Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) ≤ 0 := by
    let e (y : ℝ) := (polyP (2*y/(2-y)) - polyP (2*y/(2+y))) -
      (Real.log (1+y/2) - Real.log (1-y/2) - Real.arctan y)
    let v (y : ℝ) := y^22 * qPoly y / (13167 * (4 - y^2)^22 * (1 + y^2))
    have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1/100)) : HasDerivAt e (v y) y := by
      obtain ⟨h0, h1⟩ := hy
      have hm2 : 2 - y ≠ 0 := by linarith
      have hp2 : 2 + y ≠ 0 := by linarith
      have hlogp : 1 + y/2 ≠ 0 := by linarith
      have hlogm : 1 - y/2 ≠ 0 := by linarith
      have hu1 : HasDerivAt (fun z : ℝ => 2*z/(2-z)) (4/(2-y)^2) y := by
        convert ((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_sub 2) hm2 using 1 <;>
          first | rfl | (dsimp only [id]; field_simp [hm2]; ring)
      have hu2 : HasDerivAt (fun z : ℝ => 2*z/(2+z)) (4/(2+y)^2) y := by
        convert ((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_add 2) hp2 using 1 <;>
          first | rfl | (dsimp only [id]; field_simp [hp2]; ring)
      have hP1 := (hderivP (2*y/(2-y))).comp y hu1
      have hP2 := (hderivP (2*y/(2+y))).comp y hu2
      have h1' : HasDerivAt (fun z : ℝ => 1+z/2) (1/2) y := ((hasDerivAt_id y).div_const 2).const_add 1
      have h2' : HasDerivAt (fun z : ℝ => 1-z/2) (-(1/2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
      have hlog := ((h1'.log hlogp).sub (h2'.log hlogm)).sub (Real.hasDerivAt_arctan y)
      convert (hP1.sub hP2).sub hlog using 1 <;> first | rfl | skip
      have hlogval : 1/2 / (1+y/2) - -(1/2) / (1-y/2) - 1/(1 + y^2) = 4/(4 - y^2) - 1/(1 + y^2) := by
        have h3 : 4 - y^2 ≠ 0 := by
          have : 4 - y^2 = (2 - y) * (2 + y) := by ring
          rw [this]; exact mul_ne_zero hm2 hp2
        have h4 : 1 + y^2 ≠ 0 := by positivity
        field_simp [hlogp, hlogm, h3, h4]; ring
      rw [hlogval]; exact (hderiv_id y hm2 hp2).symm
    have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1/100)) : -(6900000 : ℝ) * y^22 ≤ v y ∧ v y ≤ 0 := by
      obtain ⟨h0, h1⟩ := hy
      have hs : y^2 ≤ (1/100 : ℝ)^2 := by nlinarith
      have hpow : ∀ k : ℕ, 0 ≤ y^(2*k) ∧ y^(2*k) ≤ ((1/100 : ℝ)^2)^k := fun k => by
        rw [pow_mul]
        exact ⟨pow_nonneg (sq_nonneg y) k, pow_le_pow_left₀ (sq_nonneg y) hs k⟩
      have p1 := hpow 1; have p2 := hpow 2; have p3 := hpow 3; have p4 := hpow 4
      have p5 := hpow 5; have p6 := hpow 6; have p7 := hpow 7; have p8 := hpow 8
      have p9 := hpow 9; have p10 := hpow 10; have p11 := hpow 11
      norm_num at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      have hq_hi : qPoly y ≤ 0 := by
        dsimp only [qPoly]
        linarith only [p1.1, p2.1, p3.1, p4.1, p5.1, p6.2, p7.2, p8.2, p9.2, p10.2, p11.2]
      have hq_lo : -(141 : ℝ) * 10^22 ≤ qPoly y := by
        dsimp only [qPoly]
        linarith only [p1.2, p2.2, p3.2, p4.2, p5.2, p6.1, p7.1, p8.1, p9.1, p10.1, p11.1]
      have hD : (399/100 : ℝ) ≤ 4 - y^2 := by linarith only [hs]
      have hD22 : (399/100 : ℝ)^22 ≤ (4 - y^2)^22 := pow_le_pow_left₀ (by norm_num) hD 22
      have hden_lo : 13167 * (399/100 : ℝ)^22 ≤ 13167 * (4 - y^2)^22 * (1 + y^2) := by
        have hposD : 0 ≤ (4 - y^2)^22 := pow_nonneg (by linarith only [hD]) 22
        nlinarith only [hD22, mul_nonneg hposD (sq_nonneg y)]
      have hden_pos : 0 < 13167 * (4 - y^2)^22 * (1 + y^2) := by
        have : (0 : ℝ) < 13167 * (399/100 : ℝ)^22 := by positivity
        linarith only [this, hden_lo]
      dsimp only [v]
      constructor
      · rw [le_div_iff₀ hden_pos]
        have hconst : (141 : ℝ) * 10^22 ≤ 6900000 * (13167 * (399/100 : ℝ)^22) := by norm_num
        have hmul : (141 : ℝ) * 10^22 ≤ 6900000 * (13167 * (4 - y^2)^22 * (1 + y^2)) := by
          linarith only [hconst, hden_lo]
        have hy22 : 0 ≤ y^22 := pow_nonneg h0 22
        nlinarith only [hmul, hq_lo, hy22]
      · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 22) hq_hi) hden_pos.le
    have hz : e 0 = 0 := by dsimp only [e, polyP]; norm_num
    constructor
    · have hnn := nonneg_on_seg (by norm_num : (0 : ℝ) ≤ 1/100)
        (f := fun y => e y + 300000 * y^23) (g := fun y => v y + 6900000 * y^22)
        (by norm_num [hz])
        (fun y hy => by
          convert (hd y hy).add ((hasDerivAt_pow 23 y).const_mul (300000 : ℝ)) using 1 <;>
            first | rfl | ring)
        (fun y hy => by linarith only [(hb y hy).1]) hx hx1
      linarith only [hnn]
    · have hnn := nonneg_on_seg (by norm_num : (0 : ℝ) ≤ 1/100)
        (f := fun y => -e y) (g := fun y => -v y)
        (by norm_num [hz]) (fun y hy => (hd y hy).neg)
        (fun y hy => by linarith only [(hb y hy).2]) hx hx1
      linarith only [hnn]
  let a (k : ℕ) := angleSum k - Real.log ((k:ℝ)+1/2) - polyP (1/((k:ℝ)+1/2))
  have htele : a n ≤ a 160 ∧ a 160 - 300000 / (22 * ((160 : ℕ) : ℝ)^22) ≤ a n - 300000 / (22 * (n : ℝ)^22) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ m hm ih =>
      have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 100 ≤ m by omega)
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      let u : ℝ := (m : ℝ) + 1
      have hu : 0 < u := by dsimp [u]; linarith
      have h1 : 1/u ≤ 1/100 := by
        rw [div_le_div_iff₀ hu (by norm_num : (0:ℝ) < 100)]; dsimp [u]; linarith
      have hpos : 0 < (m : ℝ) + 1/2 := by linarith
      have hposu : 0 < u + 1/2 := by dsimp [u]; linarith
      have ha : 1 + (1/u)/2 = (u + 1/2)/u := by field_simp
      have hb' : 1 - (1/u)/2 = ((m : ℝ) + 1/2)/u := by dsimp [u]; field_simp; ring
      have hp1 : 2*(1/u)/(2 - 1/u) = 1/((m : ℝ) + 1/2) := by
        have hd : 2 - 1/u ≠ 0 := by linarith only [h1]
        rw [div_eq_div_iff hd hpos.ne']; dsimp [u]; field_simp [hu.ne']; ring
      have hp2 : 2*(1/u)/(2 + 1/u) = 1/(u + 1/2) := by
        have hd : 2 + 1/u ≠ 0 := by positivity
        rw [div_eq_div_iff hd hposu.ne']; field_simp [hu.ne']
      have hloc := hlocal (by positivity : 0 ≤ 1/u) h1
      rw [hp1, hp2, ha, hb', Real.log_div hposu.ne' hu.ne', Real.log_div hpos.ne' hu.ne'] at hloc
      have hlogeq : Real.log (u+1/2) - Real.log u - (Real.log ((m:ℝ)+1/2) - Real.log u) =
          Real.log (u+1/2) - Real.log ((m:ℝ)+1/2) := by ring
      rw [hlogeq] at hloc
      have hstep : angleSum (m+1) = angleSum m + Real.arctan (1/((m:ℝ)+1)) := by
        simp only [angleSum, sum_Icc_succ_top (by omega : 1 ≤ m+1), Nat.cast_succ]
      have hstep_a : a (m+1) - a m = (polyP (1/((m:ℝ)+1/2)) - polyP (1/(u+1/2))) -
          (Real.log (u+1/2) - Real.log ((m:ℝ)+1/2) - Real.arctan (1/u)) := by
        dsimp only [a, u]; rw [hstep, Nat.cast_succ]; ring
      have hdiff := inv_pow_23_le (m : ℝ) hm0
      have h300 : (300000 : ℝ) * (1/u)^23 ≤
          300000 / (22 * (m:ℝ)^22) - 300000 / (22 * u^22) := by
        have := mul_le_mul_of_nonneg_left hdiff (by norm_num : (0:ℝ) ≤ 300000)
        dsimp only [u]
        linarith only [this, show (300000:ℝ) * (1/(22*(m:ℝ)^22) - 1/(22*((m:ℝ)+1)^22)) =
          300000/(22*(m:ℝ)^22) - 300000/(22*((m:ℝ)+1)^22) by ring]
      have hle : a (m+1) ≤ a m := by linarith only [hstep_a, hloc.2]
      have hge : a m - 300000 / (22 * (m:ℝ)^22) ≤ a (m+1) - 300000 / (22 * ((m+1:ℕ):ℝ)^22) := by
        rw [Nat.cast_succ]; dsimp only [u] at hstep_a hloc h300
        linarith only [hstep_a, hloc.1, h300]
      exact ⟨hle.trans ih.1, ih.2.trans hge⟩
  obtain ⟨s_lo, s_hi⟩ := angleSum_160_bounds
  obtain ⟨pi_lo, pi_hi⟩ := pi_bounds_46
  obtain ⟨l_lo, l_hi⟩ := log_160_bounds_46
  have hP_loR : (8087246512028804974095161263981066162078 : ℝ) / 10^45 ≤ polyP (1 / ((160 : ℝ) + 1/2)) := by
    dsimp only [polyP]; norm_num
  have hP_hiR : polyP (1 / ((160 : ℝ) + 1/2)) ≤ (8087246512028804974095161263981066162079 : ℝ) / 10^45 := by
    dsimp only [polyP]; norm_num
  have htail_n : (0 : ℝ) ≤ 300000 / (22 * (n : ℝ)^22) := by positivity
  have htail_160 : (300000 : ℝ) / (22 * ((160 : ℕ) : ℝ)^22) ≤ 5 / 10^45 := by norm_num
  have ha_bounds :
      (30164032046753319788753165779689654065989976 : ℝ) / 10^44 ≤ a n ∧
      a n ≤ (30164032046753319788753165779689654065989979 : ℝ) / 10^44 := by
    dsimp only [a] at htele ⊢
    constructor <;> linarith only [htele.1, htele.2, s_lo, s_hi, pi_lo, pi_hi, l_lo, l_hi, hP_loR, hP_hiR, htail_n, htail_160]
  have hnR : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := 1 / ((n : ℝ) + 1/2)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1/100 := by
    dsimp [u]; rw [div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 100)]; linarith
  let t : ℝ := u^2
  have ht0 : 0 ≤ t := sq_nonneg u
  have ht1 : t ≤ (1/100 : ℝ)^2 := by dsimp [t]; nlinarith
  have hp : ∀ k : ℕ, 1 ≤ k → 0 ≤ t^k ∧ t^k ≤ ((1/100 : ℝ)^2)^k := fun k _ =>
    ⟨pow_nonneg ht0 k, pow_le_pow_left₀ ht0 ht1 k⟩
  have h1 := hp 1 (by decide); have h2 := hp 2 (by decide); have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide); have h5 := hp 5 (by decide); have h6 := hp 6 (by decide)
  have h7 := hp 7 (by decide); have h8 := hp 8 (by decide); have h9 := hp 9 (by decide)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hPu : polyP u = t * ((5/24) - (19/192)*t + (755/8064)*t^2 - (2537/18432)*t^3 +
      (6585/22528)*t^4 - (895973/1032192)*t^5 + (7249855/2064384)*t^6 -
      (19741633/1048576)*t^7 + (81597358195/627572736)*t^8 -
      (16380537581029/14533263360)*t^9) := by dsimp only [polyP, t]; ring
  have hP0 : 0 ≤ polyP u := by
    rw [hPu]
    exact mul_nonneg ht0 (by linarith only [h1.1, h1.2, h2.1, h3.2, h4.1, h5.2, h6.1, h7.2, h8.1, h9.2])
  have hP1 : polyP u ≤ (1/4) * u^2 := by
    rw [hPu]
    have hcoeff : (5/24 : ℝ) - (19/192)*t + (755/8064)*t^2 - (2537/18432)*t^3 +
        (6585/22528)*t^4 - (895973/1032192)*t^5 + (7249855/2064384)*t^6 -
        (19741633/1048576)*t^7 + (81597358195/627572736)*t^8 -
        (16380537581029/14533263360)*t^9 ≤ 1/4 := by
      linarith only [h1.1, h2.2, h3.1, h4.2, h5.1, h6.2, h7.1, h8.2, h9.1]
    nlinarith only [ht0, hcoeff]
  have hsq : (1/4 : ℝ) * u^2 ≤ 1 / (4 * (n : ℝ)^2) := by
    dsimp only [u]
    rw [one_div_pow, one_div_mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [hnR]
  dsimp only [a] at ha_bounds
  dsimp only [u] at hP0 hP1 hsq
  constructor <;> linarith only [ha_bounds.1, ha_bounds.2, hP0, hP1, hsq]

-- 4. Parity-aware grid lemma

private lemma scaled_coordinates (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Real.cos (∑ k ∈ Icc 1 n, Real.arctan k) = c * (A n : ℝ) ∧
      Real.sin (∑ k ∈ Icc 1 n, Real.arctan k) = c * (B n : ℝ) := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, by norm_num [A, gaussProd], by norm_num [B, gaussProd]⟩
  | succ n ih =>
    obtain ⟨c, hc, hcos, hsin⟩ := ih
    let t : ℝ := (n + 1 : ℕ)
    have ht := Real.cos_arctan_pos t
    have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      apply (div_eq_iff ht.ne').mp
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hp : gaussProd (n + 1) = gaussProd n * (⟨1, (n + 1 : ℕ)⟩ : GaussianInt) := by
      unfold gaussProd; rw [prod_Icc_succ_top (by omega)]
    have ha : (A (n + 1) : ℝ) = A n - t * B n := by simp [A, B, hp, t, sub_eq_add_neg]; ring
    have hb : (B (n + 1) : ℝ) = t * A n + B n := by simp [A, B, hp, t]; ring
    refine ⟨c * Real.cos (Real.arctan t), mul_pos hc ht, ?_, ?_⟩
    · rw [sum_Icc_succ_top (by omega), Real.cos_add, hcos, hsin, ha]
      change _ - _ * Real.sin (Real.arctan t) = _; rw [hs]; ring
    · rw [sum_Icc_succ_top (by omega), Real.sin_add, hcos, hsin, hb]
      change _ + _ * Real.sin (Real.arctan t) = _; rw [hs]; ring

private lemma arctan_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ {u : ℝ}, 0 ≤ u → Real.arctan u ≤ u := fun {u} hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using up (neg_nonneg.mpr h.le)

private lemma complementary_angles (n : ℕ) :
    (∑ j ∈ Icc 1 n, Real.arctan j) + angleSum n = (n:ℝ)*(Real.pi/2) := by
  unfold angleSum
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j ∈ Icc 1 n, Real.pi/2 := by
      apply sum_congr rfl
      intro j hj
      have hp : 0 < (j:ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [one_div, Real.arctan_inv_of_pos hp]; ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

theorem close_to_grid_parity {n : ℕ} {m : ℤ} (hm : B n = A n * m) (hm0 : m ≠ 0) :
    ∃ j : ℤ, Odd ((n : ℤ) - j) ∧ |angleSum n - (j : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
  let θ := ∑ k ∈ Icc 1 n, Real.arctan k
  let ε := Real.arctan (1 / (m : ℝ))
  obtain ⟨c, _, hcos, hsin⟩ := scaled_coordinates n
  have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hzero : Real.cos (θ + ε) = 0 := by
    rw [Real.cos_add, hε]
    dsimp only [θ]
    rw [hcos, hsin, hm, Int.cast_mul]
    field_simp; ring
  obtain ⟨r, hr⟩ := Real.cos_eq_zero_iff.mp hzero
  let j : ℤ := (n : ℤ) - (2 * r + 1)
  have hs := complementary_angles n
  change θ + angleSum n = _ at hs
  have he : angleSum n - (j : ℝ) * (Real.pi / 2) = ε := by
    dsimp only [j]; push_cast; linarith only [hs, hr]
  refine ⟨j, ⟨r, by dsimp only [j]; ring⟩, ?_⟩
  rw [he]
  simpa only [ε, abs_div, abs_one] using arctan_abs (1 / (m : ℝ))

-- 5. Reusable Lucas primality, CRT, alignment, and crossing exclusion helpers

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v*v*a else v*v)%p) 1 : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

theorem from_witness (p k a : ℕ) (factors : List ℕ) (hs : p - 1 = k^2) (hf : factors.prod = k)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
      v (p-1) = 1 ∧ factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
  change v (p-1) = 1 ∧ factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p)^n := pow_bits p a n
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hq.dvd_of_dvd_pow (hs ▸ hd))
    have hv := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rwa [hpow] at hv

theorem crt_two_primes {p1 p2 a1 a2 : ℕ} {m R L : ℤ}
    (hcop : IsCoprime (p1 : ℤ) (p2 : ℤ))
    (hm1 : (m : ZMod p1) = (a1 : ZMod p1)) (hm2 : (m : ZMod p2) = (a2 : ZMod p2))
    (hr1 : (R : ZMod p1) = (a1 : ZMod p1)) (hr2 : (R : ZMod p2) = (a2 : ZMod p2))
    (hL1 : L ≤ R) (hL2 : L ≤ (p1 : ℤ) * (p2 : ℤ) - R) : L ≤ |m| := by
  have d1 : (p1 : ℤ) ∣ m - R :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub R m p1).mp (hr1.trans hm1.symm)
  have d2 : (p2 : ℤ) ∣ m - R :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub R m p2).mp (hr2.trans hm2.symm)
  obtain ⟨q, hq⟩ := hcop.mul_dvd d1 d2
  have hp12 : (0 : ℤ) ≤ (p1 : ℤ) * (p2 : ℤ) := by positivity
  rcases le_or_gt 0 q with h | h
  · have hmul : 0 ≤ (p1 : ℤ) * (p2 : ℤ) * q := mul_nonneg hp12 h
    have : L ≤ m := by linarith only [hq, hL1, hmul]
    exact this.trans (le_abs_self m)
  · have hq1 : q ≤ -1 := by omega
    have hmul : (p1 : ℤ) * (p2 : ℤ) * q ≤ -((p1 : ℤ) * (p2 : ℤ)) := by nlinarith only [hp12, hq1]
    have : L ≤ -m := by linarith only [hq, hL2, hmul]
    exact this.trans (neg_le_abs m)

theorem align_grid_even {n : ℕ} {m k : ℤ} (hn : 160 ≤ n) (hm : B n = A n * m)
    (hmbig : 4 ≤ |m|)
    (hxl : -(1/|(m:ℝ)|) - 0.30164032046780 ≤ Real.log ((n:ℝ)+1/2) - (k:ℝ)*Real.pi)
    (hxu : Real.log ((n:ℝ)+1/2) - (k:ℝ)*Real.pi ≤ 1/|(m:ℝ)| - 0.30164032046750) :
    Odd n ∧ |angleSum n - (k : ℝ) * Real.pi| ≤ 1 / |(m : ℝ)| := by
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hmbig
  obtain ⟨j, hodd, hj⟩ := close_to_grid_parity hm hm0
  obtain ⟨hpl, hpu⟩ := phase_window_44 n hn
  have hmr : (4 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmbig
  have hinv : 1 / |(m : ℝ)| ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hmr
  have hn160 : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hquad : 1 / (4 * (n : ℝ)^2) ≤ 1/10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 10000)]
    nlinarith only [hn160]
  obtain ⟨hjl, hju⟩ := abs_le.mp hj
  have hpi := pi_bounds_46
  have hdiff_lo : -(1 : ℝ) < ((j - 2*k : ℤ) : ℝ) * (Real.pi / 2) := by
    push_cast; linarith only [hjl, hju, hpl, hpu, hxl, hxu, hinv, hquad]
  have hdiff_hi : ((j - 2*k : ℤ) : ℝ) * (Real.pi / 2) < 1 := by
    push_cast; linarith only [hjl, hju, hpl, hpu, hxl, hxu, hinv, hquad]
  have hjk : j = 2 * k := by
    by_contra hne
    rcases le_or_gt (1 : ℤ) (j - 2 * k) with hp | hm'
    · have hpR : (1 : ℝ) ≤ ((j - 2*k : ℤ) : ℝ) := by exact_mod_cast hp
      nlinarith only [hpR, hdiff_hi, hpi.1]
    · have hmR : ((j - 2*k : ℤ) : ℝ) ≤ -1 := by
        have : j - 2 * k ≤ -1 := by omega
        exact_mod_cast this
      nlinarith only [hmR, hdiff_lo, hpi.1]
  rw [hjk] at hodd hj
  have hodd_n : Odd n := by
    obtain ⟨r, hr⟩ := hodd
    have : n % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this
  refine ⟨hodd_n, ?_⟩
  have heq : ((2 * k : ℤ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by push_cast; ring
  rwa [heq] at hj

theorem log_b256_certified (n a : ℕ)
    (hc :
      let b : ℕ := (256 * n) / 2^n.log2
      let xb : ℚ := ((b : ℚ) - 256) / ((b : ℚ) + 256)
      let u : ℚ := (256 * ((n : ℚ) + 1/2)) / ((b : ℚ) * (2 : ℚ)^n.log2)
      let xu : ℚ := (u - 1) / (u + 1)
      let ls50 (x : ℚ) : ℚ := 2 * ∑ i ∈ range 50, x^(2*i+1) / (2*(i:ℚ)+1)
      let ls10 (x : ℚ) : ℚ := 2 * ∑ i ∈ range 10, x^(2*i+1) / (2*(i:ℚ)+1)
      let approx : ℚ := (n.log2 : ℚ) * ls50 (1/3) + ls50 xb + ls10 xu
      decide (0 < b ∧ 0 ≤ xb ∧ xb ≤ 1/3 ∧ 0 ≤ xu ∧ xu ≤ 1/250 ∧
        (a : ℚ)/10^43 ≤ approx ∧
        approx + ((n.log2 : ℚ) + 2)/10^47 ≤ ((a : ℚ) + 1)/10^43) = true) :
    (a : ℝ) / 10^43 ≤ Real.log ((n : ℝ) + 1/2) ∧
    Real.log ((n : ℝ) + 1/2) ≤ ((a : ℝ) + 1) / 10^43 := by
  let b : ℕ := (256 * n) / 2^n.log2
  let xb : ℚ := ((b : ℚ) - 256) / ((b : ℚ) + 256)
  let u : ℚ := (256 * ((n : ℚ) + 1/2)) / ((b : ℚ) * (2 : ℚ)^n.log2)
  let xu : ℚ := (u - 1) / (u + 1)
  let ls50 (x : ℚ) : ℚ := 2 * ∑ i ∈ range 50, x^(2*i+1) / (2*(i:ℚ)+1)
  let ls10 (x : ℚ) : ℚ := 2 * ∑ i ∈ range 10, x^(2*i+1) / (2*(i:ℚ)+1)
  let approx : ℚ := (n.log2 : ℚ) * ls50 (1/3) + ls50 xb + ls10 xu
  rcases of_decide_eq_true hc with ⟨hbpos, hb0, hb3, hu0, hu250, hlo, hhi⟩
  have htwo := logSum50_spec (by norm_num : (0:ℚ) ≤ 1/3) le_rfl
  rw [show (1+((1/3:ℚ):ℝ))/(1-((1/3:ℚ):ℝ)) = 2 by norm_num] at htwo
  have hb := logSum50_spec hb0 hb3
  have hu := logSum10_spec hu0 hu250
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hbpos
  have hbratio : (1 + xb) / (1 - xb) = (b : ℚ) / 256 := by
    dsimp only [xb]; field_simp [show (b : ℚ) + 256 ≠ 0 by linarith]; ring
  have hbratioR : (1 + (xb : ℝ)) / (1 - (xb : ℝ)) = (b : ℝ) / 256 := by
    have h := congrArg (Rat.cast (K := ℝ)) hbratio
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using h
  rw [hbratioR] at hb
  have huQ : 0 < u := by dsimp only [u]; positivity
  have huratio : (1 + xu) / (1 - xu) = u := by
    dsimp only [xu]; field_simp [show u + 1 ≠ 0 by linarith]; ring
  have huratioR : (1 + (xu : ℝ)) / (1 - (xu : ℝ)) = (u : ℝ) := by
    have h := congrArg (Rat.cast (K := ℝ)) huratio
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one] using h
  rw [huratioR] at hu
  have hprod : ((n : ℝ) + 1/2) = 2^n.log2 * ((b : ℝ) / 256) * (u : ℝ) := by
    dsimp only [u]; push_cast
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
    field_simp [hbR]
  have hbdivpos : (0 : ℝ) < (b : ℝ) / 256 := by
    have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
    positivity
  have huRpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast huQ
  rw [hprod, Real.log_mul (by positivity) huRpos.ne', Real.log_mul (by positivity) hbdivpos.ne',
      Real.log_pow]
  have hk : (0 : ℝ) ≤ n.log2 := Nat.cast_nonneg _
  have hlow : (a : ℝ) / 10^43 ≤ (n.log2 : ℝ) * ((ls50 (1/3) : ℚ) : ℝ) + ((ls50 xb : ℚ) : ℝ) + ((ls10 xu : ℚ) : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hlo
    change (((a : ℚ) / 10^43 : ℚ) : ℝ) ≤ (((n.log2 : ℚ) * ls50 (1/3) + ls50 xb + ls10 xu : ℚ) : ℝ) at h1
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
        Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at h1
    exact h1
  have hhigh : (n.log2 : ℝ) * ((ls50 (1/3) : ℚ) : ℝ) + ((ls50 xb : ℚ) : ℝ) + ((ls10 xu : ℚ) : ℝ) +
      ((n.log2 : ℝ) + 2) / 10^47 ≤ ((a : ℝ) + 1) / 10^43 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hhi
    change ((((n.log2 : ℚ) * ls50 (1/3) + ls50 xb + ls10 xu) + ((n.log2 : ℚ) + 2) / 10^47 : ℚ) : ℝ) ≤
      ((((a : ℚ) + 1) / 10^43 : ℚ) : ℝ) at h1
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_ofNat,
        Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at h1
    exact h1
  change ((ls50 (1/3) : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((ls50 (1/3) : ℚ) : ℝ) + _ at htwo
  change ((ls50 xb : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((ls50 xb : ℚ) : ℝ) + _ at hb
  change ((ls10 xu : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((ls10 xu : ℚ) : ℝ) + _ at hu
  constructor
  · linarith only [hlow, mul_le_mul_of_nonneg_left htwo.1 hk, hb.1, hu.1]
  · linarith only [hhigh, mul_le_mul_of_nonneg_left htwo.2 hk, hb.2, hu.2]

theorem exclude_crossing {k : ℤ} {n_left a_left a_right n_lo n : ℕ} {eps : ℚ}
    (hk0 : 0 ≤ k) (hn160 : 160 ≤ n) (hnlo : n_lo ≤ n) (hlo_pos : 0 < n_lo)
    (hlogL : Real.log ((n_left : ℝ) + 1/2) ≤ ((a_left : ℝ) + 1) / 10^43)
    (hlogR : (a_right : ℝ) / 10^43 ≤ Real.log (((n_left + 1 : ℕ) : ℝ) + 1/2))
    (hgapL : ((a_left : ℚ) + 1)/10^43 + 30164032046753319788753165779689654065989979/10^44 +
      1/(4 * (n_lo : ℚ)^2) + eps <
      (k : ℚ) * (31415926535897932384626433832795028841971693993/10^46))
    (hgapR : (k : ℚ) * (31415926535897932384626433832795028841971693994/10^46) + eps <
      (a_right : ℚ)/10^43 + 30164032046753319788753165779689654065989976/10^44)
    (hclose : |angleSum n - (k : ℝ) * Real.pi| ≤ (eps : ℝ)) : False := by
  obtain ⟨hpl, hpu⟩ := phase_window_44 n hn160
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_46
  obtain ⟨hcl, hcu⟩ := abs_le.mp hclose
  have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hpiL := mul_le_mul_of_nonneg_left hpi_lo hkR
  have hpiU := mul_le_mul_of_nonneg_left hpi_hi hkR
  have hqL := (Rat.cast_lt (K := ℝ)).mpr hgapL
  have hqR := (Rat.cast_lt (K := ℝ)).mpr hgapR
  push_cast at hqL hqR
  by_cases hle : n ≤ n_left
  · have hnr : (n : ℝ) ≤ (n_left : ℝ) := by exact_mod_cast hle
    have hmono : Real.log ((n : ℝ) + 1/2) ≤ Real.log ((n_left : ℝ) + 1/2) :=
      Real.log_le_log (by positivity) (by linarith only [hnr])
    have hquad : 1 / (4 * (n : ℝ)^2) ≤ 1 / (4 * (n_lo : ℝ)^2) := by
      have h1 : (0 : ℝ) < (n_lo : ℝ) := by exact_mod_cast hlo_pos
      have h2 : (n_lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith only [h1, h2]
    linarith only [hpu, hlogL, hmono, hquad, hcl, hpiL, hqL]
  · have hge : n_left + 1 ≤ n := by omega
    have hnr : ((n_left + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have hmono : Real.log (((n_left + 1 : ℕ) : ℝ) + 1/2) ≤ Real.log ((n : ℝ) + 1/2) :=
      Real.log_le_log (by positivity) (by linarith only [hnr])
    linarith only [hpl, hlogR, hmono, hcu, hpiU, hqR]

-- 6. Discharge Range 1: 900000000000 < n < 2^64 (k = 9..14)

private lemma prime_r1_1 : Nat.Prime 809999999550000000062501 := by
  apply from_witness 809999999550000000062501 899999999750 2 [2, 5, 5, 5, 29, 2069, 59999]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

private lemma prime_r1_2 : Nat.Prime 809999999226000000184901 := by
  apply from_witness 809999999226000000184901 899999999570 3 [2, 5, 7, 7, 19, 109, 163, 5441]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

private lemma slope_large_r1 {n : ℕ} {m : ℤ} (hlo : 900000000000 < n) (hhi : n < 2^64)
    (hsigned : ∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n+a < p → p ∣ 1+a^2 → (m : ZMod p) = (a : ZMod p)) :
    (10 : ℤ)^45 ≤ |m| := by
  have hm1 : (m : ZMod 809999999550000000062501) = (899999999750 : ZMod 809999999550000000062501) :=
    hsigned 899999999750 809999999550000000062501 (by decide) (by omega) prime_r1_1 (by omega) (by decide)
  have hm2 : (m : ZMod 809999999226000000184901) = (899999999570 : ZMod 809999999226000000184901) :=
    hsigned 899999999570 809999999226000000184901 (by decide) (by omega) prime_r1_2 (by omega) (by decide)
  exact crt_two_primes
    (R := 167406332298567323248259897934578664662663530657)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    hm1 hm2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem discharge_range1 {n : ℕ} (hlo : 900000000000 < n) (hhi : n < 2^64)
    {m k : ℤ}
    (hsigned : ∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n+a < p → p ∣ 1+a^2 → (m : ZMod p) = (a : ZMod p))
    (hxl : -(1/|(m:ℝ)|) - 0.30164032046780 ≤ Real.log ((n:ℝ)+1/2) - (k:ℝ)*Real.pi)
    (hxu : Real.log ((n:ℝ)+1/2) - (k:ℝ)*Real.pi ≤ 1/|(m:ℝ)| - 0.30164032046750)
    (hm : B n = A n * m) : False := by
  have hmbig : (10 : ℤ)^45 ≤ |m| := slope_large_r1 hlo hhi hsigned
  have hm4 : 4 ≤ |m| := (by decide : (4 : ℤ) ≤ 10^45).trans hmbig
  have ⟨_, hclose⟩ := align_grid_even (by omega) hm hm4 hxl hxu
  have hmr : (10 : ℝ)^45 ≤ |(m : ℝ)| := by exact_mod_cast hmbig
  have hinv : 1 / |(m : ℝ)| ≤ (1 : ℝ) / 10^45 := one_div_le_one_div_of_le (by positivity) hmr
  have hclose' : |angleSum n - (k : ℝ) * Real.pi| ≤ ((1 / 10^45 : ℚ) : ℝ) := by
    push_cast; exact hclose.trans hinv
  have hlog_lo : Real.log ((2 : ℝ)^39) ≤ Real.log ((n : ℝ) + 1/2) := by
    apply Real.log_le_log (by positivity)
    have : (2^39 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2^39 ≤ n by omega)
    linarith
  have hlog_hi : Real.log ((n : ℝ) + 1/2) ≤ Real.log ((2 : ℝ)^65) := by
    apply Real.log_le_log (by positivity)
    have : (n : ℝ) ≤ (2^64 : ℝ) := by exact_mod_cast hhi.le
    linarith
  rw [Real.log_pow] at hlog_lo hlog_hi
  have hk_lo : 9 ≤ k := by
    by_contra hlt
    have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
    have hpi_hi := Real.pi_lt_d4
    have hln2_lo := Real.log_two_gt_d9
    have hkpi : (k : ℝ) * Real.pi ≤ 8 * 3.1416 := by nlinarith only [hk8, hpi_hi, Real.pi_pos]
    linarith only [hlog_lo, hxu, hinv, hkpi, hln2_lo]
  have hk_hi : k ≤ 14 := by
    by_contra hgt
    have hk15 : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 15 ≤ k by omega)
    have hpi_lo := Real.pi_gt_d4
    have hln2_hi := Real.log_two_lt_d9
    have hkpi : 15 * 3.1415 ≤ (k : ℝ) * Real.pi := by nlinarith only [hk15, hpi_lo]
    linarith only [hlog_hi, hxl, hinv, hkpi, hln2_hi]
  have hcases : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_crossing (by decide) (by omega) (by omega : 900000000000 ≤ n) (by decide)
      (log_b256_certified 1407299255385 279726935618402165071846141498147923342977521 (by decide +kernel)).2
      (log_b256_certified 1407299255386 279726935618409270881048930536537433064989291 (by decide +kernel)).1
      (by norm_num) (by norm_num) hclose'
  · exact exclude_crossing (by decide) (by omega) (by omega : 900000000000 ≤ n) (by decide)
      (log_b256_certified 32565879511227 311142862154303938635966022618022333984750441 (by decide +kernel)).2
      (log_b256_certified 32565879511228 311142862154304245705824109890611836629792343 (by decide +kernel)).1
      (by norm_num) (by norm_num) hclose'
  · exact exclude_crossing (by decide) (by omega) (by omega : 900000000000 ≤ n) (by decide)
      (log_b256_certified 753597008085443 342558788690201923421633996589362853668591078 (by decide +kernel)).2
      (log_b256_certified 753597008085444 342558788690201936691325745241030082989924776 (by decide +kernel)).1
      (by norm_num) (by norm_num) hclose'
  · exact exclude_crossing (by decide) (by omega) (by omega : 900000000000 ≤ n) (by decide)
      (log_b256_certified 17438756733087322 373974715226099856311965374691497415537884868 (by decide +kernel)).2
      (log_b256_certified 17438756733087323 373974715226099856885400749303183955129157903 (by decide +kernel)).1
      (by norm_num) (by norm_num) hclose'
  · exact exclude_crossing (by decide) (by omega) (by omega : 900000000000 ≤ n) (by decide)
      (log_b256_certified 403544909458183689 405390641761997789006126076434655077138691588 (by decide +kernel)).2
      (log_b256_certified 403544909458183690 405390641761997789030906465842680119876609439 (by decide +kernel)).1
      (by norm_num) (by norm_num) hclose'
  · exact exclude_crossing (by decide) (by omega) (by omega : 900000000000 ≤ n) (by decide)
      (log_b256_certified 9338308713294568469 436806568297895721405127984095728605064454689 (by decide +kernel)).2
      (log_b256_certified 9338308713294568470 436806568297895721406198841818151446867448552 (by decide +kernel)).1
      (by norm_num) (by norm_num) hclose'

end ArctanDeepPhase

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1

open Arxiv.«2607.05739»

/-- Exclude even half-periods between 2^65 and 2^128. -/
def H1 : Prop :=
  ∀ n : ℕ, 2^65 < n → n ≤ 2^128 →
    ∀ (m k : ℤ),
      (∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n+a < p → p ∣ 1+a^2 →
        (m : ZMod p) = (a : ZMod p)) →
      let x := Real.log ((n:ℝ)+1/2) - (k:ℝ)*Real.pi
      (-(1/|(m:ℝ)|) - 0.30164032046780 ≤ x) →
      x ≤ 1/|(m:ℝ)| - 0.30164032046750 →
      B n ≠ A n*m

/-- Exponential slope lower bound for indices above 2^128. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^128 < n → ∀ m : ℤ, B n = A n * m → 2^(n/8) ≤ m.natAbs

/-- Deep tail beyond 2^128 with odd index, exponential slope, and 44-digit phase enclosure. -/
def H3 : Prop :=
  ∀ n : ℕ, 2^128 < n → Odd n →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬(p:ℤ) ∣ A (n%p)) →
    let S : ℤ := 2^96 * ((n:ℤ)+1)^6
    let w : ℕ → ℤ × ℤ := Nat.rec (S,0) (fun j z =>
      (z.1 / ((j+1 : ℕ) : ℤ) - z.2, z.1 + z.2 / ((j+1 : ℕ) : ℤ)))
    ∀ (m k : ℤ), 29 ≤ k →
      2^(n/8) ≤ m.natAbs → |m| ≤ 2*(n.factorial:ℤ) →
      |(w n).2-m*(w n).1| ≤ 4*(n:ℤ)*(1+|m|) →
      (∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n+a < p → p ∣ 1+a^2 →
        (m : ZMod p) = (a : ZMod p)) →
      let x := Real.log ((n:ℝ)+1/2) - (k:ℝ)*Real.pi
      (-(1/|(m:ℝ)|) - (30164032046753319788753165779689654065989979:ℝ)/10^44 - 1/(4*(n:ℝ)^2) ≤ x) →
      x ≤ 1/|(m:ℝ)| - (30164032046753319788753165779689654065989976:ℝ)/10^44 →
      B n ≠ A n*m

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1.H1 := by
  intro mid expBound deep n hlo hsplit inert S w m k mb win signed x hxl hxu hm
  dsimp only [x] at hxl hxu
  rcases hsplit with hlt64 | hgt65
  · exact ArctanDeepPhase.discharge_range1 hlo hlt64 signed hxl hxu hm
  · by_cases hle128 : n ≤ 2^128
    · exact mid n hgt65 hle128 m k signed hxl hxu hm
    · have hgt128 : 2^128 < n := by omega
      have hexp : 2^(n/8) ≤ m.natAbs := expBound n hgt128 m hm
      have hmbig : 4 ≤ |m| := by
        have h1 : 4 ≤ 2^(n/8) := by
          change 2^2 ≤ 2^(n/8)
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : (4 : ℤ) ≤ (m.natAbs : ℤ) := by exact_mod_cast (h1.trans hexp)
        rwa [Int.natCast_natAbs] at h2
      have ⟨hodd, hclose⟩ := ArctanDeepPhase.align_grid_even (by omega) hm hmbig hxl hxu
      obtain ⟨hpl, hpu⟩ := ArctanDeepPhase.phase_window_44 n (by omega)
      obtain ⟨hcl, hcu⟩ := abs_le.mp hclose
      have hk29 : 29 ≤ k := by
        by_contra hlt
        have hk28 : (k : ℝ) ≤ 28 := by exact_mod_cast (show k ≤ 28 by omega)
        have hlog128 : Real.log ((2 : ℝ)^128) ≤ Real.log ((n : ℝ) + 1/2) := by
          apply Real.log_le_log (by positivity)
          have : (2^128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt128.le
          linarith
        rw [Real.log_pow] at hlog128
        have hmr : (4 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmbig
        have hinv : 1 / |(m : ℝ)| ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hmr
        have hpi_hi := Real.pi_lt_d4
        have hln2_lo := Real.log_two_gt_d9
        have hkpi : (k : ℝ) * Real.pi ≤ 28 * 3.1416 := by nlinarith only [hk28, hpi_hi, Real.pi_pos]
        linarith only [hlog128, hxu, hinv, hkpi, hln2_lo]
      exact deep n hgt128 hodd inert m k hk29 hexp mb win signed
        (by linarith only [hcl, hpu]) (by linarith only [hcu, hpl]) hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1
