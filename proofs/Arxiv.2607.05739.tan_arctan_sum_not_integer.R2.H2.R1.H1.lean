import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Certified exclusion of all half-periods 29 <= k <= 56 (2^64 <= n < 2^128).

This proves OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1.H1,
extending the verified non-integrality range of tan(arctan 1 + ... + arctan n)
across all unsigned 128-bit integers (2^64 <= n < 2^128).

Method:
1. Machin formula pi/4 = 4*arctan(1/5) - arctan(1/239) gives a 46-digit enclosure of pi.
2. Order-9 rational telescoping accelerates the phaseDefect tail from M = 250 with error < 14*10^-46.
3. Alternating series bounds on sum_{k=2}^{250} arctan(1/k) and 50-term log series give a 46-digit
   enclosure of the phase constant c.
4. For each k in [29, 56], an explicit integer pair (l_k, l_k + 1) straddles k*pi/2 - c on the
   logarithmic scale; monotonicity of log(x + 1/2) + 1/(4*x^2) rules out every n >= 2^64.
-/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H1

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

private def scale : ℕ := 10 ^ 46

-- Section 1: Alternating arctangent series bounds and Machin formula for pi

private def atanTerm (k j : ℕ) : ℚ :=
  (-1) ^ j * (1 / (k : ℚ)) ^ (2 * j + 1) / (2 * j + 1 : ℕ)

private def atanPartial (k : ℕ) : ℕ → ℚ :=
  Nat.rec 0 (fun j v => v + atanTerm k j)

private def atanLo (k pairs : ℕ) : ℤ :=
  ⌊(scale : ℚ) * atanPartial k (2 * pairs)⌋

private def atanHi (k pairs : ℕ) : ℤ :=
  ⌊(scale : ℚ) * atanPartial k (2 * pairs + 1)⌋ + 1

private lemma atanPartial_real (k j : ℕ) :
    Rat.cast (K := ℝ) (atanPartial k j) =
      ∑ i ∈ range j, (-1) ^ i * ((1 / (k : ℝ)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
  induction j with
  | zero => simp [atanPartial]
  | succ j ih =>
    change ((atanPartial k j + atanTerm k j : ℚ) : ℝ) = _
    rw [Rat.cast_add, ih, sum_range_succ]
    congr 1
    simp [atanTerm, mul_div_assoc]

private lemma atan_bounds (k pairs : ℕ) (hk : 2 ≤ k) :
    (atanLo k pairs : ℝ) ≤ (scale : ℝ) * Real.arctan (1 / (k : ℝ)) ∧
    (scale : ℝ) * Real.arctan (1 / (k : ℝ)) ≤ (atanHi k pairs : ℝ) := by
  let x : ℝ := 1 / k
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk'
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  have ha : Antitone f := by
    intro i j hij
    dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  have lo := ha.alternating_series_le_tendsto hconv pairs
  have hi := ha.tendsto_le_alternating_series hconv pairs
  change ∑ i ∈ range (2 * pairs), (-1) ^ i * ((1 / (k : ℝ)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ _ at lo
  change _ ≤ ∑ i ∈ range (2 * pairs + 1), (-1) ^ i * ((1 / (k : ℝ)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)) at hi
  rw [← atanPartial_real] at lo hi
  have cas (q : ℚ) : (((scale : ℚ) * q : ℚ) : ℝ) = (scale : ℝ) * (q : ℝ) := by push_cast; rfl
  have hfloor : (atanLo k pairs : ℝ) ≤ (scale : ℝ) * Rat.cast (K := ℝ) (atanPartial k (2 * pairs)) := by
    have bound (q : ℚ) : (⌊q⌋ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
    exact (bound ((scale : ℚ) * atanPartial k (2 * pairs))).trans_eq (cas _)
  have hceil : (scale : ℝ) * Rat.cast (K := ℝ) (atanPartial k (2 * pairs + 1)) ≤ (atanHi k pairs : ℝ) := by
    have bound (q : ℚ) : (q : ℝ) ≤ (⌊q⌋ : ℝ) + 1 := by exact_mod_cast (Int.lt_floor_add_one q).le
    rw [← cas]
    dsimp only [atanHi]
    rw [Int.cast_add, Int.cast_one]
    exact bound _
  exact ⟨hfloor.trans (mul_le_mul_of_nonneg_left lo (by positivity)),
    (mul_le_mul_of_nonneg_left hi (by positivity)).trans hceil⟩

private lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  simpa only [Real.tan_arctan] using
    Real.le_tan (Real.arctan_nonneg.mpr hx) (Real.arctan_lt_pi_div_two x)

private lemma machin_formula :
    4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
  let α := Real.arctan (1 / 5)
  let β := Real.arctan (1 / 239)
  have hα0 : 0 < α := Real.arctan_pos.mpr (by norm_num)
  have hαu : α ≤ 1 / 5 := arctan_le_self (by norm_num)
  have hβ0 : 0 < β := Real.arctan_pos.mpr (by norm_num)
  have hβu : β ≤ 1 / 239 := arctan_le_self (by norm_num)
  have hpi := Real.pi_gt_three
  have hcos_pos : ∀ θ : ℝ, -(Real.pi / 2) < θ → θ < Real.pi / 2 →
      ∀ k : ℤ, θ ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    intro θ h1 h2 k hk
    rcases le_or_gt k (-1) with h | h
    · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith only [hk, h1, hkR, hpi]
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
      nlinarith only [hk, h2, hkR, hpi]
  have htanα : Real.tan α = 1 / 5 := Real.tan_arctan (1 / 5)
  have htanβ : Real.tan β = 1 / 239 := Real.tan_arctan (1 / 239)
  have htan2α : Real.tan (2 * α) = 5 / 12 := by
    rw [two_mul, Real.tan_add' ⟨hcos_pos α (by linarith) (by linarith),
      hcos_pos α (by linarith) (by linarith)⟩, htanα]
    norm_num
  have htan4α : Real.tan (4 * α) = 120 / 119 := by
    rw [show 4 * α = 2 * α + 2 * α by ring,
      Real.tan_add' ⟨hcos_pos (2 * α) (by linarith) (by linarith),
        hcos_pos (2 * α) (by linarith) (by linarith)⟩, htan2α]
    norm_num
  have htan_diff : Real.tan (4 * α - β) = Real.tan (Real.pi / 4) := by
    rw [Real.tan_sub' ⟨hcos_pos (4 * α) (by linarith) (by linarith),
      hcos_pos β (by linarith) (by linarith)⟩, htan4α, htanβ, Real.tan_pi_div_four]
    norm_num
  exact Real.strictMonoOn_tan.injOn
    (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    htan_diff

private theorem atan5_lo_val : atanLo 5 35 = 1973955598498807583700497651947902934475851037 := by decide +kernel
private theorem atan5_hi_val : atanHi 5 35 = 1973955598498807583700497651947902934475851038 := by decide +kernel
private theorem atan239_lo_val : atanLo 239 11 = 41840760020747238645382149592854527410480653 := by decide +kernel
private theorem atan239_hi_val : atanHi 239 11 = 41840760020747238645382149592854527410480654 := by decide +kernel

private theorem pi_bounds :
    (31415926535897932384626433832795028841971693976 : ℝ) ≤ (scale : ℝ) * Real.pi ∧
    (scale : ℝ) * Real.pi ≤ (31415926535897932384626433832795028841971693996 : ℝ) := by
  obtain ⟨h5lo, h5hi⟩ := atan_bounds 5 35 (by decide)
  obtain ⟨h239lo, h239hi⟩ := atan_bounds 239 11 (by decide)
  rw [atan5_lo_val] at h5lo
  rw [atan5_hi_val] at h5hi
  rw [atan239_lo_val] at h239lo
  rw [atan239_hi_val] at h239hi
  have hm := machin_formula
  have hpi : (scale : ℝ) * Real.pi =
      4 * (4 * ((scale : ℝ) * Real.arctan (1 / 5)) - (scale : ℝ) * Real.arctan (1 / 239)) := by
    linarith [congrArg (fun z : ℝ => 4 * (scale : ℝ) * z) hm]
  push_cast at h5lo h5hi h239lo h239hi
  constructor <;> linarith only [hpi, h5lo, h5hi, h239lo, h239hi]

-- Section 2: Chunked anchor sum sum_{k=2}^{250} arctan(1/k)

private def anchorPairs (k : ℕ) : ℕ :=
  if k ≤ 2 then 78
  else if k ≤ 3 then 50
  else if k ≤ 5 then 36
  else if k ≤ 10 then 25
  else if k ≤ 25 then 18
  else if k ≤ 60 then 14
  else if k ≤ 150 then 11
  else 10

private def anchorLo (k : ℕ) : ℤ := atanLo k (anchorPairs k)
private def anchorHi (k : ℕ) : ℤ := atanHi k (anchorPairs k)

private def chunkSum (f : ℕ → ℤ) (start : ℕ) : ℕ → ℤ :=
  Nat.rec 0 (fun m v => v + f (start + m))

private lemma chunkSum_eq (f : ℕ → ℤ) (start len : ℕ) :
    chunkSum f start len = ∑ i ∈ range len, f (start + i) := by
  induction len with
  | zero => simp [chunkSum]
  | succ m ih =>
    change chunkSum f start m + f (start + m) = _
    rw [ih, sum_range_succ]

private theorem anchor_lo_chunk_0 : chunkSum anchorLo 2 48 = 34182998355058184960138352842825838917658323550 := by decide +kernel
private theorem anchor_hi_chunk_0 : chunkSum anchorHi 2 48 = 34182998355058184960138352842825838917658323598 := by decide +kernel
private theorem anchor_lo_chunk_1 : chunkSum anchorLo 50 50 = 6981210079589338873184835043202952126751942926 := by decide +kernel
private theorem anchor_hi_chunk_1 : chunkSum anchorHi 50 50 = 6981210079589338873184835043202952126751942976 := by decide +kernel
private theorem anchor_lo_chunk_2 : chunkSum anchorLo 100 50 = 4071270275356543587389730018442252590639239130 := by decide +kernel
private theorem anchor_hi_chunk_2 : chunkSum anchorHi 100 50 = 4071270275356543587389730018442252590639239180 := by decide +kernel
private theorem anchor_lo_chunk_3 : chunkSum anchorLo 150 50 = 2885137568101092365384944354222445691256406464 := by decide +kernel
private theorem anchor_hi_chunk_3 : chunkSum anchorHi 150 50 = 2885137568101092365384944354222445691256406514 := by decide +kernel
private theorem anchor_lo_chunk_4 : chunkSum anchorLo 200 51 = 2276427697992507012138542560216154328240231723 := by decide +kernel
private theorem anchor_hi_chunk_4 : chunkSum anchorHi 200 51 = 2276427697992507012138542560216154328240231774 := by decide +kernel

private lemma sum_Icc_split (f : ℕ → ℝ) :
    ∑ k ∈ Icc 2 250, f k =
      (∑ i ∈ range 48, f (2 + i)) +
      (∑ i ∈ range 50, f (50 + i)) +
      (∑ i ∈ range 50, f (100 + i)) +
      (∑ i ∈ range 50, f (150 + i)) +
      (∑ i ∈ range 51, f (200 + i)) := by
  have step (a b : ℕ) : ∑ k ∈ Ico a (a + b), f k = ∑ i ∈ range b, f (a + i) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
  rw [← Finset.Ico_add_one_right_eq_Icc, show (250 + 1 : ℕ) = 251 by decide]
  have s1 := (Finset.sum_Ico_consecutive f (show 2 ≤ 50 by decide) (show 50 ≤ 251 by decide)).symm
  have s2 := (Finset.sum_Ico_consecutive f (show 50 ≤ 100 by decide) (show 100 ≤ 251 by decide)).symm
  have s3 := (Finset.sum_Ico_consecutive f (show 100 ≤ 150 by decide) (show 150 ≤ 251 by decide)).symm
  have s4 := (Finset.sum_Ico_consecutive f (show 150 ≤ 200 by decide) (show 200 ≤ 251 by decide)).symm
  rw [s1, s2, s3, s4]
  simp only [show (50 : ℕ) = 2 + 48 by decide, show (100 : ℕ) = 50 + 50 by decide,
    show (150 : ℕ) = 100 + 50 by decide, show (200 : ℕ) = 150 + 50 by decide,
    show (251 : ℕ) = 200 + 51 by decide]
  rw [step 2 48, step 50 50, step 100 50, step 150 50, step 200 51]
  ring

private theorem anchor_250_bounds :
    (50397043976097666798236404818909643654546143793 : ℝ) ≤ (scale : ℝ) * (∑ k ∈ Icc (2 : ℕ) 250, Real.arctan (1 / (k : ℝ))) ∧
    (scale : ℝ) * (∑ k ∈ Icc (2 : ℕ) 250, Real.arctan (1 / (k : ℝ))) ≤ (50397043976097666798236404818909643654546144042 : ℝ) := by
  have chunk_le (start len : ℕ) (hstart : 2 ≤ start) (lo hi : ℤ)
      (hlo : chunkSum anchorLo start len = lo) (hhi : chunkSum anchorHi start len = hi) :
      (lo : ℝ) ≤ (scale : ℝ) * (∑ i ∈ range len, Real.arctan (1 / ((start + i : ℕ) : ℝ))) ∧
      (scale : ℝ) * (∑ i ∈ range len, Real.arctan (1 / ((start + i : ℕ) : ℝ))) ≤ (hi : ℝ) := by
    constructor
    · calc
        (lo : ℝ) = ∑ i ∈ range len, (anchorLo (start + i) : ℝ) := by
          exact_mod_cast hlo.symm.trans (chunkSum_eq anchorLo start len)
        _ ≤ ∑ i ∈ range len, (scale : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) :=
          sum_le_sum fun i _ => (atan_bounds (start + i) (anchorPairs (start + i)) (by omega)).1
        _ = _ := (mul_sum ..).symm
    · calc
        (scale : ℝ) * (∑ i ∈ range len, Real.arctan (1 / ((start + i : ℕ) : ℝ)))
          = ∑ i ∈ range len, (scale : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) := mul_sum ..
        _ ≤ ∑ i ∈ range len, (anchorHi (start + i) : ℝ) :=
          sum_le_sum fun i _ => (atan_bounds (start + i) (anchorPairs (start + i)) (by omega)).2
        _ = (hi : ℝ) := by exact_mod_cast (chunkSum_eq anchorHi start len).symm.trans hhi
  have c0 := chunk_le 2 48 (by decide) _ _ anchor_lo_chunk_0 anchor_hi_chunk_0
  have c1 := chunk_le 50 50 (by decide) _ _ anchor_lo_chunk_1 anchor_hi_chunk_1
  have c2 := chunk_le 100 50 (by decide) _ _ anchor_lo_chunk_2 anchor_hi_chunk_2
  have c3 := chunk_le 150 50 (by decide) _ _ anchor_lo_chunk_3 anchor_hi_chunk_3
  have c4 := chunk_le 200 51 (by decide) _ _ anchor_lo_chunk_4 anchor_hi_chunk_4
  rw [sum_Icc_split (fun k => Real.arctan (1 / (k : ℝ)))]
  push_cast at c0 c1 c2 c3 c4 ⊢
  constructor <;> linarith only [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]

private theorem angleSum_250_bounds :
    (58251025610072149894393013277108400865039067287 : ℝ) ≤ (scale : ℝ) * angleSum 250 ∧
    (scale : ℝ) * angleSum 250 ≤ (58251025610072149894393013277108400865039067541 : ℝ) := by
  have hsplit : angleSum 250 = Real.pi / 4 + ∑ k ∈ Icc (2 : ℕ) 250, Real.arctan (1 / (k : ℝ)) := by
    unfold angleSum
    have h1 : (Icc 1 250 : Finset ℕ) = insert 1 (Icc 2 250) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by decide : (1 : ℕ) ∉ Icc 2 250)]
    norm_num [Real.arctan_one]
  rw [hsplit, mul_add]
  obtain ⟨hplo, hphi⟩ := pi_bounds
  obtain ⟨halo, hahi⟩ := anchor_250_bounds
  constructor <;> linarith only [hplo, hphi, halo, hahi]

-- Section 3: Order-9 rational telescoping bound on the phaseDefect tail from M = 250

private noncomputable def teleG (y : ℝ) : ℝ :=
  (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) +
  (-19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
  (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6) +
  (-2537 : ℝ) / 18432 * ((2 * y / (2 - y)) ^ 8 - (2 * y / (2 + y)) ^ 8) +
  (6585 : ℝ) / 22528 * ((2 * y / (2 - y)) ^ 10 - (2 * y / (2 + y)) ^ 10) +
  (-895973 : ℝ) / 1032192 * ((2 * y / (2 - y)) ^ 12 - (2 * y / (2 + y)) ^ 12) +
  (7249855 : ℝ) / 2064384 * ((2 * y / (2 - y)) ^ 14 - (2 * y / (2 + y)) ^ 14) +
  (-19741633 : ℝ) / 1048576 * ((2 * y / (2 - y)) ^ 16 - (2 * y / (2 + y)) ^ 16) +
  (81597358195 : ℝ) / 627572736 * ((2 * y / (2 - y)) ^ 18 - (2 * y / (2 + y)) ^ 18)

private noncomputable def teleT (t : ℝ) : ℝ :=
  (5 : ℝ) / 24 / (t + 1 / 2) ^ 2 +
  (-19 : ℝ) / 192 / (t + 1 / 2) ^ 4 +
  (755 : ℝ) / 8064 / (t + 1 / 2) ^ 6 +
  (-2537 : ℝ) / 18432 / (t + 1 / 2) ^ 8 +
  (6585 : ℝ) / 22528 / (t + 1 / 2) ^ 10 +
  (-895973 : ℝ) / 1032192 / (t + 1 / 2) ^ 12 +
  (7249855 : ℝ) / 2064384 / (t + 1 / 2) ^ 14 +
  (-19741633 : ℝ) / 1048576 / (t + 1 / 2) ^ 16 +
  (81597358195 : ℝ) / 627572736 / (t + 1 / 2) ^ 18

private lemma teleTerm_hasDerivAt (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (h2m : 2 - y ≠ 0) (h2p : 2 + y ≠ 0) :
    HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ (2 * m) - (2 * z / (2 + z)) ^ (2 * m))
      ((2 * m : ℝ) * (2 * y) ^ (2 * m - 1) * 4 *
        (1 / (2 - y) ^ (2 * m + 1) - 1 / (2 + y) ^ (2 * m + 1))) y := by
  have hnum : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
    simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
  have hd1 : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
    have hsub : HasDerivAt (fun z : ℝ => 2 - z) (-1) y := (hasDerivAt_id y).const_sub 2
    convert hnum.div hsub h2m using 1 <;> first | rfl | skip
    field_simp [h2m]
    ring
  have hd2 : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
    have hadd : HasDerivAt (fun z : ℝ => 2 + z) 1 y := (hasDerivAt_id y).const_add 2
    convert hnum.div hadd h2p using 1 <;> first | rfl | skip
    field_simp [h2p]
    ring
  have hp1 := hd1.pow (2 * m)
  have hp2 := hd2.pow (2 * m)
  convert hp1.sub hp2 using 1 <;> first | rfl | skip
  have hpow_m : (2 - y) ^ (2 * m - 1) * (2 - y) ^ 2 = (2 - y) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_p : (2 + y) ^ (2 * m - 1) * (2 + y) ^ 2 = (2 + y) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, div_pow]
  have h1 : (2 * y) ^ (2 * m - 1) / (2 - y) ^ (2 * m - 1) * (4 / (2 - y) ^ 2) =
      (2 * y) ^ (2 * m - 1) * 4 * (1 / (2 - y) ^ (2 * m + 1)) := by
    rw [div_mul_div_comm, hpow_m]; ring
  have h2 : (2 * y) ^ (2 * m - 1) / (2 + y) ^ (2 * m - 1) * (4 / (2 + y) ^ 2) =
      (2 * y) ^ (2 * m - 1) * 4 * (1 / (2 + y) ^ (2 * m + 1)) := by
    rw [div_mul_div_comm, hpow_p]; ring
  rw [mul_assoc ((2 * m : ℕ) : ℝ), h1, mul_assoc ((2 * m : ℕ) : ℝ), h2]
  push_cast
  ring

private lemma nonneg_on_small {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) a, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) a)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 a from ⟨le_rfl, ha.le⟩) ⟨hx, hxa⟩ hx

private lemma tele9_local_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    0 ≤ teleG x - d x ∧ teleG x - d x ≤ 24000 * x ^ 21 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let e (y : ℝ) := teleG y - d y
  let Q (y : ℝ) := (1713329797812865204224 : ℝ) + (7733862552884131987456 : ℝ) * y ^ 2 + (12727030737230739210240 : ℝ) * y ^ 4 + (9780809883000874680320 : ℝ) * y ^ 6 + (3699199397637139900416 : ℝ) * y ^ 8 + (680230237335559343616 : ℝ) * y ^ 10 + (57563327041189451520 : ℝ) * y ^ 12 + (1991006907635531840 : ℝ) * y ^ 14 + (21592313875148556 : ℝ) * y ^ 16 + (31313124949849 : ℝ) * y ^ 18
  let v (y : ℝ) := y ^ 20 * Q y / ((13167 : ℝ) * (4 - y ^ 2) ^ 19 * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : HasDerivAt e (v y) y := by
    obtain ⟨h0, h1⟩ := hy
    have h2m : 2 - y ≠ 0 := by linarith
    have h2p : 2 + y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith
    have h1s : 1 + y ^ 2 ≠ 0 := by positivity
    have hd_g : HasDerivAt teleG (

      (5 : ℝ) / 24 * ((2 * (1 : ℕ) : ℝ) * (2 * y) ^ 1 * 4 * (1 / (2 - y) ^ 3 - 1 / (2 + y) ^ 3)) +
      (-19 : ℝ) / 192 * ((2 * (2 : ℕ) : ℝ) * (2 * y) ^ 3 * 4 * (1 / (2 - y) ^ 5 - 1 / (2 + y) ^ 5)) +
      (755 : ℝ) / 8064 * ((2 * (3 : ℕ) : ℝ) * (2 * y) ^ 5 * 4 * (1 / (2 - y) ^ 7 - 1 / (2 + y) ^ 7)) +
      (-2537 : ℝ) / 18432 * ((2 * (4 : ℕ) : ℝ) * (2 * y) ^ 7 * 4 * (1 / (2 - y) ^ 9 - 1 / (2 + y) ^ 9)) +
      (6585 : ℝ) / 22528 * ((2 * (5 : ℕ) : ℝ) * (2 * y) ^ 9 * 4 * (1 / (2 - y) ^ 11 - 1 / (2 + y) ^ 11)) +
      (-895973 : ℝ) / 1032192 * ((2 * (6 : ℕ) : ℝ) * (2 * y) ^ 11 * 4 * (1 / (2 - y) ^ 13 - 1 / (2 + y) ^ 13)) +
      (7249855 : ℝ) / 2064384 * ((2 * (7 : ℕ) : ℝ) * (2 * y) ^ 13 * 4 * (1 / (2 - y) ^ 15 - 1 / (2 + y) ^ 15)) +
      (-19741633 : ℝ) / 1048576 * ((2 * (8 : ℕ) : ℝ) * (2 * y) ^ 15 * 4 * (1 / (2 - y) ^ 17 - 1 / (2 + y) ^ 17)) +
      (81597358195 : ℝ) / 627572736 * ((2 * (9 : ℕ) : ℝ) * (2 * y) ^ 17 * 4 * (1 / (2 - y) ^ 19 - 1 / (2 + y) ^ 19))
    ) y := by
      unfold teleG
      exact (((((((((teleTerm_hasDerivAt 1 (by decide) h2m h2p).const_mul _).add
        ((teleTerm_hasDerivAt 2 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 3 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 4 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 5 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 6 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 7 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 8 (by decide) h2m h2p).const_mul _)).add
        ((teleTerm_hasDerivAt 9 (by decide) h2m h2p).const_mul _)
    have hd_d := ArctanR2H2Phase.phaseDefect_hasDerivAt h0 (by linarith : y ≤ 1)
    convert hd_g.sub hd_d using 1 <;> first | rfl | skip
    dsimp only [v, Q]
    have h4f : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
    rw [h4f]
    field_simp [h2m, h2p, h1s]
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : 0 ≤ v y ∧ v y ≤ 500000 * y ^ 20 := by
    obtain ⟨h0, h1⟩ := hy
    have hy2 : y ^ 2 ≤ 1 / 10000 := by nlinarith
    have h4lo : (399 / 100 : ℝ) ≤ 4 - y ^ 2 := by linarith
    have hden_lo : (13167 : ℝ) * (399 / 100 : ℝ) ^ 19 ≤ (13167 : ℝ) * (4 - y ^ 2) ^ 19 * (1 + y ^ 2) := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 399 / 100) h4lo 19
      have h1le : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 13167),
        pow_nonneg (show 0 ≤ 4 - y ^ 2 by linarith) 19]
    have hden_pos : (0 : ℝ) < (13167 : ℝ) * (4 - y ^ 2) ^ 19 * (1 + y ^ 2) := by
      have : (0 : ℝ) < (13167 : ℝ) * (399 / 100 : ℝ) ^ 19 := by positivity
      linarith
    have hy_pow (k : ℕ) : y ^ k ≤ (1 / 100 : ℝ) ^ k := pow_le_pow_left₀ h0 h1 k
    have hy_nn (k : ℕ) : 0 ≤ y ^ k := pow_nonneg h0 k
    have hQ_lo : 0 ≤ Q y := by
      dsimp only [Q]
      positivity
    have hQ_hi : Q y ≤ (1714103311348242169540 : ℝ) := by
      dsimp only [Q]
      have h2 := hy_pow 2; have h4 := hy_pow 4; have h6 := hy_pow 6; have h8 := hy_pow 8
      have h10 := hy_pow 10; have h12 := hy_pow 12; have h14 := hy_pow 14
      have h16 := hy_pow 16; have h18 := hy_pow 18
      linarith
    dsimp only [v]
    constructor
    · exact div_nonneg (mul_nonneg (pow_nonneg h0 20) hQ_lo) hden_pos.le
    · rw [div_le_iff₀ hden_pos]
      have hnum_le : (1714103311348242169540 : ℝ) ≤ 500000 * ((13167 : ℝ) * (399 / 100 : ℝ) ^ 19) := by norm_num
      have hcoeff : Q y ≤ 500000 * ((13167 : ℝ) * (4 - y ^ 2) ^ 19 * (1 + y ^ 2)) := by
        linarith only [hQ_hi, hnum_le, hden_lo]
      nlinarith [mul_le_mul_of_nonneg_left hcoeff (pow_nonneg h0 20)]
  have hz : e 0 = 0 := by norm_num [e, teleG, d]
  constructor
  · exact nonneg_on_small (by norm_num) hz hd (fun y hy => (hb y hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_small (by norm_num : (0 : ℝ) < 1 / 100)
      (f := fun y => 24000 * y ^ 21 - e y)
      (g := fun y => 24000 * (21 * y ^ 20) - v y)
      (by norm_num [hz]) _ _ hx hx1
    · intro y hy
      have hpow : HasDerivAt (fun z : ℝ => 24000 * z ^ 21) (24000 * (21 * y ^ 20)) y := by
        convert (hasDerivAt_pow 21 y).const_mul (24000 : ℝ) using 1 <;> rfl
      exact hpow.sub (hd y hy)
    · intro y hy
      have hle := (hb y hy).2
      have hnn := pow_nonneg hy.1 20
      linarith

private lemma teleG_eq_sub_teleT (t : ℝ) (ht : 0 ≤ t) :
    teleG (1 / (t + 1)) = teleT t - teleT (t + 1) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have h1 : 2 * (1 / (t + 1)) / (2 - 1 / (t + 1)) = 1 / (t + 1 / 2) := by
    have h2a : 2 - 1 / (t + 1) ≠ 0 := by
      have : 1 / (t + 1) ≤ 1 := (div_le_one ht1).mpr (by linarith)
      linarith
    rw [div_eq_div_iff h2a (by linarith)]
    field_simp [ht1.ne']
    ring
  have h2 : 2 * (1 / (t + 1)) / (2 + 1 / (t + 1)) = 1 / (t + 1 + 1 / 2) := by
    have h2b : 2 + 1 / (t + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff h2b (by linarith)]
    field_simp [ht1.ne']
  unfold teleG teleT
  simp only [h1, h2, one_div_pow]
  ring

private theorem tail_250_bounds :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    teleT 250 - 1200 / (250 : ℝ) ^ 20 ≤ ∑' k : ℕ, d (1 / (((250 + k : ℕ) : ℝ) + 1)) ∧
    ∑' k : ℕ, d (1 / (((250 + k : ℕ) : ℝ) + 1)) ≤ teleT 250 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  have hsum : Summable (fun k : ℕ => d (1 / (((250 + k : ℕ) : ℝ) + 1))) := by
    have h := (ArctanR2H2Phase.phaseDefect_summable).comp_injective (add_left_injective 250)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hstep (k : ℕ) :
      0 ≤ teleT (250 + k) - teleT (250 + (k + 1)) - d (1 / (((250 + k : ℕ) : ℝ) + 1)) ∧
      teleT (250 + k) - teleT (250 + (k + 1)) - d (1 / (((250 + k : ℕ) : ℝ) + 1)) ≤
        24000 * (1 / (((250 + k : ℕ) : ℝ) + 1)) ^ 21 := by
    have hx0 : (0 : ℝ) ≤ 1 / (((250 + k : ℕ) : ℝ) + 1) := by positivity
    have hx1 : 1 / (((250 + k : ℕ) : ℝ) + 1) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
    have hloc := tele9_local_bound hx0 hx1
    dsimp only at hloc
    have htele := teleG_eq_sub_teleT ((250 + k : ℕ) : ℝ) (by positivity)
    push_cast at hloc htele ⊢
    rw [htele] at hloc
    simpa only [add_assoc] using hloc
  have hpow_step (u : ℝ) (hu : 0 < u) :
      (1 / (u + 1)) ^ 21 ≤ 1 / (20 * u ^ 20) - 1 / (20 * (u + 1) ^ 20) := by
    have hdiff : 20 * u ^ 19 ≤ (u + 1) ^ 20 - u ^ 20 := by
      have hind : ∀ n : ℕ, (n : ℝ) * u ^ (n - 1) ≤ (u + 1) ^ n - u ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          cases n with
          | zero => norm_num
          | succ m =>
            simp only [Nat.add_sub_cancel] at ih ⊢
            have h1 : (u + 1) ^ (m + 2) - u ^ (m + 2) =
                (u + 1) * ((u + 1) ^ (m + 1) - u ^ (m + 1)) + u ^ (m + 1) := by ring
            have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ u + 1)
            have h3 : (m + 1 : ℝ) * u ^ m * u = (m + 1 : ℝ) * u ^ (m + 1) := by ring
            have hnn : (0 : ℝ) ≤ (m + 1 : ℝ) * u ^ m := by positivity
            push_cast at ih h2 h3 ⊢
            nlinarith only [h1, h2, h3, hnn]
      simpa using hind 20
    have hstep1 : 20 * u ^ 20 ≤ ((u + 1) ^ 20 - u ^ 20) * (u + 1) := by
      have h1 : 20 * u ^ 19 * (u + 1) ≤ ((u + 1) ^ 20 - u ^ 20) * (u + 1) :=
        mul_le_mul_of_nonneg_right hdiff (by linarith)
      nlinarith [pow_nonneg hu.le 19]
    have hpos1 : (0 : ℝ) < (u + 1) ^ 21 := by positivity
    have hpos2 : (0 : ℝ) < 20 * u ^ 20 * (u + 1) ^ 20 := by positivity
    rw [one_div_pow, div_sub_div _ _ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ hpos1 (by positivity)]
    have hpow21 : (u + 1) ^ 21 = (u + 1) ^ 20 * (u + 1) := by ring
    rw [hpow21]
    nlinarith [pow_nonneg (show 0 ≤ u + 1 by linarith) 20]
  have hfin (N : ℕ) :
      teleT 250 - teleT (250 + N) - 1200 / (250 : ℝ) ^ 20 + 1200 / ((250 + N : ℕ) : ℝ) ^ 20 ≤
        ∑ k ∈ range N, d (1 / (((250 + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, d (1 / (((250 + k : ℕ) : ℝ) + 1)) ≤ teleT 250 - teleT (250 + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hp := hpow_step ((250 + N : ℕ) : ℝ) (by positivity)
      push_cast at hs0 hs1 hp ih ⊢
      have hmul : 24000 * (1 / ((250 : ℝ) + N + 1)) ^ 21 ≤
          1200 / ((250 : ℝ) + N) ^ 20 - 1200 / ((250 : ℝ) + N + 1) ^ 20 := by
        have h1 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 24000)
        have h2 : ∀ A B : ℝ, 24000 * (1 / (20 * A) - 1 / (20 * B)) = 1200 / A - 1200 / B := by
          intro A B; ring
        linarith only [h1, h2 (((250 : ℝ) + N) ^ 20) (((250 : ℝ) + N + 1) ^ 20)]
      rw [← add_assoc (250 : ℝ) (N : ℝ) 1]
      rw [← add_assoc (250 : ℝ) (N : ℝ) 1] at hs0 hs1
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hmul]
  have hT_zero : Tendsto (fun N : ℕ => teleT (250 + N)) atTop (𝓝 0) := by
    have hpow_zero (m : ℕ) (hm : 1 ≤ m) :
        Tendsto (fun N : ℕ => (1 : ℝ) / ((250 : ℝ) + N + 1 / 2) ^ (2 * m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (250 : ℝ) + (N : ℝ) + 1 / 2) atTop atTop :=
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 * m ≠ 0)).comp h1)
    have hterm_zero (c : ℝ) (m : ℕ) (hm : 1 ≤ m) :
        Tendsto (fun N : ℕ => c / ((250 : ℝ) + N + 1 / 2) ^ (2 * m)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (hpow_zero m hm).const_mul c
    unfold teleT
    have h0 := ((((((((hterm_zero ((5 : ℝ) / 24) 1 (by decide)).add
      (hterm_zero ((-19 : ℝ) / 192) 2 (by decide))).add
      (hterm_zero ((755 : ℝ) / 8064) 3 (by decide))).add
      (hterm_zero ((-2537 : ℝ) / 18432) 4 (by decide))).add
      (hterm_zero ((6585 : ℝ) / 22528) 5 (by decide))).add
      (hterm_zero ((-895973 : ℝ) / 1032192) 6 (by decide))).add
      (hterm_zero ((7249855 : ℝ) / 2064384) 7 (by decide))).add
      (hterm_zero ((-19741633 : ℝ) / 1048576) 8 (by decide))).add
      (hterm_zero ((81597358195 : ℝ) / 627572736) 9 (by decide))
    simpa only [add_zero] using h0
  have herr_zero : Tendsto (fun N : ℕ => 1200 / ((250 + N : ℕ) : ℝ) ^ 20) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((250 + N : ℕ) : ℝ)) atTop atTop := by
      have := tendsto_const_nhds (x := (250 : ℝ)).add_atTop tendsto_natCast_atTop_atTop
      simpa only [Nat.cast_add, Nat.cast_ofNat] using this
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp h1)
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => teleT 250 - teleT (250 + N) - 1200 / (250 : ℝ) ^ 20 +
      1200 / ((250 + N : ℕ) : ℝ) ^ 20) atTop (𝓝 (teleT 250 - 1200 / (250 : ℝ) ^ 20)) := by
    have h := ((((tendsto_const_nhds (x := teleT 250)).sub hT_zero).sub
      (tendsto_const_nhds (x := 1200 / (250 : ℝ) ^ 20))).add herr_zero)
    simpa only [sub_zero, add_zero] using h
  have hhi_lim : Tendsto (fun N : ℕ => teleT 250 - teleT (250 + N)) atTop (𝓝 (teleT 250)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_zero
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private def teleT250Q : ℚ :=
  (5 : ℚ) / 24 / ((250 : ℚ) + 1 / 2) ^ 2 +
  (-19 : ℚ) / 192 / ((250 : ℚ) + 1 / 2) ^ 4 +
  (755 : ℚ) / 8064 / ((250 : ℚ) + 1 / 2) ^ 6 +
  (-2537 : ℚ) / 18432 / ((250 : ℚ) + 1 / 2) ^ 8 +
  (6585 : ℚ) / 22528 / ((250 : ℚ) + 1 / 2) ^ 10 +
  (-895973 : ℚ) / 1032192 / ((250 : ℚ) + 1 / 2) ^ 12 +
  (7249855 : ℚ) / 2064384 / ((250 : ℚ) + 1 / 2) ^ 14 +
  (-19741633 : ℚ) / 1048576 / ((250 : ℚ) + 1 / 2) ^ 16 +
  (81597358195 : ℚ) / 627572736 / ((250 : ℚ) + 1 / 2) ^ 18

private lemma teleT250_eq : (teleT250Q : ℝ) = teleT 250 := by
  unfold teleT250Q teleT
  push_cast
  rfl

private theorem teleT250_bounds :
    (33200147623023140057777048150434746939418 : ℝ) ≤ (scale : ℝ) * teleT 250 ∧
    (scale : ℝ) * teleT 250 ≤ (33200147623023140057777048150434746939419 : ℝ) := by
  have hq : (33200147623023140057777048150434746939418 : ℚ) ≤ (scale : ℚ) * teleT250Q ∧
      (scale : ℚ) * teleT250Q ≤ (33200147623023140057777048150434746939419 : ℚ) := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr hq.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr hq.2
  push_cast at h1 h2
  rw [teleT250_eq] at h1 h2
  exact ⟨h1, h2⟩

-- Section 4: 50-term logarithmic series evaluator (error <= 10^-47 per call)

private def tanLogSum (x : ℚ) : ℚ :=
  2 * ∑ i ∈ Finset.range 50, x ^ (2 * i + 1) / (2 * (i : ℚ) + 1)

private lemma tanLogSum_spec {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) :
    (tanLogSum x : ℝ) ≤ Real.log ((1 + (x : ℝ)) / (1 - x)) ∧
    Real.log ((1 + (x : ℝ)) / (1 - x)) ≤ (tanLogSum x : ℝ) + 1 / 10 ^ 47 := by
  have h0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have h3 : (x : ℝ) ≤ 1 / 3 := by simpa using (Rat.cast_le (K := ℝ)).mpr hx'
  have h1 : (x : ℝ) < 1 := by linarith
  have lo := Real.sum_range_le_log_div h0 h1 50
  have hi := Real.log_div_le_sum_range_add h0 h1 50
  have den : (8 : ℝ) / 9 ≤ 1 - (x : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : 0 ≤ 1 / 3 + (x : ℝ))]
  have rem : (x : ℝ) ^ (2 * 50 + 1) / (1 - (x : ℝ) ^ 2) ≤ (1 / 3 : ℝ) ^ 101 / (8 / 9) := by
    exact div_le_div₀ (by norm_num) (pow_le_pow_left₀ h0 h3 _) (by norm_num) den
  have small : 2 * ((1 / 3 : ℝ) ^ 101 / (8 / 9)) ≤ 1 / 10 ^ 47 := by norm_num
  dsimp only [tanLogSum]
  push_cast
  exact ⟨by linarith, by linarith⟩

private def tanLogReduced (n : ℕ) : ℚ := ((n : ℚ) + 1 / 2) / 2 ^ n.log2
private def tanLogArg (n : ℕ) : ℚ := (tanLogReduced n - 1) / (tanLogReduced n + 1)
private def tanLogApprox (n : ℕ) : ℚ := n.log2 * tanLogSum (1 / 3) + tanLogSum (tanLogArg n)

private def tanLogCheck (row : ℕ × ℤ × ℤ) : Bool :=
  let n := row.1
  let lo := row.2.1
  let hi := row.2.2
  decide (0 ≤ tanLogArg n ∧ tanLogArg n ≤ 1 / 3 ∧
    (lo : ℚ) ≤ (scale : ℚ) * tanLogApprox n ∧
    (scale : ℚ) * (tanLogApprox n + (n.log2 + 1 : ℚ) / 10 ^ 47) ≤ (hi : ℚ))

private lemma tan_log_of_check {n : ℕ} {lo hi : ℤ} (h : tanLogCheck (n, lo, hi) = true) :
    (lo : ℝ) ≤ (scale : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (scale : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤ (hi : ℝ) := by
  unfold tanLogCheck at h
  dsimp only at h
  rcases of_decide_eq_true h with ⟨h0, h3, hlo, hhi⟩
  have ht := tanLogSum_spec h0 h3
  have htwo := tanLogSum_spec (by norm_num : (0 : ℚ) ≤ 1 / 3) (le_refl (1 / 3))
  rw [show (1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ)) = 2 by norm_num] at htwo
  have hy : 0 < tanLogReduced n := by dsimp only [tanLogReduced]; positivity
  have hratio : (1 + tanLogArg n) / (1 - tanLogArg n) = tanLogReduced n := by
    dsimp only [tanLogArg]
    field_simp [show tanLogReduced n + 1 ≠ 0 by linarith]
    ring
  have hratioR : (1 + (tanLogArg n : ℝ)) / (1 - tanLogArg n) = (tanLogReduced n : ℝ) := by
    exact_mod_cast hratio
  rw [hratioR] at ht
  have hm : ((n : ℝ) + 1 / 2) = 2 ^ n.log2 * (tanLogReduced n : ℝ) := by
    dsimp only [tanLogReduced]
    push_cast
    field_simp
  rw [hm, Real.log_mul (by positivity) (by exact_mod_cast hy.ne'), Real.log_pow]
  have hk : (0 : ℝ) ≤ n.log2 := Nat.cast_nonneg _
  have hlow := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhigh := (Rat.cast_le (K := ℝ)).mpr hhi
  simp only [tanLogApprox] at hlow hhigh
  push_cast at hlow hhigh
  have hsc : (0 : ℝ) ≤ (scale : ℝ) := by positivity
  constructor
  · have h1 := add_le_add (mul_le_mul_of_nonneg_left htwo.1 hk) ht.1
    exact hlow.trans (mul_le_mul_of_nonneg_left h1 hsc)
  · have h2 : (n.log2 : ℝ) * Real.log 2 + Real.log (tanLogReduced n : ℝ) ≤
        (n.log2 : ℝ) * (tanLogSum (1 / 3) : ℝ) + (tanLogSum (tanLogArg n) : ℝ) +
          ((n.log2 : ℝ) + 1) / 10 ^ 47 := by
      linarith [mul_le_mul_of_nonneg_left htwo.2 hk, ht.2]
    exact (mul_le_mul_of_nonneg_left h2 hsc).trans hhigh


private def logChunk0 : List (ℕ × ℤ × ℤ) := [
  (250, 55234589205249194892377638922091285023693130260, 55234589205249194892377638922091285023693130262),
  (44921722841775178678, 452514531565844687598200709911505416156728095049, 452514531565844687598200709911505416156728095056),
  (44921722841775178679, 452514531565844687598423319361174618301941350827, 452514531565844687598423319361174618301941350834),
  (216094931644354075590, 468222494833793653790518966681453249912411092037, 468222494833793653790518966681453249912411092045),
  (216094931644354075591, 468222494833793653790565242639542159910043255559, 468222494833793653790565242639542159910043255566),
  (1039519780816419085340, 483930458101742619982826218523973059438886322895, 483930458101742619982826218523973059438886322903),
  (1039519780816419085341, 483930458101742619982835838350535807662875386421, 483930458101742619982835838350535807662875386429),
  (5000586392683444083942, 499638421369691586175146710195863184524414702114, 499638421369691586175146710195863184524414702122)
]
private theorem logChunk0_ok : logChunk0.all tanLogCheck = true := by decide +kernel

private def logChunk1 : List (ℕ × ℤ × ℤ) := [
  (5000586392683444083943, 499638421369691586175148709961333616431337341242, 499638421369691586175148709961333616431337341251),
  (24055207733566829618814, 515346384637640552367460502527637839238893842494, 515346384637640552367460502527637839238893842503),
  (24055207733566829618815, 515346384637640552367460918238036633505794847186, 515346384637640552367460918238036633505794847195),
  (115717032696746035207971, 531054347905589518559774049220934093885346814796, 531054347905589518559774049220934093885346814805),
  (115717032696746035207972, 531054347905589518559774135638635679843834310377, 531054347905589518559774135638635679843834310386),
  (556654168380124831052861, 546762311173538484752087262933402163325952577097, 546762311173538484752087262933402163325952577106),
  (556654168380124831052862, 546762311173538484752087280897877358221568451812, 546762311173538484752087280897877358221568451821),
  (2677772286012668764327834, 562470274441487450944400491873041950592643436137, 562470274441487450944400491873041950592643436147)
]
private theorem logChunk1_ok : logChunk1.all tanLogCheck = true := by decide +kernel

private def logChunk2 : List (ℕ × ℤ × ℤ) := [
  (2677772286012668764327835, 562470274441487450944400495607489443471315033838, 562470274441487450944400495607489443471315033847),
  (12881363013239825393513743, 578178237709436417136713708628090592323127142145, 578178237709436417136713708628090592323127142155),
  (12881363013239825393513744, 578178237709436417136713709404405955046910343289, 578178237709436417136713709404405955046910343298),
  (61965505411193865680227662, 593886200977385383329026926218664235237022210323, 593886200977385383329026926218664235237022210332),
  (61965505411193865680227663, 593886200977385383329026926380044343954630325556, 593886200977385383329026926380044343954630325565),
  (298083662180634192880412831, 609594164245334349521340143130646754440978175540, 609594164245334349521340143130646754440978175550),
  (298083662180634192880412832, 609594164245334349521340143164194383072634449204, 609594164245334349521340143164194383072634449214),
  (1433924714555257815661323305, 625302127513283315713653360072064176016092360701, 625302127513283315713653360072064176016092360711)
]
private theorem logChunk2_ok : logChunk2.all tanLogCheck = true := by decide +kernel

private def logChunk3 : List (ℕ × ℤ × ℤ) := [
  (1433924714555257815661323306, 625302127513283315713653360079038042843613757294, 625302127513283315713653360079038042843613757304),
  (6897862405375266079326623760, 641010090781232281905966576994075497759534094643, 641010090781232281905966576994075497759534094653),
  (6897862405375266079326623761, 641010090781232281905966576995525222241165874536, 641010090781232281905966576995525222241165874546),
  (33182011078068970778336238179, 656718054049181248098279793910576351289317858544, 656718054049181248098279793910576351289317858554),
  (33182011078068970778336238180, 656718054049181248098279793910877719400384800862, 656718054049181248098279793910877719400384800872),
  (159621313745992507335205957676, 672426017317130214290593010827087948998503419276, 672426017317130214290593010827087948998503419287),
  (159621313745992507335205957677, 672426017317130214290593010827150597273757644607, 672426017317130214290593010827150597273757644618),
  (767854719295070721658967028187, 688133980585079180482906227743509444421939234439, 688133980585079180482906227743509444421939234450)
]
private theorem logChunk3_ok : logChunk3.all tanLogCheck = true := by decide +kernel

private def logChunk4 : List (ℕ × ℤ × ℤ) := [
  (767854719295070721658967028188, 688133980585079180482906227743522467718858188722, 688133980585079180482906227743522467718858188733),
  (3693747759036437076475016586834, 703841943853028146675219444659917117273363756736, 703841943853028146675219444659917117273363756747),
  (3693747759036437076475016586835, 703841943853028146675219444659919824550809959135, 703841943853028146675219444659919824550809959146),
  (17768690045836236666262037597005, 719549907120977112867532661576316445308100418136, 719549907120977112867532661576316445308100418147),
  (17768690045836236666262037597006, 719549907120977112867532661576317008095788998663, 719549907120977112867532661576317008095788998675),
  (85475881554879414018715402080139, 735257870388926079059845878492714116317268388581, 735257870388926079059845878492714116317268388592),
  (85475881554879414018715402080140, 735257870388926079059845878492714233309334666125, 735257870388926079059845878492714233309334666137),
  (411179794837820933526705294630926, 750965833656875045252159095409111706557341567580, 750965833656875045252159095409111706557341567592)
]
private theorem logChunk4_ok : logChunk4.all tanLogCheck = true := by decide +kernel

private def logChunk5 : List (ℕ × ℤ × ℤ) := [
  (411179794837820933526705294630927, 750965833656875045252159095409111730877602741756, 750965833656875045252159095409111730877602741768),
  (1977971102577311464864453048908214, 766673796924824011444472312325509237321586822959, 766673796924824011444472312325509237321586822971),
  (1977971102577311464864453048908215, 766673796924824011444472312325509242377272412586, 766673796924824011444472312325509242377272412598),
  (9514985249151254181295949425130951, 782381760192772977636785529241906755336714505169, 782381760192772977636785529241906755336714505181),
  (9514985249151254181295949425130952, 782381760192772977636785529241906756387688283703, 782381760192772977636785529241906756387688283716),
  (45771621321261079199824261755465562, 798089723460721943829098746158304269905646906703, 798089723460721943829098746158304269905646906715),
  (45771621321261079199824261755465563, 798089723460721943829098746158304270124122890540, 798089723460721943829098746158304270124122890553),
  (220183349056037844981307390050320727, 813797686728670910021411963074701784464532557252, 813797686728670910021411963074701784464532557265)
]
private theorem logChunk5_ok : logChunk5.all tanLogCheck = true := by decide +kernel

private def logChunk6 : List (ℕ × ℤ × ℤ) := [
  (220183349056037844981307390050320728, 813797686728670910021411963074701784509949252215, 813797686728670910021411963074701784509949252228),
  (1059187020299268766225369121377049124, 829505649996619876213725179991099298902514378271, 829505649996619876213725179991099298902514378284),
  (1059187020299268766225369121377049125, 829505649996619876213725179991099298911955581579, 829505649996619876213725179991099298911955581592),
  (5095195203361721173969097077611548482, 845213613264568842406038396907496813326568167457, 845213613264568842406038396907496813326568167471),
  (5095195203361721173969097077611548483, 845213613264568842406038396907496813328530800801, 845213613264568842406038396907496813328530800815),
  (24510321277374714789768894469822453568, 860921576532517808598351613823894327747532552469, 860921576532517808598351613823894327747532552482),
  (24510321277374714789768894469822453569, 860921576532517808598351613823894327747940543857, 860921576532517808598351613823894327747940543870),
  (117906346105004850501424373418712479847, 876629539800466774790664830740291842168564746870, 876629539800466774790664830740291842168564746883)
]
private theorem logChunk6_ok : logChunk6.all tanLogCheck = true := by decide +kernel

private def logChunk7 : List (ℕ × ℤ × ℤ) := [
  (117906346105004850501424373418712479848, 876629539800466774790664830740291842168649559947, 876629539800466774790664830740291842168649559960)
]
private theorem logChunk7_ok : logChunk7.all tanLogCheck = true := by decide +kernel

private def allLogRows : List (ℕ × ℤ × ℤ) :=
  logChunk0 ++ logChunk1 ++ logChunk2 ++ logChunk3 ++
  logChunk4 ++ logChunk5 ++ logChunk6 ++ logChunk7

private theorem allLogRows_ok : allLogRows.all tanLogCheck = true := by
  unfold allLogRows
  simp only [List.all_append, Bool.and_eq_true,
    logChunk0_ok, logChunk1_ok, logChunk2_ok, logChunk3_ok,
    logChunk4_ok, logChunk5_ok, logChunk6_ok, logChunk7_ok, and_self]

private lemma log_of_mem {n : ℕ} {lo hi : ℤ} (h : (n, lo, hi) ∈ allLogRows) :
    (lo : ℝ) ≤ (scale : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (scale : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤ (hi : ℝ) :=
  tan_log_of_check (List.all_eq_true.mp allLogRows_ok (n, lo, hi) h)

-- Section 5: 46-digit enclosure of phaseConst

private theorem phaseConst_bounds :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    (3016403204675331978875316577968965406598997606 : ℝ) ≤ (scale : ℝ) * c ∧ (scale : ℝ) * c ≤ (3016403204675331978875316577968965406598997877 : ℝ) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum 250
  change c = angleSum 250 - Real.log ((250 : ℝ) + 1 / 2) -
    ∑' k : ℕ, d (1 / (((250 + k : ℕ) : ℝ) + 1)) at hsplit
  obtain ⟨ha_lo, ha_hi⟩ := angleSum_250_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_of_mem (n := 250) (lo := 55234589205249194892377638922091285023693130260) (hi := 55234589205249194892377638922091285023693130262)
    (by unfold allLogRows logChunk0; simp)
  obtain ⟨ht_lo, ht_hi⟩ := tail_250_bounds
  obtain ⟨hT_lo, hT_hi⟩ := teleT250_bounds
  have hsc : (0 : ℝ) ≤ (scale : ℝ) := by positivity
  have htsum_lo := mul_le_mul_of_nonneg_left ht_lo hsc
  have htsum_hi := mul_le_mul_of_nonneg_left ht_hi hsc
  have herr : (scale : ℝ) * (1200 / (250 : ℝ) ^ 20) ≤ (14 : ℝ) := by
    unfold scale
    norm_num
  have hmul : (scale : ℝ) * c = (scale : ℝ) * angleSum 250 - (scale : ℝ) * Real.log ((250 : ℝ) + 1 / 2) -
      (scale : ℝ) * ∑' k : ℕ, d (1 / (((250 + k : ℕ) : ℝ) + 1)) := by
    rw [hsplit]; ring
  push_cast at hlog_lo hlog_hi
  constructor <;> linarith only [hmul, ha_lo, ha_hi, hlog_lo, hlog_hi, htsum_lo, htsum_hi, hT_lo, hT_hi, herr]

-- Section 6: Monotonicity of log(x + 1/2) + 1/(4*x^2) and exclusion of all k in [29, 56]

private lemma log_plus_inv_sq_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (a + 1 / 2) + 1 / (4 * a ^ 2) ≤ Real.log (b + 1 / 2) + 1 / (4 * b ^ 2) := by
  let f (x : ℝ) := Real.log (x + 1 / 2) + 1 / (4 * x ^ 2)
  let g (x : ℝ) := 1 / (x + 1 / 2) - 1 / (2 * x ^ 3)
  have hd : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt f (g x) x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have hhalf : x + 1 / 2 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun z : ℝ => Real.log (z + 1 / 2)) (1 / (x + 1 / 2)) x := by
      simpa using ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).log hhalf
    have h2 : HasDerivAt (fun z : ℝ => 1 / (4 * z ^ 2)) (-(1 / (2 * x ^ 3))) x := by
      have hden : HasDerivAt (fun z : ℝ => 4 * z ^ 2) (8 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (4 : ℝ) using 1 <;> first | rfl | skip
        norm_num; ring
      convert (hasDerivAt_const x (1 : ℝ)).div hden (by positivity : 4 * x ^ 2 ≠ 0) using 1 <;> first | rfl | skip
      field_simp [hx0]
      ring
    convert h1.add h2 using 1 <;> rfl
  have hg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ g x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    dsimp only [g]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hx3 : x ^ 3 ≥ x := by nlinarith [sq_nonneg x]
    nlinarith
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))
    ha (ha.trans hab) hab

private def straddleTable : List (ℕ × ℕ × ℤ × ℤ) := [

  (29, 44921722841775178678, 452514531565844687598200709911505416156728095056, 452514531565844687598423319361174618301941350827),
  (30, 216094931644354075590, 468222494833793653790518966681453249912411092045, 468222494833793653790565242639542159910043255559),
  (31, 1039519780816419085340, 483930458101742619982826218523973059438886322903, 483930458101742619982835838350535807662875386421),
  (32, 5000586392683444083942, 499638421369691586175146710195863184524414702122, 499638421369691586175148709961333616431337341242),
  (33, 24055207733566829618814, 515346384637640552367460502527637839238893842503, 515346384637640552367460918238036633505794847186),
  (34, 115717032696746035207971, 531054347905589518559774049220934093885346814805, 531054347905589518559774135638635679843834310377),
  (35, 556654168380124831052861, 546762311173538484752087262933402163325952577106, 546762311173538484752087280897877358221568451812),
  (36, 2677772286012668764327834, 562470274441487450944400491873041950592643436147, 562470274441487450944400495607489443471315033838),
  (37, 12881363013239825393513743, 578178237709436417136713708628090592323127142155, 578178237709436417136713709404405955046910343289),
  (38, 61965505411193865680227662, 593886200977385383329026926218664235237022210332, 593886200977385383329026926380044343954630325556),
  (39, 298083662180634192880412831, 609594164245334349521340143130646754440978175550, 609594164245334349521340143164194383072634449204),
  (40, 1433924714555257815661323305, 625302127513283315713653360072064176016092360711, 625302127513283315713653360079038042843613757294),
  (41, 6897862405375266079326623760, 641010090781232281905966576994075497759534094653, 641010090781232281905966576995525222241165874536),
  (42, 33182011078068970778336238179, 656718054049181248098279793910576351289317858554, 656718054049181248098279793910877719400384800862),
  (43, 159621313745992507335205957676, 672426017317130214290593010827087948998503419287, 672426017317130214290593010827150597273757644607),
  (44, 767854719295070721658967028187, 688133980585079180482906227743509444421939234450, 688133980585079180482906227743522467718858188722),
  (45, 3693747759036437076475016586834, 703841943853028146675219444659917117273363756747, 703841943853028146675219444659919824550809959135),
  (46, 17768690045836236666262037597005, 719549907120977112867532661576316445308100418147, 719549907120977112867532661576317008095788998663),
  (47, 85475881554879414018715402080139, 735257870388926079059845878492714116317268388592, 735257870388926079059845878492714233309334666125),
  (48, 411179794837820933526705294630926, 750965833656875045252159095409111706557341567592, 750965833656875045252159095409111730877602741756),
  (49, 1977971102577311464864453048908214, 766673796924824011444472312325509237321586822971, 766673796924824011444472312325509242377272412586),
  (50, 9514985249151254181295949425130951, 782381760192772977636785529241906755336714505181, 782381760192772977636785529241906756387688283703),
  (51, 45771621321261079199824261755465562, 798089723460721943829098746158304269905646906715, 798089723460721943829098746158304270124122890540),
  (52, 220183349056037844981307390050320727, 813797686728670910021411963074701784464532557265, 813797686728670910021411963074701784509949252215),
  (53, 1059187020299268766225369121377049124, 829505649996619876213725179991099298902514378284, 829505649996619876213725179991099298911955581579),
  (54, 5095195203361721173969097077611548482, 845213613264568842406038396907496813326568167471, 845213613264568842406038396907496813328530800801),
  (55, 24510321277374714789768894469822453568, 860921576532517808598351613823894327747532552482, 860921576532517808598351613823894327747940543857),
  (56, 117906346105004850501424373418712479847, 876629539800466774790664830740291842168564746883, 876629539800466774790664830740291842168649559947)
]

private def straddleRowOk (row : ℕ × ℕ × ℤ × ℤ) : Bool :=
  let k := row.1
  let l := row.2.1
  let lhi := row.2.2.1
  let rlo := row.2.2.2
  let eps : ℤ := (scale / (4 * l * l) + 1 : ℕ)
  decide (1 ≤ l ∧
    2 * (lhi + eps + 3016403204675331978875316577968965406598997877) < (k : ℤ) * 31415926535897932384626433832795028841971693976 ∧
    (k : ℤ) * 31415926535897932384626433832795028841971693996 < 2 * (rlo + 3016403204675331978875316577968965406598997606))

private theorem straddleTable_ok : straddleTable.all straddleRowOk = true := by decide +kernel

private theorem straddle_mem_logs :
    straddleTable.all (fun row =>
      allLogRows.any (fun p => p.1 == row.2.1 && p.2.2 == row.2.2.1) &&
      allLogRows.any (fun p => p.1 == row.2.1 + 1 && p.2.1 == row.2.2.2)) = true := by
  decide +kernel

private theorem straddle_covers :
    ∀ k : ℕ, 29 ≤ k → k ≤ 56 → ∃ row ∈ straddleTable, row.1 = k := by
  have h : (List.range 28).all (fun i => straddleTable.any (fun row => row.1 == 29 + i)) = true := by
    decide +kernel
  intro k hk1 hk2
  have hi : k - 29 ∈ List.range 28 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp h (k - 29) hi
  obtain ⟨row, hmem, heq⟩ := List.any_eq_true.mp hany
  exact ⟨row, hmem, by have := eq_of_beq heq; omega⟩

theorem exclude_window : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1.H1 := by
  intro k hk1 hk2 n hn hlo hhi
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  change 1 / (6 * (n : ℝ) ^ 2) < (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) at hlo
  change (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) < 1 / (4 * (n : ℝ) ^ 2) at hhi
  obtain ⟨row, hmem, hk_eq⟩ := straddle_covers k hk1 hk2
  subst hk_eq
  let l := row.2.1
  let lhi := row.2.2.1
  let rlo := row.2.2.2
  have hrow := List.all_eq_true.mp straddleTable_ok row hmem
  unfold straddleRowOk at hrow
  dsimp only at hrow
  rcases of_decide_eq_true hrow with ⟨hl1, hleftI, hrightI⟩
  have hlogs := List.all_eq_true.mp straddle_mem_logs row hmem
  obtain ⟨hmem_l_any, hmem_r_any⟩ := Bool.and_eq_true_iff.mp hlogs
  obtain ⟨pl, hpl_mem, hpl_eq⟩ := List.any_eq_true.mp hmem_l_any
  obtain ⟨hpl1, hpl2⟩ := Bool.and_eq_true_iff.mp hpl_eq
  have hlog_l_hi : (scale : ℝ) * Real.log ((l : ℝ) + 1 / 2) ≤ (lhi : ℝ) := by
    have h := (log_of_mem hpl_mem).2
    rw [eq_of_beq hpl1, eq_of_beq hpl2] at h
    exact h
  obtain ⟨pr, hpr_mem, hpr_eq⟩ := List.any_eq_true.mp hmem_r_any
  obtain ⟨hpr1, hpr2⟩ := Bool.and_eq_true_iff.mp hpr_eq
  have hlog_r_lo : (rlo : ℝ) ≤ (scale : ℝ) * Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) := by
    have h := (log_of_mem hpr_mem).1
    rw [eq_of_beq hpr1, eq_of_beq hpr2] at h
    exact h
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds
  obtain ⟨hc_lo, hc_hi⟩ := phaseConst_bounds
  change (3016403204675331978875316577968965406598997606 : ℝ) ≤ (scale : ℝ) * c at hc_lo
  change (scale : ℝ) * c ≤ (3016403204675331978875316577968965406598997877 : ℝ) at hc_hi
  have hsc_pos : (0 : ℝ) < (scale : ℝ) := by unfold scale; positivity
  by_cases hnl : n ≤ l
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnlR : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hnl
    have hmono := log_plus_inv_sq_mono hn1 hnlR
    have heps : (scale : ℝ) * (1 / (4 * (l : ℝ) ^ 2)) ≤ ((scale / (4 * l * l) + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < 4 * (l : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        positivity
      rw [mul_one_div, div_le_iff₀ hden_pos]
      have hnat : scale ≤ (scale / (4 * l * l) + 1) * (4 * l * l) := by
        rw [Nat.add_one_mul]
        exact (Nat.lt_div_mul_add (by nlinarith : 0 < 4 * l * l)).le
      have hnatR : (scale : ℝ) ≤ ((scale / (4 * l * l) + 1 : ℕ) : ℝ) * (4 * (l : ℝ) * (l : ℝ)) := by
        exact_mod_cast hnat
      linarith [show (4 : ℝ) * (l : ℝ) ^ 2 = 4 * (l : ℝ) * (l : ℝ) by ring]
    have hleftR : 2 * ((lhi : ℝ) + ((scale / (4 * l * l) + 1 : ℕ) : ℝ) + (3016403204675331978875316577968965406598997877 : ℝ)) <
        (row.1 : ℝ) * (31415926535897932384626433832795028841971693976 : ℝ) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hleftI
      simpa only [l, lhi, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using h
    have hmul_hi := mul_lt_mul_of_pos_left hhi hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hmono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_lo hk_nn
    linarith only [hleftR, hlog_l_hi, heps, hc_hi, hmul_hi, hmul_mono, hkpi]
  · have hnr : l + 1 ≤ n := by omega
    have hnrR : ((l + 1 : ℕ) : ℝ) + 1 / 2 ≤ (n : ℝ) + 1 / 2 := by
      have : ((l + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnr
      linarith
    have hlog_mono : Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) ≤ Real.log ((n : ℝ) + 1 / 2) :=
      Real.log_le_log (by positivity) hnrR
    have hrightR : (row.1 : ℝ) * (31415926535897932384626433832795028841971693996 : ℝ) <
        2 * ((rlo : ℝ) + (3016403204675331978875316577968965406598997606 : ℝ)) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hrightI
      push_cast at h
      exact h
    have hpos_gap : (0 : ℝ) < 1 / (6 * (n : ℝ) ^ 2) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hmul_lo := mul_lt_mul_of_pos_left (hpos_gap.trans hlo) hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hlog_mono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_hi hk_nn
    linarith only [hrightR, hlog_r_lo, hc_lo, hmul_lo, hmul_mono, hkpi]

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1.H1 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H1.exclude_window

