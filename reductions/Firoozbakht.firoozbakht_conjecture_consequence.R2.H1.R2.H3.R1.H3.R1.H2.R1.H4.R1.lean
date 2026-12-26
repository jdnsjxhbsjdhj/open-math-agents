import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1

open Real
open scoped BigOperators

private theorem logRatioUpper {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
        x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  linarith only [Real.log_div_le_sum_range_add hx₀ hx₁ n]

private theorem logTwoUpper : Real.log 2 ≤ 0.69314718055994531 := by
  have h := logRatioUpper (x := 1 / 3) (by norm_num) (by norm_num) 20
  have he : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [he] at h
  refine h.trans ?_
  norm_num [Finset.sum_range_succ]

private noncomputable def primitive (z : ℝ) : ℝ :=
  z ^ 2 / (4 * Real.pi) * Real.log (z / (2 * Real.pi)) -
    3 * z ^ 2 / (8 * Real.pi) + 7 / 8 * z

-- Factor the difference before bounding the logarithms.
private theorem primitive_sub_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    primitive b - primitive a =
      ((b ^ 2 - a ^ 2) * (Real.log (a / (2 * Real.pi)) - 3 / 2) +
        b ^ 2 * Real.log (b / a)) / (4 * Real.pi) + (7 / 8 : ℝ) * (b - a) := by
  have hf : b / (2 * Real.pi) = b / a * (a / (2 * Real.pi)) := by
    field_simp [ha.ne']
  unfold primitive
  rw [hf, Real.log_mul (div_pos hb ha).ne' (div_pos ha (by positivity)).ne']
  field_simp [Real.pi_ne_zero]
  ring

private theorem logQuotientUpper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let x := (b - a) / (b + a)
    Real.log (b / a) ≤ 2 * (x + x ^ 3 / (1 - x ^ 2)) := by
  intro x
  have hs : 0 < b + a := by linarith
  have hx₀ : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) hs.le
  have hx₁ : x < 1 := (div_lt_one hs).mpr (by linarith)
  have he : (1 + x) / (1 - x) = b / a := by
    have h₁ : 1 - x = 2 * a / (b + a) := by
      dsimp [x]
      field_simp [hs.ne']
      ring
    have h₂ : 1 + x = 2 * b / (b + a) := by
      dsimp [x]
      field_simp [hs.ne']
      ring
    rw [h₁, h₂]
    field_simp [ha.ne', hs.ne']
  have h := logRatioUpper hx₀ hx₁ 1
  rw [he] at h
  simpa [Finset.sum_range_succ] using h

-- Platt and Trudgian, arXiv:2004.09765, Theorem 1.
private def anchor : ℝ := 3000175332800

-- Reduce the large logarithm to log 2 and a logarithm near 1.
private theorem logAnchorUpper :
    Real.log (anchor / (2 * Real.pi)) ≤ 26.89181478074618 := by
  let x : ℝ := 0.26930187900872617
  have hx₀ : 0 ≤ x := by norm_num [x]
  have hx₁ : x < 1 := by norm_num [x]
  have hlog := logRatioUpper hx₀ hx₁ 20
  have hscaled : Real.log ((1 + x) / (1 - x)) ≤ 0.55222191946825773 :=
    hlog.trans (by norm_num [x, Finset.sum_range_succ])
  have hπ : 0 < Real.pi := Real.pi_pos
  have hbound : anchor / (2 * Real.pi) ≤ (2 : ℝ)^38 * ((1 + x) / (1 - x)) := by
    have hden : (0 : ℝ) < 2 * 3.14159265358979323846 := by norm_num
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ anchor by norm_num [anchor]) hden
      (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num : (0 : ℝ) ≤ 2))
    exact hdiv.trans (by norm_num [anchor, x])
  have hupper := Real.log_le_log (by positivity : 0 < (3000175332800 : ℝ) / (2 * Real.pi)) hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hupper
  norm_num [anchor, x] at hupper hscaled ⊢
  linarith only [hupper, hscaled, logTwoUpper]

private theorem logEndpointUpper {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2 ^ 42) :
    4 + (3 / 5 : ℝ) * Real.log b ≤ 22 := by
  have h := Real.log_le_log hb hb'
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, logTwoUpper]

private noncomputable def numUpper (b : ℝ) : ℝ :=
  let x := (b - anchor) / (b + anchor)
  (b ^ 2 - anchor ^ 2) * (26.89181478074618 - 3 / 2) +
    b ^ 2 * (2 * (x + x ^ 3 / (1 - x ^ 2)))

private theorem primitive_sub_upper {b : ℝ} (hb : anchor ≤ b) (hnum : 0 ≤ numUpper b) :
    primitive b - primitive anchor ≤
      numUpper b / (4 * 3.14159265358979323846) + (7 / 8 : ℝ) * (b - anchor) := by
  have ha : 0 < anchor := by norm_num [anchor]
  have hb₀ := ha.trans_le hb
  rw [primitive_sub_eq ha hb₀]
  have hlog := logQuotientUpper ha hb
  have hnum' : (b ^ 2 - anchor ^ 2) * (Real.log (anchor / (2 * Real.pi)) - 3 / 2) +
      b ^ 2 * Real.log (b / anchor) ≤ numUpper b := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right logAnchorUpper _)
        (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hb 2))
    · exact mul_le_mul_of_nonneg_left hlog (sq_nonneg b)
  apply add_le_add_left
  refine (div_le_div_of_nonneg_right hnum' (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left hnum (by norm_num)
    (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num))

private noncomputable def pick (f : ℝ → ℝ) (prior left right : ℝ) : ℝ :=
  if f prior * f left < 0 then left else right

private theorem pick_end (f : ℝ → ℝ) (prior left right : ℝ) :
    pick f prior left right = left ∨ pick f prior left right = right := by
  unfold pick
  split <;> simp

private theorem pick_cross {f : ℝ → ℝ} {prior left right : ℝ}
    (hp : f prior ≠ 0) (hz : f left * f right < 0) :
    f prior * f (pick f prior left right) < 0 := by
  unfold pick
  split
  · assumption
  · rename_i hh
    rcases mul_neg_iff.mp hz with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases lt_or_gt_of_ne hp with hp' | hp'
      · exact (hh (mul_neg_of_neg_of_pos hp' hl)).elim
      · exact mul_neg_of_pos_of_neg hp' hr
    · rcases lt_or_gt_of_ne hp with hp' | hp'
      · exact mul_neg_of_neg_of_pos hp' hr
      · exact (hh (mul_neg_of_pos_of_neg hp' hl)).elim

private noncomputable def samplesFromBrackets {k : ℕ} (hk : 0 < k)
    (f : ℝ → ℝ) (l r : Fin k → ℝ) : ℕ → ℝ
  | 0 => l ⟨0, hk⟩
  | i + 1 => if hi : i < k then
      pick f (samplesFromBrackets hk f l r i) (l ⟨i, hi⟩) (r ⟨i, hi⟩)
    else l ⟨0, hk⟩

private theorem chainFromBrackets {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ} {a : ℝ}
    {l r : Fin k → ℝ} (h0 : 0 < l ⟨0, hk⟩) (hend : ∀ i, r i ≤ a)
    (hwidth : ∀ i, l i < r i) (horder : ∀ i j, i < j → r i < l j)
    (hcross : ∀ i, f (l i) * f (r i) < 0) :
    ∃ t : Fin (k + 1) → ℝ, 0 < t 0 ∧ t (Fin.last k) ≤ a ∧ StrictMono t ∧
      ∀ j : Fin k, f (t j.castSucc) * f (t j.succ) < 0 := by
  let s := samplesFromBrackets hk f l r
  have next (i : ℕ) (hi : i < k) :
      s (i + 1) = pick f (s i) (l ⟨i, hi⟩) (r ⟨i, hi⟩) := by
    simp only [s, samplesFromBrackets, dif_pos hi]
  have next_end (i : ℕ) (hi : i < k) : s (i + 1) = l ⟨i, hi⟩ ∨ s (i + 1) = r ⟨i, hi⟩ := by
    rw [next i hi]
    exact pick_end _ _ _ _
  have s0 : s 0 = l ⟨0, hk⟩ := rfl
  have nonzero (i : ℕ) (hi : i ≤ k) : f (s i) ≠ 0 := by
    cases i with
    | zero => exact left_ne_zero_of_mul (ne_of_lt (hcross ⟨0, hk⟩))
    | succ i =>
      have hi' : i < k := by omega
      rcases next_end i hi' with he | he
      · rw [he]
        exact left_ne_zero_of_mul (ne_of_lt (hcross ⟨i, hi'⟩))
      · rw [he]
        exact right_ne_zero_of_mul (ne_of_lt (hcross ⟨i, hi'⟩))
  refine ⟨fun j => s j.val, h0, ?_, ?_, ?_⟩
  · have hi : k - 1 < k := by omega
    have he : k - 1 + 1 = k := by omega
    have hlast : s (k - 1 + 1) ≤ a := by
      rcases next_end (k - 1) hi with h | h
      · rw [h]
        exact (hwidth _).le.trans (hend _)
      · rw [h]
        exact hend _
    simpa only [he, Fin.val_last] using hlast
  · refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro j
    change s j.val < s (j.val + 1)
    obtain ⟨i, hi⟩ := j
    change s i < s (i + 1)
    cases i with
    | zero =>
      rw [next 0 hi]
      dsimp [pick]
      rw [s0, if_neg (not_lt_of_ge (mul_self_nonneg _))]
      exact hwidth _
    | succ i =>
      have hi' : i < k := by omega
      have ordered : r ⟨i, hi'⟩ < l ⟨i + 1, hi⟩ := horder _ _ (Nat.lt_succ_self i)
      have hp : s (i + 1) ≤ r ⟨i, hi'⟩ := by
        rcases next_end i hi' with h | h
        · rw [h]
          exact (hwidth _).le
        · rw [h]
      rcases next_end (i + 1) hi with h | h
      · rw [h]
        exact hp.trans_lt ordered
      · rw [h]
        exact hp.trans_lt (ordered.trans (hwidth _))
  · intro j
    change f (s j.val) * f (s (j.val + 1)) < 0
    rw [next j.val j.isLt]
    exact pick_cross (nonzero j.val j.isLt.le) (hcross j)

private def prefixCount : ℕ := 12363153437138

private def zoneSize : ℕ := 99

-- Ordered dyadic offsets in units of 1/65536.
private def offsets : List ℕ :=
  [0, 18844, 28544, 46244, 65338, 81860, 89859, 122127, 130980, 154068, 169236, 177366,
    187456, 209768, 228648, 243335, 250551, 258720, 274968, 299740, 318916, 323908, 347458, 355356,
    370214, 397720, 413593, 418246, 438164, 447418, 459156, 484043, 502752, 508320, 515187, 543226,
    556588, 581195, 585350, 602016, 608837, 638032, 646121, 657900, 675601, 696048, 700152, 723468,
    731242, 747605, 769829, 791020, 802906, 829073, 847828, 857286, 874051, 883884, 897143, 914740,
    925809, 939264, 957908, 973201, 981456, 1011250, 1017209, 1029576, 1042984, 1063581, 1071246, 1085219,
    1108094, 1116875, 1127056, 1156704, 1171994, 1183932, 1207908, 1216842, 1228714, 1238756, 1263832, 1271716,
    1282573, 1311838, 1318083, 1339847, 1357516, 1369776, 1393174, 1400788, 1416998, 1440557, 1447151, 1461165,
    1480301, 1485395, 1498365, 1528895]

private def zoneOffset (i : ℕ) : ℕ := offsets[i]?.getD 0

private noncomputable def sample (i : Fin (zoneSize + 1)) : ℝ :=
  anchor + (zoneOffset i.val : ℝ) / 65536

private noncomputable def endpoint : ℝ := anchor + (1528895 : ℝ) / 65536

private theorem sample_first : sample 0 = anchor := by
  change anchor + ((0 : ℕ) : ℝ) / 65536 = anchor
  simp

private theorem sample_last : sample (Fin.last zoneSize) = endpoint := by
  change anchor + ((1528895 : ℕ) : ℝ) / 65536 = anchor + (1528895 : ℝ) / 65536
  norm_num


private theorem offsets_increasing_0 (i : Fin 50) :
    zoneOffset (0 + i.val) < zoneOffset (0 + i.val + 1) :=
  (by decide +kernel : ∀ j : Fin 50,
    zoneOffset (0 + j.val) < zoneOffset (0 + j.val + 1)) i


private theorem offsets_increasing_50 (i : Fin 49) :
    zoneOffset (50 + i.val) < zoneOffset (50 + i.val + 1) :=
  (by decide +kernel : ∀ j : Fin 49,
    zoneOffset (50 + j.val) < zoneOffset (50 + j.val + 1)) i


private theorem offset_lt_succ (i : ℕ) (hi : i < zoneSize) :
    zoneOffset i < zoneOffset (i + 1) := by
  change i < 99 at hi
  by_cases h : i < 50
  · have hi' : i - 0 < 50 := by omega
    have heq : 0 + (i - 0) = i := by omega
    have hstep := offsets_increasing_0 ⟨i - 0, hi'⟩
    simpa only [heq] using hstep
  · have hi' : i - 50 < 49 := by omega
    have heq : 50 + (i - 50) = i := by omega
    have hstep := offsets_increasing_50 ⟨i - 50, hi'⟩
    simpa only [heq] using hstep

private theorem sample_mono : StrictMono sample := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hi := offset_lt_succ i.val i.isLt
  have hi' : (zoneOffset i.val : ℝ) < (zoneOffset (i.val + 1) : ℝ) := by exact_mod_cast hi
  exact add_lt_add_right (div_lt_div_of_pos_right hi' (by norm_num : (0 : ℝ) < 65536)) _

private def stepAt (i : ℕ) : ℕ :=
  i * (zoneOffset (i + 1) - zoneOffset i)


private theorem step_0 :
    (∑ i ∈ Finset.range 50, stepAt (0 + i)) = 18690137 := by
  decide +kernel


private theorem step_50 :
    (∑ i ∈ Finset.range 49, stepAt (50 + i)) = 56247676 := by
  decide +kernel


private theorem step_total :
    (∑ i ∈ Finset.range zoneSize, stepAt i) = 74937813 := by
  have total_50 : (∑ i ∈ Finset.range 50, stepAt i) = 18690137 := by
    simpa only [zero_add] using step_0
  have total_99 : (∑ i ∈ Finset.range 99, stepAt i) = 74937813 := by
    calc
      _ = (∑ i ∈ Finset.range 50, stepAt i) +
          (∑ i ∈ Finset.range 49, stepAt (50 + i)) :=
        Finset.sum_range_add stepAt 50 49
      _ = _ := by rw [total_50, step_50]
  exact total_99


private theorem sample_step :
    (∑ j : Fin zoneSize, (j.val : ℝ) * (sample j.succ - sample j.castSucc)) =
      (74937813 : ℝ) / 65536 := by
  have hterm (j : Fin zoneSize) :
      (j.val : ℝ) * (sample j.succ - sample j.castSucc) =
        (stepAt j.val : ℝ) / 65536 := by
    have hle := (offset_lt_succ j.val j.isLt).le
    unfold sample stepAt
    rw [Nat.cast_mul, Nat.cast_sub hle]
    change (j.val : ℝ) * ((anchor + (zoneOffset (j.val + 1) : ℝ) / 65536) -
      (anchor + (zoneOffset j.val : ℝ) / 65536)) =
      (j.val : ℝ) * ((zoneOffset (j.val + 1) : ℝ) - (zoneOffset j.val : ℝ)) / 65536
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range, step_total]
  norm_num

private theorem zone_excess :
    4 + (3 / 5 : ℝ) * Real.log endpoint <
      ((prefixCount : ℝ) + 1) * (endpoint - anchor) +
      (∑ j : Fin zoneSize, (j.val : ℝ) * (sample j.succ - sample j.castSucc)) -
      (primitive endpoint - primitive anchor) := by
  have hlog := logEndpointUpper (b := endpoint) (by norm_num [endpoint, anchor])
    (by norm_num [endpoint, anchor])
  have hprim := primitive_sub_upper (b := endpoint) (by unfold endpoint; linarith)
    (by norm_num [numUpper, endpoint, anchor])
  rw [sample_step]
  refine hlog.trans_lt ?_
  refine lt_of_lt_of_le ?_ (sub_le_sub_left hprim _)
  norm_num [numUpper, endpoint, anchor, prefixCount]

private noncomputable def hardy (t : ℝ) : ℝ :=
  (Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) /
    ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ *
    riemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re

private theorem prefix_pos : 0 < prefixCount := by norm_num [prefixCount]

/-- Ordered sign-change brackets through the Platt and Trudgian endpoint. -/
def H1 : Prop :=
  ∃ l r : Fin prefixCount → ℝ,
    0 < l ⟨0, prefix_pos⟩ ∧
    (∀ i, r i ≤ anchor) ∧
    (∀ i, l i < r i) ∧
    (∀ i j, i < j → r i < l j) ∧
    (∀ i, hardy (l i) * hardy (r i) < 0)

/-- Signs at the fixed dyadic samples immediately above the endpoint. -/
def H2 : Prop :=
  ∀ j : Fin zoneSize, hardy (sample j.castSucc) * hardy (sample j.succ) < 0

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1.H4 := by
  intro hprefix hzone
  obtain ⟨l, r, hfirst, hlast, hwidth, horder, hcross⟩ := hprefix
  obtain ⟨t, ht0, htlast, htmono, htsign⟩ :=
    chainFromBrackets prefix_pos hfirst hlast hwidth horder hcross
  have hEnd : anchor < endpoint := by unfold endpoint; linarith
  unfold OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1.H4
  exact ⟨anchor, by norm_num [anchor], prefixCount, t, ht0, htlast, htmono, htsign,
    endpoint, hEnd, zoneSize, sample, sample_first, sample_last, sample_mono, hzone, zone_excess⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1
