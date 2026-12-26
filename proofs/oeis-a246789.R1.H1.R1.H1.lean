import OMAReductions.R_oeis_a246789_R1_H1_R1

/-!
# Proof of `oeis-a246789.R1.H1.R1.H1`

Proves the explicit Dusart prime band
`k * (log k + log (log k) - 1) ≤ prime k ≤ k * (log k + log (log k) - 1 / 2)`
for all integers `30 ≤ k ≤ 330`.

1. Proves rational arctanh/Pade bounds on `Real.log ((1 + u) / (1 - u))` for `0 ≤ u < 1`
   via `monotoneOn_of_deriv_nonneg` and deduces `0.6931 ≤ log 2 ≤ 0.6932` from
   `2 = (5 / 4) ^ 3 * (128 / 125)`.
2. Translates those bounds into fixed-point `ℕ` arithmetic (scale `10000`) with explicit
   non-underflow guards, certifying `dusartCheck k p = true → DusartBound k p`.
3. Runs a chunked, structurally recursive prime scanner over odd integers in `[3, 2215)`
   verified against `smallOddPrimes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]`,
   simultaneously tracking `Nat.count Nat.Prime` and checking `dusartCheck` for all
   `30 ≤ k ≤ 330`.
-/

namespace OMA.R_oeis_a246789_R1_H1_R1.Sol

open OMA.S_oeis_a246789

private lemma two_u_add_cube_le_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 * u ^ 3 / 3 ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - (2 * t + 2 * t ^ 3 / 3)
  have hdg : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (2 * t ^ 4 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have hne1 : 1 + t ≠ 0 := ne_of_gt h1
    have hne2 : 1 - t ≠ 0 := ne_of_gt h2
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log hne1
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).log hne2
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y + 2 * y ^ 3 / 3) (2 + 2 * t ^ 2) t :=
      (((hasDerivAt_id t).const_mul 2).add
        (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).congr_deriv (by push_cast; ring)
    exact ((hd1.sub hd2).sub hd3).congr_deriv (by field_simp [hne1, hne2, hne]; ring)
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hdg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun t ht => (hdg t ⟨le_of_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hdg t ⟨le_of_lt ht.1, ht.2⟩).deriv]
      have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp only [g] at h0
  linarith

private lemma two_u_le_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  have h := two_u_add_cube_le_log hu0 hu1
  have hcube : 0 ≤ 2 * u ^ 3 / 3 := by positivity
  linarith

private lemma log_le_pade {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  let h : ℝ → ℝ := fun t =>
    2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - (Real.log (1 + t) - Real.log (1 - t))
  have hdh : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have hne1 : 1 + t ≠ 0 := ne_of_gt h1
    have hne2 : 1 - t ≠ 0 := ne_of_gt h2
    have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt hpos
    have hne3 : 3 * (1 - t ^ 2) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log hne1
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).log hne2
    have hnum : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (2 * (3 * t ^ 2)) t :=
      ((hasDerivAt_pow 3 t).const_mul 2).congr_deriv (by push_cast; ring)
    have hden : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2)) (3 * (-(2 * t))) t :=
      (((hasDerivAt_pow 2 t).const_sub 1).const_mul 3).congr_deriv (by push_cast; ring)
    have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 t :=
      ((hasDerivAt_id t).const_mul 2).congr_deriv (by push_cast; ring)
    exact ((hlin.add (hnum.div hden hne3)).sub (hd1.sub hd2)).congr_deriv
      (by field_simp [hne1, hne2, hne, hne3]; ring)
  have hmono : MonotoneOn h (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hdh t ht).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun t ht => (hdh t ⟨le_of_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hdh t ⟨le_of_lt ht.1, ht.2⟩).deriv]
      positivity
  have h0 : h 0 ≤ h u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at h0
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp only [h] at h0
  linarith

private lemma l1_le_log_div {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    2 * (a - b) / (a + b) ≤ Real.log (a / b) := by
  have hab : 0 < a + b := by linarith
  have hu0 : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) (le_of_lt hab)
  have hu1 : (a - b) / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have h := two_u_le_log hu0 hu1
  have h1 : (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b := by
    field_simp [ne_of_gt hb, ne_of_gt hab]
    ring
  rw [h1] at h
  simpa only [mul_div_assoc] using h

private lemma l1b_le_log_div {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    8 * (a - b) * (a ^ 2 + a * b + b ^ 2) / (3 * (a + b) ^ 3) ≤ Real.log (a / b) := by
  have hab : 0 < a + b := by linarith
  have hu0 : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) (le_of_lt hab)
  have hu1 : (a - b) / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have h := two_u_add_cube_le_log hu0 hu1
  have h1 : (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b := by
    field_simp [ne_of_gt hb, ne_of_gt hab]
    ring
  have h2 : 2 * ((a - b) / (a + b)) + 2 * ((a - b) / (a + b)) ^ 3 / 3 =
      8 * (a - b) * (a ^ 2 + a * b + b ^ 2) / (3 * (a + b) ^ 3) := by
    field_simp [ne_of_gt hab]
    ring
  rw [h1, h2] at h
  exact h

private lemma log_div_le_l2 {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Real.log (a / b) ≤ (a - b) * (a ^ 2 + 10 * a * b + b ^ 2) / (6 * a * b * (a + b)) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab : 0 < a + b := by linarith
  have hu0 : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) (le_of_lt hab)
  have hu1 : (a - b) / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have h := log_le_pade hu0 hu1
  have h1 : (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b := by
    field_simp [ne_of_gt hb, ne_of_gt hab]
    ring
  have h2 : 2 * ((a - b) / (a + b)) +
      2 * ((a - b) / (a + b)) ^ 3 / (3 * (1 - ((a - b) / (a + b)) ^ 2)) =
      (a - b) * (a ^ 2 + 10 * a * b + b ^ 2) / (6 * a * b * (a + b)) := by
    have hsub : 1 - ((a - b) / (a + b)) ^ 2 = 4 * a * b / (a + b) ^ 2 := by
      field_simp [ne_of_gt hab]
      ring
    rw [hsub]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hab]
    ring
  rw [h1, h2] at h
  exact h

private lemma log_two_bounds :
    (6931 : ℝ) / 10000 ≤ Real.log 2 ∧ Real.log 2 ≤ (6932 : ℝ) / 10000 := by
  have h2 : (2 : ℝ) = ((5 : ℝ) / 4) ^ 3 * (128 / 125) := by norm_num
  have hlog : Real.log 2 = 3 * Real.log ((5 : ℝ) / 4) + Real.log ((128 : ℝ) / 125) := by
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlo1 := l1b_le_log_div (a := (5 : ℝ)) (b := 4) (by norm_num) (by norm_num)
  have hlo2 := l1b_le_log_div (a := (128 : ℝ)) (b := 125) (by norm_num) (by norm_num)
  have hhi1 := log_div_le_l2 (a := (5 : ℝ)) (b := 4) (by norm_num) (by norm_num)
  have hhi2 := log_div_le_l2 (a := (128 : ℝ)) (b := 125) (by norm_num) (by norm_num)
  rw [hlog]
  constructor <;> norm_num at hlo1 hlo2 hhi1 hhi2 ⊢ <;> linarith

private def scale : ℕ := 10000
private def log2Lo : ℕ := 6931
private def log2Hi : ℕ := 6932

private def l1Floor (a b : ℕ) : ℕ := 2 * scale * (a - b) / (a + b)

private def l2Ceil (a b : ℕ) : ℕ :=
  scale * (a - b) * (a * a + 10 * a * b + b * b) / (6 * a * b * (a + b)) + 1

private lemma l1Floor_le_log {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (l1Floor a b : ℝ) / (scale : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  have hd_pos : 0 < a + b := by omega
  have hnat : l1Floor a b * (a + b) ≤ 2 * scale * (a - b) := Nat.div_mul_le_self _ _
  have hreal : (l1Floor a b : ℝ) * ((a : ℝ) + (b : ℝ)) ≤
      2 * (scale : ℝ) * ((a : ℝ) - (b : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub hba] at this
    exact this
  have hstep : (l1Floor a b : ℝ) / (scale : ℝ) ≤ 2 * ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) := by
    have hS : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
    have hab : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast hd_pos
    rw [div_le_div_iff₀ hS hab]
    linarith
  exact le_trans hstep (l1_le_log_div (by exact_mod_cast hb) (by exact_mod_cast hba))

private lemma log_le_l2Ceil {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    Real.log ((a : ℝ) / (b : ℝ)) ≤ (l2Ceil a b : ℝ) / (scale : ℝ) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hd_pos : 0 < 6 * a * b * (a + b) := by positivity
  have hnat : scale * (a - b) * (a * a + 10 * a * b + b * b) ≤
      l2Ceil a b * (6 * a * b * (a + b)) := by
    unfold l2Ceil
    have hmod := Nat.mod_lt (scale * (a - b) * (a * a + 10 * a * b + b * b)) hd_pos
    have hdiv := Nat.div_add_mod (scale * (a - b) * (a * a + 10 * a * b + b * b))
      (6 * a * b * (a + b))
    nlinarith
  have hreal : (scale : ℝ) * ((a : ℝ) - (b : ℝ)) *
      ((a : ℝ) ^ 2 + 10 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤
      (l2Ceil a b : ℝ) * (6 * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))) := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub hba] at this
    nlinarith
  have hstep : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) ^ 2 + 10 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) /
      (6 * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))) ≤ (l2Ceil a b : ℝ) / (scale : ℝ) := by
    have hS : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
    have hden : (0 : ℝ) < 6 * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by exact_mod_cast hd_pos
    rw [div_le_div_iff₀ hden hS]
    linarith
  exact le_trans (log_div_le_l2 (by exact_mod_cast hb) (by exact_mod_cast hba)) hstep

private def logDivLo (m a b : ℕ) : ℕ :=
  if b ≤ a then m * log2Lo + l1Floor a b else m * log2Lo - l2Ceil b a

private def logDivHi (m a b : ℕ) : ℕ :=
  if b ≤ a then m * log2Hi + l2Ceil a b else m * log2Hi - l1Floor b a

private def noUnderLo (m a b : ℕ) : Bool :=
  if b ≤ a then true else l2Ceil b a ≤ m * log2Lo

private def noUnderHi (m a b : ℕ) : Bool :=
  if b ≤ a then true else l1Floor b a ≤ m * log2Hi

private lemma logDivLo_le {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hno : noUnderLo m a b = true) :
    (logDivLo m a b : ℝ) / (scale : ℝ) ≤ (m : ℝ) * Real.log 2 + Real.log ((a : ℝ) / (b : ℝ)) := by
  have hS : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hl2 : (log2Lo : ℝ) / (scale : ℝ) ≤ Real.log 2 := by
    have := log_two_bounds.1
    norm_num [log2Lo, scale] at this ⊢
    exact this
  have hm : (m : ℝ) * ((log2Lo : ℝ) / (scale : ℝ)) ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg m)
  unfold logDivLo
  unfold noUnderLo at hno
  split_ifs with hba
  · have h1 := l1Floor_le_log hb hba
    push_cast
    rw [add_div, mul_div_assoc]
    linarith
  · have hle : l2Ceil b a ≤ m * log2Lo := by simpa [hba] using hno
    have hab : a ≤ b := by omega
    have h1 := log_le_l2Ceil ha hab
    have hneg : Real.log ((a : ℝ) / (b : ℝ)) = -Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [Nat.cast_sub hle, Nat.cast_mul, sub_div, mul_div_assoc, hneg]
    linarith

private lemma le_logDivHi {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hno : noUnderHi m a b = true) :
    (m : ℝ) * Real.log 2 + Real.log ((a : ℝ) / (b : ℝ)) ≤ (logDivHi m a b : ℝ) / (scale : ℝ) := by
  have hS : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hl2 : Real.log 2 ≤ (log2Hi : ℝ) / (scale : ℝ) := by
    have := log_two_bounds.2
    norm_num [log2Hi, scale] at this ⊢
    exact this
  have hm : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * ((log2Hi : ℝ) / (scale : ℝ)) :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg m)
  unfold logDivHi
  unfold noUnderHi at hno
  split_ifs with hba
  · have h1 := log_le_l2Ceil hb hba
    push_cast
    rw [add_div, mul_div_assoc]
    linarith
  · have hle : l1Floor b a ≤ m * log2Hi := by simpa [hba] using hno
    have hab : a ≤ b := by omega
    have h1 := l1Floor_le_log ha hab
    have hneg : Real.log ((a : ℝ) / (b : ℝ)) = -Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [Nat.cast_sub hle, Nat.cast_mul, sub_div, mul_div_assoc, hneg]
    linarith

private def pow2Idx (k : ℕ) : ℕ × ℕ :=
  if k ≤ 45 then (5, 32)
  else if k ≤ 90 then (6, 64)
  else if k ≤ 180 then (7, 128)
  else (8, 256)

private lemma pow2Idx_spec (k : ℕ) : (pow2Idx k).2 = 2 ^ (pow2Idx k).1 := by
  unfold pow2Idx
  split_ifs <;> norm_num

private def DusartBound (k p : ℕ) : Prop :=
  (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1) ≤ (p : ℝ) ∧
  (p : ℝ) ≤ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2)

private def dusartCheck (k p : ℕ) : Bool :=
  let mq := pow2Idx k
  let m := mq.1
  let q := mq.2
  let lkLo := logDivLo m k q
  let lkHi := logDivHi m k q
  let llkLo := logDivLo 2 lkLo (4 * scale)
  let llkHi := logDivHi 2 lkHi (4 * scale)
  noUnderLo m k q &&
  noUnderHi m k q &&
  (0 < lkLo) &&
  (0 < lkHi) &&
  noUnderLo 2 lkLo (4 * scale) &&
  noUnderHi 2 lkHi (4 * scale) &&
  (scale ≤ lkHi + llkHi) &&
  (scale / 2 ≤ lkLo + llkLo) &&
  (k * (lkHi + llkHi - scale) ≤ scale * p) &&
  (scale * p ≤ k * (lkLo + llkLo - scale / 2))

private lemma log_eq_pow2_add_div {m a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : q = 2 ^ m) :
    Real.log ((a : ℝ) / (b : ℝ)) =
      (m : ℝ) * Real.log 2 + Real.log ((a : ℝ) / ((q * b : ℕ) : ℝ)) := by
  have hqb_pos : (0 : ℝ) < (q * b : ℕ) := by
    have hq_pos : 0 < q := by rw [hq]; positivity
    exact_mod_cast Nat.mul_pos hq_pos hb
  have hmul : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ m * ((a : ℝ) / ((q * b : ℕ) : ℝ)) := by
    have hqR : (q : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hq
    rw [Nat.cast_mul, hqR]
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have h2R : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hbR, h2R]
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [hmul, Real.log_mul (by positivity) (ne_of_gt (div_pos haR hqb_pos)), Real.log_pow]

private lemma dusartCheck_sound {k p : ℕ} (hk : 1 ≤ k) (h : dusartCheck k p = true) :
    DusartBound k p := by
  unfold dusartCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hno1, hno2⟩, hlkLoPos⟩, hlkHiPos⟩, hno3⟩, hno4⟩,
    hsub1⟩, hsub2⟩, hloNat⟩, hhiNat⟩
  have hS : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  set mq := pow2Idx k
  set m := mq.1
  set q := mq.2
  have hq : q = 2 ^ m := pow2Idx_spec k
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hk_pos : 0 < k := by omega
  have hlogk_eq : Real.log (k : ℝ) = (m : ℝ) * Real.log 2 + Real.log ((k : ℝ) / (q : ℝ)) := by
    have := log_eq_pow2_add_div (m := m) (a := k) (b := 1) (q := q) hk_pos (by norm_num) hq
    simpa using this
  have hlk_lo : (logDivLo m k q : ℝ) / (scale : ℝ) ≤ Real.log (k : ℝ) := by
    rw [hlogk_eq]; exact logDivLo_le hk_pos hq_pos hno1
  have hlk_hi : Real.log (k : ℝ) ≤ (logDivHi m k q : ℝ) / (scale : ℝ) := by
    rw [hlogk_eq]; exact le_logDivHi hk_pos hq_pos hno2
  have hlkLo_rpos : (0 : ℝ) < (logDivLo m k q : ℝ) / (scale : ℝ) :=
    div_pos (by exact_mod_cast hlkLoPos) hS
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlkLo_rpos hlk_lo
  have h4S_pos : 0 < 4 * scale := by norm_num [scale]
  have hllk_lo : (logDivLo 2 (logDivLo m k q) (4 * scale) : ℝ) / (scale : ℝ) ≤
      Real.log (Real.log (k : ℝ)) := by
    have h1 := logDivLo_le hlkLoPos h4S_pos hno3
    push_cast at h1
    have h2 : Real.log ((logDivLo m k q : ℝ) / (scale : ℝ)) =
        (2 : ℝ) * Real.log 2 + Real.log ((logDivLo m k q : ℝ) / (4 * (scale : ℝ))) := by
      have := log_eq_pow2_add_div (m := 2) (a := logDivLo m k q) (b := scale) (q := 4)
        hlkLoPos (by norm_num [scale]) (by norm_num)
      push_cast at this
      exact this
    exact le_trans (by rwa [h2]) (Real.log_le_log hlkLo_rpos hlk_lo)
  have hllk_hi : Real.log (Real.log (k : ℝ)) ≤
      (logDivHi 2 (logDivHi m k q) (4 * scale) : ℝ) / (scale : ℝ) := by
    have h1 := le_logDivHi hlkHiPos h4S_pos hno4
    push_cast at h1
    have h2 : Real.log ((logDivHi m k q : ℝ) / (scale : ℝ)) =
        (2 : ℝ) * Real.log 2 + Real.log ((logDivHi m k q : ℝ) / (4 * (scale : ℝ))) := by
      have := log_eq_pow2_add_div (m := 2) (a := logDivHi m k q) (b := scale) (q := 4)
        hlkHiPos (by norm_num [scale]) (by norm_num)
      push_cast at this
      exact this
    exact le_trans (Real.log_le_log hlogk_pos hlk_hi) (by rwa [h2])
  have hhalf : ((scale / 2 : ℕ) : ℝ) / (scale : ℝ) = (1 : ℝ) / 2 := by norm_num [scale]
  constructor
  · have hcast : (k : ℝ) * ((logDivHi m k q : ℝ) + (logDivHi 2 (logDivHi m k q) (4 * scale) : ℝ) -
        (scale : ℝ)) ≤ (scale : ℝ) * (p : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hloNat
      push_cast [Nat.cast_sub hsub1] at this
      exact this
    have hsum : Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 ≤
        ((logDivHi m k q : ℝ) + (logDivHi 2 (logDivHi m k q) (4 * scale) : ℝ) - (scale : ℝ)) /
          (scale : ℝ) := by
      rw [sub_div, add_div, div_self (ne_of_gt hS)]
      linarith
    have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_left hsum hkR
    have hstep : (k : ℝ) * ((logDivHi m k q : ℝ) + (logDivHi 2 (logDivHi m k q) (4 * scale) : ℝ) -
        (scale : ℝ)) / (scale : ℝ) ≤ (p : ℝ) := (div_le_iff₀ hS).mpr (by linarith)
    rw [mul_div_assoc] at hstep
    linarith
  · have hcast : (scale : ℝ) * (p : ℝ) ≤
        (k : ℝ) * ((logDivLo m k q : ℝ) + (logDivLo 2 (logDivLo m k q) (4 * scale) : ℝ) -
          ((scale / 2 : ℕ) : ℝ)) := by
      have := (Nat.cast_le (α := ℝ)).mpr hhiNat
      push_cast [Nat.cast_sub hsub2] at this
      exact this
    have hsum : ((logDivLo m k q : ℝ) + (logDivLo 2 (logDivLo m k q) (4 * scale) : ℝ) -
        ((scale / 2 : ℕ) : ℝ)) / (scale : ℝ) ≤
        Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2 := by
      rw [sub_div, add_div, hhalf]
      linarith
    have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_left hsum hkR
    have hstep : (p : ℝ) ≤ (k : ℝ) * ((logDivLo m k q : ℝ) +
        (logDivLo 2 (logDivLo m k q) (4 * scale) : ℝ) - ((scale / 2 : ℕ) : ℝ)) / (scale : ℝ) :=
      (le_div_iff₀ hS).mpr (by linarith)
    rw [mul_div_assoc] at hstep
    linarith

private def smallOddPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma smallOddPrimes_ge_two : ∀ d ∈ smallOddPrimes, 2 ≤ d := by decide

private lemma smallOddPrimes_sorted : smallOddPrimes.Pairwise (· ≤ ·) := by decide

private lemma prime_mem_smallOddPrimes {q : ℕ} (hq : q ≤ 47) (h2 : q ≠ 2) (hp : q.Prime) :
    q ∈ smallOddPrimes := by
  have haux : ∀ n : Fin 48,
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨
      (2 < n.val ∧ n.val % 2 = 0) ∨ (3 < n.val ∧ n.val % 3 = 0) ∨
      (5 < n.val ∧ n.val % 5 = 0) ∨ (7 < n.val ∧ n.val % 7 = 0) ∨
      n.val ∈ smallOddPrimes := by decide
  have hcases := haux ⟨q, by omega⟩
  dsimp only at hcases
  rcases hcases with h0 | h1 | h2' | ⟨gt, md⟩ | ⟨gt, md⟩ | ⟨gt, md⟩ | ⟨gt, md⟩ | hmem
  · subst h0; exact absurd hp Nat.not_prime_zero
  · subst h1; exact absurd hp Nat.not_prime_one
  · exact absurd h2' h2
  · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero md) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero md) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero md) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero md) with h | h <;> omega
  · exact hmem

private def hasDivIn (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => if decide (d < n ∧ n % d = 0) then true else hasDivIn n ds

private lemma hasDivIn_spec {n : ℕ} {ds : List ℕ} (h : hasDivIn n ds = true) :
    ∃ d ∈ ds, d < n ∧ n % d = 0 := by
  induction ds with
  | nil => simp [hasDivIn] at h
  | cons a rest ih =>
    unfold hasDivIn at h
    split_ifs at h with hd
    · rw [decide_eq_true_eq] at hd
      exact ⟨a, by simp, hd⟩
    · rcases ih h with ⟨d, hmem, hlt, hmod⟩
      exact ⟨d, by simp [hmem], hlt, hmod⟩

private lemma not_prime_of_hasDivIn {n : ℕ} (h : hasDivIn n smallOddPrimes = true) :
    ¬ n.Prime := by
  rcases hasDivIn_spec h with ⟨d, hmem, hlt, hmod⟩
  have hge : 2 ≤ d := smallOddPrimes_ge_two d hmem
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def noDivIn (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    if decide (d * d ≤ n) then decide (n % d ≠ 0) && noDivIn n ds else true

private lemma noDivIn_spec {n : ℕ} {ds : List ℕ}
    (hsorted : ds.Pairwise (· ≤ ·)) (h : noDivIn n ds = true) :
    ∀ d ∈ ds, d * d ≤ n → n % d ≠ 0 := by
  induction ds with
  | nil => intro d hd; simp at hd
  | cons a rest ih =>
    unfold noDivIn at h
    rw [List.pairwise_cons] at hsorted
    split_ifs at h with hle
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro d hd hdsq
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact h.1
      · exact ih hsorted.2 h.2 d hmem hdsq
    · rw [decide_eq_true_eq] at hle
      intro d hd hdsq
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact absurd hdsq hle
      · have had : a ≤ d := hsorted.1 d hmem
        have : a * a ≤ d * d := Nat.mul_le_mul had had
        omega

private lemma prime_of_noDivIn {n : ℕ} (h3 : 3 ≤ n) (hhi : n ≤ 2215) (hodd : n % 2 = 1)
    (h : noDivIn n smallOddPrimes = true) : n.Prime := by
  by_contra hnp
  set q := n.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hqle : q ≤ 47 := by nlinarith
  have hqne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqdvd
    have := Nat.mod_eq_zero_of_dvd hqdvd
    omega
  have hmem : q ∈ smallOddPrimes := prime_mem_smallOddPrimes hqle hqne2 hqp
  have hnd : n % q ≠ 0 := noDivIn_spec smallOddPrimes_sorted h q hmem (by nlinarith)
  exact hnd (Nat.mod_eq_zero_of_dvd hqdvd)

private def checkBound (k p : ℕ) : Bool :=
  if decide (30 ≤ k ∧ k ≤ 330) then dusartCheck k p else true

private def scanRange : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, k => some k
  | fuel + 1, cur, k =>
    if hasDivIn cur smallOddPrimes then
      scanRange fuel (cur + 2) k
    else if noDivIn cur smallOddPrimes && checkBound k cur then
      scanRange fuel (cur + 2) (k + 1)
    else
      none

private lemma not_prime_even_ge_four {n : ℕ} (h4 : 4 ≤ n) (heven : n % 2 = 0) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero heven) with h1 | h2 <;> omega

private lemma scanRange_spec {fuel cur k kEnd : ℕ}
    (hodd : cur % 2 = 1) (h3 : 3 ≤ cur) (hhi : cur + 2 * fuel ≤ 2215)
    (hcnt : Nat.count Nat.Prime cur = k - 1) (hk : 1 ≤ k)
    (hscan : scanRange fuel cur k = some kEnd) :
    Nat.count Nat.Prime (cur + 2 * fuel) = kEnd - 1 ∧
    k ≤ kEnd ∧
    ∀ j, k ≤ j → j < kEnd → 30 ≤ j → j ≤ 330 → DusartBound j (prime j) := by
  induction fuel generalizing cur k with
  | zero =>
    simp only [scanRange, Option.some.injEq] at hscan
    subst hscan
    refine ⟨by simpa using hcnt, le_rfl, fun j h1 h2 => by omega⟩
  | succ fuel ih =>
    unfold scanRange at hscan
    have hnp_next : ¬ (cur + 1).Prime := not_prime_even_ge_four (by omega) (by omega)
    by_cases hdiv : hasDivIn cur smallOddPrimes = true
    · simp only [hdiv, ↓reduceIte] at hscan
      have hnp_cur : ¬ cur.Prime := not_prime_of_hasDivIn hdiv
      have hcnt2 : Nat.count Nat.Prime (cur + 2) = k - 1 := by
        rw [show cur + 2 = (cur + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
        simp only [hnp_cur, hnp_next, ↓reduceIte, Nat.add_zero, hcnt]
      have hres := ih (by omega) (by omega) (by omega) hcnt2 hk hscan
      exact ⟨by rw [show cur + 2 * (fuel + 1) = (cur + 2) + 2 * fuel by omega]; exact hres.1,
        hres.2.1, hres.2.2⟩
    · simp only [hdiv, Bool.false_eq_true, ↓reduceIte] at hscan
      split_ifs at hscan with hok
      simp only [Bool.and_eq_true] at hok
      have hp_cur : cur.Prime := prime_of_noDivIn h3 (by omega) hodd hok.1
      have hpk : prime k = cur := by
        unfold prime
        rw [← hcnt]
        exact Nat.nth_count hp_cur
      have hcnt2 : Nat.count Nat.Prime (cur + 2) = (k + 1) - 1 := by
        rw [show cur + 2 = (cur + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
        simp only [hp_cur, hnp_next, ↓reduceIte, Nat.add_zero, hcnt]
        omega
      have hres := ih (by omega) (by omega) (by omega) hcnt2 (by omega) hscan
      refine ⟨by rw [show cur + 2 * (fuel + 1) = (cur + 2) + 2 * fuel by omega]; exact hres.1,
        by omega, ?_⟩
      intro j hj1 hj2 hj30 hj330
      by_cases hjk : j = k
      · subst hjk
        have hchk := hok.2
        unfold checkBound at hchk
        simp only [hj30, hj330, and_self, decide_true, ↓reduceIte] at hchk
        rw [hpk]
        exact dusartCheck_sound hk hchk
      · exact hres.2.2 j (by omega) hj2 hj30 hj330

private lemma scan_c1 : scanRange 100 3 2 = some 47 := by rfl
private lemma scan_c2 : scanRange 100 203 47 = some 80 := by rfl
private lemma scan_c3 : scanRange 100 403 80 = some 111 := by rfl
private lemma scan_c4 : scanRange 100 603 111 = some 140 := by rfl
private lemma scan_c5 : scanRange 100 803 140 = some 169 := by rfl
private lemma scan_c6 : scanRange 100 1003 169 = some 198 := by rfl
private lemma scan_c7 : scanRange 100 1203 198 = some 223 := by rfl
private lemma scan_c8 : scanRange 100 1403 223 = some 253 := by rfl
private lemma scan_c9 : scanRange 100 1603 253 = some 280 := by rfl
private lemma scan_c10 : scanRange 100 1803 280 = some 304 := by rfl
private lemma scan_c11 : scanRange 100 2003 304 = some 328 := by rfl
private lemma scan_c12 : scanRange 6 2203 328 = some 331 := by rfl

private lemma count_prime_three : Nat.count Nat.Prime 3 = 1 := by
  rw [Nat.count_eq_card_filter_range]
  decide

private lemma dusart_all : ∀ k : ℕ, 30 ≤ k → k ≤ 330 → DusartBound k (prime k) := by
  have h1 := scanRange_spec (by omega) (by omega) (by omega) count_prime_three (by omega) scan_c1
  have h2 := scanRange_spec (by omega) (by omega) (by omega) h1.1 (by omega) scan_c2
  have h3 := scanRange_spec (by omega) (by omega) (by omega) h2.1 (by omega) scan_c3
  have h4 := scanRange_spec (by omega) (by omega) (by omega) h3.1 (by omega) scan_c4
  have h5 := scanRange_spec (by omega) (by omega) (by omega) h4.1 (by omega) scan_c5
  have h6 := scanRange_spec (by omega) (by omega) (by omega) h5.1 (by omega) scan_c6
  have h7 := scanRange_spec (by omega) (by omega) (by omega) h6.1 (by omega) scan_c7
  have h8 := scanRange_spec (by omega) (by omega) (by omega) h7.1 (by omega) scan_c8
  have h9 := scanRange_spec (by omega) (by omega) (by omega) h8.1 (by omega) scan_c9
  have h10 := scanRange_spec (by omega) (by omega) (by omega) h9.1 (by omega) scan_c10
  have h11 := scanRange_spec (by omega) (by omega) (by omega) h10.1 (by omega) scan_c11
  have h12 := scanRange_spec (by omega) (by omega) (by omega) h11.1 (by omega) scan_c12
  intro k hk1 hk2
  by_cases c1 : k < 47
  · exact h1.2.2 k (by omega) c1 hk1 hk2
  by_cases c2 : k < 80
  · exact h2.2.2 k (by omega) c2 hk1 hk2
  by_cases c3 : k < 111
  · exact h3.2.2 k (by omega) c3 hk1 hk2
  by_cases c4 : k < 140
  · exact h4.2.2 k (by omega) c4 hk1 hk2
  by_cases c5 : k < 169
  · exact h5.2.2 k (by omega) c5 hk1 hk2
  by_cases c6 : k < 198
  · exact h6.2.2 k (by omega) c6 hk1 hk2
  by_cases c7 : k < 223
  · exact h7.2.2 k (by omega) c7 hk1 hk2
  by_cases c8 : k < 253
  · exact h8.2.2 k (by omega) c8 hk1 hk2
  by_cases c9 : k < 280
  · exact h9.2.2 k (by omega) c9 hk1 hk2
  by_cases c10 : k < 304
  · exact h10.2.2 k (by omega) c10 hk1 hk2
  by_cases c11 : k < 328
  · exact h11.2.2 k (by omega) c11 hk1 hk2
  · exact h12.2.2 k (by omega) (by omega) hk1 hk2

end OMA.R_oeis_a246789_R1_H1_R1.Sol

theorem OMA.solution : OMA.R_oeis_a246789_R1_H1_R1.H1 :=
  OMA.R_oeis_a246789_R1_H1_R1.Sol.dusart_all
