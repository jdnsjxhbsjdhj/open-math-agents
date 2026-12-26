import OMAReductions.R_oeis_a245621_R1_H2_R1

-- Reduction oeis-a245621.R1.H2.R1.H3.R1 of step oeis-a245621.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a245621_R1_H2_R1_H3_R1

open MeasureTheory

-- Source: https://github.com/Mapika/open-math-agents/blob/461d068907913b7b6351a8de1d23f7773c978c1f/research/greedy-cube-averages/all-indices.md
-- Adapted from Mapika's two-stage argument using a single multiplier at
-- each scale. The fixed small-scale integer witness is checked directly.
-- The large-scale enclosures and multiplier are requested together in H3.

-- Polynomial transformation from Mapika's project note
-- https://github.com/Mapika/open-math-agents/blob/461d068907913b7b6351a8de1d23f7773c978c1f/research/greedy-cube-averages/all-indices.md
lemma upper_arc {x y : ℤ} (hx : 1000 ≤ x) (he : 7*x^3-9*x^2+5*x-1 = y^3) :
    0 < y ∧ y < 2*x ∧ 6*x^3 < y^3 ∧ y^3 ≤ 7*x^3 ∧
    3*y^3 < 27*x^3-117*x^2+81*x-17 ∧ |-24*x^2+18*x-2| ≤ 44*x^2 ∧
    y^2 ≤ 44*x^2 := by
  have hx0 : 0 < x := by linarith
  have hx2 : 1000*x ≤ x^2 := by
    linarith [mul_le_mul_of_nonneg_right hx hx0.le]
  have hx3 : 1000*x^2 ≤ x^3 := by
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have hy : 0 < y := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hn]
  have hy2 : y < 2*x := by
    by_contra! hn
    linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*x) hn 3]
  refine ⟨hy, hy2, by linarith, by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · linarith [pow_le_pow_left₀ hy.le hy2.le 2]

lemma polynomial_identity {x y : ℤ} (he : 7*x^3-9*x^2+5*x-1 = y^3) :
    (27*x^3-117*x^2+81*x-17)^2 = (-24*x^2+18*x-2)^3 + 297*y^6 := by
  rw [show y^6 = (y^3)^2 by ring, ← he]
  ring


lemma coefficients {x : ℝ} {m n : ℤ} (hx : 0 < x)
    (hlog : Real.log x ≤ ((18:ℤ)^10206*9^1944 : ℤ))
    (hheight : (m:ℝ)^2+(n:ℝ)^2 ≤ 5*(2*Real.log x + Real.log 44 + 8)) :
    (|m| ≤ (10:ℤ)^7500 ∧ |n| ≤ (10:ℤ)^7500) ∧
    (x ≤ ((10:ℤ)^24002 : ℤ) → |m| ≤ 1000 ∧ |n| ≤ 1000) := by
  have h44 : Real.log 44 ≤ 44 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 44)).trans (by norm_num)
  have bounds (B T : ℤ) (hB : 0 ≤ B) (ht : Real.log x ≤ (T : ℝ))
      (cap : 5*(2*T+44+8) ≤ B^2) : |m| ≤ B ∧ |n| ≤ B := by
    have hcap : (5 : ℝ)*(2*(T:ℝ)+44+8) ≤ (B:ℝ)^2 := by exact_mod_cast cap
    have hsum : (m:ℝ)^2 + (n:ℝ)^2 ≤ (B:ℝ)^2 := by
      linarith only [hheight, h44, ht, hcap]
    have bound (z : ℤ) (hz : (z:ℝ)^2 ≤ (B:ℝ)^2) : |z| ≤ B := by
      have hz' : z^2 ≤ B^2 := by exact_mod_cast hz
      simpa only [abs_of_nonneg hB] using sq_le_sq.mp hz'
    exact ⟨bound m ((le_add_of_nonneg_right (sq_nonneg _)).trans hsum),
      bound n ((le_add_of_nonneg_left (sq_nonneg _)).trans hsum)⟩
  constructor
  · exact bounds (10^7500) (18^10206*9^1944) (by positivity) hlog (by decide +kernel)
  · intro small
    have h10 : Real.log 10 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 10)]
      rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
      have hE : (5:ℝ)/2 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hE 3)
    have hs := Real.log_le_log hx small
    rw [Int.cast_pow, Int.cast_ofNat, Real.log_pow] at hs
    apply bounds 1000 72006 (by decide) _ (by decide)
    norm_num at hs ⊢
    linarith only [hs, h10]


lemma separate {A B C S M D a b c m n l : ℤ} (hS : 0 < S) (hM : 1 ≤ M) (hD : 0 < D)
    (hA : 16*M*|D*A-a*S| < S) (hB : 16*M*|D*B-b*S| < S)
    (hC : S ≤ 4*(D*C-c*S)) (hC' : 4*(D*C-c*S) ≤ 3*S) (hsmall : 32*M*D < S)
    (hm : |m| ≤ M) (hn : |n| ≤ M) (hclose : |m*A+n*B+l*S-C| ≤ 4*M) : False := by
  have scale (u v : ℤ) (hu : |u| ≤ M) (hv : 16*M*|v| < S) : 16*|u*v| < S := by
    rw [abs_mul, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) (abs_nonneg _)) hv
  have ha := scale m _ hm hA
  have hb := scale n _ hn hB
  have he : 8*|(m*A+n*B+l*S-C)*D| < S := by
    have hpos : 0 ≤ 4*M := by linarith only [hM]
    rw [abs_mul]
    calc
      _ ≤ 8 * (4*M * D) := mul_le_mul_of_nonneg_left
        (mul_le_mul hclose (abs_of_pos hD).le (abs_nonneg _) hpos) (by norm_num)
      _ = 32*M*D := by ring
      _ < S := hsmall
  let z := m*a+n*b+l*D-c
  have hz : z*S = (D*C-c*S) + (m*A+n*B+l*S-C)*D - m*(D*A-a*S) - n*(D*B-b*S) := by
    unfold z
    ring
  have hband : 0 < z*S ∧ z*S < S := by
    rw [abs_eq_max_neg] at ha hb he
    omega
  rcases le_or_gt z 0 with h | h
  · exact hband.1.not_ge (mul_nonpos_of_nonpos_of_nonneg h hS.le)
  · apply hband.2.not_ge
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) hS.le


lemma rounding {u v w : ℝ} {A B C S M m n l : ℤ} (hS : 0 < S) (hM : 1 ≤ M)
    (hu : |(S : ℝ)*u-A| ≤ 1) (hv : |(S : ℝ)*v-B| ≤ 1) (hw : |(S : ℝ)*w-C| ≤ 1)
    (hm : |m| ≤ M) (hn : |n| ≤ M)
    (h : |(S : ℝ)*((m : ℝ)*u+(n : ℝ)*v+l-w)| ≤ 1) :
    |m*A+n*B+l*S-C| ≤ 4*M := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have err {k : ℤ} {t : ℝ} (hk : |k| ≤ M) (ht : |t| ≤ 1) :
      |(k : ℝ)*t| ≤ (M : ℝ) := by
    rw [abs_mul]
    have hk' : |(k : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hk
    exact (mul_le_mul hk' ht (abs_nonneg t) (by linarith)).trans_eq (mul_one _)
  obtain ⟨hmlo, hmhi⟩ := abs_le.mp (err hm hu)
  obtain ⟨hnlo, hnhi⟩ := abs_le.mp (err hn hv)
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hw
  rw [abs_mul, abs_of_pos hS'] at h
  have hhi := (mul_le_mul_of_nonneg_left (le_abs_self _) hS'.le).trans h
  have hlo := (mul_le_mul_of_nonneg_left (neg_le_abs _) hS'.le).trans h
  have bound : |(m : ℝ)*A+(n : ℝ)*B+(l : ℝ)*S-C| ≤ 4*(M : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith
  exact_mod_cast bound


lemma scaled_error {S x : ℤ} {v : ℝ} (hS : 0 < S) (h : 10*S ≤ x)
    (hv : (x:ℝ)*|v| ≤ 10) : |(S:ℝ)*v| ≤ 1 := by
  have hh : (10:ℝ)*(S:ℝ) ≤ x := by exact_mod_cast h
  have hp : (0:ℝ) < S := by exact_mod_cast hS
  rw [abs_mul, abs_of_pos hp]
  linarith only [hv, mul_le_mul_of_nonneg_right hh (abs_nonneg v)]

set_option maxHeartbeats 1200000 in
lemma exclude_small {u v w : ℝ} {m n l : ℤ}
    (hu : |(((10:ℤ)^24:ℤ):ℝ)*u - (0x607f32f388709e17260a : ℤ)| ≤ 1)
    (hv : |(((10:ℤ)^24:ℤ):ℝ)*v - (0x251ac25b1a598ab82076 : ℤ)| ≤ 1)
    (hw : |(((10:ℤ)^24:ℤ):ℝ)*w - (0x6614a34f03f7b9179253 : ℤ)| ≤ 1)
    (hm : |m| ≤ 10^3) (hn : |n| ≤ 10^3)
    (he : |(((10:ℤ)^24:ℤ):ℝ)*((m:ℝ)*u+(n:ℝ)*v+l-w)| ≤ 1) : False := by
  have hs : 0 < (10:ℤ)^24 := by decide +kernel
  have hM : 1 ≤ (10:ℤ)^3 := by decide +kernel
  have hc := rounding hs hM hu hv hw hm hn he
  exact separate (D := 0x5d063dbd54491) (a := 0x2a63ff3f3c7be) (b := 0x104cc26a9d933) (c := 0x2cd7f156361d9)
    hs hM (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hm hn hc

/-- The initial height estimate from Bérczes, Evertse and Győry specialized
to the cubic with discriminant -44 and coefficient height log 9. -/
def H1 : Prop :=
  ∀ x y : ℤ, (10:ℤ)^26 < x → 7*x^3-9*x^2+5*x-1 = y^3 →
    0 < y → y < 2*x → Real.log (x:ℝ) ≤ ((18:ℤ)^10206*9^1944 : ℤ)

/-- The coefficient estimate and approximation in the all-indices paper.
These concern just the original solution, before numerical separation. -/
def H2 : Prop :=
  let I := fun u : ℝ => ∫ z in Set.Ioi u, (1 : ℝ) / (2 * Real.sqrt (z^3+297))
  let L := fun u : ℝ => I u / (2 * I (-((297 : ℝ) ^ (1/3 : ℝ))))
  ∀ x y : ℤ, (10:ℤ)^26 < x → 7*x^3-9*x^2+5*x-1 = y^3 →
    0 < y → y < 2*x → 6*x^3 < y^3 → y^3 ≤ 7*x^3 →
    3*y^3 < 27*x^3-117*x^2+81*x-17 → |-24*x^2+18*x-2| ≤ 44*x^2 → y^2 ≤ 44*x^2 →
    (27*x^3-117*x^2+81*x-17)^2 = (-24*x^2+18*x-2)^3 + 297*y^6 →
    ∃ m n l : ℤ, (m:ℝ)^2+(n:ℝ)^2 ≤ 5*(2*Real.log (x:ℝ) + Real.log 44 + 8) ∧
      (x:ℝ)*|(m:ℝ)*(L (-6))+(n:ℝ)*(L 12)+l-(L (-24 / ((49 : ℝ) ^ (1/3 : ℝ))))| ≤ 10

/-- Fixed numerical problem, independent of any solution. At the large
scale find a multiplier carrying the first two rounded values near 0 mod S
and the third to the middle half. All three integral enclosures are required. -/
def H3 : Prop :=
  let I := fun u : ℝ => ∫ z in Set.Ioi u, (1 : ℝ) / (2 * Real.sqrt (z^3+297))
  let L := fun u : ℝ => I u / (2 * I (-((297 : ℝ) ^ (1/3 : ℝ))))
  let S : ℤ := 10^24000
  let M : ℤ := 10^7500
  ∃ A B C D a b c : ℤ,
    |(S:ℝ)*(L (-6)) - A| ≤ 1 ∧
    |(S:ℝ)*(L 12) - B| ≤ 1 ∧
    |(S:ℝ)*(L (-24 / ((49 : ℝ) ^ (1/3 : ℝ)))) - C| ≤ 1 ∧
    0 < D ∧ 16*M*|D*A-a*S| < S ∧ 16*M*|D*B-b*S| < S ∧
    S ≤ 4*(D*C-c*S) ∧ 4*(D*C-c*S) ≤ 3*S ∧ 32*M*D < S

/-- The short-scale integral estimates. No multiplier search is required. -/
def H4 : Prop :=
  let I := fun u : ℝ => ∫ z in Set.Ioi u, (1 : ℝ) / (2 * Real.sqrt (z^3+297))
  let L := fun u : ℝ => I u / (2 * I (-((297 : ℝ) ^ (1/3 : ℝ))))
  |(((10:ℤ)^24:ℤ):ℝ)*(L (-6)) - (0x607f32f388709e17260a : ℤ)| ≤ 1 ∧
  |(((10:ℤ)^24:ℤ):ℝ)*(L 12) - (0x251ac25b1a598ab82076 : ℤ)| ≤ 1 ∧
  |(((10:ℤ)^24:ℤ):ℝ)*(L (-24 / ((49 : ℝ) ^ (1/3 : ℝ)))) - (0x6614a34f03f7b9179253 : ℤ)| ≤ 1

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a245621_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 j k he _ _ _ _
  by_contra! hg
  let x : ℤ := j + 1
  let y : ℤ := k
  have hx : (10:ℤ)^26 < x := by
    change (10:ℤ)^26 < (j:ℤ) + 1
    exact_mod_cast hg
  have eq : 7*x^3-9*x^2+5*x-1 = y^3 := by
    have h : 7*(j:ℤ)^3+12*(j:ℤ)^2+8*(j:ℤ)+2 = (k:ℤ)^3 := by exact_mod_cast he
    unfold x y
    rw [← h]
    ring
  obtain ⟨hy, ht, hl, hu, hj, hab, hb⟩ := upper_arc (by omega : 1000 ≤ x) eq
  have hlog := h1 x y hx eq hy ht
  obtain ⟨m, n, l, hht, herr⟩ := h2 x y hx eq hy ht hl hu hj hab hb
    (polynomial_identity eq)
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  obtain ⟨⟨hm, hn⟩, hsm⟩ := coefficients hp hlog hht
  by_cases hxx : x ≤ (10:ℤ)^24002
  · have hx' : 10*(10:ℤ)^24 ≤ x := (show 10*(10:ℤ)^24 ≤ 10^26 by decide +kernel).trans hx.le
    have hs : (x:ℝ) ≤ ((10:ℤ)^24002:ℤ) := by exact_mod_cast hxx
    obtain ⟨hms, hns⟩ := hsm hs
    exact exclude_small (l := l) h4.1 h4.2.1 h4.2.2 hms hns
      (scaled_error (by decide +kernel) hx' herr)
  · have hx' : 10*(10:ℤ)^24000 ≤ x :=
      (show 10*(10:ℤ)^24000 ≤ 10^24002 by decide +kernel).trans (le_of_not_ge hxx)
    obtain ⟨A, B, C, D, a, b, c, hu', hv', hw', hD, hA, hB, hC, hC', hsmall⟩ := h3
    have hS : 0 < (10:ℤ)^24000 := by decide +kernel
    have hM : 1 ≤ (10:ℤ)^7500 := by decide +kernel
    exact separate hS hM hD hA hB hC hC' hsmall hm hn
      (rounding hS hM hu' hv' hw' hm hn (scaled_error hS hx' herr))


end OMA.R_oeis_a245621_R1_H2_R1_H3_R1
