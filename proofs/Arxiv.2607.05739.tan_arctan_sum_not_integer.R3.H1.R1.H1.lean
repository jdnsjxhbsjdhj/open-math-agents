import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1
import Mathlib

/-! A bounded exclusion certificate using rounded Newton products. -/

-- Credit: @bigdegenenergy
-- The rounded Newton products use the certificate method from the R2 bounded-index proof.

namespace ArctanBlocks

noncomputable def ratio (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | h+1 => ratio n h * (1 - Complex.I / ((n+h+1 : ℕ) : ℂ))

noncomputable def rotated (n : ℕ) : ℂ := ratio 0 n

noncomputable def coeff (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | j+1 => coeff n j * (-((j : ℕ) : ℂ) - Complex.I) / ((n+j+1 : ℕ) : ℂ)

noncomputable def term (n h j : ℕ) : ℂ := (h.choose j : ℂ) * coeff n j

noncomputable def trunc (n h J : ℕ) : ℂ := ∑ j ∈ Finset.range (J+1), term n h j

/-- Exact real and imaginary numerators and positive common denominator for a Newton sum. -/
def horner (n h : ℕ) : ℕ → ℕ → ℤ × ℤ × ℕ
  | 0, _ => (1, 0, 1)
  | len+1, j =>
    let t := horner n h len (j+1)
    let den := (j+1)*(n+j+1)*t.2.2
    let mult : ℤ := (h-j : ℕ)
    ((den : ℤ) + mult*(-(j:ℤ)*t.1 + t.2.1), mult*(-(j:ℤ)*t.2.1 - t.1), den)

def jump (n h : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  let t := horner n h 70 0
  ((z.1*t.1-z.2*t.2.1)/(t.2.2:ℤ), (z.1*t.2.1+z.2*t.1)/(t.2.2:ℤ))

def scale : ℕ := 2^200
def lower : ℕ := 64
def reserve (n : ℕ) : ℕ := if n < 1000000 then 2^168 else 1
def upper : ℕ := 79228162514264337593543950335

/-- Each checked integer in the block lies strictly away from both coordinate axes. -/
def clear (n h : ℕ) (z : ℤ × ℤ) : Bool := decide
  ((4*n+reserve n)*(n+1) + 3*scale*(h-1) ≤ min z.1.natAbs z.2.natAbs * (n+1))

/-- Land exactly at the lower endpoint before using the axis exclusion. -/
def width (n : ℕ) (z : ℤ × ℤ) : ℕ :=
  if n < lower then min ((n+1)/8) (lower-n)
  else min (upper+1-n) (min ((n+1)/8)
    (1 + ((min z.1.natAbs z.2.natAbs - (4*n+reserve n))*(n+1))/(3*scale)))

end ArctanBlocks

namespace ArctanBlocks

def lift (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩

def Accurate (n : ℕ) (z : ℤ × ℤ) : Prop :=
  ‖(scale : ℂ)*rotated n - lift z‖ ≤ 4*(n : ℝ)

end ArctanBlocks

namespace ArctanBlocks

/-- Consecutive terms of the Newton expansion. The natural subtraction
handles the binomial endpoint and every index beyond it. -/
theorem term_succ (n h j : ℕ) :
    term n h (j+1) = term n h j * (((h-j : ℕ) : ℂ) * (-(j:ℂ) - Complex.I)) /
      (((j+1)*(n+j+1) : ℕ) : ℂ) := by
  have hj : ((j+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hchoose : (h.choose (j+1) : ℂ) =
      (h.choose j : ℂ) * ((h-j : ℕ) : ℂ) / ((j+1 : ℕ) : ℂ) := by
    apply (eq_div_iff hj).mpr
    exact_mod_cast Nat.choose_succ_right_eq h j
  simp only [term, coeff, hchoose, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Moving the starting index forward by one cancels the intermediate
rising-factorial denominators. -/
private lemma coeff_shift_start (n j : ℕ) :
    coeff (n+1) j = coeff n j * ((n+1 : ℕ) : ℂ) / ((n+j+1 : ℕ) : ℂ) := by
  induction j with
  | zero =>
    have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [coeff, Nat.add_zero, one_mul, div_self hn]
  | succ j ih =>
    rw [coeff, ih, coeff, show n+1+j+1 = n+(j+1)+1 by omega]
    ring

private lemma coeff_diff (n j : ℕ) :
    (1-Complex.I/((n+1 : ℕ) : ℂ))*coeff (n+1) j - coeff n j = coeff n (j+1) := by
  rw [coeff_shift_start, coeff]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnj : (n:ℂ)+(j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+j)
  push_cast
  field_simp [hn, hnj]
  ring

private lemma difference_formula (n j t : ℕ) :
    ((fwdDiff (1:ℕ))^[j] (ratio n)) t = ratio n t * coeff (n+t) j := by
  induction j generalizing t with
  | zero => simp [coeff]
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ratio, ← Nat.add_assoc,
      mul_assoc, ← mul_sub, coeff_diff]

/-- Exact Newton interpolation for a finite block of the rotated product. -/
theorem ratio_eq_sum (n h : ℕ) :
    ratio n h = ∑ j ∈ Finset.range (h+1), term n h j := by
  have hx := shift_eq_sum_fwdDiff_iter (1:ℕ) (ratio n) h 0
  simpa [difference_formula, ratio, term, nsmul_eq_mul] using hx

end ArctanBlocks

namespace ArctanBlocks

private lemma coeff_norm_bound (n j : ℕ) : ‖coeff n j‖ ≤ (j.factorial : ℝ)/((n : ℝ)+1)^j := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    have hf : ‖-(j : ℂ)-Complex.I‖ ≤ (j : ℝ)+1 := by
      simpa only [norm_neg,Complex.norm_natCast,Complex.norm_I] using (norm_sub_le (-(j : ℂ)) Complex.I)
    have hp : 0 < (n : ℝ)+1 := by positivity
    have hden : (n : ℝ)+1 ≤ ((n+j+1 : ℕ) : ℝ) := by exact_mod_cast (show n+1≤n+j+1 by omega)
    rw [coeff,norm_div,norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (((j.factorial : ℝ)/((n : ℝ)+1)^j)*((j : ℝ)+1))/((n+j+1 : ℕ) : ℝ) := by gcongr
      _ ≤ (((j.factorial : ℝ)/((n : ℝ)+1)^j)*((j : ℝ)+1))/((n : ℝ)+1) := by gcongr
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]; field_simp

lemma term_norm_bound (n h j : ℕ) : ‖term n h j‖ ≤ ((h : ℝ)/((n : ℝ)+1))^j := by
  rw [term,norm_mul,Complex.norm_natCast]
  have hc := Nat.choose_le_pow_div (α:=ℝ) j h
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  calc
    _ ≤ ((h : ℝ)^j/(j.factorial : ℝ))*((j.factorial : ℝ)/((n : ℝ)+1)^j) :=
      mul_le_mul hc (coeff_norm_bound n j) (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_pow]; field_simp

private lemma quotient_bound {n h : ℕ} (hh : 8*h ≤ n+1) : (h : ℝ)/((n : ℝ)+1) ≤ 1/8 := by
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
  have he : 8*(h : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hh
  linarith

private lemma geometric_bound {q : ℝ} (h0 : 0≤q) (h1 : q≤1/8) (k : ℕ) :
    (∑ j ∈ Finset.range k, q^j) ≤ 8/7 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ,← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right ih h0
    linarith

/-- Any remainder of the finite expansion is bounded by a geometric series, including
when the truncation length exceeds the degree and all remaining terms vanish. -/
private lemma newton_tail {n h : ℕ} (hh : 8*h ≤ n+1)
    (hex : ratio n h = ∑ j ∈ Finset.range (h+1),term n h j) (L : ℕ) :
    ‖ratio n h-(∑ j ∈ Finset.range L,term n h j)‖ ≤
      (8/7 : ℝ)*((h : ℝ)/((n : ℝ)+1))^L := by
  let q := (h : ℝ)/((n : ℝ)+1)
  have hq : 0≤q := by dsimp only [q]; positivity
  have extended (m : ℕ) : (∑ j ∈ Finset.range (h+1+m),term n h j) = ratio n h := by
    induction m with
    | zero => simpa only [Nat.add_zero] using hex.symm
    | succ m ih =>
      rw [show h+1+(m+1)=h+1+m+1 by omega, Finset.sum_range_succ,ih]
      simp [term,Nat.choose_eq_zero_of_lt (show h<h+1+m by omega)]
  have splitSum : ratio n h = (∑ j ∈ Finset.range L, term n h j) +
      ∑ k ∈ Finset.range (h+1), term n h (L+k) := by
    rw [← extended L,Nat.add_comm (h+1) L,Finset.sum_range_add]
  rw [splitSum,add_sub_cancel_left]
  calc
    _ ≤ ∑ k ∈ Finset.range (h+1), ‖term n h (L+k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (h+1), q^(L+k) := Finset.sum_le_sum fun k _ => term_norm_bound n h (L+k)
    _ = (∑ k ∈ Finset.range (h+1),q^k)*q^L := by rw [Finset.sum_mul]; simp [pow_add,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (geometric_bound hq (quotient_bound hh) _) (pow_nonneg hq L)

private lemma trunc56_error_of_sum (n h : ℕ) (hh : 8*h ≤ n+1)
    (hex : ratio n h = ∑ j ∈ Finset.range (h+1),term n h j) :
    ‖ratio n h-trunc n h 70‖ ≤ 1/(16*(scale : ℝ)) := by
  calc
    _ ≤ (8/7 : ℝ)*((h : ℝ)/((n : ℝ)+1))^71 := newton_tail hh hex 71
    _ ≤ (8/7 : ℝ)*(1/8)^71 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (quotient_bound hh) 71) (by norm_num)
    _ ≤ _ := by norm_num [scale]

private lemma ratio_variation_of_sum (n h : ℕ) (hh : 8*h ≤ n+1)
    (hex : ratio n h = ∑ j ∈ Finset.range (h+1),term n h j) :
    ‖ratio n h-1‖ ≤ (8/7 : ℝ)*((h : ℝ)/((n : ℝ)+1)) := by
  simpa [term,coeff] using newton_tail hh hex 1

/-- 71 Newton terms give the required precision at scale `2^200`. -/
lemma trunc56_error (n h : ℕ) (hh : 8*h ≤ n+1) :
    ‖ratio n h-trunc n h 70‖ ≤ 1/(16*(scale : ℝ)) :=
  trunc56_error_of_sum n h hh (ratio_eq_sum n h)

lemma ratio_variation_sharp (n h : ℕ) (hh : 8*h ≤ n+1) :
    ‖ratio n h-1‖ ≤ (8/7 : ℝ)*((h : ℝ)/((n : ℝ)+1)) :=
  ratio_variation_of_sum n h hh (ratio_eq_sum n h)

lemma ratio_variation (n h : ℕ) (hh : 8*h ≤ n+1) :
    ‖ratio n h-1‖ ≤ 3*(h : ℝ)/(2*((n : ℝ)+1)) := by
  apply (ratio_variation_sharp n h hh).trans
  calc
    _ ≤ (3/2 : ℝ)*((h : ℝ)/((n : ℝ)+1)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by field_simp

end ArctanBlocks

namespace ArctanBlocks

open Arxiv.«2607.05739»

private lemma rotated_succ (n : ℕ) : rotated (n+1) =
    rotated n*(1-Complex.I/((n+1:ℕ):ℂ)) := by simp only [rotated,ratio,Nat.zero_add]

lemma rotated_add (n h : ℕ) : rotated (n+h) = rotated n * ratio n h := by
  induction h with
  | zero => simp [ratio]
  | succ h ih =>
    change rotated ((n+h)+1) = rotated n * ratio n (h+1)
    rw [rotated_succ,ih,ratio,mul_assoc]

private lemma factor_sq (k : ℕ) : ‖1-Complex.I/(k:ℂ)‖^2 = 1+1/(k:ℝ)^2 := by
  calc
    _ = 1 + (1/(k:ℝ))^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [pow_two]
    _ = _ := by rw [div_pow,one_pow]

private lemma factor_budget (k : ℕ) (hk : 0 < k) : ‖1-Complex.I/((k+1:ℕ):ℂ)‖^2 ≤
    ((k:ℝ)+1)^2 / ((k:ℝ)*((k:ℝ)+2)) := by
  rw [factor_sq,Nat.cast_succ]
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  calc
    _ = (((k:ℝ)+1)^2+1)/((k:ℝ)+1)^2 := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

/-- Squaring the norm permits the product of one-step bounds to telescope. -/
private lemma ratio_sq_budget {n : ℕ} (hn : 1 ≤ n) (h : ℕ) : ‖ratio n h‖^2 ≤
    ((n:ℝ)+1)*((n:ℝ)+(h:ℝ)) / ((n:ℝ)*((n:ℝ)+(h:ℝ)+1)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  induction h with
  | zero =>
    simp only [ratio,norm_one,one_pow,Nat.cast_zero,add_zero]
    apply (le_div_iff₀ (by positivity)).mpr
    ring_nf
    exact le_rfl
  | succ h ih =>
    let m := (n:ℝ)+(h:ℝ)
    have hm : 0 < m := by dsimp [m]; positivity
    have step : ‖1-Complex.I/((n+h+1:ℕ):ℂ)‖^2 ≤ (m+1)^2/(m*(m+2)) := by
      simpa only [m,Nat.cast_add] using factor_budget (n+h) (by omega)
    rw [ratio,norm_mul,mul_pow]
    calc
      _ ≤ (((n:ℝ)+1)*m/((n:ℝ)*(m+1)))*((m+1)^2/(m*(m+2))) :=
        mul_le_mul ih step (sq_nonneg _) (by dsimp [m]; positivity)
      _ = ((n:ℝ)+1)*(m+1)/((n:ℝ)*(m+2)) := by field_simp
      _ = _ := by dsimp only [m]; push_cast; ring

lemma norm_ratio_le {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    ‖ratio n h‖ ≤ 1+(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let R := 1+(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ))
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hs : ‖ratio n h‖^2 ≤ R := by
    apply (ratio_sq_budget hn h).trans_eq
    dsimp [R]
    push_cast
    field_simp
    ring
  change ‖ratio n h‖ ≤ R
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0≤R)).mp
  nlinarith only [hs,hR,sq_nonneg (R-1)]

lemma norm_rotated_le (n : ℕ) : ‖rotated n‖ ≤ 2 := by
  cases n with
  | zero => norm_num [rotated,ratio]
  | succ k =>
    rw [show k+1=1+k by omega,rotated_add,norm_mul]
    have first : ‖rotated 1‖^2=2 := by
      have q : rotated 1 = 1-Complex.I/((1:ℕ):ℂ) := by simp [rotated,ratio]
      rw [q,factor_sq]
      norm_num
    have hb : ‖ratio 1 k‖^2≤2 := by
      apply (ratio_sq_budget (n:=1) (by decide) k).trans
      norm_num
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,first]
    linarith only [hb]

/-- Removing the unit power `I^n` leaves precisely the rotated factorial-normalized product. -/
lemma gauss_div_factorial (n : ℕ) : (gaussProd n : ℂ)/(n.factorial:ℂ) = Complex.I^n * rotated n := by
  induction n with
  | zero => simp [gaussProd,rotated,ratio,GaussianInt.toComplex_one]
  | succ n ih =>
    have prod : gaussProd (n+1) = gaussProd n * (⟨1,((n+1:ℕ):ℤ)⟩ : GaussianInt) :=
      Finset.prod_Icc_succ_top (by omega : 1≤n+1) _
    have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have factor : (1+((n+1:ℕ):ℂ)*Complex.I)/((n+1:ℕ):ℂ) =
        Complex.I*(1-Complex.I/((n+1:ℕ):ℂ)) := by
      field_simp
      linear_combination Complex.I_sq
    have val : ((⟨1,((n+1:ℕ):ℤ)⟩ : GaussianInt):ℂ) = 1+((n+1:ℕ):ℂ)*Complex.I := by
      simp [GaussianInt.toComplex_def']
    rw [prod,GaussianInt.toComplex_mul,val,Nat.factorial_succ,Nat.cast_mul]
    rw [mul_comm ((n+1:ℕ):ℂ) (n.factorial:ℂ),← div_mul_div_comm,ih,factor,pow_succ,rotated_succ]
    ring

lemma abs_A_div_factorial (n : ℕ) :
    |(A n:ℝ)/(n.factorial:ℝ)| = |(rotated n).re| ∨ |(A n:ℝ)/(n.factorial:ℝ)| = |(rotated n).im| := by
  have h : (A n:ℝ)/(n.factorial:ℝ) = (Complex.I^n*rotated n).re := by
    simpa only [Complex.div_natCast_re,A,GaussianInt.intCast_re] using congrArg Complex.re (gauss_div_factorial n)
  rw [h,Complex.I_pow_eq_pow_mod]
  have hr : n%4<4 := Nat.mod_lt _ (by decide)
  interval_cases k : n%4 <;> simp [pow_succ,Complex.I_mul_I]

end ArctanBlocks

namespace ArctanBlocks

/-- Every Horner stage uses a strictly positive common denominator. -/
lemma horner_den_pos (n h len j : ℕ) : 0 < (horner n h len j).2.2 := by
  induction len generalizing j with
  | zero => exact Nat.zero_lt_one
  | succ len ih =>
    change 0 < (j+1)*(n+j+1)*(horner n h len (j+1)).2.2
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (ih _)

private def numerators (a b : ℤ) : ℂ := ⟨(a:ℝ),(b:ℝ)⟩

private noncomputable def hornerValue (t : ℤ × ℤ × ℕ) : ℂ := numerators t.1 t.2.1 / (t.2.2:ℂ)

private lemma numerators_step (d u j : ℕ) (a b : ℤ) :
    numerators ((d:ℤ)+(u:ℤ)*(-(j:ℤ)*a+b)) ((u:ℤ)*(-(j:ℤ)*b-a)) =
      (d:ℂ)+(u:ℂ)*(-(j:ℂ)-Complex.I)*numerators a b := by
  apply Complex.ext <;> simp [numerators,Complex.mul_re,Complex.mul_im] <;> ring

private lemma hornerValue_succ (n h len j : ℕ) :
    hornerValue (horner n h (len+1) j) = 1 +
      (((h-j : ℕ):ℂ)*(-(j:ℂ)-Complex.I)) / (((j+1)*(n+j+1):ℕ):ℂ) *
        hornerValue (horner n h len (j+1)) := by
  let t := horner n h len (j+1)
  let b := (j+1)*(n+j+1)
  have hb : (b:ℂ)≠0 := Nat.cast_ne_zero.mpr (by dsimp [b]; positivity)
  have ht : (t.2.2:ℂ)≠0 := Nat.cast_ne_zero.mpr (horner_den_pos n h len (j+1)).ne'
  change numerators (((b*t.2.2:ℕ):ℤ)+((h-j:ℕ):ℤ)*(-(j:ℤ)*t.1+t.2.1))
    (((h-j:ℕ):ℤ)*(-(j:ℤ)*t.2.1-t.1)) / ((b*t.2.2:ℕ):ℂ) =
    1 + (((h-j:ℕ):ℂ)*(-(j:ℂ)-Complex.I))/(b:ℂ)*(numerators t.1 t.2.1/(t.2.2:ℂ))
  rw [numerators_step,Nat.cast_mul]
  field_simp [hb,ht]

private lemma weighted_horner (n h len j : ℕ) :
    term n h j * hornerValue (horner n h len j) =
      ∑ s ∈ Finset.range (len+1), term n h (j+s) := by
  induction len generalizing j with
  | zero =>
    have one : numerators 1 0 = 1 := by apply Complex.ext <;> norm_num [numerators]
    simp [hornerValue,horner,one]
  | succ len ih =>
    rw [hornerValue_succ,mul_add,mul_one,← mul_assoc,← mul_div_assoc,← term_succ,ih,
      Finset.sum_range_succ' (fun s => term n h (j+s)) (len+1)]
    simp only [Nat.add_zero,Nat.add_succ,add_comm]

/-- Dividing the two integer numerators by the common denominator gives the
truncated Newton series exactly, including indices beyond the polynomial degree. -/
lemma horner_exact (n h J : ℕ) :
    (⟨((horner n h J 0).1:ℝ),((horner n h J 0).2.1:ℝ)⟩:ℂ) / ((horner n h J 0).2.2:ℂ) =
      trunc n h J := by
  have h₀ : term n h 0 = 1 := by simp [term,coeff]
  simpa only [h₀,one_mul,Nat.zero_add,hornerValue,numerators,trunc] using
    weighted_horner n h J 0

/-- Euclidean division by a positive integer changes the real quotient by at most one. -/
private lemma division_rounding_error (a : ℤ) (k : ℕ) (hk : 0 < k) :
    |(a : ℝ)/(k : ℝ) - ((a/(k : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hki : 0 < (k : ℤ) := by exact_mod_cast hk
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₀ : 0 ≤ a%(k : ℤ) := Int.emod_nonneg _ (ne_of_gt hki)
  have h₁ : a%(k : ℤ) < k := Int.emod_lt_of_pos _ hki
  have he : (k : ℝ)*((a/(k : ℤ) : ℤ) : ℝ) + ((a%(k : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod a (k : ℤ)
  have h : (a : ℝ)/k - ((a/(k : ℤ) : ℤ) : ℝ) = ((a%(k : ℤ) : ℤ) : ℝ)/k := by
    field_simp
    linarith [he]
  rw [h,abs_of_nonneg (div_nonneg (by exact_mod_cast h₀) hkr.le)]
  exact (div_le_one hkr).mpr (by exact_mod_cast h₁.le)

private lemma round_value (t : ℤ × ℤ × ℕ) (ht : 0<t.2.2) (z : ℤ × ℤ) :
    ‖numerators z.1 z.2*hornerValue t -
      numerators ((z.1*t.1-z.2*t.2.1)/(t.2.2:ℤ)) ((z.1*t.2.1+z.2*t.1)/(t.2.2:ℤ))‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hr := division_rounding_error (z.1*t.1-z.2*t.2.1) t.2.2 ht
  have hi := division_rounding_error (z.1*t.2.1+z.2*t.1) t.2.2 ht
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,sub_div,add_div,mul_div_assoc] at hr hi
  simp only [hornerValue,numerators,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.div_natCast_re,Complex.div_natCast_im]
  linarith [hr,hi]

/-- One jump floors each component of the exact scaled complex product, with
total Euclidean rounding error at most two. -/
lemma jump_round (n h : ℕ) (z : ℤ × ℤ) :
    ‖(⟨(z.1:ℝ),(z.2:ℝ)⟩:ℂ) * trunc n h 70 -
      ⟨((jump n h z).1:ℝ),((jump n h z).2:ℝ)⟩‖ ≤ 2 := by
  rw [← horner_exact]
  exact round_value (horner n h 70 0) (horner_den_pos n h 70 0) z

end ArctanBlocks

namespace ArctanBlocks

/-- Scaling the current rounded vector gives a small uniform bound on its norm. -/
private lemma lifted_bound {n : ℕ} {z : ℤ × ℤ} (hn : n ≤ upper+1) (hz : Accurate n z) :
    ‖lift z‖ ≤ 3*(scale : ℝ) := by
  have four : 4*(n:ℝ) ≤ (scale:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 4 hn).trans (by decide : 4*(upper+1) ≤ scale)
  calc
    ‖lift z‖ = ‖(scale:ℂ)*rotated n - ((scale:ℂ)*rotated n-lift z)‖ := by
      congr 1
      abel
    _ ≤ ‖(scale:ℂ)*rotated n‖ + ‖(scale:ℂ)*rotated n-lift z‖ := norm_sub_le _ _
    _ ≤ (scale:ℝ)*2 + 4*(n:ℝ) := by
      rw [norm_mul,Complex.norm_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_rotated_le n) (by positivity)) hz
    _ ≤ 3*(scale:ℝ) := by linarith

/-- Rounding and truncation preserve a four-units-per-index error budget
even when a single jump covers many integer indices. -/
lemma accurate_jump {n h : ℕ} {z : ℤ × ℤ} (hn : 8 ≤ n) (hpos : 0 < h)
    (small : 8*h ≤ n+1) (stop : n+h ≤ upper+1) (hz : Accurate n z) :
    Accurate (n+h) (jump n h z) := by
  have zn := lifted_bound (by omega : n ≤ upper+1) hz
  have sn : 0 < (scale:ℝ) := by norm_num [scale]
  have nn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hp : 1 ≤ (h:ℝ) := by exact_mod_cast hpos
  have last : 4 ≤ ((n+h+1:ℕ):ℝ) := by exact_mod_cast (by omega : 4 ≤ n+h+1)
  have fac : 4*(n:ℝ)*‖ratio n h‖ ≤ 4*(n:ℝ)+(h:ℝ) := by
    calc
      _ ≤ 4*(n:ℝ)*(1+(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_left (norm_ratio_le (by omega : 1≤n) h) (by positivity)
      _ = 4*(n:ℝ) + 4*(h:ℝ)/((n+h+1:ℕ):ℝ) := by
        field_simp
      _ ≤ 4*(n:ℝ)+(h:ℝ) := by
        apply add_le_add le_rfl
        apply (div_le_iff₀ (by positivity : 0 < ((n+h+1:ℕ):ℝ))).mpr
        nlinarith only [mul_nonneg (by positivity : 0≤(h:ℝ)) (sub_nonneg.mpr last)]
  have tr : ‖lift z‖*‖ratio n h-trunc n h 70‖ ≤ 1 := by
    calc
      _ ≤ (3*(scale:ℝ))*(1/(16*(scale:ℝ))) :=
        mul_le_mul zn (trunc56_error n h small) (norm_nonneg _) (by positivity)
      _ ≤ 1 := by field_simp; linarith
  have iden : (scale:ℂ)*rotated (n+h) - lift (jump n h z) =
      ((scale:ℂ)*rotated n - lift z)*ratio n h +
      lift z*(ratio n h-trunc n h 70) + (lift z*trunc n h 70 - lift (jump n h z)) := by
    rw [rotated_add]
    ring
  have round : ‖lift z*trunc n h 70 - lift (jump n h z)‖ ≤ 2 := jump_round n h z
  unfold Accurate
  rw [iden]
  calc
    _ ≤ ‖((scale:ℂ)*rotated n-lift z)*ratio n h‖ + ‖lift z*(ratio n h-trunc n h 70)‖ +
          ‖lift z*trunc n h 70-lift (jump n h z)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (4*(n:ℝ)+(h:ℝ))+1+2 := by
      simp only [norm_mul]
      exact add_le_add (add_le_add ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans fac) tr) round
    _ ≤ 4*((n+h:ℕ):ℝ) := by push_cast; linarith

end ArctanBlocks

namespace ArctanBlocks.Range

/-- The rotated eighth product has the same coordinates as the unrotated product. -/
def start : ℤ × ℤ :=
  ((scale : ℤ)*Arxiv.«2607.05739».A 8/(Nat.factorial 8 : ℤ),
   (scale : ℤ)*Arxiv.«2607.05739».B 8/(Nat.factorial 8 : ℤ))

structure Admissible (n h : ℕ) (z : ℤ × ℤ) : Prop where
  width_eq : h=width n z
  pos : 0<h
  small : 8*h≤n+1
  stop : n+h≤upper+1
  early : n<lower → n+h≤lower
  late : lower≤n → clear n h z=true

inductive Reach : ℕ → ℤ × ℤ → Prop
  | first : Reach 8 start
  | next {n h : ℕ} {z : ℤ × ℤ} (previous : Reach n z) (valid : Admissible n h z) :
      Reach (n+h) (jump n h z)

private def guards (n h : ℕ) (z : ℤ × ℤ) : Bool :=
  decide (0<h ∧ 8*h≤n+1 ∧ n+h≤upper+1) &&
    (if n<lower then decide (n+h≤lower) else clear n h z)

private lemma of_guards {n : ℕ} {z : ℤ × ℤ} (hg : guards n (width n z) z=true) :
    Admissible n (width n z) z := by
  obtain ⟨g,h⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hp,hs,hb⟩ : 0<width n z ∧ 8*(width n z)≤n+1 ∧ n+width n z≤upper+1 := of_decide_eq_true g
  refine ⟨rfl,hp,hs,hb,?_,?_⟩
  · intro he
    simpa only [if_pos he,decide_eq_true_eq] using h
  · intro he
    simpa only [if_neg (Nat.not_lt.mpr he)] using h

/-- A group of consecutive steps, including its exact ending index and integer state. -/
private def segment (N : ℕ) (x y : ℤ) : ℕ → ℕ → ℤ × ℤ → Bool
  | 0, n, z => decide (n=N ∧ z=(x,y))
  | len+1, n, z =>
    let h := width n z
    guards n h z && segment N x y len (n+h) (jump n h z)

private lemma traverse {N len n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (prev : Reach n z) (ok : segment N x y len n z=true) : Reach N (x,y) := by
  induction len generalizing n z with
  | zero =>
    obtain ⟨hn,hz⟩ : n=N ∧ z=(x,y) := of_decide_eq_true ok
    rwa [hn,hz] at prev
  | succ len ih =>
    obtain ⟨hg,next⟩ := Bool.and_eq_true_iff.mp ok
    exact ih (.next prev (of_guards hg)) next

private structure Checkpoint (n : ℕ) (x y : ℤ) : Type where
  reached : Reach n (x,y)

private def advanceCheckpoint {N n : ℕ} {x y u v : ℤ} (prev : Checkpoint n x y) (len : ℕ)
    (certificate : segment N u v len n (x,y)=true) : Checkpoint N u v :=
  ⟨traverse prev.reached certificate⟩

private lemma path_induction (Q : ℕ → ℤ × ℤ → Prop) (P : ℕ → Prop)
    (initial : Q 8 start)
    (advance : ∀ n z h, 8≤n → Q n z → Admissible n h z → Q (n+h) (jump n h z))
    (inside : ∀ n z h k, lower≤n → Q n z → Admissible n h z → n≤k → k<n+h → P k)
    {n : ℕ} {z : ℤ × ℤ} (reached : Reach n z) :
    8≤n ∧ Q n z ∧ ∀ k, lower≤k → k<n → P k := by
  induction reached with
  | first =>
    refine ⟨le_rfl,initial,?_⟩
    intro k hk h
    change 64≤k at hk
    omega
  | @next n h z _ good ih =>
    obtain ⟨hn,hq,prior⟩ := ih
    refine ⟨by omega,advance n z h hn hq good,?_⟩
    intro k hk hstop
    by_cases old : k<n
    · exact prior k hk old
    · have atLower : lower≤n := by
        by_contra! he
        have := good.early he
        omega
      exact inside n z h k atLower hq good (by omega) hstop

end ArctanBlocks.Range

namespace ArctanBlocks.Range

private def c0 : Checkpoint 8 (-2227872933384860029831242087347990810540455043463743042989755) (-1865195944229185141254063142895992306498985617783598826689098) := by
  constructor
  have e : start=((-2227872933384860029831242087347990810540455043463743042989755),(-1865195944229185141254063142895992306498985617783598826689098)) := by decide +kernel
  rw [← e]
  exact Reach.first

private def c8 : Checkpoint 17 (-2993498313568500903252911305008426725939767417919945285917087) (68646264110156983219478691042295111732964067825230764818446) := advanceCheckpoint c0 8 (by decide +kernel)
private def c16 : Checkpoint 40 (-1982090740721120027684361042337839712718906215413200123489676) (2309196577888123027208528305946535740530866701716833291957555) := advanceCheckpoint c8 8 (by decide +kernel)
private def c24 : Checkpoint 81 (-30970958329641784162383457789141210193382688922535558125561) (3061998609232413079529806882911157447873335279911486957913869) := advanceCheckpoint c16 8 (by decide +kernel)
private def c32 : Checkpoint 116 (1043748779647336458602051743762675106041852643187511447074636) (2884789296302536798463548384352088966651040893682852989070209) := advanceCheckpoint c24 8 (by decide +kernel)
private def c40 : Checkpoint 294 (2941772982706583441425157873576892576637301141995873801583675) (897967391448267965047495850673794152199614912928452418677347) := advanceCheckpoint c32 8 (by decide +kernel)
private def c48 : Checkpoint 398 (3077076727980541141468274900750889201428679993222374583553273) (-18966797797001776004944840737242855926498041008991741173483) := advanceCheckpoint c40 8 (by decide +kernel)
private def c56 : Checkpoint 562 (2890739568897385561135566143402898984822702890339029790473030) (-1057977238972870870481911817527143564802558938054446599134237) := advanceCheckpoint c48 8 (by decide +kernel)
private def c64 : Checkpoint 1440 (849958935686575528434670458199281561528620154360547895623849) (-2960326682889422440143441383665807996764097906227685016706884) := advanceCheckpoint c56 8 (by decide +kernel)
private def c72 : Checkpoint 1906 (-2104149196727582284817643243325746477574731659817957909624) (-3080189859099663952723382923927917490944499872217031577808746) := advanceCheckpoint c64 8 (by decide +kernel)
private def c80 : Checkpoint 2000 (-150289854046460926669198837378827542165950563869075065329737) (-3076559895752639563515620587549327729918274883192806045650855) := advanceCheckpoint c72 8 (by decide +kernel)
private def c88 : Checkpoint 4231 (-2205551471531358428687704151877431264906656952937469491215615) (-2150779254327574664751507985208455584477581118093276725987622) := advanceCheckpoint c80 8 (by decide +kernel)
private def c96 : Checkpoint 9073 (-3080673932087019458965483346896901544820112625041060932334428) (-30882577309669234439283144317499412379833718340088567424157) := advanceCheckpoint c88 8 (by decide +kernel)
private def c104 : Checkpoint 9171 (-3080829740047978629159251372861178511682602917169510662200439) (2213548603796153792594834006585029554884857325660196945303) := advanceCheckpoint c96 8 (by decide +kernel)
private def c112 : Checkpoint 9560 (-3078087036624718904121140218925509070887388262709859905961484) (130150259245384988789315837122306573826795631681435467345975) := advanceCheckpoint c104 8 (by decide +kernel)
private def c120 : Checkpoint 19624 (-2230195656649680215474713156715360407444897326403859368227887) (2125628229973751524471619831287562370014077206114498715032307) := advanceCheckpoint c112 8 (by decide +kernel)
private def c128 : Checkpoint 43454 (-44562340826571570974410806054688344519692762153068832515120) (3080640759343023341747275327102244985881457600498327149377498) := advanceCheckpoint c120 8 (by decide +kernel)
private def c136 : Checkpoint 44088 (62511098076465709459599095095780404033325254860321487020) (3080963555072647097624588820170440859719874049899463331448198) := advanceCheckpoint c128 8 (by decide +kernel)
private def c144 : Checkpoint 44178 (6345416930079503554454955070520253444359352784110875122859) (3080957092510107689249279612917740438728897481077789169480618) := advanceCheckpoint c136 8 (by decide +kernel)
private def c152 : Checkpoint 49020 (326154755539853081496518048526973626038789600446511364413198) (3063654871030117450565329542953535505622740059978660803223402) := advanceCheckpoint c144 8 (by decide +kernel)
private def c160 : Checkpoint 117677 (2561782438601195504197427728878158085005913935357628622052051) (1711648856425739707267232435363096782536840808440835354739693) := advanceCheckpoint c152 8 (by decide +kernel)
private def c168 : Checkpoint 211613 (3080983668906813395418680754539955316144761511083710649326951) (6819821894819449464022235536873747684813735091159334714851) := advanceCheckpoint c160 8 (by decide +kernel)
private def c176 : Checkpoint 212084 (3080991232826968642994498377537704681912077651109231182857734) (-30086677180555229278714741140254781550189984105085062488) := advanceCheckpoint c168 8 (by decide +kernel)
private def c184 : Checkpoint 212232 (3080990467246245394399597986290510120409169231591986289280722) (-2179360371940060855692677831593268047982605301670425804814) := advanceCheckpoint c176 8 (by decide +kernel)
private def c192 : Checkpoint 220019 (3078912193431282914920870264985121375666911161334673471971823) (-113173746971990144584384760111501872625767488357594158693990) := advanceCheckpoint c184 8 (by decide +kernel)
private def c200 : Checkpoint 437804 (2306536748525618590170529366381129293235444242667039294771574) (-2042649818607945710018652718865630809094378473397565529007739) := advanceCheckpoint c192 8 (by decide +kernel)
private def c208 : Checkpoint 999822 (62212125463629696520535923051637660303468173697063148320131) (-3080368791738555205920045803241180802301360437758057029729053) := advanceCheckpoint c200 8 (by decide +kernel)
private def c216 : Checkpoint 1020212 (15786384397786636431217378468315568801867085743506566834) (-3080996986557156288499781904739170829321454219770726502265886) := advanceCheckpoint c208 8 (by decide +kernel)
private def c224 : Checkpoint 1020237 (-59711593661573686439179773682909728615005002561706188993) (-3080996986055976522453100444669171949969582177918798754909394) := advanceCheckpoint c216 8 (by decide +kernel)
private def c232 : Checkpoint 1021276 (-3195771951003521440578509994098187973095711124681464622421) (-3080995330759012828866320478597329731525854743896719202216841) := advanceCheckpoint c224 8 (by decide +kernel)
private def c240 : Checkpoint 1076316 (-164842406885835983661783678910379078024870676190592543206924) (-3076584128107022398874054764874897905478267504432549874165726) := advanceCheckpoint c232 8 (by decide +kernel)
private def c248 : Checkpoint 2308027 (-2245029106851872970613029621940492485834331099599794183526672) (-2110069177171886258360384982962295695285561250819804582231347) := advanceCheckpoint c240 8 (by decide +kernel)
private def c256 : Checkpoint 4863972 (-3080874592554478043636394038597671870269612272133234804606001) (-27595819457188945963491926319391780694734099713138305808307) := advanceCheckpoint c248 8 (by decide +kernel)
private def c264 : Checkpoint 4907722 (-3080998182674239621191551190834687536209558207642686690674405) (-7408596726012433222741925431085838899507023301886572613) := advanceCheckpoint c256 8 (by decide +kernel)
private def c272 : Checkpoint 4907746 (-3080998182675164260024115378168824273154797545276151759341019) (7658224102312039926908924978531766802680626975003024455) := advanceCheckpoint c264 8 (by decide +kernel)
private def c280 : Checkpoint 4908397 (-3080998154599004632355663001319568229348264226050675150487909) (416317635308566415392958124976859352860577086769422209553) := advanceCheckpoint c272 8 (by decide +kernel)
private def c288 : Checkpoint 4942386 (-3080921924022359587560974129129766968530986128925735902250748) (21677484655725412970668515000977575845156929464954542972232) := advanceCheckpoint c280 8 (by decide +kernel)
private def c296 : Checkpoint 6841661 (-2912533036267120802527623766284739170504664997012732512183983) (1004839121995933246283402723104226031347747089156162377153068) := advanceCheckpoint c288 8 (by decide +kernel)
private def c304 : Checkpoint 17554223 (-899642202289290445942147205694708363842783041348317378400883) (2946726166953395704558473672508487199934878270512043614048483) := advanceCheckpoint c296 8 (by decide +kernel)
private def c312 : Checkpoint 23604599 (-514924807024824672038019270156936818352016942573349063872) (3080998388283873055125572633885041506220494795048584035676655) := advanceCheckpoint c304 8 (by decide +kernel)
private def c320 : Checkpoint 23608544 (-45358063351859608221941187629287977691877864622469649) (3080998431324264311055876608706314741622204956087250225261704) := advanceCheckpoint c312 8 (by decide +kernel)
private def c328 : Checkpoint 23608598 (7001824579250994254244296979463212172070088488538209818) (3080998431316457781778654868067255927439632425864829433792137) := advanceCheckpoint c320 8 (by decide +kernel)
private def c336 : Checkpoint 23611390 (371345306704037831640319335173457143015359818346871329155) (3080998408953452794184295381774629262530818257551545898492193) := advanceCheckpoint c328 8 (by decide +kernel)
private def c344 : Checkpoint 23757118 (19328503244283160257592634557585357522913919185234618178281) (3080937802893703305174982545958688372107716601921027738212368) := advanceCheckpoint c336 8 (by decide +kernel)
private def c352 : Checkpoint 32097649 (931589823899967648077767404666799814524855850021332666578940) (2936782566035493513875656863172554844409067684994074497617661) := advanceCheckpoint c344 8 (by decide +kernel)
private def c360 : Checkpoint 82355648 (2923274039207491722459882451562634261054398854376205966267075) (973149789259788271637926273677681208048517435272945726788916) := advanceCheckpoint c352 8 (by decide +kernel)
private def c368 : Checkpoint 113545136 (3080998418517358889856323076053810191835170142748141825129893) (630393311501031848544875607472432239589744324151792462690) := advanceCheckpoint c360 8 (by decide +kernel)
private def c376 : Checkpoint 113568365 (3080998483011517365400508809767337795983678240919999729846820) (148848871981248094032282900231232302373014732338437076) := advanceCheckpoint c368 8 (by decide +kernel)
private def c384 : Checkpoint 113568383 (3080998483011504408799921663502187614410644461975579653999766) (-339473453123505729129624973839675424725683639017351572) := advanceCheckpoint c376 8 (by decide +kernel)
private def c392 : Checkpoint 113569059 (3080998482954983999581772501663854915086980011374095809026498) (-18678633628568468525672221172028433052786633885551092580) := advanceCheckpoint c384 8 (by decide +kernel)
private def c400 : Checkpoint 113604299 (3080998328885587199614327407918174028561192384296724164203287) (-974551153579177627888924720020023585004454167446090142843) := advanceCheckpoint c392 8 (by decide +kernel)
private def c408 : Checkpoint 115449566 (3080582706560979797911676382584881266192961537978122111356520) (-50614639371377723342475460506721007416534897041591000980638) := advanceCheckpoint c400 8 (by decide +kernel)
private def c416 : Checkpoint 194108167 (2648897641244058585355300385566279167626561849308660699819791) (-1573497052177732703911483276932300448074274603011133125553993) := advanceCheckpoint c408 8 (by decide +kernel)
private def c424 : Checkpoint 498039725 (284652161409930021106829453008398260497556847819337287092232) (-3067820865671362924694161632218077510577715707527629550632094) := advanceCheckpoint c416 8 (by decide +kernel)
private def c432 : Checkpoint 546302281 (89097029611114524095954425176179698263499651788943907164) (-3080998492467900770939937673838565344898283212408972661721943) := advanceCheckpoint c424 8 (by decide +kernel)
private def c440 : Checkpoint 546318075 (24388972056732502552043904946512967042726446962056413) (-3080998493756246488572717056711422787659497981969375057482072) := advanceCheckpoint c432 8 (by decide +kernel)
private def c448 : Checkpoint 546318099 (-110960681454693510823127008976843031941906992836503722) (-3080998493756244710879998764971937459315122057426718179265303) := advanceCheckpoint c440 8 (by decide +kernel)
private def c456 : Checkpoint 546319138 (-5970467064142466115450596846214566905952095054980688649) (-3080998493750467181337941767100075242036950696637007873228202) := advanceCheckpoint c448 8 (by decide +kernel)
private def c464 : Checkpoint 546373283 (-311309206370561971088433216342398827487195932762078621919) (-3080998478028931768783639603229630515576951664783793666680190) := advanceCheckpoint c456 8 (by decide +kernel)
private def c472 : Checkpoint 549198852 (-16203557524163707079516505719119658603568831267192722420716) (-3080955884679779556891500645348484782934105793452132102876353) := advanceCheckpoint c464 8 (by decide +kernel)
private def c480 : Checkpoint 708601231 (-792337406336761086252528736082228953435375430206382977338060) (-2977373533338925096363367397008110784264057973001492046707244) := advanceCheckpoint c472 8 (by decide +kernel)
private def c488 : Checkpoint 1818118063 (-2874233170903169614011800420463595621219450367077037771982558) (-1109655536625032274163807249357925687906413347676471231287962) := advanceCheckpoint c480 8 (by decide +kernel)
private def c496 : Checkpoint 2627181964 (-3080998327575537353929601660097478727511332124155953715323290) (-1018708642803982493924472480854277607914403167346362651167) := advanceCheckpoint c488 8 (by decide +kernel)
private def c504 : Checkpoint 2628050516 (-3080998495989841572302300471015116850291956508502496044021869) (-292277417148423187965272608283389388027678229386202248) := advanceCheckpoint c496 8 (by decide +kernel)
private def c512 : Checkpoint 2628050769 (-3080998495989855489070992907603967124326365982483567857415738) (4327452914361547841775347867543192355353929500365493) := advanceCheckpoint c504 8 (by decide +kernel)
private def c520 : Checkpoint 2628051005 (-3080998495989842730346798038025575139513355675349102075258366) (281002325730577277800665777544871556337946296213083000) := advanceCheckpoint c512 8 (by decide +kernel)
private def c528 : Checkpoint 2628063300 (-3080998495954813840857852038003409098200275406847341797715888) (14695025424458056625052591525356221465674244065749624081) := advanceCheckpoint c520 8 (by decide +kernel)
private def c536 : Checkpoint 2628703916 (-3080998400861019979697359468226190367594428740431960608636915) (765626858656042399433460725861928900003216730068046550287) := advanceCheckpoint c528 8 (by decide +kernel)
private def c544 : Checkpoint 2662212743 (-3080741539905483607039201187684266807653342187129311368812339) (39790660196723440205785920530273791383449071772477315255358) := advanceCheckpoint c536 8 (by decide +kernel)
private def c552 : Checkpoint 4224776994 (-2740298250391757253492141316391972864974653558470075592747569) (1408302961921461544569872740979841226795983949222284190339104) := advanceCheckpoint c544 8 (by decide +kernel)
private def c560 : Checkpoint 10839867382 (-472015941993539755239161900038599982244987093167698871570833) (3044626854892403369764182943709505580916053800323328689609108) := advanceCheckpoint c552 8 (by decide +kernel)
private def c568 : Checkpoint 12641536296 (-156578598375170237747954239909641367820150121081144417020) (3080998492475451484933635235124390654308744936874330468730342) := advanceCheckpoint c560 8 (by decide +kernel)
private def c576 : Checkpoint 12642178580 (-44952311133403758859838499394039208833429326013722738) (3080998496454176830291668320872921307387119784743144110812744) := advanceCheckpoint c568 8 (by decide +kernel)
private def c584 : Checkpoint 12642178767 (621061438986695153855604743814932773020968295216416) (3080998496454177159962577124403317948283002892952120572601709) := advanceCheckpoint c576 8 (by decide +kernel)
private def c592 : Checkpoint 12642178923 (38639489379351939727692949080565218323456176441125252) (3080998496454176919235580057477432619418397269346841750963574) := advanceCheckpoint c584 8 (by decide +kernel)
private def c600 : Checkpoint 12642187074 (2025101696625006225712996793586780109154650463089266587) (3080998496453511703111661985923977450858520077236208280598082) := advanceCheckpoint c592 8 (by decide +kernel)
private def c608 : Checkpoint 12642611737 (105517011922228370831519024341015431142381970392526013315) (3080998494647325565267969826199649537412515169390968780058997) := advanceCheckpoint c600 8 (by decide +kernel)
private def c616 : Checkpoint 12664749366 (5495725963666837064855013048710932707717289998575690192857) (3080993594954454095797771773239802082983765311688498354871630) := advanceCheckpoint c608 8 (by decide +kernel)
private def c624 : Checkpoint 13850757300 (280908102895934372248821898029392526922442542204147289782183) (3068165962418888728968292101119615398320041663946992811453118) := advanceCheckpoint c616 8 (by decide +kernel)
private def c632 : Checkpoint 32514918988 (2496526616432078318413387845211620906979448136632294191495781) (1805521140573551384831233563590836170925726290820330926602994) := advanceCheckpoint c624 8 (by decide +kernel)
private def c640 : Checkpoint 60631867812 (3080984498231874852694372869593259883469266240960748606230941) (9287486316856979338851477953986333474680882229968188151582) := advanceCheckpoint c632 8 (by decide +kernel)
private def c648 : Checkpoint 60814862097 (3080998496549534634140906741841431491174102885760174552161699) (2679884418039013176777586675907862940867441761284422748) := advanceCheckpoint c640 8 (by decide +kernel)
private def c656 : Checkpoint 60814914980 (3080998496550700151699489380505660651874793395111557439265187) (730556092963721149574878220020280365960266731638333) := advanceCheckpoint c648 8 (by decide +kernel)
private def c664 : Checkpoint 60814915006 (3080998496550700151741080236403049651603194532406345658490625) (-586653031128289227381849409512450051647721590840471) := advanceCheckpoint c656 8 (by decide +kernel)
private def c672 : Checkpoint 60814915640 (3080998496550699978464453983883805751719097782481988801681908) (-32706290728927276227629630854720199554031647769125587) := advanceCheckpoint c664 8 (by decide +kernel)
private def c680 : Checkpoint 60814948670 (3080998496550227807895063060606267291580713992590186679516314) (-1706068024996081864546135794911572712669570165889543290) := advanceCheckpoint c672 8 (by decide +kernel)
private def c688 : Checkpoint 60816669600 (3080998495268406425649501972419006157233009109257377917079324) (-88890351480953497199946121934522697763174937105662451180) := advanceCheckpoint c680 8 (by decide +kernel)
private def c696 : Checkpoint 60906373833 (3080995017667573924387822727949709978575524156828477753542033) (-4629995193833886971208929213454764550411793735132104575170) := advanceCheckpoint c688 8 (by decide +kernel)
private def c704 : Checkpoint 65691453614 (3071837658557956310979649978929212437562481431915181003657049) (-237413426798979589485130601788988630539029815936016875852747) := advanceCheckpoint c696 8 (by decide +kernel)
private def c712 : Checkpoint 150886321710 (1894130631534060629110935328541192782895555747562620129950163) (-2429983721452724588732803132323603176621878955616697274588469) := advanceCheckpoint c704 8 (by decide +kernel)
private def c720 : Checkpoint 291428875580 (11816883986053369937948494184331270298230734594340391287990) (-3080975835206120471421935115212453185315644789045629280720840) := advanceCheckpoint c712 8 (by decide +kernel)
private def c728 : Checkpoint 292548449006 (3412251201503875654387906125182955732962414071449104574) (-3080998496568875745377379617423781760993626066389008409634517) := advanceCheckpoint c720 8 (by decide +kernel)
private def c736 : Checkpoint 292548772915 (978323648107825259327047281309811532664450100094252) (-3080998496570765310277215945173706390220115215501466991229630) := advanceCheckpoint c728 8 (by decide +kernel)
private def c744 : Checkpoint 292548773012 (-43238846034443745844995853831779529267915567752538) (-3080998496570765310433984314710753804911028399762764747092308) := advanceCheckpoint c736 8 (by decide +kernel)
private def c752 : Checkpoint 292548773254 (-2591879293861178282497381387666300927785672862938093) (-3080998496570765309348438915555938045659814600385404733474949) := advanceCheckpoint c744 8 (by decide +kernel)
private def c760 : Checkpoint 292548785874 (-135500316254714940066065669565296025797651468880154581) (-3080998496570762331057772346784961115586973325464694058609952) := advanceCheckpoint c752 8 (by decide +kernel)
private def c768 : Checkpoint 292549443394 (-7060211519005188799618190289443826967809981096744164778) (-3080998496562675966607269727867417325352858772896953444617088) := advanceCheckpoint c760 8 (by decide +kernel)
private def c776 : Checkpoint 292583702463 (-367840115016318097046869433163687890864353732962809186183) (-3080998474612567834149053330718462086213679437760005705865229) := advanceCheckpoint c768 8 (by decide +kernel)
private def c784 : Checkpoint 294372038541 (-19142140423413102203100003471054593697752795126608582156157) (-3080939031258412852784507153883987302602296308745870454754157) := advanceCheckpoint c776 8 (by decide +kernel)
private def c792 : Checkpoint 396637648374 (-923415099027177005021506874749007176237053220776440997278707) (-2939363245801454228988481663226111733022412178743967239464243) := advanceCheckpoint c784 8 (by decide +kernel)
private def c800 : Checkpoint 1017686735841 (-2920555148226860761984344701678855128153099591642193257176354) (-981279451563119040022558055779657827665258364650306390160918) := advanceCheckpoint c792 8 (by decide +kernel)
private def c808 : Checkpoint 1407001256932 (-3080998427485990599664217552049447452855694794775756880667279) (-652476720174726576547242065170777730774947134717578838324) := advanceCheckpoint c800 8 (by decide +kernel)
private def c816 : Checkpoint 1407299169603 (-3080998496574930723218608024893266596652112962934628450324508) (-187803630712751706651037816615475088241268825603733965) := advanceCheckpoint c808 8 (by decide +kernel)
private def c824 : Checkpoint 1407299255362 (-3080998496574936447111712113144471062472520861382956339642484) (-51553738600995848107165209353684613672352650116272) := advanceCheckpoint c816 8 (by decide +kernel)
private def c832 : Checkpoint 1407299255393 (-3080998496574936447112124350965971070550927547779050787898384) (16314522558688221463465236918908951082285831589633) := advanceCheckpoint c824 8 (by decide +kernel)
private def c840 : Checkpoint 1407299255805 (-3080998496574936446975635434183298071721370828848067100035582) (918305606216392681448761955593310061829751307260264) := advanceCheckpoint c832 8 (by decide +kernel)
private def c848 : Checkpoint 1407299277284 (-3080998496574936074123556359661890395353102282046203163456564) (47942253021751396000588619013134533760703473940793243) := advanceCheckpoint c840 8 (by decide +kernel)
private def c856 : Checkpoint 1407300396375 (-3080998496573923816385324135879252526137471230724561813119792) (2497965764924455298035669608641246964993064852611807694) := advanceCheckpoint c848 8 (by decide +kernel)
private def c864 : Checkpoint 1407358703507 (-3080998493826115236625296328953496858609888671429124255378126) (130146948911970944038840488228433351472013173456872789534) := advanceCheckpoint c856 8 (by decide +kernel)
private def c872 : Checkpoint 1410398634651 (-3080991040980936018272551744982772468923864057317478565655202) (6778000607976485881851969701750427092687084049872104899193) := advanceCheckpoint c864 8 (by decide +kernel)
private def c880 : Checkpoint 1574301584019 (-3061646671515159423858741606414190628818314119514881994318160) (344777311750468432637450822846178507871411947059693799726955) := advanceCheckpoint c872 8 (by decide +kernel)
private def c888 : Checkpoint 3813720465671 (-1672614768067568478550926376031579674960433787594844454038299) (2587452719093345858772388281167472166502631027529944063743910) := advanceCheckpoint c880 8 (by decide +kernel)
private def c896 : Checkpoint 6756882233140 (-5876068009789057337465141408969042517878401132399591244909) (3080992893164004583643042533779953834902230355897846928006546) := advanceCheckpoint c888 8 (by decide +kernel)
private def c904 : Checkpoint 6769777514372 (-1693881439180711880983888752031011109805380696587438474) (3080998496575337907271269147075959011405482780650666387061825) := advanceCheckpoint c896 8 (by decide +kernel)
private def c912 : Checkpoint 6769781235213 (-487180324550420799383475029472103084622331070751761) (3080998496575803541199121923549066501629711410898573285150021) := advanceCheckpoint c904 8 (by decide +kernel)
private def c920 : Checkpoint 6769781236284 (243016754581578587931215878448296298821369740025) (3080998496575803541237675405693670520846557011336239967970797) := advanceCheckpoint c912 8 (by decide +kernel)
private def c928 : Checkpoint 6769781236342 (26639425525200430420235110215245906775082106498338) (3080998496575803541237562197807776454688125405115804365447257) := advanceCheckpoint c920 8 (by decide +kernel)
private def c936 : Checkpoint 6769781239376 (1407444670210862026508998047345750812161406958029092) (3080998496575803540916308808045819124849524522132377477597892) := advanceCheckpoint c928 8 (by decide +kernel)
private def c944 : Checkpoint 6769781397438 (73343119023769182869461442528666508551456687146028885) (3080998496575802668277215518775665593122932194902340905267747) := advanceCheckpoint c936 8 (by decide +kernel)
private def c952 : Checkpoint 6769789632724 (3821305846697099374244924320827464864885491059623596521) (3080998496573433793791981948934230252157479614986035222653599) := advanceCheckpoint c944 8 (by decide +kernel)
private def c960 : Checkpoint 6770218712409 (199093543529742011247596495521024681676717427116664543842) (3080998490143109875522517679206574449265775438523350364533580) := advanceCheckpoint c952 8 (by decide +kernel)
private def c968 : Checkpoint 6792597382457 (10366388922944065145160969853351071666383392103578881555986) (3080981057047099839883420919876291866030104225764214328008531) := advanceCheckpoint c960 8 (by decide +kernel)
private def c976 : Checkpoint 8020554033167 (519849816688781408329291334104466102174914460971220138347796) (3036825300209286115125922051666081903751372108549655281222093) := advanceCheckpoint c968 8 (by decide +kernel)
private def c984 : Checkpoint 20265013167871 (2740797842204330464109939114086051075586016774760088129433823) (1407330424623649470987930814237573296939623634877279619449138) := advanceCheckpoint c976 8 (by decide +kernel)
private def c992 : Checkpoint 32539018883446 (3080997447694320240926683304296242397310860239752651794396481) (2542283335228988687888920256183250303564774396967020434020) := advanceCheckpoint c984 8 (by decide +kernel)
private def c1000 : Checkpoint 32565871772399 (3080998496575896798971140286888558124520380576136647881171015) (732156513450099735342345540144314024176774726660507516) := advanceCheckpoint c992 8 (by decide +kernel)
private def c1008 : Checkpoint 32565879509001 (3080998496575983792389941510007344265065067421388112700050479) (210614202849862948020696366852255726131347682950262) := advanceCheckpoint c1000 8 (by decide +kernel)
private def c1016 : Checkpoint 32565879511227 (3080998496575983792397143439267712057955183621817887113647792) (16400593423091975948623342289176157556875774052) := advanceCheckpoint c1008 8 (by decide +kernel)
private def c1024 : Checkpoint 32565879511281 (3080998496575983792397139309218979472654646437779624447987534) (-5092440970570463530742981349063966373713239542164) := advanceCheckpoint c1016 8 (by decide +kernel)
private def c1032 : Checkpoint 32565879514073 (3080998496575983792385383634676889637664852508958352126133443) (-269238471452917345853604655330992387000878992453609) := advanceCheckpoint c1024 8 (by decide +kernel)
private def c1040 : Checkpoint 32565879659542 (3080998496575983760444847195345188820031925234567682828877224) (-14031795355682368218065902744530473857549595582709628) := advanceCheckpoint c1032 8 (by decide +kernel)
private def c1048 : Checkpoint 32565887238707 (3080998496575897053984920205253670867146373224527002935094051) (-731082693323218320819110069775326387808307658592205606) := advanceCheckpoint c1040 8 (by decide +kernel)
private def c1056 : Checkpoint 32566282126493 (3080998496340527135888455600769683472790216488874561841278641) (-38090460918350109670995702260303909729505647663908956638) := advanceCheckpoint c1048 8 (by decide +kernel)
private def c1064 : Checkpoint 32586860436859 (3080997857569275913401132856508801375730111648807409215906918) (-1984327847008253731590330083795371564923200938315613895921) := advanceCheckpoint c1056 8 (by decide +kernel)
private def c1072 : Checkpoint 33669983919640 (3079286134531828312291898099341289319361933492907017377773494) (-102706560567049071400630820731589292825113757779783369058875) := advanceCheckpoint c1064 8 (by decide +kernel)
private def c1080 : Checkpoint 65727661428036 (2351996311814183548188857244416105095354873161273162543462781) (-1990141976120321259026000013026784789349239654504467447403676) := advanceCheckpoint c1072 8 (by decide +kernel)
private def c1088 : Checkpoint 152962199839367 (73538284022776769647081075817743759285178363301237151643776) (-3080120753588515928155330134208106808257411708755340450785837) := advanceCheckpoint c1080 8 (by decide +kernel)
private def c1096 : Checkpoint 156656327588988 (21617984005210788415466520568523802352542146568896807578) (-3080998496500179415978650900368909222998280581490218829296183) := advanceCheckpoint c1088 8 (by decide +kernel)
private def c1104 : Checkpoint 156657426463674 (6221280562120707071813341712193925829362418815308527) (-3080998496576021256650656046165042960661873288768929782062730) := advanceCheckpoint c1096 8 (by decide +kernel)
private def c1112 : Checkpoint 156657426779913 (1774059495976332628271597408451449033262390086125) (-3080998496576021262931809874713117795837899241470058203560999) := advanceCheckpoint c1104 8 (by decide +kernel)
private def c1120 : Checkpoint 156657426780010 (-133649958409399338515481841350169266554459298926) (-3080998496576021262931810388660773863731474963432582515411165) := advanceCheckpoint c1112 8 (by decide +kernel)
private def c1128 : Checkpoint 156657426780397 (-7744820668163397188076100956065518512434240118815) (-3080998496576021262931800681629883968382367473427292236356148) := advanceCheckpoint c1120 8 (by decide +kernel)
private def c1136 : Checkpoint 156657426800550 (-404096043674924786569784906054469459393355560880945) (-3080998496576021262905311568544349998701425175516121803185374) := advanceCheckpoint c1128 8 (by decide +kernel)
private def c1144 : Checkpoint 156657427850566 (-21054873811509266243792396860979097624518342622620522) (-3080998496576021190989662801193490901370479829415288133165281) := advanceCheckpoint c1136 8 (by decide +kernel)
private def c1152 : Checkpoint 156657482558042 (-1096992505299573128645296211617014342019173487775163086) (-3080998496575825970312153782783339936897632692358529110955862) := advanceCheckpoint c1144 8 (by decide +kernel)
private def c1160 : Checkpoint 156660332918959 (-57154817920269541937723553579318862957099267427259563497) (-3080998496045889032376283022075782950879768207296722937309062) := advanceCheckpoint c1152 8 (by decide +kernel)
private def c1168 : Checkpoint 156808884934342 (-2977304367710661558530003235999789324739219268730823360155) (-3080997058025600480691773672153000384870938114725771071263844) := advanceCheckpoint c1160 8 (by decide +kernel)
private def c1176 : Checkpoint 164667348236684 (-153573225544542607987218646718039893011848562455875936814952) (-3077168666209174712667690386711852993088344452975494681085627) := advanceCheckpoint c1168 8 (by decide +kernel)
private def c1184 : Checkpoint 349112315575121 (-2213030852373174122890745293344523513251742907876002230975894) (-2143605883167005844660515772274449826433765446933482064395571) := advanceCheckpoint c1176 8 (by decide +kernel)
private def c1192 : Checkpoint 746174368303578 (-3080847560979186637286129358620512666521637229836539981523165) (-30496588536228983501213296913030928911434965984687553144328) := advanceCheckpoint c1184 8 (by decide +kernel)
private def c1200 : Checkpoint 753594842491404 (-3080998496563307547010789679351519264380406101590799494555307) (-8853805805793826476042523533957840911551806804555627392) := advanceCheckpoint c1192 8 (by decide +kernel)
private def c1208 : Checkpoint 753597007462224 (-3080998496576029051237107939276320810732373456515866315986910) (-2547962604722072733226618324812152234706654496934272) := advanceCheckpoint c1200 8 (by decide +kernel)
private def c1216 : Checkpoint 753597008085265 (-3080998496576029052290682507131052381631870114044125437037892) (-727989266234452378944660519935634084438336306222) := advanceCheckpoint c1208 8 (by decide +kernel)
private def c1224 : Checkpoint 753597008085447 (-3080998496576029052290682593588633192057206781465719566692561) (16097719728374886818008437028995159351336800265) := advanceCheckpoint c1216 8 (by decide +kernel)
private def c1232 : Checkpoint 753597008085689 (-3080998496576029052290682430215917272716319400858487742486045) (1005488107656691050255988884989269326455714754052) := advanceCheckpoint c1224 8 (by decide +kernel)
private def c1240 : Checkpoint 753597008098307 (-3080998496576029052290233747748185295017327726639692707632955) (52592793540602863075039185046536075651583048481966) := advanceCheckpoint c1232 8 (by decide +kernel)
private def c1248 : Checkpoint 753597008755730 (-3080998496576029051071962355353785037368792844384106986501986) (2740394432831028999284040521746227414622766288280557) := advanceCheckpoint c1240 8 (by decide +kernel)
private def c1256 : Checkpoint 753597043008476 (-3080998496576025743974310507306123856374727207453446231010808) (142778976466872430802925414721065217838785279102146056) := advanceCheckpoint c1248 8 (by decide +kernel)
private def c1264 : Checkpoint 753598827631259 (-3080998496567048395451036534444938607677014993335606082901248) (7439003997361632172391107611395793851332251560680511030) := advanceCheckpoint c1256 8 (by decide +kernel)
private def c1272 : Checkpoint 753691812827210 (-3080998472198558213811251434770177682456877073251831349213397) (387574381783272159818176155451028067405857222789309894195) := advanceCheckpoint c1264 8 (by decide +kernel)
private def c1280 : Checkpoint 758546167342148 (-3080932488045708975049643952205364936469308332654052204440381) (20167796315629270738379962807083303507335879573221919611982) := advanceCheckpoint c1272 8 (by decide +kernel)
private def c1288 : Checkpoint 1035582726891026 (-2926658492958957383405332931624148405130330842922952476952612) (962923569913500003765996104774928312194697513726057572184590) := advanceCheckpoint c1280 8 (by decide +kernel)
private def c1296 : Checkpoint 2657082123571461 (-941851525429090543059132794507312469343264440556942592600955) (2933507702384750094923901242212418142055567630150126630458179) := advanceCheckpoint c1288 8 (by decide +kernel)
private def c1304 : Checkpoint 3624498000994604 (-563837114910385808609334420510430162203898964257177848931) (3080998444983617503206760727206440020404386565061374211909658) := advanceCheckpoint c1296 8 (by decide +kernel)
private def c1312 : Checkpoint 3625161170806899 (-162288128484933333212480083520667266967328285355024184) (3080998496576026397367017283254109896307205544558816181141444) := advanceCheckpoint c1304 8 (by decide +kernel)
private def c1320 : Checkpoint 3625161361703238 (-46702445299212310393670418021318084459416380130677) (3080998496576030671538951021771026746347153859541131763710872) := advanceCheckpoint c1312 8 (by decide +kernel)
private def c1328 : Checkpoint 3625161361758174 (-12735099086312127704776094445783020267898243259) (3080998496576030671539304991095973691499115323071562813405954) := advanceCheckpoint c1320 8 (by decide +kernel)
private def c1336 : Checkpoint 3625161361758201 (10212006188805199211152760093497265718420921086) (3080998496576030671539304991108534596300279198996614251210393) := advanceCheckpoint c1328 8 (by decide +kernel)
private def c1344 : Checkpoint 3625161361758852 (563492211155471231470933666939379472700967706122) (3080998496576030671539304939672456575037547546027612385599287) := advanceCheckpoint c1336 8 (by decide +kernel)
private def c1352 : Checkpoint 3625161361792757 (29379107187047028998233673181240797267582251498492) (3080998496576030671539164921764883518637374666565684641253780) := advanceCheckpoint c1344 8 (by decide +kernel)
private def c1360 : Checkpoint 3625161363559284 (1530737663856452417288233164404031339009318891189507) (3080998496576030671159045718490551291930228439467568975941168) := advanceCheckpoint c1352 8 (by decide +kernel)
private def c1368 : Checkpoint 3625161455598068 (79753835366875209533645975024365544903966410710734304) (3080998496576029639296966182267172107582743200834805693956700) := advanceCheckpoint c1360 8 (by decide +kernel)
private def c1376 : Checkpoint 3625166250964199 (4155298124700941514141117228056562451972141669055287080) (3080998496573228576289857769081541179832567977354107604569166) := advanceCheckpoint c1368 8 (by decide +kernel)
private def c1384 : Checkpoint 3625416102369001 (216494601289035623438652309064708414828856013003664283171) (3080998488969744511864530001607706770412406442215722662622538) := advanceCheckpoint c1376 8 (by decide +kernel)
private def c1392 : Checkpoint 3638448281355192 (11271787899812470386504363010501051215804290058186268378816) (3080977877671519882345814776934907295886611827655957099233057) := advanceCheckpoint c1384 8 (by decide +kernel)
private def c1400 : Checkpoint 4356677154342935 (563137327531098868885430391946626859146257580314445794622479) (3029096909351844028131133070825649791278683672293687383531038) := advanceCheckpoint c1392 8 (by decide +kernel)
private def c1408 : Checkpoint 11096953948155124 (2771557427800757490638806641983827600291897822552276551809418) (1345741862433584241921510221197214697702544557777298647636915) := advanceCheckpoint c1400 8 (by decide +kernel)
private def c1416 : Checkpoint 17427260744398352 (3080997826676819846287672122530567064519207164143396336511106) (2031727461085519105449412552028487564948641967617712547533) := advanceCheckpoint c1408 8 (by decide +kernel)
private def c1424 : Checkpoint 17438753421732381 (3080998496575975463527455151141821591903749011866931348429786) (585034857781278921258818157271333205464847599598344893) := advanceCheckpoint c1416 8 (by decide +kernel)
private def c1432 : Checkpoint 17438756732134377 (3080998496576031008143422523553300607986263373083540961964359) (168361994022006600746098239378716061808745325940930) := advanceCheckpoint c1424 8 (by decide +kernel)
private def c1440 : Checkpoint 17438756733087049 (3080998496576031008148022621291650954350168538119130872638159) (48332404074170079448660618738423738377538227775) := advanceCheckpoint c1432 8 (by decide +kernel)
private def c1448 : Checkpoint 17438756733087325 (3080998496576031008148022621672120387511162369227291284879752) (-429993272744794034377267677656473825798149365) := advanceCheckpoint c1440 8 (by decide +kernel)
private def c1456 : Checkpoint 17438756733087478 (3080998496576031008148022621550542341297863522412763206682854) (-27461322236795097931264108690478241006951005650) := advanceCheckpoint c1448 8 (by decide +kernel)
private def c1464 : Checkpoint 17438756733095473 (3080998496576031008148022285208130880177778190947618366591565) (-1439980767122623145533461506196986948340917092692) := advanceCheckpoint c1456 8 (by decide +kernel)
private def c1472 : Checkpoint 17438756733512007 (3080998496576031008147109008999561815915110973592506361329743) (-75031272130338627491039530974997292543134116355488) := advanceCheckpoint c1464 8 (by decide +kernel)
private def c1480 : Checkpoint 17438756755214088 (3080998496576031005667939164032930256616220104675483992487322) (-3909254084784949314684470933094925492800439646355569) := advanceCheckpoint c1472 8 (by decide +kernel)
private def c1488 : Checkpoint 17438757885926376 (3080998496576024275781013089921657407482872290522398255976354) (-203678239646545611084285814781390726438157057349377739) := advanceCheckpoint c1480 8 (by decide +kernel)
private def c1496 : Checkpoint 17438816797861192 (3080998496557755534188552258362659974723552289369181534142770) (-10611946833085155505227850874986358925002472230692973592) := advanceCheckpoint c1488 8 (by decide +kernel)
private def c1504 : Checkpoint 17441886369469234 (3080998446969337580423373904604635883575594007784921860878325) (-552879998988143068749484843541556474049486088446274184996) := advanceCheckpoint c1496 8 (by decide +kernel)
private def c1512 : Checkpoint 17602271686763491 (3080864317159800881862090911911438866854087168158057645219639) (-28754045893355640284859634789129784519091197404126679158149) := advanceCheckpoint c1504 8 (by decide +kernel)
private def c1520 : Checkpoint 25972833899630286 (2839756151983230585037832707505358936368461514413605356072390) (-1195130425174239520457779910587957644648435234171011256655087) := advanceCheckpoint c1512 8 (by decide +kernel)
private def c1528 : Checkpoint 66640695003076008 (702926454980009842271009486444861295072969858732329349367063) (-2999741011286307689024636053862295452108925101970504835733926) := advanceCheckpoint c1520 8 (by decide +kernel)
private def c1536 : Checkpoint 83880431972973422 (305322579656936195910892205862914018033491401604188715435) (-3080998481447513816453757461087441620081872743413322495182432) := advanceCheckpoint c1528 8 (by decide +kernel)
private def c1544 : Checkpoint 83888742424063534 (87873870869410208457332023692107086241538178979074654) (-3080998496576029824986599948349812862669009883288781605746807) := advanceCheckpoint c1536 8 (by decide +kernel)
private def c1552 : Checkpoint 83888744815985249 (25288451453397704100895239600080864657923925543368) (-3080998496576031078121996456304988743521826383909576215829133) := advanceCheckpoint c1544 8 (by decide +kernel)
private def c1560 : Checkpoint 83888744816673600 (7248346115306681995260556204612269716734101499) (-3080998496576031078122100238675150683737840009325907825209465) := advanceCheckpoint c1552 8 (by decide +kernel)
private def c1568 : Checkpoint 83888744816673801 (-133820576603270226953126097351056971808903722) (-3080998496576031078122100238683717993948003019060289956307467) := advanceCheckpoint c1560 8 (by decide +kernel)
private def c1576 : Checkpoint 83888744816674037 (-8801439180039808469046508740519526827687894948) (-3080998496576031078122100238671201096189229314397738049233421) := advanceCheckpoint c1568 8 (by decide +kernel)
private def c1584 : Checkpoint 83888744816686331 (-460325604903094228088446710276781515993625188068) (-3080998496576031078122100204298316101934108071867902686574423) := advanceCheckpoint c1576 8 (by decide +kernel)
private def c1592 : Checkpoint 83888744817326873 (-23985638128040506341008815193009423469209641764587) (-3080998496576031078122006874477907701984224958070539843283630) := advanceCheckpoint c1584 8 (by decide +kernel)
private def c1600 : Checkpoint 83888744850700086 (-1249690222007106694414323429496804470111820207016040) (-3080998496576031077868655518276013679456637275118262527169388) := advanceCheckpoint c1592 8 (by decide +kernel)
private def c1608 : Checkpoint 83888746589496530 (-65110809896994073571046356965269553765906922643414290) (-3080998496576030390128002259975657245146929696139491751973141) := advanceCheckpoint c1600 8 (by decide +kernel)
private def c1616 : Checkpoint 83888837183532439 (-3392373989606981722132934329724377105187628951399551170) (-3080998496574163469082688152570350763221057234519602717140682) := advanceCheckpoint c1608 8 (by decide +kernel)
private def c1624 : Checkpoint 83893557356606412 (-176746034605225780788323540332523485970717762627312594538) (-3080998491506382259876463773572743312058528056072424434133784) := advanceCheckpoint c1616 8 (by decide +kernel)
private def c1632 : Checkpoint 84139709857151462 (-9203469006910199734077498493534131929398555521239643835907) (-3080984750378034998484687932889351499041096407765057988873131) := advanceCheckpoint c1624 8 (by decide +kernel)
private def c1640 : Checkpoint 97570464636861907 (-463718791811178530027230169980543057385630272564047552069550) (-3045901610036828597160074103865752047569234993341797284482379) := advanceCheckpoint c1632 8 (by decide +kernel)
private def c1648 : Checkpoint 243933951391520651 (-2698807204731910299942832440048057360968649113175515871069030) (-1486267609682353490933268197325699004602963509216754397641454) := advanceCheckpoint c1640 8 (by decide +kernel)
private def c1656 : Checkpoint 403121351161734783 (-3080996797706128185570055446027766159118663772454438968444736) (-3235495069894420868404856427563169766604907495315299888416) := advanceCheckpoint c1648 8 (by decide +kernel)
private def c1664 : Checkpoint 403544787388553442 (-3080998496575890133563216932309484879872934523746507617299075) (-931981534988911875903253587908557234547464262757900980) := advanceCheckpoint c1656 8 (by decide +kernel)
private def c1672 : Checkpoint 403544909423054305 (-3080998496576031092656607872047857510272815442144089249015429) (-268207028859166470015714286161370923228632527350634) := advanceCheckpoint c1664 8 (by decide +kernel)
private def c1680 : Checkpoint 403544909458173581 (-3080998496576031092668281848276692754841551637196338372293133) (-77177569933777003811658450272189414257166425261) := advanceCheckpoint c1672 8 (by decide +kernel)
private def c1688 : Checkpoint 403544909458183687 (-3080998496576031092668281849243419287790720553633741776668417) (-19934992468921533639595164127847779404317685) := advanceCheckpoint c1680 8 (by decide +kernel)
private def c1696 : Checkpoint 403544909458183710 (-3080998496576031092668281849243415637371140950427520443961436) (155666195305674114568700458819086810099163286) := advanceCheckpoint c1688 8 (by decide +kernel)
private def c1704 : Checkpoint 403544909458184804 (-3080998496576031092668281849231682259758862731453385331145698) (8508174865975559908731715641006985806597897555) := advanceCheckpoint c1696 8 (by decide +kernel)
private def c1712 : Checkpoint 403544909458241797 (-3080998496576031092668281817303560578261020596892700840204638) (443640283337140587716778716425986874050886627565) := advanceCheckpoint c1704 8 (by decide +kernel)
private def c1720 : Checkpoint 403544909461211224 (-3080998496576031092668195141921914683977583944250111937366591) (23114723248900649671803890231952330412148613682423) := advanceCheckpoint c1712 8 (by decide +kernel)
private def c1728 : Checkpoint 403544909615922989 (-3080998496576031092432908354086972428930492653662219316899953) (1204313405479010186140194037138188341635997514895838) := advanceCheckpoint c1720 8 (by decide +kernel)
private def c1736 : Checkpoint 403544917676647175 (-3080998496576030453729874031012939978083679380362787112802266) (62746605870472084027664737394771644763882997713824268) := advanceCheckpoint c1728 8 (by decide +kernel)
private def c1744 : Checkpoint 403545337653079658 (-3080998496574296648773782201795110536596228115994849500654511) (3269195323427422805193027922993578847765593250872723857) := advanceCheckpoint c1736 8 (by decide +kernel)
private def c1752 : Checkpoint 403567219448821415 (-3080998491867857026750479450343520753081683142221127016064739) (170328372314351711950096775788570899086551204927530422017) := advanceCheckpoint c1744 8 (by decide +kernel)
private def c1760 : Checkpoint 404708296395057241 (-3080985729975300325306899145339985702097256510410256845808786) (8869475313098698141004689368294486251992699544353865850411) := advanceCheckpoint c1752 8 (by decide +kernel)
private def c1768 : Checkpoint 466867205999766072 (-3048328296859980299620416889521573207443892228529024113711423) (447488916585087837225740547326239589476309388678813873090872) := advanceCheckpoint c1760 8 (by decide +kernel)
private def c1776 : Checkpoint 1163620563799660299 (-1508890866301453638764107206304846841458538126252280821093220) (2686224132401429501352217868134935069666606619286518751592540) := advanceCheckpoint c1768 8 (by decide +kernel)
private def c1784 : Checkpoint 1939075698164104585 (-3442749544659961675888910104415996253698268448893977007261) (3080996573087892390833011717108287777693408434053682058141195) := advanceCheckpoint c1776 8 (by decide +kernel)
private def c1792 : Checkpoint 1941243034287065469 (-991740093798095540663328392494971043738140448108101860) (3080998496575871480487074753947688608670004457921793193676614) := advanceCheckpoint c1784 8 (by decide +kernel)
private def c1800 : Checkpoint 1941243658972478764 (-285404443315147544812089914415019734393262454713462) (3080998496576031095678916878022884440267877348304938076614229) := advanceCheckpoint c1792 8 (by decide +kernel)
private def c1808 : Checkpoint 1941243659152251693 (-82133883060230470105478168535879715914732592167) (3080998496576031095692135918873021202446904888882554081387619) := advanceCheckpoint c1800 8 (by decide +kernel)
private def c1816 : Checkpoint 1941243659152303429 (-22326652898608636124028402049908381744610431) (3080998496576031095692135919967813130609857064505327242892667) := advanceCheckpoint c1808 8 (by decide +kernel)
private def c1824 : Checkpoint 1941243659152303455 (18938625951526664930107577475701677522498941) (3080998496576031095692135919967813163927153135095576193035451) := advanceCheckpoint c1816 8 (by decide +kernel)
private def c1832 : Checkpoint 1941243659152304106 (1052157723314529599620331339557084238645197865) (3080998496576031095692135919967633832883110246599740331911567) := advanceCheckpoint c1824 8 (by decide +kernel)
private def c1840 : Checkpoint 1941243659152338006 (54855732839451991629983743472275836166063852712) (3080998496576031095692135919479487051934897793116244835429119) := advanceCheckpoint c1832 8 (by decide +kernel)
private def c1848 : Checkpoint 1941243659154104277 (2858150553603793242013455828710494508902472723180) (3080998496576031095692134594257972738807518743341705992993473) := advanceCheckpoint c1840 8 (by decide +kernel)
private def c1856 : Checkpoint 1941243659246129745 (148914173562860337233317991839393433258345581959782) (3080998496576031095688537179027788729451026079303417615972677) := advanceCheckpoint c1848 8 (by decide +kernel)
private def c1864 : Checkpoint 1941243664040800081 (7758660641086335744083839697401478366016158755030825) (3080998496576031085923092702626737265110662048716148651666162) := advanceCheckpoint c1856 8 (by decide +kernel)
private def c1872 : Checkpoint 1941243913850609366 (404238304887642035064812089569041002440415633860154198) (3080998496576004576917894486179172835899822682387644985048846) := advanceCheckpoint c1864 8 (by decide +kernel)
private def c1880 : Checkpoint 1941256929358252202 (21061418354043968128367766195705666296418805289981784844) (3080998496504044149969479620023121060058692530816226364713689) := advanceCheckpoint c1872 8 (by decide +kernel)
private def c1888 : Checkpoint 1941935131244955464 (1097257978765252068633104502930255968789836823546241045999) (3080998301188868220061528675497776646608725728301228472247347) := advanceCheckpoint c1880 8 (by decide +kernel)
private def c1896 : Checkpoint 1977470346470729031 (56963171672093809732824325822460155292551257681837460412823) (3080471868557935632539932150995954349705834523549358633804588) := advanceCheckpoint c1888 8 (by decide +kernel)
private def c1904 : Checkpoint 3411206781248999163 (1646328227435453154727789427158970627417497680192748050234892) (2604257111625694059299463499062397543978047387983473192637821) := advanceCheckpoint c1896 8 (by decide +kernel)
private def c1912 : Checkpoint 8682704583090363748 (3072839475244298353177924436972710932987240098404519237604753) (224074307505588483469776299977420275329074246950026747353757) := advanceCheckpoint c1904 8 (by decide +kernel)
private def c1920 : Checkpoint 9338099981135451719 (3080998495806345295072964095362848401893445296751809046166572) (68868001222397556974458384240489242858830529941971578983) := advanceCheckpoint c1912 8 (by decide +kernel)
private def c1928 : Checkpoint 9338308653223473556 (3080998496576031032574264202554563326040710085539528313139098) (19819322684056272435162459220889975531951576032140695) := advanceCheckpoint c1920 8 (by decide +kernel)
private def c1936 : Checkpoint 9338308713277281126 (3080998496576031096320728143772661403367634199440729695313534) (5703632385072348494752851157160003228591339499506) := advanceCheckpoint c1928 8 (by decide +kernel)
private def c1944 : Checkpoint 9338308713294563496 (3080998496576031096320733423136089953546150610915332928541394) (1640983619268692671141007335404907697746216893) := advanceCheckpoint c1936 8 (by decide +kernel)
private def c1952 : Checkpoint 9338308713294568469 (3080998496576031096320733423136527046994830147813742220443098) (236242641533367444066372165357833294743919) := advanceCheckpoint c1944 8 (by decide +kernel)
private def c1960 : Checkpoint 9338308713294568503 (3080998496576031096320733423136527028034319784984664261333235) (-10981414870094101160443605637084640774361391) := advanceCheckpoint c1952 8 (by decide +kernel)
private def c1968 : Checkpoint 9338308713294570261 (3080998496576031096320733423136470395518809503778497556512074) (-591000294441890804529725689313147371101897868) := advanceCheckpoint c1960 8 (by decide +kernel)
private def c1976 : Checkpoint 9338308713294661827 (3080998496576031096320733422982563892306624915633475115458588) (-30801471697667642544400005249029921708404899798) := advanceCheckpoint c1968 8 (by decide +kernel)
private def c1984 : Checkpoint 9338308713299432564 (3080998496576031096320733005182112814595329299225278039686787) (-1604815993581046747338314098764544726848886047601) := advanceCheckpoint c1976 8 (by decide +kernel)
private def c1992 : Checkpoint 9338308713547995391 (3080998496576031096319598855136954210406313625291001887426978) (-83613423739738337052265744588776130877011339382977) := advanceCheckpoint c1984 8 (by decide +kernel)
private def c2000 : Checkpoint 9338308726498506215 (3080998496576031093240866355827537208403663612067536130550245) (-4356389744903842254368350595105638252969712741455468) := advanceCheckpoint c1992 8 (by decide +kernel)
private def c2008 : Checkpoint 9338309401240324862 (3080998496576022735798682864321974915921781091130772109301127) (-226974694044952387208917861558442707395975483004693450) := advanceCheckpoint c2000 8 (by decide +kernel)
private def c2016 : Checkpoint 9338344556382131234 (3080998496553335886823854382407261430880218978133573147059391) (-11825726729390190179462744197374619195763866247766386196) := advanceCheckpoint c2008 8 (by decide +kernel)
private def c2024 : Checkpoint 9340176305769971157 (3080998434972952333961766855188867677035375868934929980243245) (-616115234601147079168656926691197153884476094582819225821) := advanceCheckpoint c2016 8 (by decide +kernel)
private def c2032 : Checkpoint 9435916435879880515 (3080831936959997055101951773829878311350892753777492854092015) (-32036106365734126140412646937962269682168112377693615702607) := advanceCheckpoint c2024 8 (by decide +kernel)
private def c2040 : Checkpoint 14332643539673679451 (2802554911782089298552443884461188993171309332243231078024248) (-1279936600910314451542020941686675515487103480623607665950304) := advanceCheckpoint c2032 8 (by decide +kernel)
private def c2048 : Checkpoint 36774474838065225499 (612454696420863740727676393838251554938388602649746819444152) (-3019511712303131891094056286036365316863810616875093031945471) := advanceCheckpoint c2040 8 (by decide +kernel)
private def c2056 : Checkpoint 44918548986056937275 (217689561557037495910591898677674234047192928404151719240) (-3080998488885546124987973936739525545427844581609011592165207) := advanceCheckpoint c2048 8 (by decide +kernel)
private def c2064 : Checkpoint 44921721928309114690 (62650927444346533870972964126750515457857687520214997) (-3080998496576030459460067969899074313181539582373020078151260) := advanceCheckpoint c2056 8 (by decide +kernel)
private def c2072 : Checkpoint 44921722841512300119 (18029772544938637615169340755581604231518079451413) (-3080998496576031096451353251350612643101265909852652035170704) := advanceCheckpoint c2064 8 (by decide +kernel)
private def c2080 : Checkpoint 44921722841775103027 (5188597031844059764411253062529980254023349596) (-3080998496576031096451406005786016973224741576155271940886349) := advanceCheckpoint c2072 8 (by decide +kernel)
private def c2088 : Checkpoint 44921722841775178657 (1442542761305296424071598513175154808521888) (-3080998496576031096451406005790385993994097064079014005820772) := advanceCheckpoint c2080 8 (by decide +kernel)
private def c2096 : Checkpoint 44921722841775178690 (-820793191884320834755171973060967398663248) (-3080998496576031096451406005790385994247661156270247165661544) := advanceCheckpoint c2088 8 (by decide +kernel)
private def c2104 : Checkpoint 44921722841775179341 (-45470238813897679146228920614873384871519598) (-3080998496576031096451406005790385659322701842833493079078555) := advanceCheckpoint c2096 8 (by decide +kernel)
private def c2112 : Checkpoint 44921722841775213246 (-2370876465871289893110303042995171800693692915) (-3080998496576031096451406005789473807500982099600956411765311) := advanceCheckpoint c2104 8 (by decide +kernel)
private def c2120 : Checkpoint 44921722841776979773 (-123529787719814117640797936394310494026726952500) (-3080998496576031096451406003313981023904955578806074127245484) := advanceCheckpoint c2112 8 (by decide +kernel)
private def c2128 : Checkpoint 44921722841869018557 (-6436096118472284930722571126663993218479411451666) (-3080998496576031096451399283402684276411925834158342868730325) := advanceCheckpoint c2120 8 (by decide +kernel)
private def c2136 : Checkpoint 44921722846664382702 (-335330643918863598061599469104793855850516029415979) (-3080998496576031096433157596897456527713476958136157830773139) := advanceCheckpoint c2128 8 (by decide +kernel)
private def c2144 : Checkpoint 44921723096510330964 (-17471249305313743520806412439726331887716384391814076) (-3080998496576031046914778086878475916679327665880317571054781) := advanceCheckpoint c2136 8 (by decide +kernel)
private def c2152 : Checkpoint 44921736113874912954 (-910279274708167703842627371823562681285698773094727387) (-3080998496575896625701276781315440233709536619112380075642198) := advanceCheckpoint c2144 8 (by decide +kernel)
private def c2160 : Checkpoint 44922414342046987353 (-47426829720081202530242567731390300100989369441024890649) (-3080998496211002651950295045525285014102851421600863386895248) := advanceCheckpoint c2152 8 (by decide +kernel)
private def c2168 : Checkpoint 44957759728974083184 (-2470632588345466196046318297955840922953756865261286719923) (-3080997505983797012094354519684205588796255333393274590635400) := advanceCheckpoint c2160 8 (by decide +kernel)
private def c2176 : Checkpoint 46822745781085985703 (-127663504903361578576751475083517384971579327034107818070233) (-3078352443340358205215482567558044287208008054585830551721684) := advanceCheckpoint c2168 8 (by decide +kernel)
private def c2184 : Checkpoint 95636779224467664478 (-2112799952335403511399952695218371999410680558698427156363093) (-2242460277756393291692266852062821186318090576170671177124665) := advanceCheckpoint c2176 8 (by decide +kernel)
private def c2192 : Checkpoint 212801965401890294452 (-3080635252312546723180968828068305843743696751435270605820967) (-47309387154934583617589041205146779983086797960129727825682) := advanceCheckpoint c2184 8 (by decide +kernel)
private def c2200 : Checkpoint 216093963608935341672 (-3080998496545116984925661954204448276165143443888667591947896) (-13801907927313236342132810544778091239801488214166289232) := advanceCheckpoint c2192 8 (by decide +kernel)
private def c2208 : Checkpoint 216094931365769748761 (-3080998496576031093918300634253775020126620628608016714686828) (-3971948282876949928374466749708287732236097469229184) := advanceCheckpoint c2200 8 (by decide +kernel)
private def c2216 : Checkpoint 216094931644273904200 (-3080998496576031096478569954876369046109899002497504309406858) (-1143052871841831697730940492910408970921376500165) := advanceCheckpoint c2208 8 (by decide +kernel)
private def c2224 : Checkpoint 216094931644354052519 (-3080998496576031096478570166913112551517900737876304927817017) (-328938137791485041059417808559908131174049630) := advanceCheckpoint c2216 8 (by decide +kernel)
private def c2232 : Checkpoint 216094931644354075584 (-3080998496576031096478570166913130111568615192555357666212477) (-86230980079573084328994912132810314773356) := advanceCheckpoint c2224 8 (by decide +kernel)
private def c2240 : Checkpoint 216094931644354075610 (-3080998496576031096478570166913130111557547280818757387388681) (284467028899249448102642165465969223007980) := advanceCheckpoint c2232 8 (by decide +kernel)
private def c2248 : Checkpoint 216094931644354076677 (-3080998496576031096478570166913130072630261225456272458177294) (15497343012760927952112518557059263560324028) := advanceCheckpoint c2240 8 (by decide +kernel)
private def c2256 : Checkpoint 216094931644354132243 (-3080998496576031096478570166913024232589525086362061409785634) (807736018663424392793277376164474043732548375) := advanceCheckpoint c2248 8 (by decide +kernel)
private def c2264 : Checkpoint 216094931644357027344 (-3080998496576031096478570166625699851082147603864583201851360) (42084973576070756010619756816443304227118644702) := advanceCheckpoint c2256 8 (by decide +kernel)
private def c2272 : Checkpoint 216094931644507866605 (-3080998496576031096478569386662276910593577978677634482567265) (2192693193903635232734069106992424110598965230422) := advanceCheckpoint c2264 8 (by decide +kernel)
private def c2280 : Checkpoint 216094931652366827236 (-3080998496576031096476452119425755226646634201975621721033500) (114242733905426783196273057494833758808365846177073) := advanceCheckpoint c2272 8 (by decide +kernel)
private def c2288 : Checkpoint 216094932061830928348 (-3080998496576031090728976816179498752921962283337424501648009) (5952224537024169676038139380979708739878244945958563) := advanceCheckpoint c2280 8 (by decide +kernel)
private def c2296 : Checkpoint 216094953395549597291 (-3080998496576015488791473110890525172072302024307131362348607) (310120171807835853238753605868639641908447394481520472) := advanceCheckpoint c2288 8 (by decide +kernel)
private def c2304 : Checkpoint 216096064917328584629 (-3080998496533662984078489181691159103382153899019661476136464) (16157728219432111904859149727281106143233209422490922884) := advanceCheckpoint c2296 8 (by decide +kernel)
private def c2312 : Checkpoint 216153981759983627793 (-3080998381576738440534041230494173114153041613025139516521846) (841798837214513450971665886532540025257275715648478851177) := advanceCheckpoint c2304 8 (by decide +kernel)
private def c2320 : Checkpoint 219184633621049782066 (-3080688022460072148025108119444335000775673147577255461006371) (43738360449540224697111783447206006137445521589940081520202) := advanceCheckpoint c2312 8 (by decide +kernel)
private def c2328 : Checkpoint 355304385891543392572 (-2707872032495382097088893715817349907393298733466695306283249) (1469687310802230551864263188298481292945606740017995195593752) := advanceCheckpoint c2320 8 (by decide +kernel)
private def c2336 : Checkpoint 911634491059160511457 (-403297410592315574798801200864089535029009539948090235244230) (3054488980912076743610314267304064842428138634846880796418548) := advanceCheckpoint c2328 8 (by decide +kernel)
private def c2344 : Checkpoint 1039475606576268458870 (-130929359724721344197885911238670280069842344408819917258) (3080998493794060046398406926795775012623605318096858968465335) := advanceCheckpoint c2336 8 (by decide +kernel)
private def c2352 : Checkpoint 1039519768103145680489 (-37680453233575318881315216757571508158775883521454730) (3080998496576030866069214004762716790393423818612367194075872) := advanceCheckpoint c2344 8 (by decide +kernel)
private def c2360 : Checkpoint 1039519780812760441526 (-10843734098287998841862352221658763880323947610890) (3080998496576031096484197958676795465160792423371248460524086) := advanceCheckpoint c2352 8 (by decide +kernel)
private def c2368 : Checkpoint 1039519780816418032452 (-3120622644960719035736032829315560659435510225) (3080998496576031096484217041217669615917115173713776736582522) := advanceCheckpoint c2360 8 (by decide +kernel)
private def c2376 : Checkpoint 1039519780816419085039 (-894647126496960535431291272487740242624149) (3080998496576031096484217041219249995483857858418528620035815) := advanceCheckpoint c2368 8 (by decide +kernel)
private def c2384 : Checkpoint 1039519780816419085343 (6368477288382652887362048556002806977481) (3080998496576031096484217041219249995614176554591103459379680) := advanceCheckpoint c2376 8 (by decide +kernel)
private def c2392 : Checkpoint 1039519780816419085491 (445020810710194468157655656275213721443459) (3080998496576031096484217041219249995582254621254614060947681) := advanceCheckpoint c2384 8 (by decide +kernel)
private def c2400 : Checkpoint 1039519780816419093190 (23263833749997553610180305507251654707325099) (3080998496576031096484217041219249907795732508799726373743696) := advanceCheckpoint c2392 8 (by decide +kernel)
private def c2408 : Checkpoint 1039519780816419494336 (1212207272552876521048456661085973197368155905) (3080998496576031096484217041219011527000767598867887472506193) := advanceCheckpoint c2400 8 (by decide +kernel)
private def c2416 : Checkpoint 1039519780816440394679 (63158046639215949828378900570543883834461546280) (3080998496576031096484217040571904878029361614786261499617155) := advanceCheckpoint c2408 8 (by decide +kernel)
private def c2424 : Checkpoint 1039519780817529335123 (3290632821758971476595861129537010638087993415904) (3080998496576031096484215283953809925121291010968307319954811) := advanceCheckpoint c2416 8 (by decide +kernel)
private def c2432 : Checkpoint 1039519780874264829913 (171447100232359065997323357659687515993673472124762) (3080998496576031096479446816856881330157476964659798825712741) := advanceCheckpoint c2424 8 (by decide +kernel)
private def c2440 : Checkpoint 1039519783830272560558 (8932661199857900408306455030805543564529071501590289) (3080998496576031083535097429493526064665937658137200054213930) := advanceCheckpoint c2432 8 (by decide +kernel)
private def c2448 : Checkpoint 1039519937842890777209 (465405560906999771048504253400428133940512709537259146) (3080998496575995945162922358181944349616947846312458205497203) := advanceCheckpoint c2440 8 (by decide +kernel)
private def c2456 : Checkpoint 1039527962159659968586 (24248318789371507142288696740016037128273875468506223486) (3080998496480610575381476148654149613513287158446793911078631) := advanceCheckpoint c2448 8 (by decide +kernel)
private def c2464 : Checkpoint 1039946093848678898671 (1263276122069877494583986205117188900145845720122157022064) (3080998237590733077220685282613237188548010396418312559912273) := advanceCheckpoint c2456 8 (by decide +kernel)
private def c2472 : Checkpoint 1061873245173224777496 (65545465530511512863839018385953000605037330621254576322066) (3080301207325697950191022016794368594550744148339198862297915) := advanceCheckpoint c2464 8 (by decide +kernel)
private def c2480 : Checkpoint 1882845074365508462917 (1724438361908562595839216527067562609019570173671249341469653) (2553206625379520119318744841355548048790559918294304120772051) := advanceCheckpoint c2472 8 (by decide +kernel)
private def c2488 : Checkpoint 4710536388770814765135 (3075499828493071488353422887031536398558251390285944444488913) (183990599876329988242360083771768337094226541843145246579465) := advanceCheckpoint c2480 8 (by decide +kernel)
private def c2496 : Checkpoint 5000495705626869257504 (3080998496069369357028794612378339346709867817020136316097479) (55875290735888200736731267161032334662236701782073243945) := advanceCheckpoint c2488 8 (by decide +kernel)
private def c2504 : Checkpoint 5000586366584739469090 (3080998496576031054523260650371099453999779004250167704444264) (16080128124259338694140112150769051033203293125533644) := advanceCheckpoint c2496 8 (by decide +kernel)
private def c2512 : Checkpoint 5000586392675933361859 (3080998496576031096485387435832088709569226191985060198939081) (4627561975773005531346807907562649591999356073798) := advanceCheckpoint c2504 8 (by decide +kernel)
private def c2520 : Checkpoint 5000586392683441922497 (3080998496576031096485390911057424388063722115597592466499098) (1331725858032492601910815500571850612105352391) := advanceCheckpoint c2512 8 (by decide +kernel)
private def c2528 : Checkpoint 5000586392683444083321 (3080998496576031096485390911057712199699558708788622473914648) (382896913722116166848750295598302715295567) := advanceCheckpoint c2520 8 (by decide +kernel)
private def c2536 : Checkpoint 5000586392683444083944 (3080998496576031096485390911057712199723389561383779978434560) (-950481890388059947757165191043138629877) := advanceCheckpoint c2528 8 (by decide +kernel)
private def c2544 : Checkpoint 5000586392683444084039 (3080998496576031096485390911057712199722821367060235476410620) (-59482588765489025506425371795986426644001) := advanceCheckpoint c2536 8 (by decide +kernel)
private def c2552 : Checkpoint 5000586392683444089012 (3080998496576031096485390911057712198140423888945648235730225) (-3123484351816826936830160754916870551834036) := advanceCheckpoint c2544 8 (by decide +kernel)
private def c2560 : Checkpoint 5000586392683444348092 (3080998496576031096485390911057707901215746380185617538209177) (-162749781711829013767136712220394758408065661) := advanceCheckpoint c2552 8 (by decide +kernel)
private def c2568 : Checkpoint 5000586392683457846572 (3080998496576031096485390911046043500932792438607307628946923) (-8479533718674058208125184002522394892935770669) := advanceCheckpoint c2560 8 (by decide +kernel)
private def c2576 : Checkpoint 5000586392684161138431 (3080998496576031096485390879382178721835485996642962946195243) (-441796946933131224668086536609787993550675723855) := advanceCheckpoint c2568 8 (by decide +kernel)
private def c2584 : Checkpoint 5000586392720803740689 (3080998496576031096485304925527044370765915713269152524118297) (-23018309699974250680889685911302647450383759168801) := advanceCheckpoint c2576 8 (by decide +kernel)
private def c2592 : Checkpoint 5000586394629940443637 (3080998496576031096251976958592522754435677476457885543938535) (-1199289820373280184973922102776054346021226485914941) := advanceCheckpoint c2584 8 (by decide +kernel)
private def c2600 : Checkpoint 5000586494098939587655 (3080998496576030462866311458001073714531503222268165217190375) (-62484869067587480181282538554517806471547594683142287) := advanceCheckpoint c2592 8 (by decide +kernel)
private def c2608 : Checkpoint 5000591676590534981934 (3080998496574311092284754088291682722602696795744411654996241) (-3255558433284535866956443225371848522556975058185057810) := advanceCheckpoint c2600 8 (by decide +kernel)
private def c2616 : Checkpoint 5000861697014964268386 (3080998491907053385230553875251167180628529349551200756773053) (-169617884069006562694170474870046501187176638009966693839) := advanceCheckpoint c2608 8 (by decide +kernel)
private def c2624 : Checkpoint 5014942486237011851177 (3080985836201195184599101767029636026890337448808193837909309) (-8832498592469522171554529044489884565125777890011750808569) := advanceCheckpoint c2616 8 (by decide +kernel)
private def c2632 : Checkpoint 5781839437509276234792 (3048591958891263811938155478229757575955929484360760491464055) (-445689133912069653810828147084606785425053252070988203616464) := advanceCheckpoint c2624 8 (by decide +kernel)
private def c2640 : Checkpoint 14405742733093590365901 (1511393969764847403951264708205818445454942900416974714755266) (-2684816568047474529647782971633144417462568047305169204109609) := advanceCheckpoint c2632 8 (by decide +kernel)
private def c2648 : Checkpoint 24028162376673684202944 (3465925743088905674453927195039057518036328375735321324334) (-3080996547103308146417910032795180288533698898658730765895558) := advanceCheckpoint c2640 8 (by decide +kernel)
private def c2656 : Checkpoint 24055199938279207120094 (998423027678930898501138827750617922774771894278974989) (-3080998496575869322868525512923185129553926954432391303517796) := advanceCheckpoint c2648 8 (by decide +kernel)
private def c2664 : Checkpoint 24055207731323489743636 (287327669734175714722079164581381171197104710219222) (-3080998496576031096472237136816507525346520655511468735534829) := advanceCheckpoint c2656 8 (by decide +kernel)
private def c2672 : Checkpoint 24055207733566184027302 (82687561979029806876291460050439847346155976031) (-3080998496576031096485634933512841963346535367399084913654305) := advanceCheckpoint c2664 8 (by decide +kernel)
private def c2680 : Checkpoint 24055207733566829433027 (23795761296026828260152792622602718842844735) (-3080998496576031096485634934622422568138063169906036692792083) := advanceCheckpoint c2672 8 (by decide +kernel)
private def c2688 : Checkpoint 24055207733566829618762 (6764663791225440584676687515925820856053) (-3080998496576031096485634934622422660030554748233985211614084) := advanceCheckpoint c2680 8 (by decide +kernel)
private def c2696 : Checkpoint 24055207733566829618822 (-920154890951511328866376136908115841573) (-3080998496576031096485634934622422660030562196836314231636990) := advanceCheckpoint c2688 8 (by decide +kernel)
private def c2704 : Checkpoint 24055207733566829619219 (-51768038504689009822993310810832607468617) (-3080998496576031096485634934622422660030128478592731191266306) := advanceCheckpoint c2696 8 (by decide +kernel)
private def c2712 : Checkpoint 24055207733566829639904 (-2701109279185193180830856249169812268365557) (-3080998496576031096485634934622422658846588128290140829245335) := advanceCheckpoint c2704 8 (by decide +kernel)
private def c2720 : Checkpoint 24055207733566830717648 (-140738896375920471019258959527402145175609786) (-3080998496576031096485634934622419445582559623333056347503999) := advanceCheckpoint c2712 8 (by decide +kernel)
private def c2728 : Checkpoint 24055207733566886869759 (-7332718757317143839875729404267255276120846306) (-3080998496576031096485634934613696793482024889986235555662647) := advanceCheckpoint c2720 8 (by decide +kernel)
private def c2736 : Checkpoint 24055207733569812482292 (-382046082930784036267543102779873956983180670262) (-3080998496576031096485634910935424825395131609424006837768706) := advanceCheckpoint c2728 8 (by decide +kernel)
private def c2744 : Checkpoint 24055207733722241456256 (-19905196529926697552650668898919335921344078992090) (-3080998496576031096485570634550654890706698229699766546481381) := advanceCheckpoint c2736 8 (by decide +kernel)
private def c2752 : Checkpoint 24055207741664028634243 (-1037091770943241647559015846948258441652448580023596) (-3080998496576031096311087731409999031540946555626688018987105) := advanceCheckpoint c2744 8 (by decide +kernel)
private def c2760 : Checkpoint 24055208155443523904817 (-54034097889914370979111798606789926496864759799052824) (-3080998496576030622664609377235929809075383651321267091306655) := advanceCheckpoint c2752 8 (by decide +kernel)
private def c2768 : Checkpoint 24055229714006308216532 (-2815260246237957240798762945540944093978741884546971202) (-3080998496574744875433781546928499424134686230532681675393285) := advanceCheckpoint c2760 8 (by decide +kernel)
private def c2776 : Checkpoint 24056352965042882370606 (-146678112455645813634705188408920175069501084800906736074) (-3080998493084554435648100632123930316856637162442431174704330) := advanceCheckpoint c2768 8 (by decide +kernel)
private def c2784 : Checkpoint 24114920357037541450460 (-7638526871197115256686074271702612575759013680150513036926) (-3080989027700521023032682247809804161264531864410385272583816) := advanceCheckpoint c2776 8 (by decide +kernel)
private def c2792 : Checkpoint 27286117446135961612599 (-387260565121280434333617394985745183224343943323792134097791) (-3056563591781743122991679873157881045393573519495679321343032) := advanceCheckpoint c2784 8 (by decide +kernel)
private def c2800 : Checkpoint 67230480979401651781733 (-2637801514226539645970871575134943093139918192516535087601660) (-1592028551078132663109383670133009176455597442361949102222109) := advanceCheckpoint c2792 8 (by decide +kernel)
private def c2808 : Checkpoint 115557902034741834237432 (-3080995579336060170812105524256963077261136231483240143198343) (-4239813134898513657390676997257947024967988700320014527368) := advanceCheckpoint c2800 8 (by decide +kernel)
private def c2816 : Checkpoint 115716986814528701432656 (-3080998496575788906667501201305813919208364330194413327303883) (-1221627165474243042253867820226636725676301351826041224) := advanceCheckpoint c2808 8 (by decide +kernel)
private def c2824 : Checkpoint 115717032683541978729369 (-3080998496576031096465627937714934851990164501323461480688881) (-351561712338507697993052937675635702151537148191297) := advanceCheckpoint c2816 8 (by decide +kernel)
private def c2832 : Checkpoint 115717032696742235325972 (-3080998496576031096485685660476530837879490716798071935550903) (-101172925485397328683717802051305156923498167843) := advanceCheckpoint c2824 8 (by decide +kernel)
private def c2840 : Checkpoint 115717032696746034114437 (-3080998496576031096485685662137674135680660108769666617197701) (-29115652770333370940799827798813238160498909) := advanceCheckpoint c2832 8 (by decide +kernel)
private def c2848 : Checkpoint 115717032696746035207657 (-3080998496576031096485685662137674273253259094292414048840302) (-8363221579129279342309831329139744630364) := advanceCheckpoint c2840 8 (by decide +kernel)
private def c2856 : Checkpoint 115717032696746035207973 (-3080998496576031096485685662137674273253270481015349968911162) (50367174649777317429363518693073763695) := advanceCheckpoint c2848 8 (by decide +kernel)
private def c2864 : Checkpoint 115717032696746035208121 (-3080998496576031096485685662137674273253267913682432858039186) (3990908742875411449198048092373244384858) := advanceCheckpoint c2856 8 (by decide +kernel)
private def c2872 : Checkpoint 115717032696746035215819 (-3080998496576031096485685662137674273246185844682672041725561) (208952320852341165133839608666841299248295) := advanceCheckpoint c2864 8 (by decide +kernel)
private def c2880 : Checkpoint 115717032696746035616906 (-3080998496576031096485685662137674254014638514447924187771406) (10888006347709874368941049801819822063768655) := advanceCheckpoint c2872 8 (by decide +kernel)
private def c2888 : Checkpoint 115717032696746056514147 (-3080998496576031096485685662137622048318152852715388251811360) (567282917305338327767633807139221965543181073) := advanceCheckpoint c2880 8 (by decide +kernel)
private def c2896 : Checkpoint 115717032696747145292990 (-3080998496576031096485685661995905886781110833414523164485490) (29556325413562706698979158869122263438608693258) := advanceCheckpoint c2888 8 (by decide +kernel)
private def c2904 : Checkpoint 115717032696803872368107 (-3080998496576031096485685277297117315352811380111981656231391) (1539930633132073466004643299409857540682399130294) := advanceCheckpoint c2896 8 (by decide +kernel)
private def c2912 : Checkpoint 115717032699759441418088 (-3080998496576031096484640984564793688854237397497674705087698) (80232786707839654832922655964402445750623457513389) := advanceCheckpoint c2904 8 (by decide +kernel)
private def c2920 : Checkpoint 115717032853749196657795 (-3080998496576031093649832707106678452110023630483539880610998) (4180253267676792066470235875887555225376116962955592) := advanceCheckpoint c2912 8 (by decide +kernel)
private def c2928 : Checkpoint 115717040876855684486738 (-3080998496576023398357595153855408978500224715358781537117083) (217797709231780966262563309132632075302144252451263249) := advanceCheckpoint c2920 8 (by decide +kernel)
private def c2936 : Checkpoint 115717458893681031850880 (-3080998496555133999503035335257279304434055584176042272027627) (11347592201531638466830970860274994013151842094479042993) := advanceCheckpoint c2928 8 (by decide +kernel)
private def c2944 : Checkpoint 115739239496371072465508 (-3080998439853510319182835960274079655955370201405647653303909) (591205547382888796670117723165596845321687958929280158542) := advanceCheckpoint c2936 8 (by decide +kernel)
private def c2952 : Checkpoint 116877501575040179074013 (-3080845107980329529411382076395475114813810948909361699140955) (30743398274029212216446341392894323570907137752672094394653) := advanceCheckpoint c2944 8 (by decide +kernel)
private def c2960 : Checkpoint 175522884387948135050540 (-2817453915127531554994754136835590416241282580872391401691859) (1246797967609952481569443629949767970606878432834558823114746) := advanceCheckpoint c2952 8 (by decide +kernel)
private def c2968 : Checkpoint 450353898606494613408497 (-648020242274335925313055124383050825720932448561324171860476) (3012079265475341847528139289004228520669011904442617286525744) := advanceCheckpoint c2960 8 (by decide +kernel)
private def c2976 : Checkpoint 556608726554905226619387 (-251524048349218223564833814068834076930377368343829549800) (3080998486309173278525862757037994337412859035030886868823725) := advanceCheckpoint c2968 8 (by decide +kernel)
private def c2984 : Checkpoint 556654155301333518920591 (-72389176497777923893366391514111901675263353306963761) (3080998496576030246080725245833376502963386674660676394329550) := advanceCheckpoint c2976 8 (by decide +kernel)
private def c2992 : Checkpoint 556654168376360997917198 (-20832259760360317258010029430248154715833240846766) (3080998496576031096485625778390922586509609625477267414247948) := advanceCheckpoint c2984 8 (by decide +kernel)
private def c3000 : Checkpoint 556654168380123747891653 (-5995137097892205210436295293499090084908946771) (3080998496576031096485696207346221309838507837363618289113614) := advanceCheckpoint c2992 8 (by decide +kernel)
private def c3008 : Checkpoint 556654168380124830741149 (-1725283690408751317927496308766039092247891) (3080998496576031096485696207352054104940328696126535372453291) := advanceCheckpoint c3000 8 (by decide +kernel)
private def c3016 : Checkpoint 556654168380124831052773 (-490937502655120547502780914867736244398) (3080998496576031096485696207352054105423388509552535774103185) := advanceCheckpoint c3008 8 (by decide +kernel)
private def c3024 : Checkpoint 556654168380124831052866 (23803743270311852798309950057904945218) (3080998496576031096485696207352054105423388549036818265539344) := advanceCheckpoint c3016 8 (by decide +kernel)
private def c3032 : Checkpoint 556654168380124831053109 (1368772805204506189068496294080605775449) (3080998496576031096485696207352054105423388246289483058949248) := advanceCheckpoint c3024 8 (by decide +kernel)
private def c3040 : Checkpoint 556654168380124831065795 (71583906631118865652959185299032574741735) (3080998496576031096485696207352054105422557023306918922836292) := advanceCheckpoint c3032 8 (by decide +kernel)
private def c3048 : Checkpoint 556654168380124831726733 (3729777988345779506301328614111823993691854) (3080998496576031096485696207352054103165804974490440324778790) := advanceCheckpoint c3040 8 (by decide +kernel)
private def c3056 : Checkpoint 556654168380124866162645 (194327458068545221753450506458951242584319420) (3080998496576031096485696207352047977027038181631102486696755) := advanceCheckpoint c3048 8 (by decide +kernel)
private def c3064 : Checkpoint 556654168380126660327352 (10124763766419263713780408188485822640310268346) (3080998496576031096485696207335418128258245582988626336181751) := advanceCheckpoint c3056 8 (by decide +kernel)
private def c3072 : Checkpoint 556654168380220139105636 (527515976685658139543284827285165077446213713312) (3080998496576031096485696162192488794866763227573466028057289) := advanceCheckpoint c3064 8 (by decide +kernel)
private def c3080 : Checkpoint 556654168385090529185757 (27484404772093760332439768105751238086005090742838) (3080998496576031096485573618440291308494518251960953835570797) := advanceCheckpoint c3072 8 (by decide +kernel)
private def c3088 : Checkpoint 556654168638845445235066 (1431980336126803491588309752868624694314561418673071) (3080998496576031096152919725095951443016997745719960350656506) := advanceCheckpoint c3080 8 (by decide +kernel)
private def c3096 : Checkpoint 556654181859872267780960 (74608407594950629817066435155073460433859689375278014) (3080998496576030193139834461501884895376366503091353198390405) := advanceCheckpoint c3088 8 (by decide +kernel)
private def c3104 : Checkpoint 556654870696246046843197 (3887213410899536679887108729290004319141731105308508322) (3080998496573578899881466164190147016110661273030835445782096) := advanceCheckpoint c3096 8 (by decide +kernel)
private def c3112 : Checkpoint 556690760864596748763077 (202527332979988852949781343100824770645818839050330865828) (3080998489919533098534783473399226748089618489765973107758506) := advanceCheckpoint c3104 8 (by decide +kernel)
private def c3120 : Checkpoint 558562647293098606798966 (10545061442655582735152461499965681375633736867774570967863) (3080980450697948605653793097413369687064020385651466863291411) := advanceCheckpoint c3112 8 (by decide +kernel)
private def c3128 : Checkpoint 661365102597455241421426 (528421127325618215089145788835156987178500858162592173831113) (3035345589566316035615364258305420864229708724742720255004083) := advanceCheckpoint c3120 8 (by decide +kernel)
private def c3136 : Checkpoint 1673710125813867289392872 (2747000897809774746260887178852993273298831631237506808606356) (1395183788372003476035163880374029962182623770195925685787070) := advanceCheckpoint c3128 8 (by decide +kernel)
private def c3144 : Checkpoint 2675652841005013502074014 (3080997530742355284386957923327780778415469657091812864116308) (2439562106896331246978781870857361752316439598475293576582) := advanceCheckpoint c3136 8 (by decide +kernel)
private def c3152 : Checkpoint 2677771675406501267951414 (3080998496575950995718063977829883683781417935907128344208118) (702552979719303342988578889640392676475463157150170913) := advanceCheckpoint c3144 8 (by decide +kernel)
private def c3160 : Checkpoint 2677772285836947604606885 (3080998496576031096479064600196170111918119615855928865540399) (202181728357779918093708158905384813293806476878864) := advanceCheckpoint c3152 8 (by decide +kernel)
private def c3168 : Checkpoint 2677772286012618195044608 (3080998496576031096485698398937352992436002303070176487569817) (58184142993233888207408321483122716788611225457) := advanceCheckpoint c3160 8 (by decide +kernel)
private def c3176 : Checkpoint 2677772286012668749774935 (3080998496576031096485698399486751867397188988852477387192457) (16744314152090049440000123989351182738648966) := advanceCheckpoint c3168 8 (by decide +kernel)
private def c3184 : Checkpoint 2677772286012668764323647 (3080998496576031096485698399486751912897381992164848921635114) (4817655969544773765102269090806634764489) := advanceCheckpoint c3176 8 (by decide +kernel)
private def c3192 : Checkpoint 2677772286012668764327834 (3080998496576031096485698399486751912897385759669435433033130) (166158126652845046147272115802941227) := advanceCheckpoint c3184 8 (by decide +kernel)
private def c3200 : Checkpoint 2677772286012668764327888 (3080998496576031096485698399486751912897385759057915428396108) (-61965308273294260204109372863268921154) := advanceCheckpoint c3192 8 (by decide +kernel)
private def c3208 : Checkpoint 2677772286012668764330680 (3080998496576031096485698399486751912897384020318238039000450) (-3274392237692781627956412487730723716395) := advanceCheckpoint c3200 8 (by decide +kernel)
private def c3216 : Checkpoint 2677772286012668764476149 (3080998496576031096485698399486751912892659902583163741781866) (-170648508640172512246374384487177894837469) := advanceCheckpoint c3208 8 (by decide +kernel)
private def c3224 : Checkpoint 2677772286012668772055313 (3080998496576031096485698399486751900068474518597971535675349) (-8891103571708481796032573985623590061332867) := advanceCheckpoint c3216 8 (by decide +kernel)
private def c3232 : Checkpoint 2677772286012669166941559 (3080998496576031096485698399486717087878868494836287451466402) (-463240391074490798666083311539255106254481229) := advanceCheckpoint c3224 8 (by decide +kernel)
private def c3240 : Checkpoint 2677772286012689741130625 (3080998496576031096485698399392216876360935603422682743677636) (-24135546625525102146939640199458902464888669061) := advanceCheckpoint c3232 8 (by decide +kernel)
private def c3248 : Checkpoint 2677772286013761688455681 (3080998496576031096485698142864546321835042170529176573353370) (-1257499606055454532493121332629026850375833283720) := advanceCheckpoint c3240 8 (by decide +kernel)
private def c3256 : Checkpoint 2677772286069611815235522 (3080998496576031096485001779917885512450987335817798936642448) (-65517689891553112148105395742809570259809425622667) := advanceCheckpoint c3248 8 (by decide +kernel)
private def c3264 : Checkpoint 2677772288979490490659614 (3080998496576031094594674111828732479862473031664301386984309) (-3413573783372235823110168397048608470664791324820919) := advanceCheckpoint c3256 8 (by decide +kernel)
private def c3272 : Checkpoint 2677772440588708590590498 (3080998496576025963163381737948843932134941184241571820987390) (-177852513842646453862635334351626023826072398406328909) := advanceCheckpoint c3264 8 (by decide +kernel)
private def c3280 : Checkpoint 2677780339672571629208127 (3080998496562096337185179823834146062635872445683567483827489) (-9266387910609992322417890984299314978673718317604258903) := advanceCheckpoint c3272 8 (by decide +kernel)
private def c3288 : Checkpoint 2678191913921582896744494 (3080998458751384263171473661756781795382825638755133383025362) (-482778788497606857876133208507985741529405131592632119532) := advanceCheckpoint c3280 8 (by decide +kernel)
private def c3296 : Checkpoint 2699688947161315295869234 (3080896139446877906522384811399260486993138609511147713521676) (-25114016904663924292194392081406790342868523491916699806692) := advanceCheckpoint c3288 8 (by decide +kernel)
private def c3304 : Checkpoint 3855682126039926020901057 (2878514526401766428757812450043456520662243196340577440836821) (-1098501641873046187727318906984187317629406710042676396786871) := advanceCheckpoint c3296 8 (by decide +kernel)
private def c3312 : Checkpoint 9892849489708395617149347 (803876949517278321378477784685282791485703935948991343874557) (-2974278666490172548129382194519645174529667961232253707188731) := advanceCheckpoint c3304 8 (by decide +kernel)
private def c3320 : Checkpoint 12879651137194960364796224 (409478251282362025889438954004696402057757462900731525696) (-3080998469365300679054067919240718130973517672266245948872226) := advanceCheckpoint c3312 8 (by decide +kernel)
private def c3328 : Checkpoint 12881362520503028411641113 (117854093404866789063765897672200476485223565226769142) (-3080998496576028842413301916529027370869322969760315510124164) := advanceCheckpoint c3320 8 (by decide +kernel)
private def c3336 : Checkpoint 12881363013098024895494793 (33916218397345068630688781522934099936819198369441) (-3080998496576031096485512177090112813243515217124126956854996) := advanceCheckpoint c3328 8 (by decide +kernel)
private def c3344 : Checkpoint 12881363013239784585966396 (9760457173562793984446086781532831344884314525) (-3080998496576031096485698855171323864118522393178376341030971) := advanceCheckpoint c3336 8 (by decide +kernel)
private def c3352 : Checkpoint 12881363013239825381770091 (2808877981298942362976450470006568617407180) (-3080998496576031096485698855186784195640164344667110149631598) := advanceCheckpoint c3344 8 (by decide +kernel)
private def c3360 : Checkpoint 12881363013239825393510365 (808174849709235118008608815383391080786) (-3080998496576031096485698855186784196920560219752585394565967) := advanceCheckpoint c3352 8 (by decide +kernel)
private def c3368 : Checkpoint 12881363013239825393513744 (-23312956470872729636491036737961159) (-3080998496576031096485698855186784196920560325779883827297439) := advanceCheckpoint c3360 8 (by decide +kernel)
private def c3376 : Checkpoint 12881363013239825393513799 (-13178358516285560356330059206011322271) (-3080998496576031096485698855186784196920560325752210634456399) := advanceCheckpoint c3368 8 (by decide +kernel)
private def c3384 : Checkpoint 12881363013239825393516665 (-698675823505901828321775361880911942627) (-3080998496576031096485698855186784196920560246587894478070002) := advanceCheckpoint c3376 8 (by decide +kernel)
private def c3392 : Checkpoint 12881363013239825393665975 (-36411036778704647456136173357407111686091) (-3080998496576031096485698855186784196920345175579081975204154) := advanceCheckpoint c3384 8 (by decide +kernel)
private def c3400 : Checkpoint 12881363013239825401445279 (-1897085555754134441655716396927216059752391) (-3080998496576031096485698855186784196336507273481969173035144) := advanceCheckpoint c3392 8 (by decide +kernel)
private def c3408 : Checkpoint 12881363013239825806759133 (-98841125835646470452808439221557296906686968) (-3080998496576031096485698855186782611465691770323842846338208) := advanceCheckpoint c3400 8 (by decide +kernel)
private def c3416 : Checkpoint 12881363013239846924242806 (-5149776759053056911156986508285103703423065128) (-3080998496576031096485698855182480364786866712471395874036960) := advanceCheckpoint c3408 8 (by decide +kernel)
private def c3424 : Checkpoint 12881363013240947178063911 (-268311397558977267186702992186242324953762493201) (-3080998496576031096485698843503720063654628297147812852780679) := advanceCheckpoint c3416 8 (by decide +kernel)
private def c3432 : Checkpoint 12881363013298272117416862 (-13979442104830625424179941055367184248498651943765) (-3080998496576031096485667140662778507360633231248581123936533) := advanceCheckpoint c3424 8 (by decide +kernel)
private def c3440 : Checkpoint 12881363016284990826334987 (-728350727294567998733924115057805758255719762308824) (-3080998496576031096399607482123786218278244764048106359347906) := advanceCheckpoint c3432 8 (by decide +kernel)
private def c3448 : Checkpoint 12881363171897692379117405 (-37948208286637543662577091776644103082004993360887679) (-3080998496576030862784430619191516260611835592210042584084231) := advanceCheckpoint c3440 8 (by decide +kernel)
private def c3456 : Checkpoint 12881371279563626850484253 (-1977160569607169338102845211749369423614124104660571919) (-3080998496575396697617547171119950460255655243164302275883810) := advanceCheckpoint c3448 8 (by decide +kernel)
private def c3464 : Checkpoint 12881793705905262657006894 (-103012489427495104544780946202228022058697068543458814070) (-3080998494853931427691921547223537917085143041583743701925141) := advanceCheckpoint c3456 8 (by decide +kernel)
private def c3472 : Checkpoint 12903814467442492564931137 (-5365321159048678781840760592867715911458514683894850844399) (-3080993824926077998502935666910820413752684374411896815934462) := advanceCheckpoint c3464 8 (by decide +kernel)
private def c3480 : Checkpoint 14082793914211886793725880 (-274375523867021346750087753150389135229972729757794206923402) (-3068757046070356723750400565961787622530820926176474455501720) := advanceCheckpoint c3472 8 (by decide +kernel)
private def c3488 : Checkpoint 32952234074780023115716403 (-2486771802349636566023584595843977064338192727436222000172714) (-1818933132070144020384159344110373065459115659557265825348305) := advanceCheckpoint c3480 8 (by decide +kernel)
private def c3496 : Checkpoint 61771600307185390369958631 (-3080983364433880630526674191072639502311735759451432219175303) (-9656292531266581190091410106888303720351820100136365046085) := advanceCheckpoint c3488 8 (by decide +kernel)
private def c3504 : Checkpoint 61965449366125562398657140 (-3080998496574770904548880618090006702069651135405918382268470) (-2786628594819813115239361917547304269634691104843341880) := advanceCheckpoint c3496 8 (by decide +kernel)
private def c3512 : Checkpoint 61965505395065116660281261 (-3080998496576031096381332030167366241280090489261279648430331) (-801940549969230640688609351772813193197106454724760) := advanceCheckpoint c3504 8 (by decide +kernel)
private def c3520 : Checkpoint 61965505411189224126081281 (-3080998496576031096485698941274039643994999415572576429943455) (-230783582767224310194167789258536418171559051340) := advanceCheckpoint c3512 8 (by decide +kernel)
private def c3528 : Checkpoint 61965505411193864344474663 (-3080998496576031096485698949917513135315362977863139806348062) (-66415224969308169157989429392723792437247000) := advanceCheckpoint c3520 8 (by decide +kernel)
private def c3536 : Checkpoint 61965505411193865679843258 (-3080998496576031096485698949917513851151763193433213622110502) (-19113031413479742199915454497234542492408) := advanceCheckpoint c3528 8 (by decide +kernel)
private def c3544 : Checkpoint 61965505411193865680227553 (-3080998496576031096485698949917513851151822477605343329025541) (-5427765534704677127487434334682709981) := advanceCheckpoint c3536 8 (by decide +kernel)
private def c3552 : Checkpoint 61965505411193865680227666 (-3080998496576031096485698949917513851151822477610163782447575) (190728622694688568314860826933171288) := advanceCheckpoint c3544 8 (by decide +kernel)
private def c3560 : Checkpoint 61965505411193865680227902 (-3080998496576031096485698949917513851151822477587186797631650) (11924928809829647012645284934146057840) := advanceCheckpoint c3552 8 (by decide +kernel)
private def c3568 : Checkpoint 61965505411193865680240197 (-3080998496576031096485698949917513851151822414577722264153007) (623246925847220808339035016572200511650) := advanceCheckpoint c3560 8 (by decide +kernel)
private def c3576 : Checkpoint 61965505411193865680880801 (-3080998496576031096485698949917513851151651329602062565948712) (32474838352454860296608042091443794693315) := advanceCheckpoint c3568 8 (by decide +kernel)
private def c3584 : Checkpoint 61965505411193865714257264 (-3080998496576031096485698949917513850687226740431505244556372) (1691992204371535438322576363425897073536773) := advanceCheckpoint c3576 8 (by decide +kernel)
private def c3592 : Checkpoint 61965505411193867453223010 (-3080998496576031096485698949917512589972940534850977551876599) (88155433654093918134490050260749508520404940) := advanceCheckpoint c3584 8 (by decide +kernel)
private def c3600 : Checkpoint 61965505411193958056049397 (-3080998496576031096485698949914090289701242937996476600635178) (4593035528337529270707655223964114628813937651) := advanceCheckpoint c3592 8 (by decide +kernel)
private def c3608 : Checkpoint 61965505411198678604552103 (-3080998496576031096485698940624008262784823492167203057793738) (239304311476770582783314734247013837715092869038) := advanceCheckpoint c3600 8 (by decide +kernel)
private def c3616 : Checkpoint 61965505411444626540782485 (-3080998496576031096485673722023297333506454860850159768336478) (12468127698485472703857785016520808624140997513117) := advanceCheckpoint c3608 8 (by decide +kernel)
private def c3624 : Checkpoint 61965505424258897447037524 (-3080998496576031096417216003359036055481356902892237647119576) (649608890622298653056366130444578164023257079844407) := advanceCheckpoint c3616 8 (by decide +kernel)
private def c3632 : Checkpoint 61965506091902391086988055 (-3080998496576030910583779837851899528654475282038348855903943) (33845635857370831290508773455825227706946030683876516) := advanceCheckpoint c3624 8 (by decide +kernel)
private def c3640 : Checkpoint 61965540877175323359702602 (-3080998496575526452368484065253116011343434324036024457712938) (1763410199837162522472433463578104722330487082609165290) := advanceCheckpoint c3632 8 (by decide +kernel)
private def c3648 : Checkpoint 61967353260604811297740222 (-3080998495206153702188795775688293710641921809888202999679981) (91875896636538656389858635613090297161211716586596200189) := advanceCheckpoint c3640 8 (by decide +kernel)
private def c3656 : Checkpoint 62061825997908771215304503 (-3080994780154143845446790008748026604563447236051578527613460) (4785453654851728894405965619596901437099872365944213534493) := advanceCheckpoint c3648 8 (by decide +kernel)
private def c3664 : Checkpoint 67105199274722770595190998 (-3071222293000213532166657031176035257369770122265668120198114) (245245515519192402773543909051929711930944045495551234472711) := advanceCheckpoint c3656 8 (by decide +kernel)
private def c3672 : Checkpoint 154743517930282048103397323 (-1878297027487028811303374477879556119143433358012706750068132) (2442243233676194594416912828043241071710342604343275094435226) := advanceCheckpoint c3664 8 (by decide +kernel)
private def c3680 : Checkpoint 296987735170417802134907662 (-11348371534473578670779349851669366829363891410644759132345) (3080977596537709238454236723456074929372616888881298016146557) := advanceCheckpoint c3672 8 (by decide +kernel)
private def c3688 : Checkpoint 298083345179937353665967607 (-3276527074851596586486695805471912733681741469063050274) (3080998496574288864270368567266614873094600846932981785396955) := advanceCheckpoint c3680 8 (by decide +kernel)
private def c3696 : Checkpoint 298083662089407150800659291 (-942924471209309985952686217232339758034339953711471) (3080998496576031096341410265900336672016761802819263252746728) := advanceCheckpoint c3688 8 (by decide +kernel)
private def c3704 : Checkpoint 298083662180607939433544103 (-271356134518636856968997055132834965908755558493) (3080998496576031096485698957660375684190987980949951630875086) := advanceCheckpoint c3696 8 (by decide +kernel)
private def c3712 : Checkpoint 298083662180634185325158859 (-78091251165965669673038972826101233553460215) (3080998496576031096485698969610096809418212779838791260236869) := advanceCheckpoint c3704 8 (by decide +kernel)
private def c3720 : Checkpoint 298083662180634192878238571 (-22473202921752362226268937676290522301257) (3080998496576031096485698969610097799071893429974170297029148) := advanceCheckpoint c3712 8 (by decide +kernel)
private def c3728 : Checkpoint 298083662180634192880412207 (-6459192452378625450046362492676760012) (3080998496576031096485698969610097799071975391234556995534532) := advanceCheckpoint c3720 8 (by decide +kernel)
private def c3736 : Checkpoint 298083662180634192880412833 (11155653073156602726656059678391970) (3080998496576031096485698969610097799071975391241338550341817) := advanceCheckpoint c3728 8 (by decide +kernel)
private def c3744 : Checkpoint 298083662180634192880412923 (941397393473572552805842913239197319) (3080998496576031096485698969610097799071975391241196309180677) := advanceCheckpoint c3736 8 (by decide +kernel)
private def c3752 : Checkpoint 298083662180634192880417620 (49489680223037502747493682546239047921) (3080998496576031096485698969610097799071975390843948399735689) := advanceCheckpoint c3744 8 (by decide +kernel)
private def c3760 : Checkpoint 298083662180634192880662355 (2579075372855213030997857173264969462414) (3080998496576031096485698969610097799071974311785582749384580) := advanceCheckpoint c3752 8 (by decide +kernel)
private def c3768 : Checkpoint 298083662180634192893413433 (134374464158426935382555521369679650642076) (3080998496576031096485698969610097799069045091981369127608466) := advanceCheckpoint c3760 8 (by decide +kernel)
private def c3776 : Checkpoint 298083662180634193557764442 (7001119340257675821373213976134255356069685) (3080998496576031096485698969610097791117464540515775936803885) := advanceCheckpoint c3768 8 (by decide +kernel)
private def c3784 : Checkpoint 298083662180634228171487716 (364769232452970361464418085364233558091051155) (3080998496576031096485698969610076205975924155409363129826211) := advanceCheckpoint c3776 8 (by decide +kernel)
private def c3792 : Checkpoint 298083662180636031600432386 (19005045678878536656815496405732029590146173852) (3080998496576031096485698969551481775458613978382830141672377) := advanceCheckpoint c3784 8 (by decide +kernel)
private def c3800 : Checkpoint 298083662180729993059958748 (990192508349455364907401550506904816944796881607) (3080998496576031096485698810492655080258196408793319838387104) := advanceCheckpoint c3792 8 (by decide +kernel)
private def c3808 : Checkpoint 298083662185625531585310792 (51590573374815136799603803839110226885184114291140) (3080998496576031096485267033784082295715911278263238910937964) := advanceCheckpoint c3800 8 (by decide +kernel)
private def c3816 : Checkpoint 298083662440690720868959449 (2687949301033646538964572841027269628276489947943452) (3080998496576031095313177877347861956760454625309681251053516) := advanceCheckpoint c3808 8 (by decide +kernel)
private def c3824 : Checkpoint 298083675729984908185754655 (140046347824898306420419223102013866404570944023702814) (3080998496576027913592302415105972405947880399109479248593438) := advanceCheckpoint c3816 8 (by decide +kernel)
private def c3832 : Checkpoint 298084368123429826519298898 (7296629746836924192460337101771427371072057293222749912) (3080998496567390909591471726111817902554206441691562409676825) := advanceCheckpoint c3824 8 (by decide +kernel)
private def c3840 : Checkpoint 298120444258673981760367820 (380156814667263957745522274838330642109659509662543802707) (3080998473122724571243176389122575107461265352317692939732539) := advanceCheckpoint c3832 8 (by decide +kernel)
private def c3848 : Checkpoint 300003751221895069424589720 (19782296008363711155403479182948847248936101280635448221642) (3080934987413463967745947580188177529375319948071844757003606) := advanceCheckpoint c3840 8 (by decide +kernel)
private def c3856 : Checkpoint 408015261347867870849846086 (951410207867529682169761916341776825750262371306314516479701) (2930421531498365827115986273347520050059534604231531481150982) := advanceCheckpoint c3848 8 (by decide +kernel)
private def c3864 : Checkpoint 1046879239021763335546097593 (2929782219180053427935549072973404274181346411533423344825034) (953377094375654315715328148436458728375988263390317026281752) := advanceCheckpoint c3856 8 (by decide +kernel)
private def c3872 : Checkpoint 1433656008342023730857825849 (3080998442470010164531293076684386238093467799190861856552898) (577408984487307822716390112901894503057781314879769649317) := advanceCheckpoint c3864 8 (by decide +kernel)
private def c3880 : Checkpoint 1433924637206529815157623104 (3080998496576026614038668856365209840921351132994175825018087) (166195141690563299578223186457446066132920777414164839) := advanceCheckpoint c3872 8 (by decide +kernel)
private def c3888 : Checkpoint 1433924714532998287943610071 (3080998496576031096485327745741278129458620318759103848855223) (47827874599797490509064705754188841448933189550488) := advanceCheckpoint c3880 8 (by decide +kernel)
private def c3896 : Checkpoint 1433924714555251409783036538 (3080998496576031096485698973673039397932284221016444254644403) (13763973220101882811979446087219840459558533978) := advanceCheckpoint c3888 8 (by decide +kernel)
private def c3904 : Checkpoint 1433924714555257813817830617 (3080998496576031096485698973703783804871236373229206894357127) (3961015627330701996670440450639423686137037) := advanceCheckpoint c3896 8 (by decide +kernel)
private def c3912 : Checkpoint 1433924714555257815660792784 (3080998496576031096485698973703783807417430979705111464551388) (1139904333188746997962405798550187873430) := advanceCheckpoint c3904 8 (by decide +kernel)
private def c3920 : Checkpoint 1433924714555257815661323154 (3080998496576031096485698973703783807417431190575748431195773) (326253501454588731546327623409326709) := advanceCheckpoint c3912 8 (by decide +kernel)
private def c3928 : Checkpoint 1433924714555257815661323310 (3080998496576031096485698973703783807417431190575765808956163) (-8935480635683372531921883278180956) := advanceCheckpoint c3920 8 (by decide +kernel)
private def c3936 : Checkpoint 1433924714555257815661323552 (3080998496576031096485698973703783807417431190575720604985416) (-528908132339823431422539635593177127) := advanceCheckpoint c3928 8 (by decide +kernel)
private def c3944 : Checkpoint 1433924714555257815661336172 (3080998496576031096485698973703783807417431190451751212405908) (-27644837324514400056214137173181434039) := advanceCheckpoint c3936 8 (by decide +kernel)
private def c3952 : Checkpoint 1433924714555257815661993692 (3080998496576031096485698973703783807417430853864055730205153) (-1440423423888589488988766038009398088843) := advanceCheckpoint c3944 8 (by decide +kernel)
private def c3960 : Checkpoint 1433924714555257815696251514 (3080998496576031096485698973703783807416517158595346882357582) (-75048400890617625853960616130609682664758) := advanceCheckpoint c3952 8 (by decide +kernel)
private def c3968 : Checkpoint 1433924714555257817481137452 (3080998496576031096485698973703783804936224957292511042533905) (-3910138790028185092366873319472961142306785) := advanceCheckpoint c3960 8 (by decide +kernel)
private def c3976 : Checkpoint 1433924714555257910476477433 (3080998496576031096485698973703777072003340218419408479403440) (-203724326914195962664286731437648099461324082) := advanceCheckpoint c3968 8 (by decide +kernel)
private def c3984 : Checkpoint 1433924714555262755678668260 (3080998496576031096485698973685500037899030379690788961006573) (-10614355034381219125146191312856166310839208608) := advanceCheckpoint c3976 8 (by decide +kernel)
private def c3992 : Checkpoint 1433924714555515198266381989 (3080998496576031096485698924071166825149824594475919456013826) (-553024444854838364315999911068199165298683142415) := advanceCheckpoint c3984 8 (by decide +kernel)
private def c4000 : Checkpoint 1433924714568667850639162589 (3080998496576031096485564242369196614780658981032385450359783) (-28813435730742794016510881747394156803420362343755) := advanceCheckpoint c3992 8 (by decide +kernel)
private def c4008 : Checkpoint 1433924715253941544080282139 (3080998496576031096119961005004415911622200996889603367855890) (-1501224920991870563463703895954027358498722709465235) := advanceCheckpoint c4000 8 (by decide +kernel)
private def c4016 : Checkpoint 1433924750957769576498159407 (3080998496576030103663495553422637685448686048252259413775804) (-78216158383101227797500159177302904523898907969742753) := advanceCheckpoint c4008 8 (by decide +kernel)
private def c4024 : Checkpoint 1433926611183621889463893214 (3080998496573336010049676310705993143899806743183803581676006) (-4075182758484494463846067522537008980272548399531956195) := advanceCheckpoint c4016 8 (by decide +kernel)
private def c4032 : Checkpoint 1434023533887274993146011492 (3080998489260216521792687920410172207728928968756729506228597) (-212320576860075490717138163573375750446250938807833976141) := advanceCheckpoint c4024 8 (by decide +kernel)
private def c4040 : Checkpoint 1439078886171513799541737914 (3080978664537509064070382905168551620922643770170641190831206) (-11054617516272902298628584213975871956362129088776572091519) := advanceCheckpoint c4032 8 (by decide +kernel)
private def c4048 : Checkpoint 1717398111858164572035325992 (3031002724747985139948124253571717746826105648716900160906368) (-552787679379754022233628802237550528680791036735932517810278) := advanceCheckpoint c4040 8 (by decide +kernel)
private def c4056 : Checkpoint 4366000010884816957490305211 (1360522253035003528341203888863931835108822589220263743590138) (-2764331914749081236438193252821042718558837097747202506222236) := advanceCheckpoint c4048 8 (by decide +kernel)
private def c4064 : Checkpoint 6893046219795498540035378064 (2151948117496226605518645530041219056876670517895344947196) (-3080997745053226017472922512454255842874539068718763720428391) := advanceCheckpoint c4056 8 (by decide +kernel)
private def c4072 : Checkpoint 6897861018025093822463287442 (619673744357267263968810566234953781503585849291091731) (-3080998496575968779748142545876092441377821443433791353910946) := advanceCheckpoint c4064 8 (by decide +kernel)
private def c4080 : Checkpoint 6897862404976012378492459922 (178330616032511803344796499272563845120244196583125) (-3080998496576031096480538016402756823948760328570514378434299) := advanceCheckpoint c4072 8 (by decide +kernel)
private def c4088 : Checkpoint 6897862405375151181533387989 (51320236243543751824903003763765354352845776206) (-3080998496576031096485698974127356564154059337021334586078426) := advanceCheckpoint c4080 8 (by decide +kernel)
private def c4096 : Checkpoint 6897862405375266046261174745 (14769009979813176368236247156342928905178771) (-3080998496576031096485698974554777485147117385561314535427786) := advanceCheckpoint c4088 8 (by decide +kernel)
private def c4104 : Checkpoint 6897862405375266079317108140 (4250245906639242187365639462328967810598) (-3080998496576031096485698974554777520545323189334096506438103) := advanceCheckpoint c4096 8 (by decide +kernel)
private def c4112 : Checkpoint 6897862405375266079326621022 (1223032934837859741900054558943792448) (-3080998496576031096485698974554777520545326120947125373165524) := advanceCheckpoint c4104 8 (by decide +kernel)
private def c4120 : Checkpoint 6897862405375266079326623760 (78142777718656472339377353902549) (-3080998496576031096485698974554777520545326120947368209343492) := advanceCheckpoint c4112 8 (by decide +kernel)
private def c4128 : Checkpoint 6897862405375266079326623814 (-24041491543409034766921618424281023) (-3080998496576031096485698974554777520545326120947368117293153) := advanceCheckpoint c4120 8 (by decide +kernel)
private def c4136 : Checkpoint 6897862405375266079326626606 (-1271115917924677811433897291022674575) (-3080998496576031096485698974554777520545326120947106091740865) := advanceCheckpoint c4128 8 (by decide +kernel)
private def c4144 : Checkpoint 6897862405375266079326772075 (-66246284159778828124100922548366855108) (-3080998496576031096485698974554777520545326120235173675614276) := advanceCheckpoint c4136 8 (by decide +kernel)
private def c4152 : Checkpoint 6897862405375266079334351239 (-3451554879342286917820729897594401448725) (-3080998496576031096485698974554777520545324187608297015418212) := advanceCheckpoint c4144 8 (by decide +kernel)
private def c4160 : Checkpoint 6897862405375266079729237485 (-179831403989765851359220074144927784972055) (-3080998496576031096485698974554777520540077930496034627204894) := advanceCheckpoint c4152 8 (by decide +kernel)
private def c4168 : Checkpoint 6897862405375266100303426551 (-9369496528539093205351718855884045485303273) (-3080998496576031096485698974554777506298732801982603167739072) := advanceCheckpoint c4160 8 (by decide +kernel)
private def c4176 : Checkpoint 6897862405375267172250751607 (-488165376007459779163501756742714589673686110) (-3080998496576031096485698974554738847135618664152376682794163) := advanceCheckpoint c4168 8 (by decide +kernel)
private def c4184 : Checkpoint 6897862405375323022377531088 (-25434177129890738133634012713443060933622229911) (-3080998496576031096485698974449795748078777637741312162335207) := advanceCheckpoint c4176 8 (by decide +kernel)
private def c4192 : Checkpoint 6897862405378232901051953694 (-1325160279831847317116031488827030230737121889447) (-3080998496576031096485698689574150429109074854361532839965903) := advanceCheckpoint c4184 8 (by decide +kernel)
private def c4200 : Checkpoint 6897862405529842116432053759 (-69042916476856712420368430709151449775366686554676) (-3080998496576031096484925373996236550696058638331160078960944) := advanceCheckpoint c4192 8 (by decide +kernel)
private def c4208 : Checkpoint 6897862413428918596229539070 (-3597243584143115785435300632441280778253015791861259) (-3080998496576031094385704213434406436314935492448330855163078) := advanceCheckpoint c4200 8 (by decide +kernel)
private def c4216 : Checkpoint 6897862824983125327322205283 (-187421996583354050721161833068486659845310352326853585) (-3080998496576025395897911877598938665561697283777086694251363) := advanceCheckpoint c4208 8 (by decide +kernel)
private def c4224 : Checkpoint 6897884267619624059382149968 (-9764972291135217633604787411339443235918078303041167210) (-3080998496560556456697194141315446194010470543190433489752478) := advanceCheckpoint c4216 8 (by decide +kernel)
private def c4232 : Checkpoint 6899001518664834400711733696 (-508754213122287871533933726559237024380610031549169911278) (-3080998454571653064219625011238912738273575106254924906380773) := advanceCheckpoint c4224 8 (by decide +kernel)
private def c4240 : Checkpoint 6957364719552885215109431200 (-26462996498987847312351809973902357659798604067585615008379) (-3080884847851353638305328072155841788162726818541480511689062) := advanceCheckpoint c4232 8 (by decide +kernel)
private def c4248 : Checkpoint 10057859104349158351620247442 (-1134625584704653642919937437795986105868153548813733318491104) (-2864467929378401461290004076911186513124401663415457576302259) := advanceCheckpoint c4240 8 (by decide +kernel)
private def c4256 : Checkpoint 25806299133433586725414794059 (-2984155854067302954282030508020730402376123350200634162538762) (-766397791319631592625522859615164077659223751641742373587398) := advanceCheckpoint c4248 8 (by decide +kernel)
private def c4264 : Checkpoint 33178026581310112455683043819 (-3080998474360577212890421833172477230486923194777652358594928) (-369988593795397980720823799771232949390040099413173528983) := advanceCheckpoint c4256 8 (by decide +kernel)
private def c4272 : Checkpoint 33182009931214136706463780383 (-3080998496576029256251926246594805924570975861348356874332021) (-106487158729339996565025380125910061293818075821273566) := advanceCheckpoint c4264 8 (by decide +kernel)
private def c4280 : Checkpoint 33182011077738927260596243018 (-3080998496576031096485546569983570684935792022329953142661560) (-30645025691005322790839426753022745589703775352812) := advanceCheckpoint c4272 8 (by decide +kernel)
private def c4288 : Checkpoint 33182011078068875797947131329 (-3080998496576031096485698974719059855294930322582236325446482) (-8819068722324202348187374724412493924219410482) := advanceCheckpoint c4280 8 (by decide +kernel)
private def c4296 : Checkpoint 33182011078068970751002647820 (-3080998496576031096485698974731681732062194284189611086310466) (-2537964037366641767264637582502496242805212) := advanceCheckpoint c4288 8 (by decide +kernel)
private def c4304 : Checkpoint 33182011078068970778328372081 (-3080998496576031096485698974731681733107514645252276050843479) (-730378806497294674580732140561235055679) := advanceCheckpoint c4296 8 (by decide +kernel)
private def c4312 : Checkpoint 33182011078068970778336235917 (-3080998496576031096485698974731681733107514731823760139268824) (-210076328500841836112100586358270333) := advanceCheckpoint c4304 8 (by decide +kernel)
private def c4320 : Checkpoint 33182011078068970778336238179 (-3080998496576031096485698974731681733107514731823767304407548) (-46304013834267583441702567759054) := advanceCheckpoint c4312 8 (by decide +kernel)
private def c4328 : Checkpoint 33182011078068970778336238214 (-3080998496576031096485698974731681733107514731823767302791436) (3203497426061959162138784027392306) := advanceCheckpoint c4320 8 (by decide +kernel)
private def c4336 : Checkpoint 33182011078068970778336240031 (-3080998496576031096485698974731681733107514731823762510723476) (171914617891531787639845754844653229) := advanceCheckpoint c4328 8 (by decide +kernel)
private def c4344 : Checkpoint 33182011078068970778336334678 (-3080998496576031096485698974731681733107514731810738855349904) (8960027671658908153038584586167898975) := advanceCheckpoint c4336 8 (by decide +kernel)
private def c4352 : Checkpoint 33182011078068970778341265935 (-3080998496576031096485698974731681733107514696456272683503462) (466834487645897405659603047083304994347) := advanceCheckpoint c4344 8 (by decide +kernel)
private def c4360 : Checkpoint 33182011078068970778598192130 (-3080998496576031096485698974731681733107418724141407367545455) (24322809300733289765541558948102786975542) := advanceCheckpoint c4352 8 (by decide +kernel)
private def c4368 : Checkpoint 33182011078068970791984447435 (-3080998496576031096485698974731681732846894919463369157557594) (1267256288300947687291008440283209564653348) := advanceCheckpoint c4360 8 (by decide +kernel)
private def c4376 : Checkpoint 33182011078068971489429217706 (-3080998496576031096485698974731681025636152547422179035589984) (66026028250437772027254792897467428688583091) := advanceCheckpoint c4368 8 (by decide +kernel)
private def c4384 : Checkpoint 33182011078069007827389051044 (-3080998496576031096485698974729761250839894368717765175395413) (3440059005086809682419571587915555185254992252) := advanceCheckpoint c4376 8 (by decide +kernel)
private def c4392 : Checkpoint 33182011078070901091746507989 (-3080998496576031096485698969518393482340738831382573692476743) (179232437147018295318966040191206961921126200518) := advanceCheckpoint c4384 8 (by decide +kernel)
private def c4400 : Checkpoint 33182011078169543116330717149 (-3080998496576031096485684822883032161033450829587543719052597) (9338289395076926674687826623747643823967320937819) := advanceCheckpoint c4392 8 (by decide +kernel)
private def c4408 : Checkpoint 33182011083308946378324759034 (-3080998496576031096447282756300046911960985148961124724277299) (486539435671977774002570519203545964634342417065787) := advanceCheckpoint c4400 8 (by decide +kernel)
private def c4416 : Checkpoint 33182011351079869225135359342 (-3080998496576030992202091187756680561448212039995243660991281) (25349463063709829295897376670542431083278280004193458) := advanceCheckpoint c4408 8 (by decide +kernel)
private def c4424 : Checkpoint 33182025302364222632354555741 (-3080998496575748011123619003037910290106810398644855609704398) (1320746436656964161494443014332322686509240558666151105) := advanceCheckpoint c4416 8 (by decide +kernel)
private def c4432 : Checkpoint 33182752190979280095352342973 (-3080998495807581935777048582198187412255229117781225764762676) (68812654483651591071689844230955650664253300294895918789) := advanceCheckpoint c4424 8 (by decide +kernel)
private def c4440 : Checkpoint 33220637659119535192376395799 (-3080996411493437206353277038255977095028957316290628489066371) (3584448120206969189506929205317554392808056173944537915005) := advanceCheckpoint c4432 8 (by decide +kernel)
private def c4448 : Checkpoint 35230955852882368863206622032 (-3075469644019294652937669879028348997664997372306498198421129) (184494456880408538121657503166606294199600204829415753333860) := advanceCheckpoint c4440 8 (by decide +kernel)
private def c4456 : Checkpoint 77049390573700199169240446535 (-2050850745970857866943864302193085463030315241489188945435509) (2299252694606345288997421767430177012161189913912436384325998) := advanceCheckpoint c4448 8 (by decide +kernel)
private def c4457 : Checkpoint 79228162514264337593543950336 (-1985946699558754677777525045775372478763823518449111091043617) (2355539734841136846301498994658805181491852677325301582167158) := advanceCheckpoint c4456 1 (by decide +kernel)

theorem reached_79228162514264337593543950336 : Reach 79228162514264337593543950336 ((-1985946699558754677777525045775372478763823518449111091043617), (2355539734841136846301498994658805181491852677325301582167158)) := c4457.reached

/-- Every requested integer is in one of the certified half-open blocks. -/
theorem cover (Q : ℕ → ℤ × ℤ → Prop) (P : ℕ → Prop)
    (initial : Q 8 start)
    (advance : ∀ n z h, 8≤n → Q n z → Admissible n h z → Q (n+h) (jump n h z))
    (inside : ∀ n z h k, lower≤n → Q n z → Admissible n h z → n≤k → k<n+h → P k) :
    ∀ k, lower≤k → k≤upper → P k := by
  intro k lo hi
  apply (path_induction Q P initial advance inside reached_79228162514264337593543950336).2.2 k lo
  change k≤79228162514264337593543950335 at hi
  omega

end ArctanBlocks.Range

namespace ArctanBlocks

open Arxiv.«2607.05739»

/-- At the eighth step the unit rotation is one. Both integer divisions in the
starting pair can therefore be checked against the exact Gaussian product. -/
lemma accurate_start : Accurate 8 Range.start := by
  have product : gaussProd 8 = (⟨-55900,-46800⟩ : GaussianInt) := by decide +kernel
  have unit : Complex.I^8=1 := by rw [show 8=4*2 by decide,pow_mul,Complex.I_pow_four,one_pow]
  have rot : rotated 8 = (gaussProd 8:ℂ)/(Nat.factorial 8:ℂ) := by
    simpa only [unit,one_mul] using (gauss_div_factorial 8).symm
  unfold Accurate
  rw [rot]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  norm_num [Range.start,A,B,product,lift,scale,Nat.factorial,Complex.mul_re,Complex.mul_im]

end ArctanBlocks

namespace ArctanBlocks

open Arxiv.«2607.05739»

private lemma guarded_coord {n h t : ℕ} {z : ℤ × ℤ} (hok : clear n h z=true) (ht : t<h)
    (x : ℤ) (hx : min z.1.natAbs z.2.natAbs ≤ x.natAbs) :
    4*(n : ℝ)+(reserve n:ℝ)+3*(scale : ℝ)*(t : ℝ)/((n : ℝ)+1) ≤ |(x : ℝ)| := by
  have hg : (4*n+reserve n)*(n+1)+3*scale*(h-1) ≤ min z.1.natAbs z.2.natAbs*(n+1) := of_decide_eq_true hok
  have hb : (4*n+reserve n)*(n+1)+3*scale*t ≤ x.natAbs*(n+1) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left (3*scale) (show t ≤ h-1 by omega)) _).trans
      (hg.trans (Nat.mul_le_mul_right (n+1) hx))
  have hbr : (4*(n : ℝ)+(reserve n:ℝ))*((n : ℝ)+1)+3*(scale : ℝ)*(t : ℝ) ≤
      (x.natAbs : ℝ)*((n : ℝ)+1) := by exact_mod_cast hb
  rw [Nat.cast_natAbs,Int.cast_abs] at hbr
  have hd : 3*(scale : ℝ)*(t : ℝ)/((n : ℝ)+1) ≤ |(x : ℝ)|-(4*(n : ℝ)+(reserve n:ℝ)) := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    nlinarith only [hbr]
  linarith

private lemma within_block {n t : ℕ} {z : ℤ × ℤ} (ht : 8*t≤n+1) (hz : Accurate n z) :
    ‖(scale : ℂ)*rotated (n+t)-lift z‖ ≤ 4*(n : ℝ)+3*(scale : ℝ)*(t : ℝ)/((n : ℝ)+1) := by
  have he : (scale : ℂ)*rotated (n+t)-(scale : ℂ)*rotated n =
      ((scale : ℂ)*rotated n)*(ratio n t-1) := by rw [rotated_add]; ring
  have drift : ‖(scale : ℂ)*rotated (n+t)-(scale : ℂ)*rotated n‖ ≤
      3*(scale : ℝ)*(t : ℝ)/((n : ℝ)+1) := by
    rw [he,norm_mul,norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (scale : ℝ)*2*(3*(t : ℝ)/(2*((n : ℝ)+1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_rotated_le n) (by positivity))
          (ratio_variation n t ht) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  calc
    _ = ‖((scale : ℂ)*rotated (n+t)-(scale : ℂ)*rotated n) + ((scale : ℂ)*rotated n-lift z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [drift,show ‖(scale : ℂ)*rotated n-lift z‖ ≤ 4*(n : ℝ) from hz])

/-- Every index in a checked half-open block is excluded by the signed CRT bound. -/
lemma exclude_in_block {n h k : ℕ} {z : ℤ × ℤ} (hn : lower≤n) (hd : 8*h≤n+1) (hu : n+h≤upper+1)
    (hok : clear n h z=true) (hz : Accurate n z) (hlo : n≤k) (hhi : k<n+h) : ¬IsIntegerValue k := by
  let t := k-n
  have he : n+t=k := by dsimp only [t]; omega
  have ht : t<h := by omega
  have hstep : 8*t ≤ n+1 := by omega
  let loss := 4*(n : ℝ)+3*(scale : ℝ)*(t : ℝ)/((n : ℝ)+1)
  have near : ‖(scale : ℂ)*rotated k-lift z‖ ≤ loss := he ▸ within_block hstep hz
  have lower_bound (x : ℤ) (y : ℝ) (hy : |(scale : ℝ)*y-x|≤loss)
      (hx : min z.1.natAbs z.2.natAbs ≤ x.natAbs) : (reserve n:ℝ)≤(scale : ℝ)*|y| := by
    have hg := guarded_coord hok ht x hx
    have ht' : |(x : ℝ)| ≤ |(scale : ℝ)*y| + |(scale : ℝ)*y-x| := by
      calc
        |(x : ℝ)| = |(scale : ℝ)*y-((scale : ℝ)*y-x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have hs : |(scale : ℝ)| = (scale : ℝ) := abs_of_nonneg (Nat.cast_nonneg scale)
    rw [abs_mul (scale : ℝ) y,hs] at ht'
    dsimp only [loss] at hy
    linarith
  have hreal : (reserve n:ℝ) ≤ (scale : ℝ)*|(rotated k).re| := by
    apply lower_bound z.1 _ _ (min_le_left _ _)
    simpa only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,lift] using
      (Complex.abs_re_le_norm ((scale : ℂ)*rotated k-lift z)).trans near
  have him : (reserve n:ℝ) ≤ (scale : ℝ)*|(rotated k).im| := by
    apply lower_bound z.2 _ _ (min_le_right _ _)
    simpa only [Complex.sub_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,lift] using
      (Complex.abs_im_le_norm ((scale : ℂ)*rotated k-lift z)).trans near
  have hA : (reserve n:ℝ) ≤ (scale : ℝ)*|(A k : ℝ)/(k.factorial : ℝ)| := by
    rcases abs_A_div_factorial k with h|h
    · rwa [h]
    · rwa [h]
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [abs_div,abs_of_nonneg hp.le,← mul_div_assoc] at hA
  have hA' : (reserve n:ℝ)*(k.factorial : ℝ) ≤ (scale : ℝ)*|(A k : ℝ)| :=
    (le_div_iff₀ hp).mp hA
  intro hv
  obtain ⟨m,hm⟩ := hv
  have hB : |(B k:ℝ)/(k.factorial:ℝ)| ≤ 2 := by
    have he : (B k:ℝ)/(k.factorial:ℝ) = (Complex.I^k*rotated k).im := by
      simpa only [Complex.div_natCast_im,B,GaussianInt.intCast_im] using
        congrArg Complex.im (gauss_div_factorial k)
    rw [he]
    apply (Complex.abs_im_le_norm _).trans
    simpa only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul] using norm_rotated_le k
  have hslope : |(A k:ℝ)| * |(m:ℝ)| ≤ 2*(k.factorial:ℝ) := by
    rw [abs_div,abs_of_nonneg hp.le,div_le_iff₀ hp,hm,Int.cast_mul,abs_mul] at hB
    exact hB
  have hbound (C : ℝ) (hC : C ≤ |(m:ℝ)|) : C*|(A k:ℝ)| ≤ 2*(k.factorial:ℝ) :=
    (mul_le_mul_of_nonneg_right hC (abs_nonneg _)).trans (by rwa [mul_comm])
  have conclude (C : ℝ) (hC : C ≤ |(m:ℝ)|)
      (gap : 2*(scale:ℝ) < C*(reserve n:ℝ)) : False := by
    have hcpos : 0 < C := by
      by_contra! h
      have hr : (0:ℝ) ≤ (reserve n:ℝ) := by positivity
      have := mul_nonpos_of_nonpos_of_nonneg h hr
      have hsc : (0:ℝ) ≤ (scale:ℝ) := by positivity
      linarith
    have hleft := mul_le_mul_of_nonneg_left hA' hcpos.le
    have hright := mul_le_mul_of_nonneg_left (hbound C hC) (show 0 ≤ (scale:ℝ) by positivity)
    have hgap := mul_lt_mul_of_pos_right gap hp
    ring_nf at hleft hright hgap
    linarith only [hleft, hright, hgap]
  by_cases early : n < 1000000
  · have hk : 64≤k := by change 64≤n at hn; omega
    have hk' : (64:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hquartic : 1000*(k:ℝ)^4 ≤ |(m:ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast ArctanPhase.quartic_all (by omega : 5≤k) hm
    apply conclude (1000*64^4)
    · exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hk' 4) (by norm_num)).trans hquartic
    · norm_num [reserve, if_pos early, scale]
  · have lo : 1000000≤k := by omega
    have hcrt : (10:ℝ)^119 ≤ |(m:ℝ)| := by
      by_cases above_word : 2^64 ≤ k
      · have hExp : (2:ℝ)^(k/8) ≤ |(m:ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast ArctanGlobal.quotient_exponential above_word hm
        have hPower : (2:ℝ)^400 ≤ (2:ℝ)^(k/8) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hBase : (10:ℝ)^119 ≤ 2^400 := by
          exact_mod_cast (show (10:ℕ)^119 ≤ 2^400 by decide +kernel)
        exact hBase.trans (hPower.trans hExp)
      · have hi : k≤18446744073709551615 := by omega
        rw [← Int.cast_abs]
        exact_mod_cast (if low : k ≤ 900000000000 then ArctanCRT.quotient_large lo low hm
          else ArctanWordCRT.quotient_large (by omega) hi hm)
    exact conclude _ hcrt (by norm_num [reserve, if_neg early, scale])

end ArctanBlocks

namespace ArctanBlocks

/-- The certified jumps exclude integral values between index 64 and
the largest unsigned 96-bit index, including both endpoints. -/
theorem word_range (n : ℕ) (lo : 64 ≤ n) (hi : n ≤ 79228162514264337593543950335) :
    ¬ Arxiv.«2607.05739».IsIntegerValue n := by
  apply Range.cover Accurate (fun k => ¬ Arxiv.«2607.05739».IsIntegerValue k)
    accurate_start _ _ n lo hi
  · intro k z h hk hz valid
    exact accurate_jump hk valid.pos valid.small valid.stop hz
  · intro k z h j hk hz valid floor ceiling
    exact exclude_in_block hk valid.small valid.stop (valid.late hk) hz floor ceiling

end ArctanBlocks

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1.H1 := by
  intro n lo hi
  exact ArctanBlocks.word_range n lo (by norm_num at hi; omega)
