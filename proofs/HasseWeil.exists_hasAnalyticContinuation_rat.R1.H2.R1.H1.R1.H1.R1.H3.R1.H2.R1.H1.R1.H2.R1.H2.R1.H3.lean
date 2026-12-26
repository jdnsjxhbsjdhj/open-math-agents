import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Binary theta series with congruence conditions

For an arbitrary positive definite integral binary form, group the lattice
sum by its norm for the Fourier coefficients. Two applications of Poisson
summation give the inversion law and estimates at every cusp. To compute
the action of Γ₀, apply that inversion at γS, complete the finite square,
and evaluate the binary Gauss sum by prime powers and the Chinese remainder
theorem. Quadratic reciprocity then gives invariance under Γ₁.
-/

open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups
noncomputable section
namespace BinaryTheta

abbrev Pair := ℤ × ℤ

def delta (a b c : ℤ) : ℤ := 4*a*c-b^2

def Q (a b c : ℤ) (r : Pair) : ℤ := a*r.1^2 + b*r.1*r.2 + c*r.2^2

def dot (u v : Pair) : ℤ := u.1*v.1 + u.2*v.2

def shift (h : Pair) (m : ℕ) (v : Pair) : Pair :=
  (h.1 + (m : ℤ)*v.1, h.2 + (m : ℤ)*v.2)

def res {n : ℕ} (r : ZMod n × ZMod n) : Pair := (r.1.val,r.2.val)

def phase (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

def theta (a b c : ℤ) (m : ℕ) (h : Pair) (z : ℂ) : ℂ :=
  ∑' v : Pair, phase (z * (Q a b c (shift h m v) : ℂ))

def thetaF (a b c : ℤ) (m : ℕ) (h : Pair) (τ : ℍ) : ℂ := theta a b c m h τ

def dualTerm (a b c : ℤ) (m : ℕ) (h : Pair) (w : ℂ) (v : Pair) : ℂ :=
  phase (w * (Q c (-b) a v : ℂ) / ((m : ℂ)^2 * (delta a b c : ℂ)) + (dot v h : ℂ) / (m : ℂ))

def dual (a b c : ℤ) (m : ℕ) (h : Pair) (w : ℂ) : ℂ :=
  ∑' v : Pair, dualTerm a b c m h w v

def gauss (a b c t : ℤ) (n : ℕ) [NeZero n] : ℂ :=
  ∑ r : ZMod n × ZMod n, phase ((t : ℂ) * (Q a b c (res r) : ℂ) / (n : ℂ))

lemma phase_add (z w : ℂ) : phase (z+w) = phase z * phase w := by
  simp only [phase, mul_add, Complex.exp_add]

lemma phase_int (t : ℤ) : phase (t : ℂ) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨t, by ring⟩


private lemma theta_gaussian {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * (t * (n : ℝ)^2))) := by
  simpa only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero] using
    summable_pow_mul_jacobiTheta₂_term_bound 0 ht 0

private lemma theta_phase_norm (z : ℂ) (n : ℤ) :
    ‖phase (z * (n : ℂ))‖ = Real.exp (-Real.pi * (2 * z.im * (n : ℝ))) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma theta_majorant {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {t : ℝ} (ht : 0 < t) :
    ∃ D : Pair → ℝ, Summable D ∧ ∀ (v : Pair) (z : ℂ), t ≤ z.im →
      ‖phase (z * (Q a b c (shift h m v) : ℂ))‖ ≤ D v := by
  let L : Pair → Pair := fun v =>
    (2*a*(shift h m v).1 + b*(shift h m v).2, (shift h m v).2)
  have hL : Function.Injective L := by
    intro u v huv
    simp only [L, shift, Prod.mk.injEq] at huv
    obtain ⟨hx, hy⟩ := huv
    rw [hy] at hx
    have hm0 : (m : ℤ) ≠ 0 := by positivity
    have hx' := mul_left_cancel₀ (show 2 * a ≠ 0 by positivity) (add_right_cancel hx)
    exact Prod.ext (mul_left_cancel₀ hm0 (add_left_cancel hx'))
      (mul_left_cancel₀ hm0 (add_left_cancel hy))
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd' : 0 < (delta a b c : ℝ) := by exact_mod_cast hd
  let T := t / (2 * (a : ℝ))
  have hT : 0 < T := by unfold T; positivity
  have hs := (theta_gaussian hT).mul_of_nonneg (theta_gaussian (mul_pos hT hd'))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine ⟨_, hs.comp_injective hL, ?_⟩
  intro v z hz
  have hsq : 4 * (a : ℝ) * (Q a b c (shift h m v) : ℝ) =
      ((L v).1 : ℝ)^2 + (delta a b c : ℝ) * ((L v).2 : ℝ)^2 := by
    dsimp [L, Q, delta]
    push_cast
    ring
  have hq : 0 ≤ (Q a b c (shift h m v) : ℝ) := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * (a : ℝ) by positivity)
    rw [hsq]
    positivity
  have he : T * ((L v).1 : ℝ)^2 + T * (delta a b c : ℝ) * ((L v).2 : ℝ)^2 =
      2 * t * (Q a b c (shift h m v) : ℝ) := by
    rw [mul_assoc T (delta a b c : ℝ), ← mul_add, ← hsq]
    unfold T
    field_simp <;> ring
  change ‖phase (z * (Q a b c (shift h m v) : ℂ))‖ ≤
    Real.exp (-Real.pi * (T * ((L v).1 : ℝ)^2)) *
      Real.exp (-Real.pi * (T * (delta a b c : ℝ) * ((L v).2 : ℝ)^2))
  rw [theta_phase_norm, ← Real.exp_add, ← mul_add, he, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hq)
    (neg_nonpos.mpr Real.pi_pos.le)

lemma theta_summable {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun v : Pair => phase (z * (Q a b c (shift h m v) : ℂ))) := by
  obtain ⟨D, hD, hbound⟩ := theta_majorant ha hd hm h hz
  exact hD.of_norm_bounded (fun v => hbound v z le_rfl)

open scoped Manifold in
lemma theta_holo {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaF a b c m h) := by
  intro τ
  let t := (τ : ℂ).im / 2
  have ht : 0 < t := half_pos τ.im_pos
  obtain ⟨D, hD, hbound⟩ := theta_majorant ha hd hm h ht
  let U := {w : ℂ | t < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ U := half_lt_self τ.im_pos
  have hdiff : DifferentiableOn ℂ (theta a b c m h) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (v : Pair) (w : ℂ) => phase (w * (Q a b c (shift h m v) : ℂ)))
      hD ?_ hU ?_
    · intro v
      unfold phase
      apply Differentiable.differentiableOn
      fun_prop
    · intro v w hw
      exact hbound v w (le_of_lt hw)
  exact (hdiff.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (UpperHalfPlane.mdifferentiable_coe τ)


lemma theta_expansion {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) (τ : ℍ) :
    HasSum (fun n : ℕ => (Nat.card {v : ℤ × ℤ // (v.1 : ZMod m) = h.1 ∧
        (v.2 : ZMod m) = h.2 ∧ Q a b c v = (n : ℤ)} : ℂ) *
        Function.Periodic.qParam 1 τ ^ n) (thetaF a b c m (res h) τ) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hQ (v : Pair) : 0 ≤ Q a b c v := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * a by positivity)
    rw [show 4 * a * Q a b c v =
        (2 * a * v.1 + b * v.2) ^ 2 + delta a b c * v.2 ^ 2 by
      unfold Q delta
      ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  have hinj : Function.Injective (shift (res h) m) := by
    intro v w hvw
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold shift at hvw
    obtain ⟨hx, hy⟩ := Prod.mk.inj hvw
    exact Prod.ext (mul_left_cancel₀ hm' (add_left_cancel hx))
      (mul_left_cancel₀ hm' (add_left_cancel hy))
  let k : Pair → ℕ := fun v => (Q a b c (shift (res h) m v)).toNat
  have hs : HasSum (fun v : Pair => phase ((τ : ℂ) * (Q a b c (shift (res h) m v) : ℂ)))
      (thetaF a b c m (res h) τ) :=
    (theta_summable ha hd hm (res h) τ.coe_im_pos).hasSum
  refine (hs.tsum_fiberwise k).congr_fun fun n => ?_
  have hindex (v : Pair) (hv : k v = n) : Q a b c (shift (res h) m v) = (n : ℤ) := by
    change (Q a b c (shift (res h) m v)).toNat = n at hv
    rw [← hv, Int.toNat_of_nonneg (hQ _)]
  let targets : Set Pair := {v | (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
    Q a b c v = (n : ℤ)}
  have himage : shift (res h) m '' (k ⁻¹' {n}) = targets := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(ZMod.intCast_eq_iff m _ h.1).mpr ⟨v.1, rfl⟩,
        (ZMod.intCast_eq_iff m _ h.2).mpr ⟨v.2, rfl⟩, hindex v hv⟩
    · rintro ⟨hw₁, hw₂, hwQ⟩
      obtain ⟨x, hx⟩ := (ZMod.intCast_eq_iff m w.1 h.1).mp hw₁
      obtain ⟨y, hy⟩ := (ZMod.intCast_eq_iff m w.2 h.2).mp hw₂
      have hw : shift (res h) m (x, y) = w := Prod.ext hx.symm hy.symm
      refine ⟨(x, y), ?_, hw⟩
      change (Q a b c (shift (res h) m (x, y))).toNat = n
      rw [hw, hwQ, Int.toNat_natCast]
  have hcard : Nat.card (k ⁻¹' {n}) = Nat.card targets := by
    rw [← himage, Nat.card_image_of_injective hinj]
  symm
  calc
    _ = ∑' _ : k ⁻¹' {n}, Function.Periodic.qParam 1 τ ^ n := by
      refine tsum_congr fun v => ?_
      rw [hindex v.1 v.2, Int.cast_natCast, phase, Function.Periodic.qParam,
        Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      apply congrArg Complex.exp
      ring
    _ = (Nat.card targets : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
      rw [tsum_const, nsmul_eq_mul, hcard]


private lemma tb_swap {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c) :
    0 < c ∧ 0 < delta c (-b) a := by
  have hac : 0 < 4 * a * c := by
    unfold delta at hd
    exact lt_of_le_of_lt (sq_nonneg b) (sub_pos.mp hd)
  have hs : delta c (-b) a = delta a b c := by unfold delta; ring
  exact ⟨pos_of_mul_pos_right hac (by positivity), hs.symm ▸ hd⟩

private lemma tb_norm (z : ℂ) : ‖phase z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma tb_mono {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    (v : Pair) {z w : ℂ} (hwz : w.im ≤ z.im) :
    ‖phase (z * (Q a b c v : ℂ))‖ ≤ ‖phase (w * (Q a b c v : ℂ))‖ := by
  have hq : 0 ≤ Q a b c v := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * a by positivity)
    have he : 4 * a * Q a b c v =
        (2*a*v.1 + b*v.2)^2 + delta a b c * v.2^2 := by unfold Q delta; ring
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  rw [tb_norm, tb_norm, Real.exp_le_exp, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_right hwz (by exact_mod_cast hq)

private lemma tb_dual_norm (a b c : ℤ) (m : ℕ) (h : Pair) (w : ℂ) (v : Pair) :
    ‖dualTerm a b c m h w v‖ =
      ‖phase ((w / (((m : ℝ)^2 * (delta a b c : ℝ) : ℝ) : ℂ)) * (Q c (-b) a v : ℂ))‖ := by
  have he : (m : ℂ)^2 * (delta a b c : ℂ) =
      (((m : ℝ)^2 * (delta a b c : ℝ) : ℝ) : ℂ) := by simp
  rw [dualTerm, he, tb_norm, tb_norm, div_mul_eq_mul_div]
  simp only [Complex.add_im, Complex.div_natCast_im, Complex.intCast_im, zero_div, add_zero]

lemma dual_summable {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {w : ℂ} (hw : 0 < w.im) :
    Summable (dualTerm a b c m h w) := by
  obtain ⟨hc, hs⟩ := tb_swap ha hd
  let D : ℝ := (m : ℝ)^2 * (delta a b c : ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hz : 0 < (w / (D : ℂ)).im := by
    rw [Complex.div_ofReal_im]
    exact div_pos hw hD
  apply Summable.of_norm_bounded (theta_summable hc hs (m := 1) (by decide) (0, 0) hz).norm
  intro v
  have hv : shift (0, 0) 1 v = v := by simp [shift]
  simp only [tb_dual_norm, hv, D, le_refl]

lemma theta_bound {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) :
    IsBoundedAtImInfty (thetaF a b c m h) := by
  have hs := (theta_summable ha hd hm h (z := Complex.I) (by simp)).norm
  refine isBoundedAtImInfty_iff.mpr
    ⟨∑' v : Pair, ‖phase (Complex.I * (Q a b c (shift h m v) : ℂ))‖, 1, ?_⟩
  intro τ hτ
  unfold thetaF theta
  apply tsum_of_norm_bounded hs.hasSum
  intro v
  exact tb_mono ha hd _ (by simpa only [Complex.I_im, UpperHalfPlane.coe_im] using hτ)

lemma dual_bound {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {d : ℕ} (hd' : 0 < d) (j : ℤ) :
    IsBoundedAtImInfty (fun τ : ℍ => dual a b c m h ((d : ℂ) * ((d : ℂ)*τ + (j : ℂ)))) := by
  have hs := (dual_summable ha hd hm h (w := Complex.I) (by simp)).norm
  refine isBoundedAtImInfty_iff.mpr
    ⟨∑' v : Pair, ‖dualTerm a b c m h Complex.I v‖, 1, ?_⟩
  intro τ hτ
  unfold dual
  apply tsum_of_norm_bounded hs.hasSum
  intro v
  change ‖dualTerm a b c m h ((d : ℂ) * ((d : ℂ)*τ + (j : ℂ))) v‖ ≤
    ‖dualTerm a b c m h Complex.I v‖
  rw [tb_dual_norm, tb_dual_norm]
  obtain ⟨hc, hswap⟩ := tb_swap ha hd
  apply tb_mono hc hswap v
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.I_im]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd')
  simpa [Complex.mul_im] using
    one_le_mul_of_one_le_of_one_le hd1 (one_le_mul_of_one_le_of_one_le hd1 hτ)

lemma gaussian_shift (A : ℂ) (hA : 0 < A.re) (x y : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * A * ((n : ℂ) + x)^2 +
      2 * Real.pi * Complex.I * y * ((n : ℂ) + x))) =
    (1 / A ^ (1/2 : ℂ)) * ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / A * ((k : ℂ) - y)^2 +
      2 * Real.pi * Complex.I * k * x) := by
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hA
    exact lt_irrefl _ hA
  let B : ℂ := Complex.I * y - A * x
  let D : ℂ := -(Real.pi : ℂ) * A * (x : ℂ)^2 + 2 * Real.pi * Complex.I * y * x
  have hB : Complex.I * B = -(y : ℂ) - Complex.I * A * x := by
    dsimp only [B]
    rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
    ring
  calc
    _ = Complex.exp D * ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * A * (n : ℂ)^2 +
          2 * Real.pi * B * (n : ℂ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      dsimp only [B, D]
      push_cast
      ring
    _ = (1 / A ^ (1/2 : ℂ)) * (Complex.exp D * ∑' k : ℤ, Complex.exp
          (-(Real.pi : ℂ) / A * ((k : ℂ) + Complex.I * B)^2)) := by
      rw [Complex.tsum_exp_neg_quadratic hA B]
      exact mul_left_comm _ _ _
    _ = _ := by
      refine congrArg (fun t : ℂ => (1 / A ^ (1/2 : ℂ)) * t) ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [← Complex.exp_add, hB]
      apply congrArg Complex.exp
      dsimp only [D]
      push_cast
      field_simp [hA0]
      ring_nf
      rw [Complex.I_sq]
      ring

lemma gaussian_summable (A : ℂ) (hA : 0 < A.re) (x : ℝ) :
    Summable (fun n : ℤ => Complex.exp (-(Real.pi : ℂ) * A * ((n : ℂ) + x)^2)) := by
  have ht : 0 < (Complex.I * A).im := by rwa [Complex.I_mul_im]
  have hs := (summable_jacobiTheta₂_term_iff (Complex.I * A * x) (Complex.I * A)).mpr ht
  refine (hs.mul_left (Complex.exp (-(Real.pi : ℂ) * A * (x : ℂ)^2))).congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

def directG (A B : ℂ) (l u v : ℝ) (n : Pair) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * A * ((n.1 : ℂ) + u + l * ((n.2 : ℂ) + v)) ^ 2 -
    Real.pi * B * ((n.2 : ℂ) + v) ^ 2)

def dualG (A B : ℂ) (l u v : ℝ) (n : Pair) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / A * (n.1 : ℂ) ^ 2 -
    Real.pi / B * ((n.2 : ℂ) - l * (n.1 : ℂ)) ^ 2 +
    2 * Real.pi * Complex.I * ((n.1 : ℂ) * u + (n.2 : ℂ) * v))

private def po2_mid (A B : ℂ) (l u v : ℝ) (t s : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * A⁻¹ * (t : ℂ) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * B * ((s : ℂ) + v) ^ 2) *
    Complex.exp (((2 * Real.pi * (t : ℝ) * (u + l * ((s : ℝ) + v)) : ℝ) : ℂ) * Complex.I)

private lemma po2_mid_sum (A B : ℂ) (hA : 0 < A.re) (hB : 0 < B.re) (l u v : ℝ) :
    Summable (Function.uncurry (po2_mid A B l u v)) := by
  have hA' : 0 < (A⁻¹).re := by
    rw [Complex.inv_re]
    refine div_pos hA (Complex.normSq_pos.mpr ?_)
    intro he
    rw [he, Complex.zero_re] at hA
    exact lt_irrefl _ hA
  have hs := (gaussian_summable A⁻¹ hA' 0).norm.mul_norm (gaussian_summable B hB v).norm
  apply Summable.of_norm
  simpa only [Function.uncurry, po2_mid, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.ofReal_zero, add_zero] using hs

private lemma po2_lift (A : ℂ) (hA : 0 < A.re) (x y : ℝ) (D : ℂ) (f g : ℤ → ℂ)
    (hf : ∀ n, f n = D * Complex.exp (-(Real.pi : ℂ) * A * ((n : ℂ) + x) ^ 2 +
      2 * Real.pi * Complex.I * y * ((n : ℂ) + x)))
    (hg : ∀ t, g t = D * Complex.exp (-(Real.pi : ℂ) / A * ((t : ℂ) - y) ^ 2 +
      2 * Real.pi * Complex.I * t * x)) :
    (∑' n, f n) = (1 / A ^ (1 / 2 : ℂ)) * ∑' t, g t := by
  rw [funext hf, funext hg, tsum_mul_left, tsum_mul_left, gaussian_shift A hA x y]
  exact mul_left_comm _ _ _

private lemma po2_first (A B : ℂ) (hA : 0 < A.re) (l u v : ℝ) (s : ℤ) :
    (∑' r : ℤ, directG A B l u v (r, s)) =
      (1 / A ^ (1 / 2 : ℂ)) * ∑' t : ℤ, po2_mid A B l u v t s := by
  refine po2_lift A hA (u + l * ((s : ℝ) + v)) 0
    (Complex.exp (-(Real.pi : ℂ) * B * ((s : ℂ) + v) ^ 2))
    (fun r => directG A B l u v (r, s)) (fun t => po2_mid A B l u v t s) ?_ ?_
  · intro r
    simp only [directG, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, Complex.ofReal_zero]
    ring
  · intro t
    simp only [po2_mid, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, Complex.ofReal_zero, div_eq_mul_inv]
    ring

private lemma po2_second (A B : ℂ) (hB : 0 < B.re) (l u v : ℝ) (t : ℤ) :
    (∑' s : ℤ, po2_mid A B l u v t s) =
      (1 / B ^ (1 / 2 : ℂ)) * ∑' k : ℤ, dualG A B l u v (t, k) := by
  refine po2_lift B hB v (l * (t : ℝ))
    (Complex.exp (-(Real.pi : ℂ) / A * (t : ℂ) ^ 2 + 2 * Real.pi * Complex.I * t * u))
    (po2_mid A B l u v t) (fun k => dualG A B l u v (t, k)) ?_ ?_
  · intro s
    simp only [po2_mid, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  · intro k
    simp only [dualG, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, div_eq_mul_inv]
    ring

lemma gaussian_two (A B : ℂ) (hA : 0 < A.re) (hB : 0 < B.re) (l u v : ℝ)
    (h1 : Summable (directG A B l u v)) (h2 : Summable (dualG A B l u v)) :
    (∑' n, directG A B l u v n) =
      (1 / A ^ (1 / 2 : ℂ)) * (1 / B ^ (1 / 2 : ℂ)) * ∑' n, dualG A B l u v n := by
  have hcomm : (∑' r : ℤ, ∑' s : ℤ, directG A B l u v (r, s)) =
      ∑' s : ℤ, ∑' r : ℤ, directG A B l u v (r, s) := by
    symm
    apply Summable.tsum_comm
    exact h1
  rw [h1.tsum_prod, hcomm, h2.tsum_prod]
  simp_rw [po2_first A B hA l u v]
  rw [tsum_mul_left, (po2_mid_sum A B hA hB l u v).tsum_comm]
  simp_rw [po2_second A B hB l u v]
  rw [tsum_mul_left, mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean#L39-L49
private lemma cpow_ofReal_mul_half {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ((c : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * z ^ (1 / 2 : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hz), Complex.cpow_def_of_ne_zero hz,
      Complex.log_ofReal_mul hc hz, add_mul, Complex.exp_add]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc, Complex.ofReal_exp, Complex.ofReal_mul]
    push_cast
    rfl

private lemma gaussian_factor {A B d m : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : A*B = m^4*d) {w : ℂ} (hw : 0 < w.im) :
    (1 / ((A : ℂ) * (Complex.I/w)) ^ (1/2 : ℂ)) *
        (1 / ((B : ℂ) * (Complex.I/w)) ^ (1/2 : ℂ)) =
      (-Complex.I * w) / ((m : ℂ)^2 * Real.sqrt d) := by
  have hn : w ≠ 0 := ne_of_apply_ne Complex.im (by simp [hw.ne'])
  have hs : ((Real.sqrt A : ℂ) * Real.sqrt B) = (m : ℂ)^2 * Real.sqrt d := by
    have hr : Real.sqrt A * Real.sqrt B = m^2 * Real.sqrt d := by
      rw [← Real.sqrt_mul hA.le, h, show m^4 = (m^2)^2 by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (sq_nonneg m)]
    exact_mod_cast hr
  have hq : (Complex.I/w)^(1/2 : ℂ) * (Complex.I/w)^(1/2 : ℂ) = Complex.I/w := by
    rw [← Complex.cpow_add _ _ (div_ne_zero Complex.I_ne_zero hn), show (1/2 : ℂ) + 1/2 = 1 by norm_num,
      Complex.cpow_one]
  rw [cpow_ofReal_mul_half hA, cpow_ofReal_mul_half hB, div_mul_div_comm, one_mul,
    mul_mul_mul_comm, hs, hq, one_div, mul_inv, inv_div, div_eq_mul_inv w, Complex.inv_I,
    div_eq_mul_inv]
  ring

private lemma reciprocal_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  have hz0 : z ≠ 0 := ne_of_apply_ne Complex.im (by simp [hz.ne'])
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
  rw [neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

set_option maxHeartbeats 1000000 in
lemma theta_reciprocal {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {w : ℂ} (hw : 0 < w.im) :
    theta a b c m h (-1/w) =
      ((-Complex.I * w) / ((m : ℂ)^2 * Real.sqrt (delta a b c))) * dual a b c m h w := by
  let A : ℝ := 2*a*(m : ℝ)^2
  let B : ℝ := (delta a b c : ℝ)*(m : ℝ)^2/(2*a)
  let l : ℝ := (b : ℝ)/(2*a)
  let u : ℝ := (h.1 : ℝ)/m
  let v : ℝ := (h.2 : ℝ)/m
  let t := Complex.I/w
  have hn : w ≠ 0 := ne_of_apply_ne Complex.im (by simp [hw.ne'])
  have ht : 0 < t.re := by
    rw [show t = Complex.I * w⁻¹ by rfl, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, Complex.inv_im]
    rw [neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr hn)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hr : A * B = (m : ℝ)^4 * (delta a b c : ℝ) := by
    dsimp [A,B]
    field_simp
  have hA' : 0 < ((A : ℂ) * t).re := by simpa using mul_pos hA ht
  have hB' : 0 < ((B : ℂ) * t).re := by simpa using mul_pos hB ht
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd' : (delta a b c : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : directG (A*t) (B*t) l u v =
      (fun n : Pair => phase ((-1/w) * (Q a b c (shift h m n) : ℂ))) := by
    funext n
    dsimp only [directG, phase, A, B, l, t, u, v, Q, shift, delta]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : dualG (A*t) (B*t) l u v = dualTerm a b c m h w := by
    funext n
    dsimp only [dualG, dualTerm, A, B, l, t, u, v, Q, dot, phase]
    congr 1
    push_cast
    field_simp [Complex.I_ne_zero]
    simp only [Complex.I_sq]
    unfold delta
    push_cast
    ring
  have hg := gaussian_two _ _ hA' hB' l u v
    (h1.symm ▸ theta_summable ha hd hm h (reciprocal_im hw))
    (h2.symm ▸ dual_summable ha hd hm h hw)
  rw [h1, h2] at hg
  unfold t at hg
  rw [gaussian_factor hA hB hr hw] at hg
  push_cast at hg
  exact hg

-- The residue representative and the integral quotient parametrise the lattice.
private def ts_class (n : ℕ) [NeZero n] : ZMod n × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun t : ZMod n × ℤ => (t.1.val : ℤ) + (n : ℤ) * t.2) (by
    constructor
    · rintro ⟨u, x⟩ ⟨v, y⟩ e
      change (u.val : ℤ) + (n : ℤ) * x = (v.val : ℤ) + (n : ℤ) * y at e
      have h : u = v := by
        have hu := (ZMod.intCast_eq_iff n ((u.val : ℤ) + (n : ℤ) * x) u).mpr ⟨x, rfl⟩
        have hv := (ZMod.intCast_eq_iff n ((v.val : ℤ) + (n : ℤ) * y) v).mpr ⟨y, rfl⟩
        rw [e] at hu
        exact hu.symm.trans hv
      subst v
      have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact Prod.ext rfl (mul_left_cancel₀ hn (add_left_cancel e))
    · intro z
      obtain ⟨x, hx⟩ := (ZMod.intCast_eq_iff n z (z : ZMod n)).mp rfl
      exact ⟨((z : ZMod n), x), hx.symm⟩)

private def ts_pairs (n : ℕ) [NeZero n] : (ZMod n × ZMod n) × Pair ≃ Pair :=
  (Equiv.prodProdProdComm (ZMod n) (ZMod n) ℤ ℤ).trans
    ((ts_class n).prodCongr (ts_class n))

private lemma ts_shift (h : Pair) (m n : ℕ) [NeZero n] (u : ZMod n × ZMod n) (v : Pair) :
    shift h m (ts_pairs n (u, v)) = shift (shift h m (res u)) (m * n) v := by
  change shift h m (shift (res u) n v) = _
  apply Prod.ext <;> simp only [shift, Nat.cast_mul] <;> ring

private lemma ts_phase {q r : ℤ} {n : ℕ} [NeZero n] (s : ℤ)
    (he : (q : ZMod n) = (r : ZMod n)) :
    phase ((s : ℂ) / (n : ℂ) * (q : ℂ)) = phase ((s : ℂ) * (r : ℂ) / (n : ℂ)) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r q n).mp he.symm
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (s : ℂ) / (n : ℂ) * (q : ℂ) =
      (s : ℂ) * (r : ℂ) / (n : ℂ) + ((s * t : ℤ) : ℂ) := by
    rw [sub_eq_iff_eq_add.mp ht]
    push_cast
    field_simp <;> ring
  rw [e, phase_add, phase_int, mul_one]

lemma theta_congr {a b c : ℤ} {m : ℕ} {h g : Pair}
    (e1 : (h.1 : ZMod m) = (g.1 : ZMod m))
    (e2 : (h.2 : ZMod m) = (g.2 : ZMod m)) (z : ℂ) :
    theta a b c m h z = theta a b c m g z := by
  obtain ⟨x, hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.1 h.1 m).mp e1.symm
  obtain ⟨y, hy⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.2 h.2 m).mp e2.symm
  let w : Pair := (x, y)
  have hs (v : Pair) : shift h m v = shift g m (w + v) := by
    apply Prod.ext
    · change h.1 + (m : ℤ) * v.1 = g.1 + (m : ℤ) * (x + v.1)
      linear_combination hx
    · change h.2 + (m : ℤ) * v.2 = g.2 + (m : ℤ) * (y + v.2)
      linear_combination hy
  unfold theta
  simp_rw [hs]
  exact (Equiv.addLeft w).tsum_eq (fun v : Pair => phase (z * (Q a b c (shift g m v) : ℂ)))

lemma theta_neg (a b c : ℤ) (m : ℕ) (h : Pair) (z : ℂ) :
    theta a b c m (-h) z = theta a b c m h z := by
  have hs (v : Pair) : Q a b c (shift (-h) m v) = Q a b c (shift h m (-v)) := by
    simp only [Q, shift, Prod.fst_neg, Prod.snd_neg]
    ring
  unfold theta
  simp_rw [hs]
  exact (Equiv.neg Pair).tsum_eq (fun v : Pair => phase (z * (Q a b c (shift h m v) : ℂ)))

lemma theta_split {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m n : ℕ} [NeZero n] (hm : 0 < m) (h : Pair) (s : ℤ) {z : ℂ} (hz : 0 < z.im) :
    theta a b c m h ((s : ℂ) / (n : ℂ) + z) =
      ∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
        theta a b c (m * n) (shift h m (res u)) z := by
  let f := fun v : Pair => phase (((s : ℂ) / (n : ℂ) + z) * (Q a b c (shift h m v) : ℂ))
  have hf : Summable f :=
    theta_summable ha hd hm h (z := (s : ℂ) / (n : ℂ) + z) (by simpa using hz)
  have hprod : Summable (fun t => f (ts_pairs n t)) := hf.comp_injective (ts_pairs n).injective
  change (∑' v, f v) = _
  rw [← (ts_pairs n).tsum_eq f, hprod.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [theta, ← tsum_mul_left]
  apply tsum_congr
  intro v
  dsimp only [f]
  rw [ts_shift, add_mul, phase_add]
  apply congrArg (fun w : ℂ => w * phase (z * (Q a b c
    (shift (shift h m (res u)) (m * n) v) : ℂ)))
  apply ts_phase
  simp only [Q, shift, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, add_zero]

private def gp_chi (F : Type) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (algebraMap ℤ ℂ)

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma gp_chi_apply (a : F) : gp_chi F a = (quadraticChar F a : ℂ) := by
  rw [gp_chi, MulChar.ringHomComp_apply, eq_intCast]

private lemma gp_chi_square {a : F} (ha : a ≠ 0) : gp_chi F (a ^ 2) = 1 := by
  rw [gp_chi_apply, quadraticChar_sq_one' ha, Int.cast_one]

-- Group by the square of the summation variable. Each fibre has size 1 + χ.
private lemma gp_unary (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (∑ x : F, ψ (x ^ 2)) = gaussSum (gp_chi F) ψ := by
  calc
    _ = ∑ y : F, ∑ _x ∈ Finset.univ.filter (fun x : F => x ^ 2 = y), ψ y :=
      (Finset.sum_fiberwise' Finset.univ (fun x : F => x ^ 2) (fun y => ψ y)).symm
    _ = ∑ y : F, (gp_chi F y * ψ y + ψ y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hc := quadraticChar_card_sqrts hF y
      rw [Set.toFinset_ofPred] at hc
      have hcc := congrArg (fun z : ℤ => (z : ℂ)) hc
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at hcc
      rw [Finset.sum_const, nsmul_eq_mul, hcc, add_mul, one_mul, gp_chi_apply]
    _ = _ := by
      simp only [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ, add_zero, gaussSum]

private lemma gp_scaled (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    (∑ x : F, ψ (a * x ^ 2)) = gp_chi F a * gaussSum (gp_chi F) ψ := by
  have hχ : (gp_chi F).IsQuadratic := (quadraticChar_isQuadratic F).comp _
  have hs := gaussSum_mulShift_eq (gp_chi F) ψ (Units.mk0 a ha)
  rw [hχ.inv] at hs
  exact (gp_unary hF (ψ.mulShift a) (hψ ha)).trans hs

-- If the first square coefficient vanishes, orthogonality leaves just the y = 0 row.
private lemma gp_binary (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (a b c : F) (hd : 4 * a * c - b ^ 2 ≠ 0) :
    (∑ y : F, ∑ x : F, ψ (a*x^2 + b*x*y + c*y^2)) =
      (Fintype.card F : ℂ) * gp_chi F (-(4*a*c-b^2)) := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro h
      exact hd (by simp [h])
    rw [show -(4 * (0 : F) * c - b ^ 2) = b ^ 2 by ring, gp_chi_square hb, mul_one]
    rw [Finset.sum_eq_single (0 : F)]
    · simp [AddChar.map_zero_eq_one]
    · intro y _ hy
      have hh (x : F) : (0 : F)*x^2 + b*x*y + c*y^2 = x*(b*y) + c*y^2 := by ring
      simp only [hh, AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, AddChar.sum_mulShift _ hψ, if_neg (mul_ne_zero hb hy), Nat.cast_zero, zero_mul]
    · simp
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let s := b / (2 * a)
  let d := c - a * s ^ 2
  have hs : 2 * a * s = b := mul_div_cancel₀ b (mul_ne_zero h2 ha)
  have hdisc : 4*a*c-b^2 = (2 : F)^2 * (a*d) := by
    unfold d
    rw [← hs]
    ring
  have hd' : d ≠ 0 := by
    intro hz
    exact hd (by rw [hdisc, hz, mul_zero, mul_zero])
  have hdiag (x y : F) : a*x^2 + b*x*y + c*y^2 = a*(x+s*y)^2 + d*y^2 := by
    unfold d
    rw [← hs]
    ring
  have hχ : (gp_chi F).IsQuadratic := (quadraticChar_isQuadratic F).comp _
  have hχ₁ : gp_chi F ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (algebraMap ℤ ℂ).injective_int).mpr
      (quadraticChar_ne_one hF)
  calc
    _ = (∑ x : F, ψ (a*x^2)) * (∑ y : F, ψ (d*y^2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.addRight (s*y)) _ _ fun x => ?_
      rw [hdiag, AddChar.map_add_eq_mul] <;> rfl
    _ = (gp_chi F a * gp_chi F d) * gaussSum (gp_chi F) ψ ^ 2 := by
      rw [gp_scaled hF ψ hψ ha, gp_scaled hF ψ hψ hd', pow_two]
      ring
    _ = _ := by
      have he : -(4*a*c-b^2) = (2 : F)^2 * ((-1)*(a*d)) := by rw [hdisc]; ring
      rw [gaussSum_sq hχ₁ hχ hψ, he, map_mul, gp_chi_square h2, map_mul, map_mul]
      ring

end

lemma gauss_prime (a b c t : ℤ) (p : ℕ) [NeZero p] (hp : p.Prime) (ho : Odd p)
    (ht : IsCoprime t (p : ℤ)) (hd : IsCoprime (delta a b c) (p : ℤ)) :
    gauss a b c t p = (p : ℂ) * (jacobiSym (-delta a b c) p : ℂ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact ho.ne_two_of_dvd_nat (dvd_refl p)
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (t : ZMod p)
  have ht' : (t : ZMod p) ≠ 0 := (ZMod.unitOfIsCoprime _ ht).ne_zero
  have hψ : ψ.IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one (ZMod.isPrimitive_stdAddChar p ht')
  have hD : (delta a b c : ZMod p) = 4 * (a : ZMod p) * c - (b : ZMod p)^2 := by
    unfold delta
    push_cast <;> rfl
  have hd' : (delta a b c : ZMod p) ≠ 0 := (ZMod.unitOfIsCoprime _ hd).ne_zero
  rw [hD] at hd'
  have hphase (j : ℤ) : ψ (j : ZMod p) = phase ((t : ℂ) * (j : ℂ) / (p : ℂ)) := by
    change ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p)) = _
    rw [← Int.cast_mul, ZMod.stdAddChar_coe, Int.cast_mul, phase]
    congr 1
    ring
  calc
    _ = ∑ y : ZMod p, ∑ x : ZMod p, ψ ((a : ZMod p)*x^2 + (b : ZMod p)*x*y + (c : ZMod p)*y^2) := by
      rw [gauss, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hQ : (Q a b c (res (x,y)) : ZMod p) =
          (a : ZMod p)*x^2 + (b : ZMod p)*x*y + (c : ZMod p)*y^2 := by
        simp only [Q, res, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_zmod_val]
      rw [← hQ]
      exact (hphase _).symm
    _ = (Fintype.card (ZMod p) : ℂ) * gp_chi (ZMod p) (-(4*(a : ZMod p)*c-(b : ZMod p)^2)) :=
      gp_binary hF ψ hψ a b c hd'
    _ = _ := by
      rw [ZMod.card, gp_chi_apply, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_neg, hD]

private def gl_fin (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun x := ↑x.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

private def gl_join (m n : ℕ) [NeZero m] [NeZero n] :
    ZMod m × ZMod n ≃ ZMod (n * m) :=
  (((gl_fin m).prodCongr (gl_fin n)).trans (Equiv.prodComm _ _)).trans
    (finProdFinEquiv.trans (gl_fin (n * m)).symm)

private lemma gl_join_val {m n : ℕ} [NeZero m] [NeZero n] (x : ZMod m) (y : ZMod n) :
    (gl_join m n (x, y)).val = x.val + m * y.val :=
  ZMod.val_natCast_of_lt (finProdFinEquiv (gl_fin n y, gl_fin m x)).isLt

private lemma gl_split (m n : ℕ) [NeZero m] [NeZero n] (F : Pair → ℂ) :
    (∑ r : ZMod (n * m) × ZMod (n * m), F (res r)) =
      ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n, F (shift (res v) m (res w)) := by
  let e := (Equiv.prodProdProdComm (ZMod m) (ZMod m) (ZMod n) (ZMod n)).trans
    ((gl_join m n).prodCongr (gl_join m n))
  symm
  calc
    _ = ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n),
          F (shift (res z.1) m (res z.2)) := by
      symm
      rw [Fintype.sum_prod_type]
    _ = _ := by
      refine Fintype.sum_equiv e _ _ ?_
      rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩
      change F (shift (res (x, y)) m (res (u, v))) =
        F (res (gl_join m n (x, u), gl_join m n (y, v)))
      simp only [res, shift, gl_join_val, Nat.cast_add, Nat.cast_mul]

private lemma gl_orth (A : ℤ) (p : ℕ) [NeZero p] :
    (∑ x : ZMod p, phase ((A : ℂ) * x.val / p)) =
      if (p : ℤ) ∣ A then (p : ℂ) else 0 := by
  have h (x : ZMod p) :
      phase ((A : ℂ) * x.val / p) = ZMod.stdAddChar (x * (A : ZMod p)) := by
    rw [show x * (A : ZMod p) = (((x.val : ℤ) * A : ℤ) : ZMod p) by
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val],
        ZMod.stdAddChar_coe, phase]
    push_cast
    congr 1
    ring
  simp only [h, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.card, apply_ite Nat.cast, Nat.cast_zero]

private lemma gl_expand (a b c : ℤ) (p n : ℕ) (x y z : Pair) :
    Q a b c (shift (shift x p y) (n*p) z) =
      Q a b c (shift x p y) +
      (↑(n*p) : ℤ) * ((2*a*x.1 + b*x.2)*z.1 + (b*x.1 + 2*c*x.2)*z.2) +
      (↑(p*(n*p)) : ℤ) * ((2*a*y.1 + b*y.2)*z.1 + (b*y.1 + 2*c*y.2)*z.2 +
        (n : ℤ)*Q a b c z) := by
  simp only [Q, shift, Nat.cast_mul]
  ring

private lemma gl_phase (a b c t : ℤ) (p n : ℕ) [NeZero p] [NeZero n] (x y z : Pair) :
    phase ((t : ℂ) * Q a b c (shift (shift x p y) (n*p) z) / ↑(p*(n*p))) =
      phase ((t : ℂ) * Q a b c (shift x p y) / ↑(p*(n*p))) *
        (phase (((t * (2*a*x.1 + b*x.2) : ℤ) : ℂ) * z.1 / p) *
         phase (((t * (b*x.1 + 2*c*x.2) : ℤ) : ℂ) * z.2 / p)) := by
  let k : ℤ := t * ((2*a*y.1 + b*y.2)*z.1 + (b*y.1 + 2*c*y.2)*z.2 + (n : ℤ)*Q a b c z)
  conv_rhs => rw [← phase_add, ← phase_add, ← mul_one (phase _), ← phase_int k, ← phase_add]
  congr 1
  rw [gl_expand]
  dsimp only [k]
  push_cast
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0), (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]

private lemma gl_inner (a b c t : ℤ) (p n : ℕ) [NeZero p] [NeZero n] (x y : Pair) :
    (∑ u : ZMod p × ZMod p,
      phase ((t : ℂ) * Q a b c (shift (shift x p y) (n*p) (res u)) / ↑(p*(n*p)))) =
      phase ((t : ℂ) * Q a b c (shift x p y) / ↑(p*(n*p))) *
        ((if (p : ℤ) ∣ t * (2*a*x.1 + b*x.2) then (p : ℂ) else 0) *
         (if (p : ℤ) ∣ t * (b*x.1 + 2*c*x.2) then (p : ℂ) else 0)) := by
  rw [Fintype.sum_prod_type, ← gl_orth, ← gl_orth, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  simpa only [res, Int.cast_natCast] using gl_phase a b c t p n x y (res (u, v))

private lemma gl_vanish (a b c t : ℤ) (p : ℕ) [NeZero p]
    (ht : IsCoprime t (p : ℤ)) (hd : IsCoprime (delta a b c) (p : ℤ))
    (v : ZMod p × ZMod p)
    (h₁ : (p : ℤ) ∣ t * (2*a*(res v).1 + b*(res v).2))
    (h₂ : (p : ℤ) ∣ t * (b*(res v).1 + 2*c*(res v).2)) : v = 0 := by
  have hx := ht.symm.dvd_of_dvd_mul_left h₁
  have hy := ht.symm.dvd_of_dvd_mul_left h₂
  have hz (x : ZMod p) (h : (p : ℤ) ∣ (x.val : ℤ)) : x = 0 := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val : ℤ) p).mpr h
  refine Prod.ext (hz v.1 (hd.symm.dvd_of_dvd_mul_left ?_))
    (hz v.2 (hd.symm.dvd_of_dvd_mul_left ?_))
  · change (p : ℤ) ∣ delta a b c * (res v).1
    rw [show delta a b c * (res v).1 =
        2*c * (2*a*(res v).1 + b*(res v).2) - b * (b*(res v).1 + 2*c*(res v).2) by
        unfold delta
        ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  · change (p : ℤ) ∣ delta a b c * (res v).2
    rw [show delta a b c * (res v).2 =
        2*a * (b*(res v).1 + 2*c*(res v).2) - b * (2*a*(res v).1 + b*(res v).2) by
        unfold delta
        ring]
    exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)

lemma gauss_lift (a b c t : ℤ) (p n : ℕ) [NeZero p] [NeZero n] (hp : p.Prime)
    (ho : Odd p) (ht : IsCoprime t (p : ℤ)) (hd : IsCoprime (delta a b c) (p : ℤ)) :
    gauss a b c t (p^2*n) = (p : ℂ)^2 * gauss a b c t n := by
  have he (k l : ℕ) [NeZero k] [NeZero l] (h : k = l) :
      gauss a b c t k = gauss a b c t l := by subst l; rfl
  rw [he (p^2*n) (p*(n*p)) (by ring)]
  unfold gauss
  rw [gl_split (n*p) p (fun x => phase ((t : ℂ) * Q a b c x / ↑(p*(n*p))))]
  rw [gl_split p n (fun x => ∑ u : ZMod p × ZMod p,
    phase ((t : ℂ) * Q a b c (shift x (n*p) (res u)) / ↑(p*(n*p))))]
  rw [Fintype.sum_eq_single (0 : ZMod p × ZMod p)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [gl_inner, show res (0 : ZMod p × ZMod p) = (0, 0) by simp [res]]
    have hq : (t : ℂ) * Q a b c (shift (0, 0) p (res w)) / ↑(p*(n*p)) =
        (t : ℂ) * Q a b c (res w) / n := by
      simp only [shift, Q, zero_add]
      push_cast
      field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0), (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)] <;> ring
    rw [hq]
    simp only [mul_zero, add_zero, dvd_zero, if_true]
    ring
  · intro v hv
    refine Finset.sum_eq_zero ?_
    intro w _
    rw [gl_inner]
    by_cases h₁ : (p : ℤ) ∣ t * (2*a*(res v).1 + b*(res v).2)
    · have h₂ : ¬ (p : ℤ) ∣ t * (b*(res v).1 + 2*c*(res v).2) :=
        fun h => hv (gl_vanish a b c t p ht hd v h₁ h)
      rw [if_neg h₂, mul_zero, mul_zero]
    · rw [if_neg h₁, zero_mul, mul_zero]

-- Multiplication by the complementary modulus gives a bijection on each
-- factor. These representatives make the mixed terms in Q integral phases.
private def gc_join (m n : ℕ) (x : ZMod m × ZMod n) : ZMod (m*n) :=
  (n : ZMod (m*n)) * x.1.val + (m : ZMod (m*n)) * x.2.val

private lemma gc_bij (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Function.Bijective (gc_join m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]⟩
  intro u v huv
  apply Prod.ext
  · apply ((ZMod.isUnit_iff_coprime n m).mpr h.symm).mul_left_cancel
    have he := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) huv
    simpa only [gc_join, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero] using he
  · apply ((ZMod.isUnit_iff_coprime m n).mpr h).mul_left_cancel
    have he := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) huv
    simpa only [gc_join, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, zero_add] using he

private def gc_pair (m n : ℕ) (x : ZMod m × ZMod m) (y : ZMod n × ZMod n) :
    ZMod (m*n) × ZMod (m*n) :=
  (gc_join m n (x.1,y.1), gc_join m n (x.2,y.2))

private lemma gc_phase (a b c t : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (x : ZMod m × ZMod m) (y : ZMod n × ZMod n) :
    phase ((t : ℂ) * (Q a b c (res (gc_pair m n x y)) : ℂ) / ((m*n : ℕ) : ℂ)) =
      phase (((t * (n : ℤ) : ℤ) : ℂ) * (Q a b c (res x) : ℂ) / (m : ℂ)) *
      phase (((t * (m : ℤ) : ℤ) : ℂ) * (Q a b c (res y) : ℂ) / (n : ℂ)) := by
  have hzero : (m : ZMod (m*n)) * (n : ZMod (m*n)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hdiv : (m : ℤ) * (n : ℤ) ∣ Q a b c (res (gc_pair m n x y)) -
      (n : ℤ)^2 * Q a b c (res x) - (m : ℤ)^2 * Q a b c (res y) := by
    rw [← Nat.cast_mul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Q, res, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_zmod_val, gc_pair, gc_join]
    linear_combination
      (2*(a : ZMod (m*n))*x.1.val*y.1.val + (b : ZMod (m*n))*
        ((x.1.val : ZMod (m*n))*y.2.val + (x.2.val : ZMod (m*n))*y.1.val) +
        2*(c : ZMod (m*n))*x.2.val*y.2.val) * hzero
  obtain ⟨w,hw⟩ := hdiv
  have hq : Q a b c (res (gc_pair m n x y)) =
      (n : ℤ)^2 * Q a b c (res x) + (m : ℤ)^2 * Q a b c (res y) +
        (m : ℤ) * (n : ℤ) * w := by linear_combination hw
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : (t : ℂ) * (Q a b c (res (gc_pair m n x y)) : ℂ) / ((m*n : ℕ) : ℂ) =
      (((t * (n : ℤ) : ℤ) : ℂ) * (Q a b c (res x) : ℂ) / (m : ℂ) +
        ((t * (m : ℤ) : ℤ) : ℂ) * (Q a b c (res y) : ℂ) / (n : ℂ)) +
          ((t*w : ℤ) : ℂ) := by
    rw [hq]
    push_cast
    field_simp
  rw [he, phase_add, phase_int, mul_one, phase_add]

private lemma gc_split (a b c t : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    gauss a b c t (m*n) =
      gauss a b c (t * (n : ℤ)) m * gauss a b c (t * (m : ℤ)) n := by
  let e := Equiv.ofBijective (gc_join m n) (gc_bij m n h)
  let f := (Equiv.prodProdProdComm (ZMod m) (ZMod m) (ZMod n) (ZMod n)).trans
    (Equiv.prodCongr e e)
  let g (x : ZMod m × ZMod m) :=
    phase (((t * (n : ℤ) : ℤ) : ℂ) * (Q a b c (res x) : ℂ) / (m : ℂ))
  let k (y : ZMod n × ZMod n) :=
    phase (((t * (m : ℤ) : ℤ) : ℂ) * (Q a b c (res y) : ℂ) / (n : ℂ))
  calc
    gauss a b c t (m*n) =
        ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n), g z.1 * k z.2 := by
      unfold gauss
      symm
      exact Fintype.sum_equiv f _ _ fun z => (gc_phase a b c t m n z.1 z.2).symm
    _ = _ := by
      change _ = (∑ x, g x) * (∑ y, k y)
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]

private lemma gc_congr (a b c t : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    gauss a b c t m = gauss a b c t n := by
  subst n
  rfl

lemma gauss_odd (a b c t : ℤ) (n : ℕ) [NeZero n] (ho : Odd n)
    (ht : IsCoprime t (n : ℤ)) (hd : IsCoprime (delta a b c) (n : ℤ)) :
    gauss a b c t n = (n : ℂ) * (jacobiSym (-delta a b c) n : ℂ) := by
  suffices aux : ∀ k : ℕ, ∀ [NeZero k], ∀ u : ℤ, Odd k →
      IsCoprime u (k : ℤ) → IsCoprime (delta a b c) (k : ℤ) →
      gauss a b c u k = (k : ℂ) * (jacobiSym (-delta a b c) k : ℂ) from
    aux n t ho ht hd
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk u hok hut hdk
    by_cases h1 : k = 1
    · subst k
      rw [gauss, Fintype.sum_subsingleton _ (0,0), jacobiSym.one_right]
      simp [phase, Q, res]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hpm0 : p*m ≠ 0 := NeZero.ne _
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero m := ⟨right_ne_zero_of_mul hpm0⟩
    obtain ⟨hop,hom⟩ := Nat.odd_mul.mp hok
    rw [Nat.cast_mul] at hut hdk
    obtain ⟨hutp,hutm⟩ := IsCoprime.mul_right_iff.mp hut
    obtain ⟨hdp,hdm⟩ := IsCoprime.mul_right_iff.mp hdk
    have hm : m < p*m := lt_mul_of_one_lt_left (NeZero.pos m) hp.one_lt
    by_cases hpm : p ∣ m
    · obtain ⟨j,hj⟩ := hpm
      have hj0 : j ≠ 0 := by
        intro he
        apply hpm0
        rw [hj,he,mul_zero,mul_zero]
      letI : NeZero j := ⟨hj0⟩
      have hjm : j < m := by
        rw [hj]
        exact lt_mul_of_one_lt_left (NeZero.pos j) hp.one_lt
      have he : p*m = p^2*j := by rw [hj,sq,mul_assoc]
      rw [hj] at hom
      rw [hj, Nat.cast_mul] at hutm hdm
      have hjac : jacobiSym (-delta a b c) p ^ 2 = 1 :=
        jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hdp.neg_left)
      rw [gc_congr a b c u he, he, gauss_lift a b c u p j hp hop hutp hdp,
        ih j (hjm.trans hm) u (Nat.odd_mul.mp hom).2 hutm.of_mul_right_right
          hdm.of_mul_right_right,
        jacobiSym.mul_right, jacobiSym.pow_right, hjac]
      push_cast
      ring
    · have hcop := hp.coprime_iff_not_dvd.mpr hpm
      rw [gc_split a b c u p m hcop,
        gauss_prime a b c (u * (m : ℤ)) p hp hop
          (hutp.mul_left hcop.symm.isCoprime) hdp,
        ih m hm (u * (p : ℤ)) hom (hutm.mul_left hcop.isCoprime) hdm,
        jacobiSym.mul_right]
      push_cast
      ring


private def tc_corr (a b c k : ℤ) (m : ℕ) (v : Pair) : Pair :=
  ((m : ℤ)*k*(2*c*v.1 - b*v.2), (m : ℤ)*k*(2*a*v.2 - b*v.1))

private lemma tc_square (a b c k : ℤ) (m : ℕ) (v z : Pair) :
    Q a b c (z - tc_corr a b c k m v) =
      Q a b c z - (m : ℤ)*k*delta a b c*dot v z +
        (m : ℤ)^2*k^2*delta a b c*Q c (-b) a v := by
  simp only [tc_corr, Q, delta, dot, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma tc_identity (a b c r s k : ℤ) {m n : ℕ}
    (hdet : r * (n : ℤ) - s * (delta a b c * (m : ℤ)^2 * k) = 1)
    (h v u : Pair) :
    s*(m : ℤ)*Q a b c (shift h m u) + dot v (shift h m u) =
      (m : ℤ)*k*Q c (-b) a v + (n : ℤ)*dot v (r*h.1,r*h.2) +
      s*(m : ℤ)*Q a b c (shift h m u - tc_corr a b c k m v) +
      (m : ℤ)*(n : ℤ)*(r*(dot v u - k*Q c (-b) a v)) := by
  have hs : dot v (shift h m u) = dot v h + (m : ℤ)*dot v u := by
    simp only [dot, shift]
    ring
  have hr : dot v (r*h.1,r*h.2) = r*dot v h := by
    simp only [dot]
    ring
  rw [tc_square, hs, hr]
  linear_combination -(dot v h + (m : ℤ)*dot v u - (m : ℤ)*k*Q c (-b) a v) * hdet

private lemma tc_phase_clear {m n : ℕ} [NeZero n] {D : ℤ}
    (hm : 0 < m) (hd : 0 < D) (k s x y q w z j : ℤ)
    (he : s*(m : ℤ)*x + y = (m : ℤ)*k*q + (n : ℤ)*w +
      s*(m : ℤ)*z + (m : ℤ)*(n : ℤ)*j) :
    phase ((s : ℂ)*(x : ℂ)/(n : ℂ) + (y : ℂ)/((m : ℂ)*n)) =
      phase (((D*(m : ℤ)^2*k : ℤ) : ℂ)*(q : ℂ)/((m : ℂ)^2*(D : ℂ)*n) +
        (w : ℂ)/(m : ℂ)) * phase ((s : ℂ)*(z : ℂ)/(n : ℂ)) := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hd' : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
  calc
    _ = phase (((s*(m : ℤ)*x + y : ℤ) : ℂ)/((m : ℂ)*n)) := by
      congr 1
      push_cast
      field_simp <;> ring
    _ = phase ((((D*(m : ℤ)^2*k : ℤ) : ℂ)*(q : ℂ)/((m : ℂ)^2*(D : ℂ)*n) +
          (w : ℂ)/(m : ℂ)) + (s : ℂ)*(z : ℂ)/(n : ℂ) + (j : ℂ)) := by
      rw [he]
      congr 1
      push_cast
      field_simp <;> ring
    _ = _ := by rw [phase_add _ (j : ℂ), phase_int, mul_one, phase_add]

private lemma tc_unit (r s D k : ℤ) {m n : ℕ}
    (hdet : r*(n : ℤ) - s*(D*(m : ℤ)^2*k) = 1) :
    IsUnit (m : ZMod n) := by
  have he := congrArg (fun z : ℤ => (z : ZMod n)) hdet
  change ((r*(n : ℤ) - s*(D*(m : ℤ)^2*k) : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) at he
  push_cast at he
  rw [ZMod.natCast_self, mul_zero, zero_sub] at he
  refine isUnit_iff_exists_inv.mpr ⟨-((s : ZMod n)*D*m*k), ?_⟩
  linear_combination he

private lemma tc_phase_mod (s : ℤ) {n : ℕ} [NeZero n] {x y : ℤ}
    (he : (x : ZMod n) = (y : ZMod n)) :
    phase ((s : ℂ)*(x : ℂ)/(n : ℂ)) = phase ((s : ℂ)*(y : ℂ)/(n : ℂ)) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y x n).mp he.symm
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hq : (s : ℂ)*(x : ℂ)/(n : ℂ) =
      (s : ℂ)*(y : ℂ)/(n : ℂ) + ((s*j : ℤ) : ℂ) := by
    rw [show x = y + (n : ℤ)*j by linear_combination hj]
    push_cast
    field_simp <;> ring
  rw [hq, phase_add, phase_int, mul_one]

private lemma tc_cast_Q (a b c : ℤ) {x y : Pair} {n : ℕ}
    (h₁ : (x.1 : ZMod n) = (y.1 : ZMod n)) (h₂ : (x.2 : ZMod n) = (y.2 : ZMod n)) :
    (Q a b c x : ZMod n) = (Q a b c y : ZMod n) := by
  unfold Q
  push_cast
  rw [h₁, h₂]

private lemma tc_gauss (a b c s : ℤ) {m n : ℕ} [NeZero n]
    (hu : IsUnit (m : ZMod n)) (h l : Pair) :
    (∑ u : ZMod n × ZMod n,
      phase ((s : ℂ)*(Q a b c (shift h m (res u) - l) : ℂ)/(n : ℂ))) = gauss a b c s n := by
  let e : Equiv.Perm (ZMod n × ZMod n) :=
    (Equiv.prodCongr hu.unit.mulLeft hu.unit.mulLeft).trans
      (Equiv.addLeft ((h.1 : ZMod n) - l.1, (h.2 : ZMod n) - l.2))
  let f (u : ZMod n × ZMod n) := phase ((s : ℂ)*(Q a b c (res u) : ℂ)/(n : ℂ))
  change _ = ∑ u, f u
  rw [← Equiv.sum_comp e f]
  refine Finset.sum_congr rfl fun u _ => ?_
  change phase _ = phase ((s : ℂ)*(Q a b c (res (e u)) : ℂ)/(n : ℂ))
  apply tc_phase_mod
  apply tc_cast_Q
  · have he : (e u).1 = ((h.1 : ZMod n) - l.1) + (↑hu.unit : ZMod n)*u.1 := rfl
    simp only [Prod.fst_sub, shift, res, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, he, hu.unit_spec]
    ring
  · have he : (e u).2 = ((h.2 : ZMod n) - l.2) + (↑hu.unit : ZMod n)*u.2 := rfl
    simp only [Prod.snd_sub, shift, res, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, he, hu.unit_spec]
    ring

lemma complete_phase (a b c r s t : ℤ) {m n : ℕ} [NeZero n]
    (hm : 0 < m) (hd : 0 < delta a b c) (hdet : r * (n : ℤ) - s*t = 1)
    (ht : delta a b c * (m : ℤ)^2 ∣ t) (h v : Pair) :
    (∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ) +
      (dot v (shift h m (res u)) : ℂ) / ((m : ℂ)*n))) =
      phase ((t : ℂ) * (Q c (-b) a v : ℂ) / ((m : ℂ)^2 * (delta a b c : ℂ) * n) +
        (dot v (r*h.1,r*h.2) : ℂ) / (m : ℂ)) * gauss a b c s n := by
  obtain ⟨k, rfl⟩ := ht
  have hu := tc_unit r s (delta a b c) k hdet
  rw [← tc_gauss a b c s hu h (tc_corr a b c k m v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact tc_phase_clear hm hd k s _ _ _ _ _ _ (tc_identity a b c r s k hdet h v (res u))

private lemma th_im (n : ℕ) [NeZero n] (d : ℤ) (τ : ℍ) :
    0 < ((n : ℂ) * ((n : ℂ) * τ + (d : ℂ))).im := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simpa [Complex.mul_im] using mul_pos hn (mul_pos hn τ.im_pos)

private lemma th_denom (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma th_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.prop
  rwa [Matrix.det_fin_two] at h

set_option maxHeartbeats 700000 in
lemma theta_slash_pos {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) {n : ℕ} [NeZero n]
    (hn : γ 1 0 = (n : ℤ)) (τ : ℍ) :
    (thetaF a b c m h ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ((-Complex.I) / ((m : ℂ)^2 * n * Real.sqrt (delta a b c))) *
        ∑ u : ZMod n × ZMod n, phase ((γ 0 0 : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
          dual a b c (m*n) (shift h m (res u)) ((n : ℂ) * ((n : ℂ)*τ + (γ 1 1 : ℂ))) := by
  have hnp := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  have hd0 : (n : ℂ) * τ + (γ 1 1 : ℂ) ≠ 0 := by
    have h := denom_ne_zero (γ : GL (Fin 2) ℝ) τ
    rwa [th_denom, hn, Int.cast_natCast] at h
  have he : ((γ • τ : ℍ) : ℂ) = (γ 0 0 : ℂ) / (n : ℂ) +
      (-1 / ((n : ℂ) * ((n : ℂ) * τ + (γ 1 1 : ℂ)))) := by
    have hdet := th_det γ
    rw [hn] at hdet
    have hdet' : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (n : ℂ) = 1 := by
      exact_mod_cast hdet
    rw [coe_specialLinearGroup_apply, hn]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Int.cast_natCast,
      Complex.ofReal_natCast]
    apply (div_eq_iff hd0).mpr
    rw [add_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hd0]
    field_simp [hn0]
    linear_combination -hdet'
  have hw := th_im n (γ 1 1) τ
  change (thetaF a b c m h ∣[(1 : ℤ)] γ) τ = _
  rw [ModularForm.SL_slash_apply, th_denom, hn, Int.cast_natCast, zpow_neg_one, thetaF,
    he, theta_split ha hd hm h (γ 0 0) (reciprocal_im hw), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [theta_reciprocal ha hd (Nat.mul_pos hm hnp) _ hw, Nat.cast_mul]
  have hs : (Real.sqrt (delta a b c) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show 0 < (delta a b c : ℝ) by exact_mod_cast hd)).ne'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hd0, hs, hm0, hn0] <;> ring

-- Diagonalise the finite sum after applying the inversion formula at γS.
set_option maxHeartbeats 700000 in
private lemma tf_point {a b c r s t : ℤ} {m n : ℕ} [NeZero n]
    (hm : 0 < m) (hd : 0 < delta a b c) (hdet : r*(n : ℤ) - s*t = 1)
    (ht : delta a b c * (m : ℤ)^2 ∣ t) (h v : Pair) (τ : ℍ) :
    (∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
       dualTerm a b c (m*n) (shift h m (res u)) ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ))) v) =
      gauss a b c s n * dualTerm a b c m (r*h.1, r*h.2) τ v := by
  let x := (Q c (-b) a v : ℂ)
  let y := (m : ℂ)^2 * (delta a b c : ℂ)
  let A := (τ : ℂ) * x / y - (t : ℂ) * x / (y*n)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd0 : (delta a b c : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    _ = phase A * ∑ u : ZMod n × ZMod n,
        phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ) +
          (dot v (shift h m (res u)) : ℂ) / ((m : ℂ)*n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dualTerm, ← phase_add, ← phase_add]
      apply congrArg phase
      unfold A x y
      push_cast
      field_simp [hn0, hm0, hd0] <;> ring
    _ = _ := by
      rw [complete_phase a b c r s t hm hd hdet ht, ← mul_assoc, ← phase_add, mul_comm,
          dualTerm]
      congr 2
      dsimp only [A, x, y]
      ring

private lemma tf_sum {a b c r s t : ℤ} {m n : ℕ} [NeZero n]
    (ha : 0 < a) (hm : 0 < m) (hd : 0 < delta a b c) (hdet : r*(n : ℤ) - s*t = 1)
    (ht : delta a b c * (m : ℤ)^2 ∣ t) (h : Pair) (τ : ℍ) :
    (∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
       dual a b c (m*n) (shift h m (res u)) ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ)))) =
      gauss a b c s n * dual a b c m (r*h.1, r*h.2) τ := by
  let f (u : ZMod n × ZMod n) (v : Pair) :=
    phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
      dualTerm a b c (m*n) (shift h m (res u)) ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ))) v
  have hs (u : ZMod n × ZMod n) : Summable (f u) :=
    (dual_summable ha hd (Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne n)))
      (shift h m (res u)) (th_im n (-t) τ)).mul_left _
  simp only [dual, ← tsum_mul_left]
  change (∑ u, ∑' v, f u v) = _
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hs i)]
  exact tsum_congr fun v => tf_point hm hd hdet ht h v τ

private lemma tl_S {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) (τ : ℍ) :
    (thetaF a b c m h ∣[(1 : ℤ)] ModularGroup.S) τ =
      (-Complex.I / ((m : ℂ)^2 * Real.sqrt (delta a b c))) * dual a b c m h τ := by
  rw [SlashInvariantForm.slash_S_apply, zpow_neg_one]
  change theta a b c m h (-(τ : ℂ))⁻¹ * (τ : ℂ)⁻¹ = _
  rw [show (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) by rw [inv_neg, neg_div, one_div],
    theta_reciprocal ha hd hm _ τ.coe_im_pos]
  have h0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (-Complex.I * ((m : ℂ)^2 * Real.sqrt (delta a b c))⁻¹ * dual a b c m h τ) *
        ((τ : ℂ) * (τ : ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h0, mul_one]

private lemma tl_odd (γ : SL(2, ℤ)) (ht : (2 : ℤ) ∣ γ 1 0) : Odd (γ 1 1).natAbs := by
  by_contra h
  have he : (2 : ℤ) ∣ γ 1 1 := by
    have h' := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
    omega
  have bad : (2 : ℤ) ∣ 1 := by
    rw [← th_det γ]
    exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right ht _)
  norm_num at bad

private lemma tl_pos {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) {n : ℕ} [NeZero n]
    (hn : γ 1 1 = (n : ℤ)) (ho : Odd n) (ht : delta a b c * (m : ℤ)^2 ∣ γ 1 0) :
    (thetaF a b c m h ∣[(1 : ℤ)] γ) =
      (jacobiSym (-delta a b c) n : ℂ) •
        thetaF a b c m (γ 0 0*h.1, γ 0 0*h.2) := by
  have hdet := th_det γ
  rw [hn] at hdet
  have hs : IsCoprime (γ 0 1) (n : ℤ) :=
    ⟨-(γ 1 0), γ 0 0, by linear_combination hdet⟩
  have hc : IsCoprime (delta a b c) (n : ℤ) := by
    obtain ⟨j, hj⟩ := ht
    rw [hj] at hdet
    exact ⟨-(γ 0 1) * (m : ℤ)^2 * j, γ 0 0, by linear_combination hdet⟩
  let S := ModularGroup.S
  have e₁ : (γ * S) 1 0 = (n : ℤ) := by
    simp [S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hn]
  have e₂ : (γ * S) 1 1 = -(γ 1 0) := by
    simp [S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e₃ : (γ * S) 0 0 = γ 0 1 := by
    simp [S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  suffices hv : ((thetaF a b c m h ∣[(1 : ℤ)] γ) ∣[(1 : ℤ)] S) =
      (((jacobiSym (-delta a b c) n : ℂ) • thetaF a b c m (γ 0 0*h.1,γ 0 0*h.2)) ∣[(1 : ℤ)] S) by
    have he := congrArg (fun f : ℍ → ℂ => (f ∣[(1 : ℤ)] S⁻¹)) hv
    simpa only [← SlashAction.slash_mul, mul_inv_cancel, mul_inv_cancel_right, SlashAction.slash_one] using he
  rw [← SlashAction.slash_mul, ModularForm.SL_smul_slash]
  funext τ
  change (thetaF a b c m h ∣[(1 : ℤ)] mapGL ℝ (γ * S)) τ =
    (jacobiSym (-delta a b c) n : ℂ) *
      (thetaF a b c m (γ 0 0*h.1, γ 0 0*h.2) ∣[(1 : ℤ)] ModularGroup.S) τ
  rw [theta_slash_pos ha hd hm h _ e₁, e₂, e₃, tf_sum ha hm hd hdet ht h τ,
      gauss_odd a b c _ n ho hs hc, tl_S ha hd hm]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [div_eq_mul_inv, mul_inv]
  generalize dual a b c m (γ 0 0*h.1, γ 0 0*h.2) τ = z
  field_simp [hn0] <;> ring

private lemma tl_neg (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(1 : ℤ)] (-γ)) τ = - (f ∣[(1 : ℤ)] γ) τ := by
  have he : (-γ) • τ = γ • τ := by
    rw [show -γ = (-1 : SL(2, ℤ))*γ by simp, mul_smul]
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    simp
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, he, th_denom, th_denom,
    zpow_neg_one, zpow_neg_one]
  change f (γ • τ) * (((-(γ 1 0) : ℤ) : ℂ)*τ + ((-(γ 1 1) : ℤ) : ℂ))⁻¹ = _
  rw [Int.cast_neg, Int.cast_neg, neg_mul, ← neg_add, inv_neg, mul_neg]

lemma theta_law {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) (γ : SL(2, ℤ))
    (hg : γ ∈ Gamma0 (4 * (-delta a b c).natAbs * m^2)) (τ : ℍ) :
    (thetaF a b c m (res h) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ((if 0 < γ 1 1 then (1 : ℂ) else -1) * (jacobiSym (-delta a b c) (γ 1 1).natAbs : ℂ)) *
        thetaF a b c m (res ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2)) τ := by
  haveI : NeZero m := ⟨hm.ne'⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_neg,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_of_nonneg hd.le] at hg
  obtain ⟨k, hk⟩ := hg
  have ht : delta a b c * (m : ℤ)^2 ∣ γ 1 0 := ⟨4*k, by rw [hk]; ring⟩
  have ho := tl_odd γ ⟨2 * delta a b c * (m : ℤ)^2 * k, by rw [hk]; ring⟩
  haveI : NeZero (γ 1 1).natAbs := ⟨by obtain ⟨k, hk⟩ := ho; omega⟩
  let v : Pair := (γ 0 0*(res h).1, γ 0 0*(res h).2)
  have hc : thetaF a b c m (res ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2)) τ =
      thetaF a b c m v τ := by
    unfold thetaF
    apply theta_congr <;>
      simp only [v, res, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hc]
  change (thetaF a b c m (res h) ∣[(1 : ℤ)] γ) τ = _
  by_cases hp : 0 < γ 1 1
  · rw [if_pos hp, one_mul, tl_pos ha hd hm _ γ (Int.natAbs_of_nonneg hp.le).symm ho ht]
    rfl
  · have hn : (-γ) 1 1 = ((γ 1 1).natAbs : ℤ) := by
      change -(γ 1 1) = _
      rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_gt hp)]
    have hn' : delta a b c * (m : ℤ)^2 ∣ (-γ) 1 0 := dvd_neg.mpr ht
    have hv : ((-γ) 0 0*(res h).1, (-γ) 0 0*(res h).2) = -v := by
      change (-(γ 0 0)*(res h).1, -(γ 0 0)*(res h).2) = _
      simp [v, neg_mul]
    rw [if_neg hp, ← neg_neg ((thetaF a b c m (res h) ∣[(1 : ℤ)] γ) τ),
      ← tl_neg, tl_pos ha hd hm _ (-γ) hn ho hn', hv, Pi.smul_apply, smul_eq_mul,
      thetaF, theta_neg, thetaF]
    ring


private lemma th_char_minus {a b : ℕ} (ha : 0 < a) (h : 4*a ∣ b+1) :
    jacobiSym (a : ℤ) b = 1 := by
  have h4 : 4 ∣ b+1 := (dvd_mul_right 4 a).trans h
  have hb : Odd b := Nat.odd_iff.mpr (by omega)
  have hb4 : b % 4 = 3 := by omega
  obtain ⟨e, j, hj, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hjd : j ∣ b+1 :=
    (dvd_mul_left j (2^e)).trans ((dvd_mul_left (2^e*j) 4).trans h)
  have hm : (-1 : ℤ) ≡ (b : ℤ) [ZMOD (j : ℤ)] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    simpa only [Nat.cast_add, Nat.cast_one] using Int.natCast_dvd_natCast.mpr hjd
  have hswap : jacobiSym (b : ℤ) j = qrSign b j := by
    rw [qrSign, ZMod.χ₄_nat_three_mod_four hb4]
    exact jacobiSym.mod_left' hm.symm
  have hodd : jacobiSym (j : ℤ) b = 1 := by
    rw [jacobiSym.quadratic_reciprocity' hj hb, hswap, ← sq, qrSign.sq_eq_one hb hj]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two, jacobiSym.mul_left, jacobiSym.pow_left,
    hodd, mul_one]
  cases e with
  | zero => rw [pow_zero]
  | succ e =>
    have h8 : 8 ∣ b+1 := by
      refine dvd_trans ?_ h
      refine ⟨2^e*j, ?_⟩
      rw [pow_succ]
      ring
    have hb8 : b % 8 = 7 := by omega
    rw [jacobiSym.at_two hb, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hb8, Nat.odd_iff.mp hb]

lemma theta_character {D d : ℤ} (hD : D < 0)
    (hd : ((4 * D.natAbs : ℕ) : ℤ) ∣ (d - 1 : ℤ)) :
    (if 0 < d then (1 : ℂ) else -1) * (jacobiSym D d.natAbs : ℂ) = 1 := by
  have hN : 0 < D.natAbs := Int.natAbs_pos.mpr hD.ne
  have h4 : (4 : ℤ) ∣ d - 1 := by
    refine dvd_trans ?_ hd
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact dvd_mul_right _ _
  by_cases hp : 0 < d
  · have hpos : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hp.le
    have ho : Odd d.natAbs := Nat.odd_iff.mpr (by omega)
    have hm : 1 ≡ d.natAbs [MOD 4 * D.natAbs] := by
      rw [Nat.modEq_iff_dvd, Nat.cast_one, hpos]
      exact hd
    have hr : d.natAbs % (4 * D.natAbs) = 1 % (4 * D.natAbs) := hm.symm
    rw [if_pos hp, jacobiSym.mod_right D ho, hr,
      Nat.mod_eq_of_lt (by omega : 1 < 4 * D.natAbs), jacobiSym.one_right,
      Int.cast_one, one_mul]
  · have hneg : (d.natAbs : ℤ) = -d := by
      rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_gt hp)]
    have hm : 4 * D.natAbs ∣ d.natAbs + 1 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_add, Nat.cast_one, hneg,
        show -d + 1 = -(d - 1) by ring, dvd_neg]
      exact hd
    have hb4 : d.natAbs % 4 = 3 := by omega
    have ho : Odd d.natAbs := Nat.odd_iff.mpr (by omega)
    have hD' : D = -(D.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
    have hJ : jacobiSym D d.natAbs = -1 := by
      rw [hD', jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four hb4,
        th_char_minus hN hm, mul_one]
    rw [if_neg hp, hJ]
    norm_num

private lemma tc_sum {ι : Type} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i, IsBoundedAtImInfty (f i)) :
    IsBoundedAtImInfty (fun τ : ℍ => ∑ i ∈ s, f i τ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_form_isBoundedAtImInfty (α := ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma tc_pos {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) (hg : 0 < γ 1 0) :
    IsBoundedAtImInfty (thetaF a b c m h ∣[(1 : ℤ)] mapGL ℝ γ) := by
  let n := (γ 1 0).toNat
  have hn : 0 < n := by unfold n; omega
  letI : NeZero n := ⟨hn.ne'⟩
  have he : γ 1 0 = (n : ℤ) := (Int.toNat_of_nonneg hg.le).symm
  rw [funext (theta_slash_pos ha hd hm h γ he)]
  let F (u : ZMod n × ZMod n) (τ : ℍ) :=
    phase ((γ 0 0 : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
      dual a b c (m*n) (shift h m (res u)) ((n : ℂ) * ((n : ℂ)*τ + (γ 1 1 : ℂ)))
  have hF (u : ZMod n × ZMod n) : IsBoundedAtImInfty (F u) := by
    exact (dual_bound ha hd (Nat.mul_pos hm hn) (shift h m (res u)) hn (γ 1 1)).const_mul_left
      (phase ((γ 0 0 : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)))
  exact (tc_sum Finset.univ F hF).const_mul_left
    ((-Complex.I) / ((m : ℂ)^2 * n * Real.sqrt (delta a b c)))

lemma theta_cusps {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) (K : ℕ) [NeZero K] {x : OnePoint ℝ}
    (hx : IsCusp x ((Gamma1 K).map (mapGL ℝ))) :
    x.IsBoundedAt (thetaF a b c m h) 1 := by
  have hxSL : IsCusp x 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hx
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hxSL]
  intro γ _
  change IsBoundedAtImInfty (thetaF a b c m h ∣[(1 : ℤ)] mapGL ℝ γ)
  rcases lt_trichotomy (γ 1 0) 0 with hg | hg | hg
  · have hp : 0 < (-γ) 1 0 := by
      change 0 < -(γ 1 0)
      exact neg_pos.mpr hg
    have h₀ : (mapGL ℝ (-1 : SL(2, ℤ))) 1 0 = 0 := by
      change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
      simp
    have hb := UpperHalfPlane.IsBoundedAtImInfty.slash 1 h₀ (tc_pos ha hd hm h (-γ) hp)
    rw [← SlashAction.slash_mul, ← map_mul, neg_mul_neg, mul_one] at hb
    exact hb
  · have h₀ : (mapGL ℝ γ) 1 0 = 0 := by
      change ((γ 1 0 : ℤ) : ℝ) = 0
      rw [hg, Int.cast_zero]
    exact UpperHalfPlane.IsBoundedAtImInfty.slash 1 h₀ (theta_bound ha hd hm h)
  · exact tc_pos ha hd hm h γ hg

private lemma te_mod {x : ℤ} {m K : ℕ} (hx : (x : ZMod K) = 1)
    (hd : m ∣ K) : (m : ℤ) ∣ x - 1 := by
  apply (Int.natCast_dvd_natCast.mpr hd).trans
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hx, sub_self]

def theta_modular {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) :
    ModularForm ((Gamma1 (4 * (-delta a b c).natAbs * m^2)).map (mapGL ℝ)) 1 := by
  let K := 4 * (-delta a b c).natAbs * m^2
  have hD : -delta a b c < 0 := neg_lt_zero.mpr hd
  have hN : 0 < (-delta a b c).natAbs := Int.natAbs_pos.mpr hD.ne
  haveI : NeZero K := ⟨(show 0 < K by unfold K; positivity).ne'⟩
  exact {
    toFun := thetaF a b c m (res h)
    slash_action_eq' := by
      rintro g ⟨γ,hg,rfl⟩
      obtain ⟨hu, hv, hw⟩ := (Gamma1_mem K γ).mp hg
      have hc := theta_character hD (te_mod hv (dvd_mul_right _ (m^2)))
      have hmK : m ∣ K := dvd_mul_of_dvd_right (dvd_pow_self m (by decide : 2 ≠ 0)) _
      have hr : (γ 0 0 : ZMod m) = 1 := by
        have hv' := te_mod hu hmK
        rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero] at hv'
      funext τ
      have H := theta_law ha hd hm h γ (Gamma0_mem.mpr hw) τ
      rw [hc, hr, one_mul, one_mul, one_mul, Prod.mk.eta] at H
      exact H
    holo' := theta_holo ha hd hm (res h)
    bdd_at_cusps' := fun h' => theta_cusps ha hd hm (res h) K h' }

lemma theta_coeff {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (theta_modular ha hd hm h)).coeff n =
      (Nat.card {v : ℤ × ℤ // (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
        Q a b c v = (n : ℤ)} : ℂ) := by
  let K := 4 * (-delta a b c).natAbs * m^2
  have hN : 0 < (-delta a b c).natAbs := Int.natAbs_pos.mpr (neg_ne_zero.mpr hd.ne')
  haveI : NeZero K := ⟨(show 0 < K by unfold K; positivity).ne'⟩
  have hp : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    have h₁ := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h₁
  exact (ModularFormClass.qExpansion_coeff_unique (f := theta_modular ha hd hm h)
    zero_lt_one hp (theta_expansion ha hd hm h) n).symm

end BinaryTheta

open BinaryTheta

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro a b c ha hb m hm
  have hd : 0 < delta a b c := by unfold delta; linarith
  have he : b^2 - 4*a*c = -delta a b c := by unfold delta; ring
  dsimp only
  rw [he]
  exact ⟨theta_modular ha hd hm,
    fun h γ hg τ => theta_law ha hd hm h γ hg τ, theta_coeff ha hd hm⟩

end
