import OMAStatements.S_mo_126184

open OMA.S_mo_126184 Filter Topology
open scoped BigOperators

namespace AlternatingZetaProof

private lemma sign_sq (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma sign_abs (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma z_ne_zero (β γ σ : ℝ) (hγ : 0 < γ) (hσ : σ = 1 ∨ σ = -1) :
    ((β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, Complex.zero_im] at him
  rcases hσ with rfl | rfl <;> linarith

private lemma norm_z (β γ σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ‖(β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I‖ = Real.sqrt (β ^ 2 + γ ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : ((β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I).re = β := by simp
  have him : ((β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I).im = σ * γ := by simp
  rw [hre, him]
  congr 1
  have hsq := sign_sq σ hσ
  nlinarith

private lemma arg_z (β γ σ : ℝ) (hγ : 0 < γ) (hσ : σ = 1 ∨ σ = -1) :
    Complex.arg ((β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I) =
      σ * (Real.pi / 2 - Real.arctan (β / γ)) := by
  set z : ℂ := (β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I
  set r : ℝ := Real.sqrt (β ^ 2 + γ ^ 2)
  set α : ℝ := Real.arctan (β / γ)
  set θ : ℝ := σ * (Real.pi / 2 - α)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hα_lo : -(Real.pi / 2) < α := Real.neg_pi_div_two_lt_arctan (β / γ)
  have hα_hi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two (β / γ)
  have hθ_range : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rcases hσ with rfl | rfl
    · constructor <;> dsimp only [θ] <;> linarith
    · constructor <;> dsimp only [θ] <;> linarith
  have hsqrt : Real.sqrt (1 + (β / γ) ^ 2) = r / γ := by
    have h1 : 1 + (β / γ) ^ 2 = (β ^ 2 + γ ^ 2) / γ ^ 2 := by
      field_simp [hγ.ne']
      ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hγ.le]
  have hcos : Real.cos θ = β / r := by
    have h1 : Real.cos θ = Real.cos (Real.pi / 2 - α) := by
      rcases hσ with rfl | rfl
      · simp [θ]
      · rw [show θ = -(Real.pi / 2 - α) by dsimp only [θ]; ring, Real.cos_neg]
    rw [h1, Real.cos_pi_div_two_sub, Real.sin_arctan, hsqrt]
    field_simp [hγ.ne', hr_pos.ne']
  have hsin : Real.sin θ = σ * γ / r := by
    have h1 : Real.sin θ = σ * Real.sin (Real.pi / 2 - α) := by
      rcases hσ with rfl | rfl
      · simp [θ]
      · rw [show θ = -(Real.pi / 2 - α) by dsimp only [θ]; ring, Real.sin_neg]; ring
    rw [h1, Real.sin_pi_div_two_sub, Real.cos_arctan, hsqrt]
    field_simp [hγ.ne', hr_pos.ne']
  have hz_eq : z = (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, hcos]
      field_simp [hr_pos.ne']
    · simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero, hsin]
      field_simp [hr_pos.ne']
  rw [hz_eq]
  exact Complex.arg_mul_cos_add_sin_mul_I hr_pos hθ_range

private lemma cpow_neg_real_parts (β γ σ s : ℝ) (hγ : 0 < γ) (hσ : σ = 1 ∨ σ = -1) :
    ((β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I) ^ (-s : ℂ) =
      (((Real.sqrt (β ^ 2 + γ ^ 2)) ^ (-s) : ℝ) : ℂ) *
        ((Real.cos (s * (Real.pi / 2 - Real.arctan (β / γ))) : ℂ) -
          ((σ * Real.sin (s * (Real.pi / 2 - Real.arctan (β / γ))) : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := (β : ℂ) + ((σ * γ : ℝ) : ℂ) * Complex.I
  set r : ℝ := Real.sqrt (β ^ 2 + γ ^ 2)
  set φ : ℝ := Real.pi / 2 - Real.arctan (β / γ)
  have hz : z ≠ 0 := z_ne_zero β γ σ hγ hσ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log, norm_z β γ σ hσ, arg_z β γ σ hγ hσ]
  have harg : (Real.log r + (σ * φ : ℝ) * Complex.I) * (-s : ℂ) =
      ((-s * Real.log r : ℝ) : ℂ) + (((-s * (σ * φ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add]
  have hrad : Complex.exp ((-s * Real.log r : ℝ) : ℂ) = ((r ^ (-s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hr_pos]
    congr 1
    ring
  have hrot : Complex.exp (((-s * (σ * φ) : ℝ) : ℂ) * Complex.I) =
      (Real.cos (s * φ) : ℂ) - ((σ * Real.sin (s * φ) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    have hc : Real.cos (-s * (σ * φ)) = Real.cos (s * φ) := by
      rcases hσ with rfl | rfl
      · simp [Real.cos_neg]
      · have : -s * (-1 * φ) = s * φ := by ring
        rw [this]
    have hs : Real.sin (-s * (σ * φ)) = -(σ * Real.sin (s * φ)) := by
      rcases hσ with rfl | rfl
      · have : -s * (1 * φ) = -(s * φ) := by ring
        rw [this, Real.sin_neg]; ring
      · have : -s * (-1 * φ) = s * φ := by ring
        rw [this]; ring
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    push_cast
    ring
  rw [hrad, hrot]

private lemma pairing_identity (β γ : ℕ → ℝ) (s : ℝ) (n : ℕ) (hγ : 0 < γ n) :
    (mu β γ n) ^ (-s : ℂ) + (starRingEnd ℂ (mu β γ n)) ^ (-s : ℂ) =
      (rho β γ n) ^ (-s : ℂ) + (starRingEnd ℂ (rho β γ n)) ^ (-s : ℂ) ∧
    ((mu β γ n) ^ (-s : ℂ)).re = ((rho β γ n) ^ (-s : ℂ)).re := by
  have hσ : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
    rcases Nat.even_or_odd n with h | h
    · left; exact h.neg_one_pow
    · right; exact h.neg_one_pow
  have hnegσ : -((-1 : ℝ) ^ n) = 1 ∨ -((-1 : ℝ) ^ n) = -1 := by
    rcases hσ with h | h <;> simp [h]
  have hmu_eq : mu β γ n = (β n : ℂ) + ((((-1 : ℝ) ^ n) * γ n : ℝ) : ℂ) * Complex.I := rfl
  have hmu_conj : starRingEnd ℂ (mu β γ n) =
      (β n : ℂ) + (((-((-1 : ℝ) ^ n)) * γ n : ℝ) : ℂ) * Complex.I := by
    simp [mu, Complex.conj_I]
  have hrho_eq : rho β γ n = (β n : ℂ) + (((1 : ℝ) * γ n : ℝ) : ℂ) * Complex.I := by
    simp [rho]
  have hrho_conj : starRingEnd ℂ (rho β γ n) =
      (β n : ℂ) + ((((-1 : ℝ)) * γ n : ℝ) : ℂ) * Complex.I := by
    simp [rho, Complex.conj_I]
  rw [hmu_conj, hrho_conj, hmu_eq, hrho_eq]
  rw [cpow_neg_real_parts (β n) (γ n) ((-1 : ℝ) ^ n) s hγ hσ,
    cpow_neg_real_parts (β n) (γ n) (-((-1 : ℝ) ^ n)) s hγ hnegσ,
    cpow_neg_real_parts (β n) (γ n) 1 s hγ (Or.inl rfl),
    cpow_neg_real_parts (β n) (γ n) (-1) s hγ (Or.inr rfl)]
  constructor
  · push_cast; ring
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]

private lemma abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hderiv : ∀ t : ℝ, HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan
  have hbound : ∀ t : ℝ, ‖(1 : ℝ) / (1 + t ^ 2)‖ ≤ 1 := by
    intro t
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbound t) convex_univ
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa [Real.arctan_zero, Real.norm_eq_abs] using hlip

private lemma rpow_neg_sub_bound (γ r s : ℝ) (hγ : 0 < γ) (hγr : γ ≤ r) (hs : 0 < s) :
    |r ^ (-s) - γ ^ (-s)| ≤ s * (r - γ) * γ ^ (-(s + 1)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hγ hγr
  have hderiv : ∀ x ∈ Set.Icc γ r,
      HasDerivWithinAt (fun t : ℝ => t ^ (-s)) ((-s) * x ^ (-s - 1)) (Set.Icc γ r) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hγ hx.1).ne')).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc γ r, ‖(-s) * x ^ (-s - 1)‖ ≤ s * γ ^ (-(s + 1)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hγ hx.1
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hs,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]
    have hmono : x ^ (-(s + 1)) ≤ γ ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos hγ hx.1 (by linarith)
    exact mul_le_mul_of_nonneg_left hmono hs.le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc γ r)
    ⟨le_rfl, hγr⟩ ⟨hγr, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hγr)] at hmv
  linarith

private lemma asymptotic_bound (β γ : ℕ → ℝ) (s : ℝ) (n : ℕ) (hγ : 0 < γ n) (hs : 0 < s) :
    ‖(mu β γ n) ^ (-s : ℂ) - mainTerm γ s n‖ ≤ 3 * s * |β n| * (γ n) ^ (-(s + 1)) := by
  have hσ : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
    rcases Nat.even_or_odd n with h | h
    · left; exact h.neg_one_pow
    · right; exact h.neg_one_pow
  set σ : ℝ := (-1 : ℝ) ^ n
  set r : ℝ := Real.sqrt (β n ^ 2 + γ n ^ 2)
  set α : ℝ := Real.arctan (β n / γ n)
  set φ : ℝ := Real.pi / 2 - α
  have hγr : γ n ≤ r := by
    calc
      γ n = Real.sqrt (γ n ^ 2) := (Real.sqrt_sq hγ.le).symm
      _ ≤ Real.sqrt (β n ^ 2 + γ n ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (β n)])
  have hr_le : r ≤ γ n + |β n| := by
    have hsq : β n ^ 2 + γ n ^ 2 ≤ (γ n + |β n|) ^ 2 := by
      have h0 : 0 ≤ 2 * γ n * |β n| := by positivity
      have hab : |β n| ^ 2 = β n ^ 2 := sq_abs (β n)
      nlinarith
    calc
      r = Real.sqrt (β n ^ 2 + γ n ^ 2) := rfl
      _ ≤ Real.sqrt ((γ n + |β n|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = γ n + |β n| := Real.sqrt_sq (by positivity)
  have hmu_eq : mu β γ n = (β n : ℂ) + ((σ * γ n : ℝ) : ℂ) * Complex.I := rfl
  rw [hmu_eq, cpow_neg_real_parts (β n) (γ n) σ s hγ hσ]
  unfold mainTerm
  set u₁ : ℂ := (Real.cos (s * φ) : ℂ) - ((σ * Real.sin (s * φ) : ℝ) : ℂ) * Complex.I
  set u₀ : ℂ := (Real.cos (Real.pi * s / 2) : ℂ) - ((σ * Real.sin (Real.pi * s / 2) : ℝ) : ℂ) * Complex.I
  have hsplit : ((r ^ (-s) : ℝ) : ℂ) * u₁ - (((γ n) ^ (-s) : ℝ) : ℂ) * u₀ =
      (((r ^ (-s) - (γ n) ^ (-s) : ℝ) : ℂ) * u₁) + (((γ n) ^ (-s) : ℝ) : ℂ) * (u₁ - u₀) := by
    push_cast
    ring
  rw [hsplit]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : u₁.re = Real.cos (s * φ) := by
      simp only [u₁, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    have him : u₁.im = -(σ * Real.sin (s * φ)) := by
      simp only [u₁, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]
    rw [hre, him]
    have hsq := sign_sq σ hσ
    have hcs := Real.cos_sq_add_sin_sq (s * φ)
    have h1 : Real.cos (s * φ) * Real.cos (s * φ) +
        -(σ * Real.sin (s * φ)) * -(σ * Real.sin (s * φ)) = 1 := by
      nlinarith
    rw [h1, Real.sqrt_one]
  have hrad_diff : ‖(((r ^ (-s) - (γ n) ^ (-s) : ℝ) : ℂ) * u₁)‖ ≤
      s * |β n| * (γ n) ^ (-(s + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu₁_norm, mul_one]
    have hb := rpow_neg_sub_bound (γ n) r s hγ hγr hs
    have hrg : r - γ n ≤ |β n| := by linarith
    have hpow_nn : 0 ≤ (γ n) ^ (-(s + 1)) := Real.rpow_nonneg hγ.le _
    calc
      |r ^ (-s) - (γ n) ^ (-s)| ≤ s * (r - γ n) * (γ n) ^ (-(s + 1)) := hb
      _ ≤ s * |β n| * (γ n) ^ (-(s + 1)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrg hs.le) hpow_nn
  have hang_diff : ‖u₁ - u₀‖ ≤ 2 * s * |β n| / γ n := by
    have hre : (u₁ - u₀).re = Real.cos (s * φ) - Real.cos (Real.pi * s / 2) := by
      simp only [u₁, u₀, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    have him : (u₁ - u₀).im = -σ * (Real.sin (s * φ) - Real.sin (Real.pi * s / 2)) := by
      simp only [u₁, u₀, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]
      ring
    have harg_diff : s * φ - Real.pi * s / 2 = -(s * α) := by
      dsimp only [φ]; ring
    have hcos_le : |Real.cos (s * φ) - Real.cos (Real.pi * s / 2)| ≤ s * |α| := by
      have h := Real.abs_cos_sub_cos_le (s * φ) (Real.pi * s / 2)
      rw [harg_diff, abs_neg, abs_mul, abs_of_pos hs] at h
      exact h
    have hsin_le : |Real.sin (s * φ) - Real.sin (Real.pi * s / 2)| ≤ s * |α| := by
      have h := Real.abs_sin_sub_sin_le (s * φ) (Real.pi * s / 2)
      rw [harg_diff, abs_neg, abs_mul, abs_of_pos hs] at h
      exact h
    have hα_le : |α| ≤ |β n| / γ n := by
      calc
        |α| ≤ |β n / γ n| := abs_arctan_le_abs (β n / γ n)
        _ = |β n| / γ n := by rw [abs_div, abs_of_pos hγ]
    have hnorm_le : ‖u₁ - u₀‖ ≤ |(u₁ - u₀).re| + |(u₁ - u₀).im| := by
      exact Complex.norm_le_abs_re_add_abs_im (u₁ - u₀)
    have him_abs : |(u₁ - u₀).im| = |Real.sin (s * φ) - Real.sin (Real.pi * s / 2)| := by
      rw [him, abs_mul, abs_neg, sign_abs σ hσ, one_mul]
    rw [hre, him_abs] at hnorm_le
    calc
      ‖u₁ - u₀‖ ≤ s * |α| + s * |α| := by linarith
      _ = 2 * s * |α| := by ring
      _ ≤ 2 * s * (|β n| / γ n) := by nlinarith
      _ = 2 * s * |β n| / γ n := by ring
  have hterm2 : ‖(((γ n) ^ (-s) : ℝ) : ℂ) * (u₁ - u₀)‖ ≤
      2 * s * |β n| * (γ n) ^ (-(s + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hγ.le _)]
    have hpow : (γ n) ^ (-s) / γ n = (γ n) ^ (-(s + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (γ n), ← Real.rpow_add hγ]
      congr 1; ring
    calc
      (γ n) ^ (-s) * ‖u₁ - u₀‖
          ≤ (γ n) ^ (-s) * (2 * s * |β n| / γ n) :=
            mul_le_mul_of_nonneg_left hang_diff (Real.rpow_nonneg hγ.le _)
      _ = 2 * s * |β n| * ((γ n) ^ (-s) / γ n) := by ring
      _ = 2 * s * |β n| * (γ n) ^ (-(s + 1)) := by rw [hpow]
  calc
    ‖(((r ^ (-s) - (γ n) ^ (-s) : ℝ) : ℂ) * u₁) + (((γ n) ^ (-s) : ℝ) : ℂ) * (u₁ - u₀)‖
        ≤ ‖(((r ^ (-s) - (γ n) ^ (-s) : ℝ) : ℂ) * u₁)‖ +
          ‖(((γ n) ^ (-s) : ℝ) : ℂ) * (u₁ - u₀)‖ := norm_add_le _ _
    _ ≤ s * |β n| * (γ n) ^ (-(s + 1)) + 2 * s * |β n| * (γ n) ^ (-(s + 1)) :=
        add_le_add hrad_diff hterm2
    _ = 3 * s * |β n| * (γ n) ^ (-(s + 1)) := by ring

private lemma summable_gamma_rpow_of_gt_one {γ : ℕ → ℝ} (hG : HasRvMGrowth γ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (γ n) ^ (-s)) := by
  rcases hG with ⟨hpos, _, c₁, _, hc₁, _, hbd⟩
  set δ : ℝ := (s - 1) / (2 * s)
  have hδ : 0 < δ := by positivity
  set p : ℝ := (s + 1) / 2
  have hp : 1 < p := by dsimp only [p]; linarith
  have hbase : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-p)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hp)
    exact h1.comp_injective (fun a b hab => by omega)
  set C : ℝ := (c₁ * δ) ^ (-s)
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (hpos n).le _) ?_ (hbase.mul_left C)
  intro n
  have hn2 : (1 : ℝ) < (n + 2 : ℝ) := by norm_cast; omega
  have hlog_pos : 0 < Real.log (n + 2) := Real.log_pos hn2
  have hlog_le : Real.log (n + 2) ≤ (n + 2 : ℝ) ^ δ / δ :=
    Real.log_le_rpow_div (by positivity) hδ
  have hfrac_ge : (c₁ * δ) * (n + 2 : ℝ) ^ (1 - δ) ≤ γ n := by
    have h1 : δ * (n + 2 : ℝ) ^ (1 - δ) ≤ (n + 2 : ℝ) / Real.log (n + 2) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul : δ * (n + 2 : ℝ) ^ (1 - δ) * Real.log (n + 2) ≤
          δ * (n + 2 : ℝ) ^ (1 - δ) * ((n + 2 : ℝ) ^ δ / δ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : δ * (n + 2 : ℝ) ^ (1 - δ) * ((n + 2 : ℝ) ^ δ / δ) = (n + 2 : ℝ) := by
        have : (n + 2 : ℝ) ^ (1 - δ) * (n + 2 : ℝ) ^ δ = (n + 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
        field_simp [hδ.ne']
        linarith
      linarith
    have h2 := (hbd n).1
    nlinarith
  have hpow_le : (γ n) ^ (-s) ≤ ((c₁ * δ) * (n + 2 : ℝ) ^ (1 - δ)) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hfrac_ge (by linarith)
  have hrhs : ((c₁ * δ) * (n + 2 : ℝ) ^ (1 - δ)) ^ (-s) = C * ((n + 2 : ℕ) : ℝ) ^ (-p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp : (1 - δ) * (-s) = -p := by
      dsimp only [δ, p]
      have hs0 : s ≠ 0 := by linarith
      field_simp [hs0]
      ring
    rw [hexp]
    push_cast
    rfl
  linarith

private lemma tendsto_sum_gamma_rpow_atTop {γ : ℕ → ℝ} (hG : HasRvMGrowth γ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (γ n) ^ (-s)) atTop atTop := by
  rcases hG with ⟨hpos, _, _, c₂, _, hc₂, hbd⟩
  have hnot : ¬ Summable (fun n : ℕ => (γ n) ^ (-s)) := by
    intro hsum
    have hharm : ¬ Summable (fun n : ℕ => ((n + 3 : ℕ) : ℝ)⁻¹) := by
      intro h
      have h0 : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
        (summable_nat_add_iff 3).mp (by simpa [Nat.cast_add] using h)
      exact Real.not_summable_natCast_inv h0
    apply hharm
    have hshift : Summable (fun n : ℕ => (γ (n + 1)) ^ (-s)) :=
      (summable_nat_add_iff 1).mpr hsum
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hshift.mul_left (c₂ ^ s))
    intro n
    have hlog1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) + 2 : ℝ) := by
      have h3 : Real.exp 1 ≤ ((n + 1 : ℕ) + 2 : ℝ) := by
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h3n : (3 : ℝ) ≤ ((n + 1 : ℕ) + 2 : ℝ) := by norm_cast; omega
        linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((n + 1 : ℕ) + 2 : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
    have hgle : γ (n + 1) ≤ c₂ * ((n + 3 : ℕ) : ℝ) := by
      have h1 := (hbd (n + 1)).2
      have hdiv : ((n + 1 : ℕ) + 2 : ℝ) / Real.log ((n + 1 : ℕ) + 2 : ℝ) ≤
          ((n + 1 : ℕ) + 2 : ℝ) :=
        div_le_self (by positivity) hlog1
      have heq : ((n + 1 : ℕ) + 2 : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
      have h1' : γ (n + 1) ≤ c₂ * (((n + 1 : ℕ) + 2 : ℝ) / Real.log ((n + 1 : ℕ) + 2 : ℝ)) := by
        simpa [Nat.cast_add] using h1
      calc
        γ (n + 1) ≤ c₂ * (((n + 1 : ℕ) + 2 : ℝ) / Real.log ((n + 1 : ℕ) + 2 : ℝ)) := h1'
        _ ≤ c₂ * ((n + 1 : ℕ) + 2 : ℝ) := mul_le_mul_of_nonneg_left hdiv hc₂.le
        _ = c₂ * ((n + 3 : ℕ) : ℝ) := by rw [heq]
    have hpow : (c₂ * ((n + 3 : ℕ) : ℝ)) ^ (-s) ≤ (γ (n + 1)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (hpos (n + 1)) hgle (by linarith)
    rw [Real.mul_rpow hc₂.le (by positivity)] at hpow
    have hmul : c₂ ^ s * (c₂ ^ (-s) * ((n + 3 : ℕ) : ℝ) ^ (-s)) =
        ((n + 3 : ℕ) : ℝ) ^ (-s) := by
      rw [← mul_assoc, ← Real.rpow_add hc₂, add_neg_cancel, Real.rpow_zero, one_mul]
    have hinv : ((n + 3 : ℕ) : ℝ)⁻¹ ≤ ((n + 3 : ℕ) : ℝ) ^ (-s) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
    calc
      ((n + 3 : ℕ) : ℝ)⁻¹ ≤ ((n + 3 : ℕ) : ℝ) ^ (-s) := hinv
      _ = c₂ ^ s * (c₂ ^ (-s) * ((n + 3 : ℕ) : ℝ) ^ (-s)) := hmul.symm
      _ ≤ c₂ ^ s * (γ (n + 1)) ^ (-s) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmono : Monotone (fun N : ℕ => ∑ n ∈ Finset.range N, (γ n) ^ (-s)) :=
    monotone_nat_of_le_succ fun N => by
      rw [Finset.sum_range_succ]
      linarith [Real.rpow_nonneg (hpos N).le (-s)]
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra h
  have hbdM : ∀ N : ℕ, ∑ n ∈ Finset.range N, (γ n) ^ (-s) ≤ M := by
    intro N
    by_contra hlt
    apply h
    refine ⟨N, fun k hk => le_trans (le_of_not_ge hlt) (hmono hk)⟩
  exact hnot (summable_of_sum_range_le (fun n => Real.rpow_nonneg (hpos n).le (-s)) hbdM)

private lemma tendsto_gamma_atTop {γ : ℕ → ℝ} (hG : HasRvMGrowth γ) :
    Tendsto γ atTop atTop := by
  rcases hG with ⟨_, _, c₁, _, hc₁, _, hbd⟩
  have hlog : Tendsto (fun n : ℕ => c₁ * ((n + 2 : ℝ) / Real.log (n + 2))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (c₁ / 2) * (n + 2 : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop := by
      have hrp : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 2)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have hadd : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop (by positivity) (hrp.comp hadd)
    refine tendsto_atTop_mono (fun n => ?_) h1
    have hn2 : (1 : ℝ) < (n + 2 : ℝ) := by norm_cast; omega
    have hlog_pos : 0 < Real.log (n + 2) := Real.log_pos hn2
    have hlog_le : Real.log (n + 2) ≤ (n + 2 : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have hfrac : (1 / 2 : ℝ) * (n + 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n + 2 : ℝ) / Real.log (n + 2) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (1 / 2 : ℝ) * (n + 2 : ℝ) ^ ((1 : ℝ) / 2))
      have hsimp : (1 / 2 : ℝ) * (n + 2 : ℝ) ^ ((1 : ℝ) / 2) *
          ((n + 2 : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2)) = (n + 2 : ℝ) := by
        have hsq : (n + 2 : ℝ) ^ ((1 : ℝ) / 2) * (n + 2 : ℝ) ^ ((1 : ℝ) / 2) = (n + 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]
          norm_num
        linarith
      linarith
    nlinarith
  exact tendsto_atTop_mono (fun n => (hbd n).1) hlog

private lemma alternating_series_converges {a : ℕ → ℝ}
    (hnonneg : ∀ n, 0 ≤ a n) (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * a n) atTop (𝓝 L) := by
  set S : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * a n
  have hstep_even : ∀ k : ℕ, S (2 * (k + 1)) = S (2 * k) + (a (2 * k) - a (2 * k + 1)) := by
    intro k
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    dsimp only [S]
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have he : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by omega⟩
    have ho : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [he, ho]
    ring
  have hstep_odd : ∀ k : ℕ, S (2 * (k + 1) + 1) = S (2 * k + 1) - (a (2 * k + 1) - a (2 * k + 2)) := by
    intro k
    have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    dsimp only [S]
    rw [h1, Finset.sum_range_succ, h2, Finset.sum_range_succ]
    have he : (-1 : ℝ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    have ho : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [he, ho]
    ring
  have hdiff : ∀ k : ℕ, S (2 * k + 1) - S (2 * k) = a (2 * k) := by
    intro k
    dsimp only [S]
    rw [Finset.sum_range_succ]
    have he : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by omega⟩
    rw [he]
    ring
  have hmono_even : Monotone (fun k : ℕ => S (2 * k)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hstep_even]
    have hle : a (2 * k + 1) ≤ a (2 * k) := hanti (by omega)
    linarith
  have hanti_odd : Antitone (fun k : ℕ => S (2 * k + 1)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [hstep_odd]
    have hle : a (2 * k + 2) ≤ a (2 * k + 1) := hanti (by omega)
    linarith
  have hb_even : BddAbove (Set.range (fun k : ℕ => S (2 * k))) := by
    refine ⟨S 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : S (2 * k) ≤ S (2 * k + 1) := by linarith [hdiff k, hnonneg (2 * k)]
    have h2 : S (2 * k + 1) ≤ S 1 := hanti_odd (Nat.zero_le k)
    linarith
  set L : ℝ := ⨆ k : ℕ, S (2 * k)
  have hL_even : Tendsto (fun k : ℕ => S (2 * k)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono_even hb_even
  have ha_even : Tendsto (fun k : ℕ => a (2 * k)) atTop (𝓝 0) :=
    htend.comp (tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k) tendsto_id)
  have hL_odd : Tendsto (fun k : ℕ => S (2 * k + 1)) atTop (𝓝 L) := by
    have heq : (fun k : ℕ => S (2 * k + 1)) = fun k => S (2 * k) + a (2 * k) := by
      funext k; linarith [hdiff k]
    rw [heq]
    simpa using hL_even.add ha_even
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL_even hL_odd ⊢
  intro ε hε
  rcases hL_even ε hε with ⟨K₁, hK₁⟩
  rcases hL_odd ε hε with ⟨K₂, hK₂⟩
  refine ⟨2 * max K₁ K₂ + 1, fun N hN => ?_⟩
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : K₁ ≤ k := by omega
    have h2k : k + k = 2 * k := by omega
    rw [h2k]
    exact hK₁ k hk
  · have hk : K₂ ≤ k := by omega
    exact hK₂ k hk

private lemma alternating_gamma_rpow_converges {γ : ℕ → ℝ} (hG : HasRvMGrowth γ)
    {s : ℝ} (hs : 0 < s) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (γ n) ^ (-s)) atTop (𝓝 L) := by
  have hanti : Antitone (fun n : ℕ => (γ n) ^ (-s)) := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos (hG.1 i) (hG.2.1 hij) (by linarith)
  have htend : Tendsto (fun n : ℕ => (γ n) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_gamma_atTop hG)
  exact alternating_series_converges (fun n => Real.rpow_nonneg (hG.1 n).le _) hanti htend

end AlternatingZetaProof

open AlternatingZetaProof

theorem OMA.solution : type_of% @OMA.S_mo_126184.main := by
  refine ⟨pairing_identity, asymptotic_bound, ?_⟩
  intro β γ B hβ hG
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (β 0)) (hβ 0)
  have hnorm_mu : ∀ s : ℝ, 0 < s → ∀ n : ℕ, ‖(mu β γ n) ^ (-s : ℂ)‖ =
      (Real.sqrt (β n ^ 2 + γ n ^ 2)) ^ (-s) := by
    intro s _ n
    have hσ : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
      rcases Nat.even_or_odd n with h | h
      · left; exact h.neg_one_pow
      · right; exact h.neg_one_pow
    have hmu_eq : mu β γ n = (β n : ℂ) + ((((-1 : ℝ) ^ n) * γ n : ℝ) : ℂ) * Complex.I := rfl
    rw [hmu_eq, cpow_neg_real_parts (β n) (γ n) ((-1 : ℝ) ^ n) s (hG.1 n) hσ, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
    have hu1 : ‖(Real.cos (s * (Real.pi / 2 - Real.arctan (β n / γ n))) : ℂ) -
        (((-1 : ℝ) ^ n * Real.sin (s * (Real.pi / 2 - Real.arctan (β n / γ n))) : ℝ) : ℂ) *
          Complex.I‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq := sign_sq ((-1 : ℝ) ^ n) hσ
      have hcs := Real.cos_sq_add_sin_sq (s * (Real.pi / 2 - Real.arctan (β n / γ n)))
      have hre_u : ((Real.cos (s * (Real.pi / 2 - Real.arctan (β n / γ n))) : ℂ) -
          (((-1 : ℝ) ^ n * Real.sin (s * (Real.pi / 2 - Real.arctan (β n / γ n))) : ℝ) : ℂ) *
            Complex.I).re = Real.cos (s * (Real.pi / 2 - Real.arctan (β n / γ n))) := by
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
      have him_u : ((Real.cos (s * (Real.pi / 2 - Real.arctan (β n / γ n))) : ℂ) -
          (((-1 : ℝ) ^ n * Real.sin (s * (Real.pi / 2 - Real.arctan (β n / γ n))) : ℝ) : ℂ) *
            Complex.I).im = -((-1 : ℝ) ^ n * Real.sin (s * (Real.pi / 2 - Real.arctan (β n / γ n)))) := by
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]
      rw [hre_u, him_u]
      have h1 : Real.cos (s * (Real.pi / 2 - Real.arctan (β n / γ n))) *
          Real.cos (s * (Real.pi / 2 - Real.arctan (β n / γ n))) +
          -((-1 : ℝ) ^ n * Real.sin (s * (Real.pi / 2 - Real.arctan (β n / γ n)))) *
          -((-1 : ℝ) ^ n * Real.sin (s * (Real.pi / 2 - Real.arctan (β n / γ n)))) = 1 := by
        nlinarith
      rw [h1, Real.sqrt_one]
    rw [hu1, mul_one]
  have herr_sum : ∀ s : ℝ, 0 < s →
      Summable (fun n : ℕ => (mu β γ n) ^ (-s : ℂ) - mainTerm γ s n) := by
    intro s hs
    have hgam : Summable (fun n : ℕ => (γ n) ^ (-(s + 1))) :=
      summable_gamma_rpow_of_gt_one hG (by linarith)
    refine Summable.of_norm_bounded (g := fun n => (3 * s * B) * (γ n) ^ (-(s + 1)))
      (hgam.mul_left (3 * s * B)) fun n => ?_
    calc
      ‖(mu β γ n) ^ (-s : ℂ) - mainTerm γ s n‖
          ≤ 3 * s * |β n| * (γ n) ^ (-(s + 1)) := asymptotic_bound β γ s n (hG.1 n) hs
      _ ≤ 3 * s * B * (γ n) ^ (-(s + 1)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hβ n) (by positivity))
          (Real.rpow_nonneg (hG.1 n).le _)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: s > 1 => absolute convergence (Summable)
    intro s hs
    have hgam : Summable (fun n : ℕ => (γ n) ^ (-s)) := summable_gamma_rpow_of_gt_one hG hs
    refine Summable.of_norm_bounded hgam fun n => ?_
    rw [hnorm_mu s (by linarith) n]
    have hγr : γ n ≤ Real.sqrt (β n ^ 2 + γ n ^ 2) := by
      calc
        γ n = Real.sqrt (γ n ^ 2) := (Real.sqrt_sq (hG.1 n).le).symm
        _ ≤ Real.sqrt (β n ^ 2 + γ n ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (β n)])
    exact Real.rpow_le_rpow_of_nonpos (hG.1 n) hγr (by linarith)
  · -- Part 2: s = 1 => conditional convergence + non-alternating diverges
    have herr1 := herr_sum 1 (by norm_num)
    rcases alternating_gamma_rpow_converges hG (s := 1) (by norm_num) with ⟨Lalt, hLalt⟩
    have hmain1 : ∀ n : ℕ, mainTerm γ 1 n =
        (-(((-1 : ℝ) ^ n * (γ n) ^ (-1 : ℝ) : ℝ) : ℂ)) * Complex.I := by
      intro n
      unfold mainTerm
      have hcos : Real.cos (Real.pi * 1 / 2) = 0 := by rw [mul_one, Real.cos_pi_div_two]
      have hsin : Real.sin (Real.pi * 1 / 2) = 1 := by rw [mul_one, Real.sin_pi_div_two]
      rw [hcos, hsin]
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨(∑' n, ((mu β γ n) ^ (-1 : ℂ) - mainTerm γ 1 n)) - (Lalt : ℂ) * Complex.I, ?_⟩
      have hsum_err : Tendsto (fun N : ℕ =>
          ∑ n ∈ Finset.range N, ((mu β γ n) ^ (-1 : ℂ) - mainTerm γ 1 n))
          atTop (𝓝 (∑' n, ((mu β γ n) ^ (-1 : ℂ) - mainTerm γ 1 n))) :=
        herr1.hasSum.tendsto_sum_nat
      have hsum_main : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, mainTerm γ 1 n)
          atTop (𝓝 (-((Lalt : ℂ) * Complex.I))) := by
        have heq : (fun N : ℕ => ∑ n ∈ Finset.range N, mainTerm γ 1 n) =
            fun N => -((↑(∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (γ n) ^ (-1 : ℝ)) : ℂ) * Complex.I) := by
          funext N
          calc
            ∑ n ∈ Finset.range N, mainTerm γ 1 n
                = ∑ n ∈ Finset.range N, (-(((-1 : ℝ) ^ n * (γ n) ^ (-1 : ℝ) : ℝ) : ℂ)) * Complex.I :=
                  Finset.sum_congr rfl (fun n _ => hmain1 n)
            _ = (∑ n ∈ Finset.range N, -(((-1 : ℝ) ^ n * (γ n) ^ (-1 : ℝ) : ℝ) : ℂ)) * Complex.I :=
                  (Finset.sum_mul ..).symm
            _ = -((∑ n ∈ Finset.range N, (((-1 : ℝ) ^ n * (γ n) ^ (-1 : ℝ) : ℝ) : ℂ)) * Complex.I) := by
                  rw [Finset.sum_neg_distrib, neg_mul]
            _ = -((↑(∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (γ n) ^ (-1 : ℝ)) : ℂ) * Complex.I) := by
                  rw [Complex.ofReal_sum]
        rw [heq]
        exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hLalt).mul_const Complex.I).neg
      have hdecomp : (fun N : ℕ => ∑ n ∈ Finset.range N, (mu β γ n) ^ (-1 : ℂ)) =
          fun N => (∑ n ∈ Finset.range N, ((mu β γ n) ^ (-1 : ℂ) - mainTerm γ 1 n)) +
            ∑ n ∈ Finset.range N, mainTerm γ 1 n := by
        funext N
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hdecomp, sub_eq_add_neg]
      exact hsum_err.add hsum_main
    · -- Not absolutely summable at s = 1
      intro hsum_abs
      have hnot_gam : ¬ Summable (fun n : ℕ => (γ n) ^ (-1 : ℝ)) := by
        intro h
        have ht := tendsto_sum_gamma_rpow_atTop hG (s := 1) (by norm_num) le_rfl
        exact not_tendsto_atTop_of_tendsto_nhds h.hasSum.tendsto_sum_nat ht
      apply hnot_gam
      have hgam_ge : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, M ≤ γ n :=
        ⟨γ 0, hG.1 0, fun n => hG.2.1 (Nat.zero_le n)⟩
      rcases hgam_ge with ⟨M, hM, hγM⟩
      set K : ℝ := Real.sqrt (1 + (B / M) ^ 2)
      refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (hG.1 n).le _) ?_
        (hsum_abs.mul_left K)
      intro n
      have hn1 : ‖(mu β γ n) ^ (-1 : ℂ)‖ = (Real.sqrt (β n ^ 2 + γ n ^ 2)) ^ (-1 : ℝ) := by
        simpa using hnorm_mu 1 (by norm_num) n
      rw [hn1, Real.rpow_neg_one, Real.rpow_neg_one]
      have hr_le : Real.sqrt (β n ^ 2 + γ n ^ 2) ≤ K * γ n := by
        have h1 : β n ^ 2 ≤ (B / M) ^ 2 * γ n ^ 2 := by
          have hb : |β n| ≤ B / M * γ n := by
            have : M ≤ γ n := hγM n
            have : B ≤ B / M * γ n := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hM]
              nlinarith
            linarith [hβ n]
          have hsq : |β n| ^ 2 ≤ (B / M * γ n) ^ 2 := by nlinarith [abs_nonneg (β n)]
          rw [sq_abs] at hsq
          nlinarith
        have h2 : β n ^ 2 + γ n ^ 2 ≤ (1 + (B / M) ^ 2) * γ n ^ 2 := by linarith
        calc
          Real.sqrt (β n ^ 2 + γ n ^ 2)
              ≤ Real.sqrt ((1 + (B / M) ^ 2) * γ n ^ 2) := Real.sqrt_le_sqrt h2
          _ = K * γ n := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hG.1 n).le]
      have hr_pos : 0 < Real.sqrt (β n ^ 2 + γ n ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hG.1 n])
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (hG.1 n) hr_pos]
      linarith [hr_le]
    · -- Non-alternating Im(∑ ρ_n^{-1}) → -∞
      have hrho_im : ∀ n : ℕ, ((rho β γ n) ^ (-1 : ℂ)).im = -(γ n / (β n ^ 2 + γ n ^ 2)) := by
        intro n
        have h1 : (rho β γ n) ^ (-1 : ℂ) = (rho β γ n)⁻¹ := Complex.cpow_neg_one _
        rw [h1, Complex.inv_im, Complex.normSq_apply]
        have hre : (rho β γ n).re = β n := by simp [rho]
        have him : (rho β γ n).im = γ n := by simp [rho]
        rw [hre, him]
        ring
      have hsum_im : (fun N : ℕ => (∑ n ∈ Finset.range N, (rho β γ n) ^ (-1 : ℂ)).im) =
          fun N => -(∑ n ∈ Finset.range N, γ n / (β n ^ 2 + γ n ^ 2)) := by
        funext N
        rw [Complex.im_sum]
        simp_rw [hrho_im, Finset.sum_neg_distrib]
      rw [hsum_im]
      apply Filter.tendsto_neg_atTop_atBot.comp
      have hM : 0 < γ 0 := hG.1 0
      set C : ℝ := 1 / (1 + (B / γ 0) ^ 2)
      have hC : 0 < C := by positivity
      have hbase := Tendsto.const_mul_atTop hC (tendsto_sum_gamma_rpow_atTop hG (s := 1) (by norm_num) le_rfl)
      refine tendsto_atTop_mono (fun N => ?_) hbase
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Real.rpow_neg_one]
      have hβle : β n ^ 2 ≤ (B / γ 0) ^ 2 * γ n ^ 2 := by
        have hγn : γ 0 ≤ γ n := hG.2.1 (Nat.zero_le n)
        have hb : |β n| ≤ B / γ 0 * γ n := by
          have : B ≤ B / γ 0 * γ n := by rw [div_mul_eq_mul_div, le_div_iff₀ hM]; nlinarith
          linarith [hβ n]
        have hsq : |β n| ^ 2 ≤ (B / γ 0 * γ n) ^ 2 := by nlinarith [abs_nonneg (β n)]
        rw [sq_abs] at hsq
        nlinarith
      have hden_le : β n ^ 2 + γ n ^ 2 ≤ (1 + (B / γ 0) ^ 2) * γ n ^ 2 := by linarith
      have hpos_d : 0 < β n ^ 2 + γ n ^ 2 := by nlinarith [hG.1 n]
      have hpos_g : 0 < γ n := hG.1 n
      have hpos_c : 0 < 1 + (B / γ 0) ^ 2 := by positivity
      dsimp only [C]
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (mul_pos hpos_c hpos_g) hpos_d]
      nlinarith
  · -- Part 3: 0 < s < 1 => Re diverges to +∞, Im converges, Z_{2-} converges
    intro s hs0 hs1
    have herr := herr_sum s hs0
    have herr_re : Summable (fun n : ℕ => ((mu β γ n) ^ (-s : ℂ) - mainTerm γ s n).re) :=
      Summable.of_norm_bounded herr.norm fun n => by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have herr_im : Summable (fun n : ℕ => ((mu β γ n) ^ (-s : ℂ) - mainTerm γ s n).im) :=
      Summable.of_norm_bounded herr.norm fun n => by
        rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
    rcases alternating_gamma_rpow_converges hG hs0 with ⟨Lalt, hLalt⟩
    have hcos_pos : 0 < Real.cos (Real.pi * s / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    have hmain_re : ∀ n : ℕ, (mainTerm γ s n).re = Real.cos (Real.pi * s / 2) * (γ n) ^ (-s) := by
      intro n
      unfold mainTerm
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
      ring
    have hmain_im : ∀ n : ℕ, (mainTerm γ s n).im =
        -(Real.sin (Real.pi * s / 2) * ((-1 : ℝ) ^ n * (γ n) ^ (-s))) := by
      intro n
      unfold mainTerm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_sub]
      ring
    have hre_div : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).re)
        atTop atTop := by
      have hdecomp : (fun N : ℕ => (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).re) =
          fun N => (∑ n ∈ Finset.range N, ((mu β γ n) ^ (-s : ℂ) - mainTerm γ s n).re) +
            Real.cos (Real.pi * s / 2) * ∑ n ∈ Finset.range N, (γ n) ^ (-s) := by
        funext N
        rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Complex.sub_re, hmain_re]
        ring
      rw [hdecomp]
      have h1 := herr_re.hasSum.tendsto_sum_nat
      have h2 := Tendsto.const_mul_atTop hcos_pos (tendsto_sum_gamma_rpow_atTop hG hs0 hs1.le)
      exact h1.add_atTop h2
    have him_conv : ∃ L : ℝ,
        Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).im) atTop (𝓝 L) := by
      refine ⟨(∑' n, ((mu β γ n) ^ (-s : ℂ) - mainTerm γ s n).im) -
          Real.sin (Real.pi * s / 2) * Lalt, ?_⟩
      have hdecomp : (fun N : ℕ => (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).im) =
          fun N => (∑ n ∈ Finset.range N, ((mu β γ n) ^ (-s : ℂ) - mainTerm γ s n).im) -
            Real.sin (Real.pi * s / 2) *
              ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (γ n) ^ (-s) := by
        funext N
        rw [Complex.im_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Complex.sub_im, hmain_im]
        ring
      rw [hdecomp]
      exact herr_im.hasSum.tendsto_sum_nat.sub (hLalt.const_mul (Real.sin (Real.pi * s / 2)))
    refine ⟨hre_div, him_conv, ?_⟩
    rcases him_conv with ⟨Lim, hLim⟩
    refine ⟨((2 * Lim : ℝ) : ℂ) * Complex.I, ?_⟩
    have hdiff_eq : ∀ n : ℕ,
        (mu β γ n) ^ (-s : ℂ) - (starRingEnd ℂ (mu β γ n)) ^ (-s : ℂ) =
          ((2 * ((mu β γ n) ^ (-s : ℂ)).im : ℝ) : ℂ) * Complex.I := by
      intro n
      have hσ : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
        rcases Nat.even_or_odd n with h | h
        · left; exact h.neg_one_pow
        · right; exact h.neg_one_pow
      have hnegσ : -((-1 : ℝ) ^ n) = 1 ∨ -((-1 : ℝ) ^ n) = -1 := by
        rcases hσ with h | h <;> simp [h]
      have hmu_eq : mu β γ n = (β n : ℂ) + ((((-1 : ℝ) ^ n) * γ n : ℝ) : ℂ) * Complex.I := rfl
      have hmu_conj : starRingEnd ℂ (mu β γ n) =
          (β n : ℂ) + (((-((-1 : ℝ) ^ n)) * γ n : ℝ) : ℂ) * Complex.I := by
        simp [mu, Complex.conj_I]
      rw [hmu_conj, hmu_eq,
        cpow_neg_real_parts (β n) (γ n) ((-1 : ℝ) ^ n) s (hG.1 n) hσ,
        cpow_neg_real_parts (β n) (γ n) (-((-1 : ℝ) ^ n)) s (hG.1 n) hnegσ]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero,
        zero_sub]
      push_cast
      ring
    have hsum_eq : (fun N : ℕ => ∑ n ∈ Finset.range N,
        ((mu β γ n) ^ (-s : ℂ) - (starRingEnd ℂ (mu β γ n)) ^ (-s : ℂ))) =
        fun N => (((2 * (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).im : ℝ) : ℂ) * Complex.I) := by
      funext N
      simp_rw [hdiff_eq, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, Complex.im_sum]
    rw [hsum_eq]
    have h2Lim : Tendsto (fun N : ℕ => 2 * (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).im)
        atTop (𝓝 (2 * Lim)) := hLim.const_mul 2
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h2Lim).mul_const Complex.I
