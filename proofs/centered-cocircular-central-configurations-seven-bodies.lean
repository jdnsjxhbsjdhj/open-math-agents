import OMAStatements.S_centered_cocircular_central_configurations_seven_bodies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Proof of Chenciner's question for seven bodies

Every centered co-circular central configuration of seven positive masses on the unit circle
in `ℝ²` has equal masses at the vertices of a regular heptagon (up to rotation and relabelling).

## Proof overview

Following Wang (arXiv:2211.14820) for the `K = 16` convexity bound and switching to `K = 12`
for the global Laplacian positivity step:

1. **Radial/tangential equations & constant row sums.** For any `K > 0`, define
   `h_K(r) = 1 / r + r² / K` and `φ_K(t) = h_K(2 sin (t / 2))`. Using `∑ m_i q_i = 0`, the
   central-configuration equations yield `H_K(θ) m = c_K M 1` where `c_K = 2 lam / M + 2 / K`,
   and the tangential equations yield `∑_{j ≠ i} m_j φ₁₆'(θ_j - θ_i) = 0`.
2. **Convexity at `K = 16`.** `φ₁₆''(t) = (1 - s)(2 + 2s + s² + 2s³ + 2s⁴) / (8 s³) ≥ 0` on
   `(0, 2π)` (where `s = sin (t / 2)`). Summing tangent inequalities against the regular heptagon
   `θ₁` gives `c₁₆ M² ≤ mᵀ H₁₆(θ₁) m`.
3. **Regular heptagon circulant spectrum.** All nonzero eigenvalues of `H₁₆(θ₁)` are strictly
   negative (certified from the exact cubic `8 cos³(2π/7) + 4 cos²(2π/7) - 4 cos(2π/7) - 1 = 0`),
   so `c₁₆ ≤ c₁(16)`, hence `c₁₂ ≤ c₁(12)`.
4. **Global optimality of the regular heptagon at `K = 12`.** A global quadratic lower bound
   `φ₁₆(t) ≥ φ₁₆(2π/7) + φ₁₆'(2π/7)(t - 2π/7) + (1/5)(t - 2π/7)²` on `(0, 2π)`, combined with
   discrete Wirtinger on `Fin 7` (`(8/5) sin²(π/7) > 7/24`) and `‖∑ q_j‖² ≤ 7 ∑ δ_j²`, implies
   `49 c₁(12) ≤ 1ᵀ H₁₂(θ) 1`.
5. **Equal masses & rigidity.** The weighted Laplacian identity at `K = 12` gives
   `∑_{i ≠ j} (m_i - m_j)² / (2 m_i m_j) * (h₁₂(r_ij) - c₁₂) = 49 c₁₂ - 1ᵀ H₁₂(θ) 1 ≤ 0`.
   By AM-GM, `h₁₂(r)³ ≥ 9/16 > (0.8253)³ > c₁(12)³ ≥ c₁₂³`, so every coefficient is strictly
   positive, forcing all masses equal. Then `E₁₆(θ) ≤ 49 c₁(16)` with the quadratic + Wirtinger
   bound forces `δ_j = 0` for all `j`, i.e., a regular heptagon.
-/

namespace OMA.CenteredCocircular7

open OMA.S_centered_cocircular_central_configurations_seven_bodies
open scoped BigOperators Real

-- ============================================================================
-- Part 1: Exact cubic and rational bounds for heptagon trig values
-- ============================================================================

private lemma cos_two_pi_div_seven_poly :
    8 * Real.cos (2 * Real.pi / 7) ^ 3 + 4 * Real.cos (2 * Real.pi / 7) ^ 2
      - 4 * Real.cos (2 * Real.pi / 7) - 1 = 0 := by
  set θ : ℝ := 2 * Real.pi / 7
  set c : ℝ := Real.cos θ
  have h43 : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    have : 4 * θ = 2 * Real.pi - 3 * θ := by simp [θ]; ring
    rw [this, Real.cos_two_pi_sub]
  have hc4 : Real.cos (4 * θ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have h2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := by
      have := Real.cos_two_mul θ; simpa [c] using this
    have : 4 * θ = 2 * (2 * θ) := by ring
    rw [this, Real.cos_two_mul, h2]; ring
  have hc3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by
    simpa [c] using Real.cos_three_mul θ
  have hfact : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
    linarith [h43, hc4, hc3]
  have hlt1 : c < 1 := by
    have hpos : 0 < θ := by positivity
    have hlt : θ < Real.pi := by simp [θ]; linarith [Real.pi_pos]
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpos.le, hlt.le⟩ hpos
    simpa [c] using this
  have hne : c - 1 ≠ 0 := by linarith
  exact (mul_eq_zero.mp hfact).resolve_left hne

private lemma hept_cubic_strictMono :
    StrictMonoOn (fun x : ℝ => 8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1) (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  dsimp only
  have : 8 * y ^ 3 + 4 * y ^ 2 - 4 * y - 1 - (8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1) =
      (y - x) * (8 * (y ^ 2 + y * x + x ^ 2) + 4 * (y + x) - 4) := by ring
  have hpos : 0 < 8 * (y ^ 2 + y * x + x ^ 2) + 4 * (y + x) - 4 := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  nlinarith

private lemma cos_two_pi_div_seven_bounds :
    (62348 / 100000 : ℝ) < Real.cos (2 * Real.pi / 7) ∧
    Real.cos (2 * Real.pi / 7) < (62350 / 100000 : ℝ) := by
  set c : ℝ := Real.cos (2 * Real.pi / 7)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_mem : c ∈ Set.Icc (1 / 2) 1 := by
    constructor
    · have h1 : (2 * Real.pi / 7 : ℝ) ≤ Real.pi / 3 := by linarith
      have h2 : Real.cos (Real.pi / 3) ≤ c :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      simpa [Real.cos_pi_div_three] using h2
    · exact Real.cos_le_one _
  have hpoly : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := cos_two_pi_div_seven_poly
  constructor
  · by_contra hle; push Not at hle
    have hlt : 8 * (62348 / 100000 : ℝ) ^ 3 + 4 * (62348 / 100000 : ℝ) ^ 2
        - 4 * (62348 / 100000 : ℝ) - 1 < 0 := by norm_num
    have hmono := hept_cubic_strictMono.monotoneOn
      hc_mem ⟨by norm_num, by norm_num⟩ hle
    linarith
  · by_contra hge; push Not at hge
    have hgt : 0 < 8 * (62350 / 100000 : ℝ) ^ 3 + 4 * (62350 / 100000 : ℝ) ^ 2
        - 4 * (62350 / 100000 : ℝ) - 1 := by norm_num
    have hmono := hept_cubic_strictMono.monotoneOn
      ⟨by norm_num, by norm_num⟩ hc_mem hge
    linarith

private lemma cos_four_pi_div_seven_bounds :
    (-22255 / 100000 : ℝ) < Real.cos (4 * Real.pi / 7) ∧
    Real.cos (4 * Real.pi / 7) < (-22249 / 100000 : ℝ) := by
  have h : Real.cos (4 * Real.pi / 7) = 2 * Real.cos (2 * Real.pi / 7) ^ 2 - 1 := by
    have : (4 * Real.pi / 7 : ℝ) = 2 * (2 * Real.pi / 7) := by ring
    rw [this, Real.cos_two_mul]
  rw [h]
  rcases cos_two_pi_div_seven_bounds with ⟨hl, hr⟩
  constructor <;> nlinarith

private lemma cos_six_pi_div_seven_bounds :
    (-90105 / 100000 : ℝ) < Real.cos (6 * Real.pi / 7) ∧
    Real.cos (6 * Real.pi / 7) < (-90089 / 100000 : ℝ) := by
  have h : Real.cos (6 * Real.pi / 7) =
      4 * Real.cos (2 * Real.pi / 7) ^ 3 - 3 * Real.cos (2 * Real.pi / 7) := by
    have : (6 * Real.pi / 7 : ℝ) = 3 * (2 * Real.pi / 7) := by ring
    rw [this, Real.cos_three_mul]
  rw [h]
  rcases cos_two_pi_div_seven_bounds with ⟨hl, hr⟩
  have hc2_lo : (62348 / 100000 : ℝ) ^ 2 < Real.cos (2 * Real.pi / 7) ^ 2 := by nlinarith
  have hc2_hi : Real.cos (2 * Real.pi / 7) ^ 2 < (62350 / 100000 : ℝ) ^ 2 := by nlinarith
  have hc3_lo : (62348 / 100000 : ℝ) ^ 3 < Real.cos (2 * Real.pi / 7) ^ 3 := by nlinarith
  have hc3_hi : Real.cos (2 * Real.pi / 7) ^ 3 < (62350 / 100000 : ℝ) ^ 3 := by nlinarith
  constructor <;> linarith

private lemma sin_sq_eq_half_one_sub_cos (x : ℝ) :
    Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
  have := Real.cos_two_mul x
  have hpy := Real.sin_sq_add_cos_sq x
  linarith

private lemma sin_pi_div_seven_pos : 0 < Real.sin (Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sin_two_pi_div_seven_pos : 0 < Real.sin (2 * Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sin_three_pi_div_seven_pos : 0 < Real.sin (3 * Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sin_pi_div_seven_bounds :
    (43387 / 100000 : ℝ) < Real.sin (Real.pi / 7) ∧
    Real.sin (Real.pi / 7) < (43390 / 100000 : ℝ) := by
  have hs2 : Real.sin (Real.pi / 7) ^ 2 = (1 - Real.cos (2 * Real.pi / 7)) / 2 := by
    simpa [mul_div_assoc] using sin_sq_eq_half_one_sub_cos (Real.pi / 7)
  have hpos := sin_pi_div_seven_pos
  rcases cos_two_pi_div_seven_bounds with ⟨hl, hr⟩
  constructor <;> nlinarith

private lemma sin_two_pi_div_seven_bounds :
    (78181 / 100000 : ℝ) < Real.sin (2 * Real.pi / 7) ∧
    Real.sin (2 * Real.pi / 7) < (78185 / 100000 : ℝ) := by
  have hs2 : Real.sin (2 * Real.pi / 7) ^ 2 = (1 - Real.cos (4 * Real.pi / 7)) / 2 := by
    have := sin_sq_eq_half_one_sub_cos (2 * Real.pi / 7)
    rwa [show 2 * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring] at this
  have hpos := sin_two_pi_div_seven_pos
  rcases cos_four_pi_div_seven_bounds with ⟨hl, hr⟩
  constructor <;> nlinarith

private lemma sin_three_pi_div_seven_bounds :
    (97490 / 100000 : ℝ) < Real.sin (3 * Real.pi / 7) ∧
    Real.sin (3 * Real.pi / 7) < (97496 / 100000 : ℝ) := by
  have hs2 : Real.sin (3 * Real.pi / 7) ^ 2 = (1 - Real.cos (6 * Real.pi / 7)) / 2 := by
    have := sin_sq_eq_half_one_sub_cos (3 * Real.pi / 7)
    rwa [show 2 * (3 * Real.pi / 7) = 6 * Real.pi / 7 by ring] at this
  have hpos := sin_three_pi_div_seven_pos
  rcases cos_six_pi_div_seven_bounds with ⟨hl, hr⟩
  constructor <;> nlinarith

-- ============================================================================
-- Part 2: Discrete Fourier / circulant identities on Fin 7
-- ============================================================================

private noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma ζ_pow_nat (n : ℕ) : ζ ^ n = Complex.exp (2 * Real.pi * (n : ℂ) * Complex.I / 7) := by
  simp only [ζ, ← Complex.exp_nat_mul]; congr 1; ring

private lemma ζ_pow_re (n : ℕ) : (ζ ^ n).re = Real.cos (2 * Real.pi * (n : ℝ) / 7) := by
  rw [ζ_pow_nat]
  have hexp : (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I / 7) =
      ((2 * Real.pi * (n : ℝ) / 7 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma ζ_pow_im (n : ℕ) : (ζ ^ n).im = Real.sin (2 * Real.pi * (n : ℝ) / 7) := by
  rw [ζ_pow_nat]
  have hexp : (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I / 7) =
      ((2 * Real.pi * (n : ℝ) / 7 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im]

private lemma ζ_pow_seven : ζ ^ 7 = 1 := by
  rw [ζ_pow_nat]
  have : (2 * (Real.pi : ℂ) * ((7 : ℕ) : ℂ) * Complex.I / 7) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma ζ_pow_mod_seven (n : ℕ) : ζ ^ n = ζ ^ (n % 7) := by
  conv_lhs => rw [← Nat.div_add_mod n 7]
  rw [pow_add, pow_mul, ζ_pow_seven, one_pow, one_mul]

private lemma ζ_pow_fin (a : Fin 7) (b : Fin 7) :
    ζ ^ (a.val * b.val) = Complex.exp (2 * Real.pi * (a.val : ℂ) * (b.val : ℂ) * Complex.I / 7) := by
  rw [ζ_pow_nat]; congr 1; push_cast; ring

private lemma sum_ζ_pow (k : ℕ) :
    ∑ j : Fin 7, (ζ ^ k) ^ j.val = if k % 7 = 0 then (7 : ℂ) else 0 := by
  by_cases h : k % 7 = 0
  · rw [if_pos h]
    have h1 : ζ ^ k = 1 := by rw [ζ_pow_mod_seven, h, pow_zero]
    simp [h1]
  · rw [if_neg h]
    have hne : ζ ^ k ≠ 1 := by
      intro heq
      rw [ζ_pow_mod_seven] at heq
      have harg : (2 * Real.pi * ((k % 7 : ℕ) : ℝ) / 7) ∈ Set.Ioo 0 (2 * Real.pi) := by
        have hpos : 0 < k % 7 := Nat.pos_of_ne_zero h
        have hlt : k % 7 < 7 := Nat.mod_lt k (by omega)
        constructor
        · positivity
        · have : ((k % 7 : ℕ) : ℝ) < 7 := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
      have hre : Real.cos (2 * Real.pi * ((k % 7 : ℕ) : ℝ) / 7) = 1 := by
        have := congrArg Complex.re heq
        rw [ζ_pow_re] at this
        simpa using this
      have hlt1 : Real.cos (2 * Real.pi * ((k % 7 : ℕ) : ℝ) / 7) < 1 := by
        set x := 2 * Real.pi * ((k % 7 : ℕ) : ℝ) / 7
        by_cases hx : x ≤ Real.pi
        · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨harg.1.le, hx⟩ harg.1
          rwa [Real.cos_zero] at this
        · push Not at hx
          have : Real.cos x = Real.cos (2 * Real.pi - x) := by rw [Real.cos_two_pi_sub]
          rw [this]
          have hlo : 0 < 2 * Real.pi - x := by linarith [harg.2]
          have hhi : 2 * Real.pi - x ≤ Real.pi := by linarith
          have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨hlo.le, hhi⟩ hlo
          rwa [Real.cos_zero] at this
      linarith
    have hgeom : (ζ ^ k - 1) * ∑ j : Fin 7, (ζ ^ k) ^ j.val = (ζ ^ k) ^ 7 - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ k) ^ j), mul_comm]
      exact geom_sum_mul (ζ ^ k) 7
    have hpow7 : (ζ ^ k) ^ 7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ζ_pow_seven, one_pow]
    rw [hpow7, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)

private lemma sum_cos_reg7 : ∑ j : Fin 7, Real.cos (2 * Real.pi * (j.val : ℝ) / 7) = 0 := by
  have h := congrArg Complex.re (sum_ζ_pow 1)
  have h1 : (1 : ℕ) % 7 ≠ 0 := by omega
  simp only [h1, ite_false, Complex.zero_re, pow_one, Complex.re_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => (ζ_pow_re j.val).symm

private lemma sum_sin_reg7 : ∑ j : Fin 7, Real.sin (2 * Real.pi * (j.val : ℝ) / 7) = 0 := by
  have h := congrArg Complex.im (sum_ζ_pow 1)
  have h1 : (1 : ℕ) % 7 ≠ 0 := by omega
  simp only [h1, ite_false, Complex.zero_im, pow_one, Complex.im_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => (ζ_pow_im j.val).symm

private lemma sum_ζ_fin_sub (i j : Fin 7) :
    ∑ k : Fin 7, ζ ^ (k.val * (j - i).val) = if i = j then (7 : ℂ) else 0 := by
  have h := sum_ζ_pow (j - i).val
  have heq : ∑ k : Fin 7, ζ ^ (k.val * (j - i).val) = ∑ k : Fin 7, (ζ ^ (j - i).val) ^ k.val :=
    Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
  rw [heq, h]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (j - i).val % 7 ≠ 0 := by
      have hsub : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      have hlt : (j - i).val < 7 := (j - i).isLt
      have hpos : (j - i).val ≠ 0 := fun hz => hsub (Fin.ext hz)
      omega
    simp [hij, hne]

private lemma ζ_pow_add_fin (k : Fin 7) (a b : Fin 7) :
    ζ ^ (k.val * (a + b).val) = ζ ^ (k.val * a.val) * ζ ^ (k.val * b.val) := by
  rw [← pow_add, ζ_pow_mod_seven (k.val * (a + b).val), ζ_pow_mod_seven (k.val * a.val + k.val * b.val)]
  congr 1
  have hab : (a + b).val = (a.val + b.val) % 7 := Fin.val_add a b
  rw [hab, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]

private lemma ζ_conj_fin (k a : Fin 7) :
    starRingEnd ℂ (ζ ^ (k.val * a.val)) = ζ ^ (k.val * (-a).val) := by
  have hmul : ζ ^ (k.val * a.val) * ζ ^ (k.val * (-a).val) = 1 := by
    rw [← ζ_pow_add_fin, add_neg_cancel]; simp
  have hnorm : ‖ζ ^ (k.val * a.val)‖ = 1 := by
    rw [ζ_pow_nat]
    have : (2 * (Real.pi : ℂ) * ((k.val * a.val : ℕ) : ℂ) * Complex.I / 7) =
        ((2 * Real.pi * ((k.val * a.val : ℕ) : ℝ) / 7 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hprod : starRingEnd ℂ (ζ ^ (k.val * a.val)) * ζ ^ (k.val * a.val) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : ζ ^ (k.val * a.val) ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
  exact mul_right_cancel₀ hne (by rw [hprod, mul_comm, hmul])

private lemma circulant_parseval (a : Fin 7 → ℝ) (hsym : ∀ d : Fin 7, a (-d) = a d)
    (v : Fin 7 → ℝ) :
    ∑ i : Fin 7, ∑ j : Fin 7, v i * v j * a (j - i) =
      (1 / 7 : ℝ) * ∑ k : Fin 7,
        (a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                    a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                    a 3 * Real.cos (6 * Real.pi * k.val / 7))) *
        ((∑ j : Fin 7, v j * Real.cos (2 * Real.pi * k.val * j.val / 7)) ^ 2 +
         (∑ j : Fin 7, v j * Real.sin (2 * Real.pi * k.val * j.val / 7)) ^ 2) := by
  let lamC : Fin 7 → ℂ := fun k => ∑ d : Fin 7, (a d : ℂ) * ζ ^ (k.val * d.val)
  have hlam_eq (k : Fin 7) :
      lamC k = ((a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                            a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                            a 3 * Real.cos (6 * Real.pi * k.val / 7)) : ℝ) : ℂ) := by
    have hre : ∀ d : Fin 7, (ζ ^ (k.val * d.val)).re =
        Real.cos (2 * Real.pi * k.val * d.val / 7) := fun d => by
      rw [ζ_pow_re]; congr 1; push_cast; ring
    have him : ∀ d : Fin 7, (ζ ^ (k.val * d.val)).im =
        Real.sin (2 * Real.pi * k.val * d.val / 7) := fun d => by
      rw [ζ_pow_im]; congr 1; push_cast; ring
    have hconj : ∀ d : Fin 7, ζ ^ (k.val * (-d).val) = starRingEnd ℂ (ζ ^ (k.val * d.val)) :=
      fun d => (ζ_conj_fin k d).symm
    have h16 : (6 : Fin 7) = -1 := by decide
    have h25 : (5 : Fin 7) = -2 := by decide
    have h34 : (4 : Fin 7) = -3 := by decide
    have ha6 : a 6 = a 1 := by rw [h16, hsym]
    have ha5 : a 5 = a 2 := by rw [h25, hsym]
    have ha4 : a 4 = a 3 := by rw [h34, hsym]
    apply Complex.ext
    · simp only [lamC, Fin.sum_univ_seven, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        h16, h25, h34, hconj, Complex.conj_re, ha6, ha5, ha4, hre,
        hsym 1, hsym 2, hsym 3]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero, mul_one]
      have hv3 : ((3 : Fin 7).val : ℝ) = 3 := by norm_num
      rw [hv3]
      rw [show (2 * Real.pi * (k.val : ℝ) * 2 / 7) = 4 * Real.pi * k.val / 7 by ring,
          show (2 * Real.pi * (k.val : ℝ) * 3 / 7) = 6 * Real.pi * k.val / 7 by ring]
      push_cast; ring
    · simp only [lamC, Fin.sum_univ_seven, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        h16, h25, h34, hconj, Complex.conj_im, ha6, ha5, ha4,
        hsym 1, hsym 2, hsym 3]
      simp only [Fin.val_zero, mul_zero, pow_zero, Complex.one_im]
      push_cast; ring
  have hnorm_sq (k : Fin 7) :
      ((∑ j : Fin 7, v j * Real.cos (2 * Real.pi * k.val * j.val / 7)) ^ 2 +
       (∑ j : Fin 7, v j * Real.sin (2 * Real.pi * k.val * j.val / 7)) ^ 2 : ℝ) =
      ((∑ i : Fin 7, (v i : ℂ) * ζ ^ (k.val * (-i).val)) *
       (∑ j : Fin 7, (v j : ℂ) * ζ ^ (k.val * j.val))).re := by
    let z : ℂ := ∑ j : Fin 7, (v j : ℂ) * ζ ^ (k.val * j.val)
    have hz_conj : ∑ i : Fin 7, (v i : ℂ) * ζ ^ (k.val * (-i).val) = starRingEnd ℂ z := by
      simp only [z, map_sum, map_mul, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun i _ => by rw [ζ_conj_fin]
    have hmul_eq : (∑ i : Fin 7, (v i : ℂ) * ζ ^ (k.val * (-i).val)) *
        (∑ j : Fin 7, (v j : ℂ) * ζ ^ (k.val * j.val)) = z * starRingEnd ℂ z := by
      rw [hz_conj, mul_comm]
    rw [hmul_eq, Complex.mul_conj]
    simp only [Complex.ofReal_re, Complex.normSq_apply]
    have hre : z.re = ∑ j : Fin 7, v j * Real.cos (2 * Real.pi * k.val * j.val / 7) := by
      simp only [z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ζ_pow_re]; congr 2; push_cast; ring
    have him : z.im = ∑ j : Fin 7, v j * Real.sin (2 * Real.pi * k.val * j.val / 7) := by
      simp only [z, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ζ_pow_im]; congr 2; push_cast; ring
    rw [hre, him]; ring
  have hC : ∑ k : Fin 7, lamC k *
        ((∑ i : Fin 7, (v i : ℂ) * ζ ^ (k.val * (-i).val)) *
         (∑ j : Fin 7, (v j : ℂ) * ζ ^ (k.val * j.val))) =
      (7 : ℂ) * ∑ i : Fin 7, ∑ j : Fin 7, (v i : ℂ) * (v j : ℂ) * (a (j - i) : ℂ) := by
    calc ∑ k : Fin 7, lamC k *
            ((∑ i : Fin 7, (v i : ℂ) * ζ ^ (k.val * (-i).val)) *
             (∑ j : Fin 7, (v j : ℂ) * ζ ^ (k.val * j.val)))
        = ∑ k : Fin 7, ∑ d : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
            (v i : ℂ) * (v j : ℂ) * (a d : ℂ) * ζ ^ (k.val * (d + (j - i)).val) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [lamC]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpow : ζ ^ (k.val * (d + (j - i)).val) =
              ζ ^ (k.val * d.val) * (ζ ^ (k.val * (-i).val) * ζ ^ (k.val * j.val)) := by
            rw [ζ_pow_add_fin, show j - i = (-i) + j by abel, ζ_pow_add_fin]
          rw [hpow]; ring
      _ = ∑ i : Fin 7, ∑ j : Fin 7, ∑ d : Fin 7,
            (v i : ℂ) * (v j : ℂ) * (a d : ℂ) *
            (∑ k : Fin 7, ζ ^ (k.val * (d - (i - j)).val)) := by
          trans (∑ d : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7,
              (v i : ℂ) * (v j : ℂ) * (a d : ℂ) * (∑ k : Fin 7, ζ ^ (k.val * (d + (j - i)).val)))
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [show d + (j - i) = d - (i - j) by abel]
      _ = ∑ i : Fin 7, ∑ j : Fin 7, ∑ d : Fin 7,
            (v i : ℂ) * (v j : ℂ) * (a d : ℂ) * (if i - j = d then (7 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun d _ => by rw [sum_ζ_fin_sub]
      _ = (7 : ℂ) * ∑ i : Fin 7, ∑ j : Fin 7, (v i : ℂ) * (v j : ℂ) * (a (j - i) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          have : i - j = -(j - i) := by abel
          rw [this, hsym]; ring
  have hre_eq := congrArg Complex.re hC
  simp only [Complex.re_sum, hlam_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre_eq
  have hrhs_re : ((7 : ℂ) * ∑ i : Fin 7, ∑ j : Fin 7,
      (v i : ℂ) * (v j : ℂ) * (a (j - i) : ℂ)).re =
      7 * ∑ i : Fin 7, ∑ j : Fin 7, v i * v j * a (j - i) := by
    have : (7 : ℂ) * ∑ i : Fin 7, ∑ j : Fin 7, (v i : ℂ) * (v j : ℂ) * (a (j - i) : ℂ) =
        ((7 * ∑ i : Fin 7, ∑ j : Fin 7, v i * v j * a (j - i) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hlhs_eq :
      ∑ k : Fin 7,
        (a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                    a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                    a 3 * Real.cos (6 * Real.pi * k.val / 7))) *
        ((∑ j : Fin 7, v j * Real.cos (2 * Real.pi * k.val * j.val / 7)) ^ 2 +
         (∑ j : Fin 7, v j * Real.sin (2 * Real.pi * k.val * j.val / 7)) ^ 2) =
      7 * ∑ i : Fin 7, ∑ j : Fin 7, v i * v j * a (j - i) := by
    calc _ = ∑ k : Fin 7,
          (a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                      a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                      a 3 * Real.cos (6 * Real.pi * k.val / 7))) *
          ((∑ i : Fin 7, (v i : ℂ) * ζ ^ (k.val * (-i).val)) *
           (∑ j : Fin 7, (v j : ℂ) * ζ ^ (k.val * j.val))).re :=
          Finset.sum_congr rfl fun k _ => by rw [hnorm_sq]
      _ = ((7 : ℂ) * ∑ i : Fin 7, ∑ j : Fin 7, (v i : ℂ) * (v j : ℂ) * (a (j - i) : ℂ)).re := by
          simpa [Complex.re_sum, hlam_eq, Complex.mul_re] using hre_eq
      _ = 7 * ∑ i : Fin 7, ∑ j : Fin 7, v i * v j * a (j - i) := hrhs_re
  linarith

private lemma wirtinger_seven (δ : Fin 7 → ℝ) (hsum : ∑ j : Fin 7, δ j = 0) :
    4 * Real.sin (Real.pi / 7) ^ 2 * ∑ j : Fin 7, δ j ^ 2 ≤
      ∑ j : Fin 7, (δ (j + 1) - δ j) ^ 2 := by
  let a : Fin 7 → ℝ := fun d => if d = 0 then 2 else if d = 1 ∨ d = 6 then -1 else 0
  have hsym : ∀ d : Fin 7, a (-d) = a d := fun d => by
    fin_cases d <;> simp only [a]
    · simp
    · simp [show -(1 : Fin 7) = 6 by decide, show (6 : Fin 7) ≠ 0 by decide,
        show (1 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 1 by decide]
    · simp [show -(2 : Fin 7) = 5 by decide, show (5 : Fin 7) ≠ 0 by decide,
        show (2 : Fin 7) ≠ 0 by decide, show (5 : Fin 7) ≠ 1 by decide,
        show (5 : Fin 7) ≠ 6 by decide, show (2 : Fin 7) ≠ 1 by decide, show (2 : Fin 7) ≠ 6 by decide]
    · simp [show -(3 : Fin 7) = 4 by decide, show (4 : Fin 7) ≠ 0 by decide,
        show (3 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 1 by decide,
        show (4 : Fin 7) ≠ 6 by decide, show (3 : Fin 7) ≠ 1 by decide, show (3 : Fin 7) ≠ 6 by decide]
    · simp [show -(4 : Fin 7) = 3 by decide, show (3 : Fin 7) ≠ 0 by decide,
        show (4 : Fin 7) ≠ 0 by decide, show (3 : Fin 7) ≠ 1 by decide,
        show (3 : Fin 7) ≠ 6 by decide, show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 6 by decide]
    · simp [show -(5 : Fin 7) = 2 by decide, show (2 : Fin 7) ≠ 0 by decide,
        show (5 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 1 by decide,
        show (2 : Fin 7) ≠ 6 by decide, show (5 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 6 by decide]
    · simp [show -(6 : Fin 7) = 1 by decide, show (1 : Fin 7) ≠ 0 by decide,
        show (6 : Fin 7) ≠ 0 by decide, show (1 : Fin 7) ≠ 6 by decide]
  have hquad : ∑ i : Fin 7, ∑ j : Fin 7, δ i * δ j * a (j - i) =
      ∑ j : Fin 7, (δ (j + 1) - δ j) ^ 2 := by
    have hexp : ∑ j : Fin 7, (δ (j + 1) - δ j) ^ 2 =
        2 * ∑ j : Fin 7, δ j ^ 2 - 2 * ∑ j : Fin 7, δ j * δ (j + 1) := by
      have hsq : ∑ j : Fin 7, (δ (j + 1) - δ j) ^ 2 =
          ∑ j : Fin 7, δ (j + 1) ^ 2 + ∑ j : Fin 7, δ j ^ 2 - 2 * ∑ j : Fin 7, δ j * δ (j + 1) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        have : ∑ j : Fin 7, 2 * δ (j + 1) * δ j = ∑ j : Fin 7, 2 * (δ j * δ (j + 1)) :=
          Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hsh : ∑ j : Fin 7, δ (j + 1) ^ 2 = ∑ j : Fin 7, δ j ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => δ j ^ 2)
      linarith
    rw [hexp]
    have hmat : ∑ i : Fin 7, ∑ j : Fin 7, δ i * δ j * a (j - i) =
        2 * ∑ i : Fin 7, δ i ^ 2 - ∑ i : Fin 7, δ i * δ (i + 1) - ∑ i : Fin 7, δ i * δ (i + 6) := by
      have hi : ∀ i : Fin 7, ∑ j : Fin 7, δ i * δ j * a (j - i) =
          2 * δ i ^ 2 - δ i * δ (i + 1) - δ i * δ (i + 6) := fun i => by
        rw [show ∑ j : Fin 7, δ i * δ j * a (j - i) =
            ∑ d : Fin 7, δ i * δ (i + d) * a d from
          (Equiv.sum_comp (Equiv.addLeft i) (fun j => δ i * δ j * a (j - i))).symm.trans
            (Finset.sum_congr rfl fun d _ => by simp)]
        simp [Fin.sum_univ_seven, a]; ring
      simp only [hi, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hmat]
    have hrev : ∑ i : Fin 7, δ i * δ (i + 6) = ∑ i : Fin 7, δ i * δ (i + 1) := by
      have := Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun i => δ i * δ (i + 6))
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      change δ (i + 1) * δ (i + 1 + 6) = δ i * δ (i + 1)
      have h6 : (1 : Fin 7) + 6 = 0 := by decide
      rw [add_assoc, h6, add_zero, mul_comm]
    linarith
  have hparseval := circulant_parseval a hsym δ
  have hident := circulant_parseval (fun d => if d = 0 then (1 : ℝ) else 0)
    (fun d => by simp) δ
  have hquad_id : ∑ i : Fin 7, ∑ j : Fin 7, δ i * δ j * (if j - i = 0 then (1 : ℝ) else 0) =
      ∑ j : Fin 7, δ j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hquad_id] at hident
  rw [← hquad, hparseval, hident]
  have hzero_c0 : ∑ j : Fin 7, δ j * Real.cos (2 * Real.pi * (0 : Fin 7).val * j.val / 7) = 0 := by
    simpa using hsum
  have hzero_s0 : ∑ j : Fin 7, δ j * Real.sin (2 * Real.pi * (0 : Fin 7).val * j.val / 7) = 0 := by
    simp
  have hlam : ∀ k : Fin 7, k ≠ 0 →
      4 * Real.sin (Real.pi / 7) ^ 2 ≤ 2 - 2 * Real.cos (2 * Real.pi * k.val / 7) := by
    intro k hk
    have hcos_eq : 2 - 2 * Real.cos (2 * Real.pi * k.val / 7) =
        4 * Real.sin (Real.pi * k.val / 7) ^ 2 := by
      have := sin_sq_eq_half_one_sub_cos (Real.pi * k.val / 7)
      rw [show 2 * (Real.pi * k.val / 7) = 2 * Real.pi * k.val / 7 by ring] at this
      linarith
    rw [hcos_eq]
    have hle : Real.sin (Real.pi / 7) ≤ Real.sin (Real.pi * k.val / 7) := by
      fin_cases k
      · exact absurd rfl hk
      · norm_num
      · change Real.sin (Real.pi / 7) ≤ Real.sin (Real.pi * (2 : ℕ) / 7)
        rw [show Real.pi * (2 : ℕ) / 7 = 2 * Real.pi / 7 by push_cast; ring]
        linarith [sin_pi_div_seven_bounds.2, sin_two_pi_div_seven_bounds.1]
      · change Real.sin (Real.pi / 7) ≤ Real.sin (Real.pi * (3 : ℕ) / 7)
        rw [show Real.pi * (3 : ℕ) / 7 = 3 * Real.pi / 7 by push_cast; ring]
        linarith [sin_pi_div_seven_bounds.2, sin_three_pi_div_seven_bounds.1]
      · change Real.sin (Real.pi / 7) ≤ Real.sin (Real.pi * (4 : ℕ) / 7)
        rw [show Real.pi * (4 : ℕ) / 7 = Real.pi - 3 * Real.pi / 7 by push_cast; ring, Real.sin_pi_sub]
        linarith [sin_pi_div_seven_bounds.2, sin_three_pi_div_seven_bounds.1]
      · change Real.sin (Real.pi / 7) ≤ Real.sin (Real.pi * (5 : ℕ) / 7)
        rw [show Real.pi * (5 : ℕ) / 7 = Real.pi - 2 * Real.pi / 7 by push_cast; ring, Real.sin_pi_sub]
        linarith [sin_pi_div_seven_bounds.2, sin_two_pi_div_seven_bounds.1]
      · change Real.sin (Real.pi / 7) ≤ Real.sin (Real.pi * (6 : ℕ) / 7)
        rw [show Real.pi * (6 : ℕ) / 7 = Real.pi - Real.pi / 7 by push_cast; ring, Real.sin_pi_sub]
    have hpos := sin_pi_div_seven_pos
    nlinarith
  have hterm : ∀ k : Fin 7,
      a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                 a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                 a 3 * Real.cos (6 * Real.pi * k.val / 7)) =
      2 - 2 * Real.cos (2 * Real.pi * k.val / 7) := fun k => by
    have ha0 : a 0 = 2 := by simp [a]
    have ha1 : a 1 = -1 := by simp [a]
    have ha2 : a 2 = 0 := by simp [a]
    have ha3 : a 3 = 0 := by simp [a]
    rw [ha0, ha1, ha2, ha3]; ring
  have hid : ∀ k : Fin 7,
      (if (0 : Fin 7) = 0 then (1 : ℝ) else 0) +
      2 * ((if (1 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * k.val / 7) +
           (if (2 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (4 * Real.pi * k.val / 7) +
           (if (3 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (6 * Real.pi * k.val / 7)) = 1 := by
    intro k
    simp [show (1 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 0 by decide,
      show (3 : Fin 7) ≠ 0 by decide]
  let S : Fin 7 → ℝ := fun k =>
    (∑ j : Fin 7, δ j * Real.cos (2 * Real.pi * k.val * j.val / 7)) ^ 2 +
    (∑ j : Fin 7, δ j * Real.sin (2 * Real.pi * k.val * j.val / 7)) ^ 2
  have hS_nn : ∀ k : Fin 7, 0 ≤ S k := fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS0 : S 0 = 0 := by simp only [S, hzero_c0, hzero_s0]; norm_num
  have hpt : ∀ k : Fin 7,
      4 * Real.sin (Real.pi / 7) ^ 2 *
        (((if (0 : Fin 7) = 0 then (1 : ℝ) else 0) +
          2 * ((if (1 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * k.val / 7) +
               (if (2 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (4 * Real.pi * k.val / 7) +
               (if (3 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (6 * Real.pi * k.val / 7))) * S k) ≤
      (a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                  a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                  a 3 * Real.cos (6 * Real.pi * k.val / 7))) * S k := fun k => by
    rw [hid k, one_mul, hterm k]
    by_cases hk : k = 0
    · subst hk; simp [hS0]
    · exact mul_le_mul_of_nonneg_right (hlam k hk) (hS_nn k)
  have hstep := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun k _ => hpt k)
    (by norm_num : (0 : ℝ) ≤ 1 / 7)
  have hmul_in : 4 * Real.sin (Real.pi / 7) ^ 2 *
      ((1 / 7 : ℝ) * ∑ k : Fin 7,
        ((if (0 : Fin 7) = 0 then (1 : ℝ) else 0) +
         2 * ((if (1 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * k.val / 7) +
              (if (2 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (4 * Real.pi * k.val / 7) +
              (if (3 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (6 * Real.pi * k.val / 7))) * S k) =
      (1 / 7 : ℝ) * ∑ k : Fin 7,
        4 * Real.sin (Real.pi / 7) ^ 2 *
          (((if (0 : Fin 7) = 0 then (1 : ℝ) else 0) +
            2 * ((if (1 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * k.val / 7) +
                 (if (2 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (4 * Real.pi * k.val / 7) +
                 (if (3 : Fin 7) = 0 then (1 : ℝ) else 0) * Real.cos (6 * Real.pi * k.val / 7))) * S k) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact le_trans (le_of_eq hmul_in) hstep

private lemma com_norm_sq_le (θ : Fin 7 → ℝ) :
    (∑ j : Fin 7, Real.cos (θ j)) ^ 2 + (∑ j : Fin 7, Real.sin (θ j)) ^ 2 ≤
      7 * ∑ j : Fin 7, (θ j - 2 * Real.pi * (j.val : ℝ) / 7) ^ 2 := by
  let δ : Fin 7 → ℝ := fun j => θ j - 2 * Real.pi * (j.val : ℝ) / 7
  let dx : Fin 7 → ℝ := fun j => Real.cos (θ j) - Real.cos (2 * Real.pi * (j.val : ℝ) / 7)
  let dy : Fin 7 → ℝ := fun j => Real.sin (θ j) - Real.sin (2 * Real.pi * (j.val : ℝ) / 7)
  have hcx : ∑ j : Fin 7, Real.cos (θ j) = ∑ j : Fin 7, dx j := by
    simp [dx, Finset.sum_sub_distrib, sum_cos_reg7]
  have hsy : ∑ j : Fin 7, Real.sin (θ j) = ∑ j : Fin 7, dy j := by
    simp [dy, Finset.sum_sub_distrib, sum_sin_reg7]
  have hdist : ∀ j : Fin 7, dx j ^ 2 + dy j ^ 2 ≤ δ j ^ 2 := fun j => by
    have h1 : dx j ^ 2 + dy j ^ 2 = 2 - 2 * Real.cos (δ j) := by
      simp only [dx, dy, δ]
      have hcd := Real.cos_sub (θ j) (2 * Real.pi * (j.val : ℝ) / 7)
      nlinarith [Real.sin_sq_add_cos_sq (θ j), Real.sin_sq_add_cos_sq (2 * Real.pi * (j.val : ℝ) / 7)]
    rw [h1]
    have h2 : 2 - 2 * Real.cos (δ j) = 4 * Real.sin (δ j / 2) ^ 2 := by
      have := sin_sq_eq_half_one_sub_cos (δ j / 2)
      rw [show 2 * (δ j / 2) = δ j by ring] at this
      linarith
    rw [h2]
    have hs : |Real.sin (δ j / 2)| ≤ |δ j / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (δ j / 2) ^ 2 ≤ (δ j / 2) ^ 2 := by
      have h1 := mul_self_le_mul_self (abs_nonneg _) hs
      simpa only [← sq, sq_abs] using h1
    linarith
  have hnorm_le : Real.sqrt ((∑ j : Fin 7, dx j) ^ 2 + (∑ j : Fin 7, dy j) ^ 2) ≤
      ∑ j : Fin 7, Real.sqrt (dx j ^ 2 + dy j ^ 2) := by
    have hsq : (∑ j : Fin 7, dx j) ^ 2 + (∑ j : Fin 7, dy j) ^ 2 ≤
        (∑ j : Fin 7, Real.sqrt (dx j ^ 2 + dy j ^ 2)) ^ 2 := by
      have hpair : ∀ i j : Fin 7,
          dx i * dx j + dy i * dy j ≤
          Real.sqrt (dx i ^ 2 + dy i ^ 2) * Real.sqrt (dx j ^ 2 + dy j ^ 2) := fun i j => by
        by_cases hneg : dx i * dx j + dy i * dy j ≤ 0
        · exact hneg.trans (by positivity)
        · push Not at hneg
          have hcs : (dx i * dx j + dy i * dy j) ^ 2 ≤
              (dx i ^ 2 + dy i ^ 2) * (dx j ^ 2 + dy j ^ 2) := by
            nlinarith [sq_nonneg (dx i * dy j - dy i * dx j)]
          have hmul : (Real.sqrt (dx i ^ 2 + dy i ^ 2) * Real.sqrt (dx j ^ 2 + dy j ^ 2)) ^ 2 =
              (dx i ^ 2 + dy i ^ 2) * (dx j ^ 2 + dy j ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hrhs_nn : 0 ≤ Real.sqrt (dx i ^ 2 + dy i ^ 2) * Real.sqrt (dx j ^ 2 + dy j ^ 2) := by
            positivity
          by_contra hgt; push Not at hgt
          have : (Real.sqrt (dx i ^ 2 + dy i ^ 2) * Real.sqrt (dx j ^ 2 + dy j ^ 2)) ^ 2 <
              (dx i * dx j + dy i * dy j) ^ 2 := by nlinarith
          linarith
      calc (∑ j : Fin 7, dx j) ^ 2 + (∑ j : Fin 7, dy j) ^ 2
          = ∑ i : Fin 7, ∑ j : Fin 7, (dx i * dx j + dy i * dy j) := by
            simp only [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.sum_comm]
        _ ≤ ∑ i : Fin 7, ∑ j : Fin 7,
              Real.sqrt (dx i ^ 2 + dy i ^ 2) * Real.sqrt (dx j ^ 2 + dy j ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
        _ = (∑ j : Fin 7, Real.sqrt (dx j ^ 2 + dy j ^ 2)) ^ 2 := by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, hsq⟩
  have hsum_le : ∑ j : Fin 7, Real.sqrt (dx j ^ 2 + dy j ^ 2) ≤ ∑ j : Fin 7, |δ j| :=
    Finset.sum_le_sum fun j _ =>
      Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by simpa [sq_abs] using hdist j⟩
  have hcs7 : (∑ j : Fin 7, |δ j|) ^ 2 ≤ 7 * ∑ j : Fin 7, δ j ^ 2 := by
    have hvar : 0 ≤ ∑ i : Fin 7, ∑ j : Fin 7, (|δ i| - |δ j|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin 7, ∑ j : Fin 7, (|δ i| - |δ j|) ^ 2 =
        14 * ∑ j : Fin 7, δ j ^ 2 - 2 * (∑ j : Fin 7, |δ j|) ^ 2 := by
      have h1 : ∀ i j : Fin 7, (|δ i| - |δ j|) ^ 2 = δ i ^ 2 + δ j ^ 2 - 2 * (|δ i| * |δ j|) :=
        fun i j => by rw [sub_sq, sq_abs, sq_abs]; ring
      have hs1 : ∑ i : Fin 7, ∑ j : Fin 7, (δ i ^ 2 + δ j ^ 2) = 14 * ∑ j : Fin 7, δ j ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← Finset.mul_sum]; push_cast; ring
      have hs2 : ∑ i : Fin 7, ∑ j : Fin 7, (|δ i| * |δ j|) = (∑ j : Fin 7, |δ j|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      calc ∑ i : Fin 7, ∑ j : Fin 7, (|δ i| - |δ j|) ^ 2
          = (∑ i : Fin 7, ∑ j : Fin 7, (δ i ^ 2 + δ j ^ 2)) -
            2 * (∑ i : Fin 7, ∑ j : Fin 7, (|δ i| * |δ j|)) := by
            simp only [h1, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = 14 * ∑ j : Fin 7, δ j ^ 2 - 2 * (∑ j : Fin 7, |δ j|) ^ 2 := by rw [hs1, hs2]
    linarith
  rw [hcx, hsy]
  set sx := ∑ j : Fin 7, dx j
  set sy := ∑ j : Fin 7, dy j
  set sd := ∑ j : Fin 7, |δ j|
  have h1 : Real.sqrt (sx ^ 2 + sy ^ 2) ≤ sd := hnorm_le.trans hsum_le
  have hsq1 : sx ^ 2 + sy ^ 2 ≤ sd ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (sx ^ 2 + sy ^ 2) := Real.sqrt_nonneg _
    have hs := mul_self_le_mul_self hnn h1
    rw [← sq, ← sq, Real.sq_sqrt (add_nonneg (sq_nonneg sx) (sq_nonneg sy))] at hs
    exact hs
  exact hsq1.trans hcs7

-- ============================================================================
-- Part 3: Kernels φ_K, h_K, convexity of φ_16, quadratic lower bound, AM-GM
-- ============================================================================

private noncomputable def hK (K r : ℝ) : ℝ := 1 / r + r ^ 2 / K

private noncomputable def phiK (K t : ℝ) : ℝ :=
  1 / (2 * Real.sin (t / 2)) + (2 - 2 * Real.cos t) / K

private noncomputable def phi16 (t : ℝ) : ℝ :=
  1 / (2 * Real.sin (t / 2)) + (1 - Real.cos t) / 8

private noncomputable def phi16' (t : ℝ) : ℝ :=
  -Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 2) + Real.sin t / 8

private noncomputable def phi16'' (t : ℝ) : ℝ :=
  (2 - Real.sin (t / 2) ^ 2) / (8 * Real.sin (t / 2) ^ 3) + Real.cos t / 8

private lemma phiK_16_eq (t : ℝ) : phiK 16 t = phi16 t := by
  simp [phiK, phi16]; ring

private lemma chord_sq (a b : ℝ) :
    (Real.cos b - Real.cos a) ^ 2 + (Real.sin b - Real.sin a) ^ 2 =
      2 - 2 * Real.cos (b - a) := by
  have := Real.cos_sub b a
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private lemma chord_eq_two_sin (t : ℝ) (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.sqrt (2 - 2 * Real.cos t) = 2 * Real.sin (t / 2) := by
  have hspos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hsq : 2 - 2 * Real.cos t = (2 * Real.sin (t / 2)) ^ 2 := by
    have := sin_sq_eq_half_one_sub_cos (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith
  rw [hsq, Real.sqrt_sq (by linarith)]

private lemma hK_eq_phiK (K t : ℝ) (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    hK K (Real.sqrt (2 - 2 * Real.cos t)) = phiK K t := by
  have hch := chord_eq_two_sin t ht
  have hnn : 0 ≤ 2 - 2 * Real.cos t := by linarith [Real.cos_le_one t]
  rw [hK, Real.sq_sqrt hnn, hch, phiK]

private lemma hasDerivAt_phi16 {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt phi16 (phi16' t) t := by
  have hspos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hne : 2 * Real.sin (t / 2) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hsin : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2)) (Real.cos (t / 2)) t := by
    have h1 := ((Real.hasDerivAt_sin (t / 2)).comp t hlin).const_mul 2
    rwa [show 2 * (Real.cos (t / 2) * (1 / 2)) = Real.cos (t / 2) by ring] at h1
  have hpart1 : HasDerivAt (fun x : ℝ => 1 / (2 * Real.sin (x / 2)))
      (-Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).div hsin hne
    have hder : (0 * (2 * Real.sin (t / 2)) - 1 * Real.cos (t / 2)) / (2 * Real.sin (t / 2)) ^ 2 =
        -Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 2) := by ring
    rwa [hder] at h1
  have hpart2 : HasDerivAt (fun x : ℝ => (1 - Real.cos x) / 8) (Real.sin t / 8) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div_const 8
    rwa [show (0 - -Real.sin t) / 8 = Real.sin t / 8 by ring] at h1
  exact hpart1.add hpart2

private lemma hasDerivAt_phi16' {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt phi16' (phi16'' t) t := by
  have hspos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hne : 4 * Real.sin (t / 2) ^ 2 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hnum : HasDerivAt (fun x : ℝ => -Real.cos (x / 2)) (Real.sin (t / 2) / 2) t := by
    have h1 := ((Real.hasDerivAt_cos (t / 2)).comp t hlin).neg
    rwa [show -(-Real.sin (t / 2) * (1 / 2)) = Real.sin (t / 2) / 2 by ring] at h1
  have hden : HasDerivAt (fun x : ℝ => 4 * Real.sin (x / 2) ^ 2)
      (4 * Real.sin (t / 2) * Real.cos (t / 2)) t := by
    have h0 := (Real.hasDerivAt_sin (t / 2)).comp t hlin
    have h1 := (h0.mul h0).const_mul 4
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · change 4 * Real.sin (x / 2) ^ 2 = 4 * (Real.sin (x / 2) * Real.sin (x / 2)); ring
    · change 4 * (Real.cos (t / 2) * (1 / 2) * Real.sin (t / 2) +
        Real.sin (t / 2) * (Real.cos (t / 2) * (1 / 2))) =
        4 * Real.sin (t / 2) * Real.cos (t / 2); ring
  have hpart1 : HasDerivAt (fun x : ℝ => -Real.cos (x / 2) / (4 * Real.sin (x / 2) ^ 2))
      ((2 - Real.sin (t / 2) ^ 2) / (8 * Real.sin (t / 2) ^ 3)) t := by
    have h1 := hnum.div hden hne
    have hder : ((Real.sin (t / 2) / 2) * (4 * Real.sin (t / 2) ^ 2) -
        (-Real.cos (t / 2)) * (4 * Real.sin (t / 2) * Real.cos (t / 2))) /
        (4 * Real.sin (t / 2) ^ 2) ^ 2 =
        (2 - Real.sin (t / 2) ^ 2) / (8 * Real.sin (t / 2) ^ 3) := by
      have hne_s : Real.sin (t / 2) ≠ 0 := hspos.ne'
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    rwa [hder] at h1
  have hpart2 : HasDerivAt (fun x : ℝ => Real.sin x / 8) (Real.cos t / 8) t :=
    (Real.hasDerivAt_sin t).div_const 8
  exact hpart1.add hpart2

private lemma phi16''_eq_poly {t : ℝ} (hs : Real.sin (t / 2) ≠ 0) :
    phi16'' t = (1 - Real.sin (t / 2)) *
        (2 + 2 * Real.sin (t / 2) + Real.sin (t / 2) ^ 2 +
         2 * Real.sin (t / 2) ^ 3 + 2 * Real.sin (t / 2) ^ 4) /
      (8 * Real.sin (t / 2) ^ 3) := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := sin_sq_eq_half_one_sub_cos (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith
  simp only [phi16'', hcos]
  field_simp; ring

private lemma phi16''_nonneg {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) : 0 ≤ phi16'' t := by
  have hspos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hsle : Real.sin (t / 2) ≤ 1 := Real.sin_le_one _
  rw [phi16''_eq_poly hspos.ne']
  apply div_nonneg _ (by positivity)
  have h1 : 0 ≤ 1 - Real.sin (t / 2) := by linarith
  have h2 : 0 ≤ 2 + 2 * Real.sin (t / 2) + Real.sin (t / 2) ^ 2 +
      2 * Real.sin (t / 2) ^ 3 + 2 * Real.sin (t / 2) ^ 4 := by positivity
  exact mul_nonneg h1 h2

private lemma phi16'_monotoneOn : MonotoneOn phi16' (Set.Ioo 0 (2 * Real.pi)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 (2 * Real.pi))
  · exact (fun t ht => (hasDerivAt_phi16' ht).continuousAt.continuousWithinAt)
  · intro t ht; exact (hasDerivAt_phi16' (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_phi16' (interior_subset ht)).deriv]
    exact phi16''_nonneg (interior_subset ht)

private lemma phi16_tangent_le {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 (2 * Real.pi)) (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    phi16 t₀ + phi16' t₀ * (t - t₀) ≤ phi16 t := by
  let g : ℝ → ℝ := fun x => phi16 x - phi16 t₀ - phi16' t₀ * (x - t₀)
  have hdg : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt g (phi16' x - phi16' t₀) x := fun x hx => by
    have h1 := hasDerivAt_phi16 hx
    have h2 := ((hasDerivAt_id x).sub_const t₀).const_mul (phi16' t₀)
    have h3 := (h1.sub_const (phi16 t₀)).sub h2
    rwa [show phi16' x - phi16' t₀ * 1 = phi16' x - phi16' t₀ by ring] at h3
  have hg0 : g t₀ = 0 := by simp [g]
  suffices 0 ≤ g t by simp only [g] at this; linarith
  rcases le_total t₀ t with hle | hle
  · have hmono : MonotoneOn g (Set.Icc t₀ t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
      · exact fun x hx => (hdg x ⟨by linarith [ht₀.1, hx.1], by linarith [ht.2, hx.2]⟩).continuousAt.continuousWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [ht₀.1, (interior_subset hx).1], by linarith [ht.2, (interior_subset hx).2]⟩
        exact (hdg x hxm).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [ht₀.1, (interior_subset hx).1], by linarith [ht.2, (interior_subset hx).2]⟩
        rw [(hdg x hxm).deriv]
        exact sub_nonneg.mpr (phi16'_monotoneOn ht₀ hxm (interior_subset hx).1)
    rw [← hg0]
    exact hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  · have hanti : AntitoneOn g (Set.Icc t t₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
      · exact fun x hx => (hdg x ⟨by linarith [ht.1, hx.1], by linarith [ht₀.2, hx.2]⟩).continuousAt.continuousWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [ht.1, (interior_subset hx).1], by linarith [ht₀.2, (interior_subset hx).2]⟩
        exact (hdg x hxm).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [ht.1, (interior_subset hx).1], by linarith [ht₀.2, (interior_subset hx).2]⟩
        rw [(hdg x hxm).deriv]
        exact sub_nonpos.mpr (phi16'_monotoneOn hxm ht₀ (interior_subset hx).2)
    rw [← hg0]
    exact hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

private lemma phi16''_ge_two_fifths {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) (hs : Real.sin (t / 2) ≤ 3 / 4) :
    (2 / 5 : ℝ) ≤ phi16'' t := by
  have hspos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := sin_sq_eq_half_one_sub_cos (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith
  set s := Real.sin (t / 2)
  have hnum : 0 ≤ 2 - s ^ 2 - (11 / 5) * s ^ 3 - 2 * s ^ 5 := by
    have hs2 : s ^ 2 ≤ 9 / 16 := by nlinarith
    have hs3 : s ^ 3 ≤ 27 / 64 := by nlinarith
    have hs5 : s ^ 5 ≤ 243 / 1024 := by nlinarith
    linarith
  have hs_eq : phi16'' t - 2 / 5 = (2 - s ^ 2 - (11 / 5) * s ^ 3 - 2 * s ^ 5) / (8 * s ^ 3) := by
    simp only [phi16'', hcos]
    have hne : s ≠ 0 := hspos.ne'
    change (2 - s ^ 2) / (8 * s ^ 3) + (1 - 2 * s ^ 2) / 8 - 2 / 5 =
        (2 - s ^ 2 - (11 / 5) * s ^ 3 - 2 * s ^ 5) / (8 * s ^ 3)
    field_simp; ring
  have hnn : 0 ≤ phi16'' t - 2 / 5 := by rw [hs_eq]; exact div_nonneg hnum (by positivity)
  linarith

private lemma sin_half_le_three_fourths_of_Ioc {t : ℝ}
    (ht1 : 0 < t) (ht2 : t ≤ Real.pi / 2) : Real.sin (t / 2) ≤ 3 / 4 := by
  have hle : Real.sin (t / 2) ≤ Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith)
  rw [Real.sin_pi_div_four] at hle
  have hsqrt : Real.sqrt 2 / 2 ≤ 3 / 4 := by
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  linarith

private lemma h16_min_ge_three_fourths {r : ℝ} (hr : 0 < r) : (3 / 4 : ℝ) ≤ hK 16 r := by
  have : hK 16 r - 3 / 4 = (r - 2) ^ 2 * (r + 4) / (16 * r) := by
    simp only [hK]; field_simp; ring
  have hnn : 0 ≤ (r - 2) ^ 2 * (r + 4) / (16 * r) := by positivity
  linarith

private lemma phi16_ge_three_fourths {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    (3 / 4 : ℝ) ≤ phi16 t := by
  rw [← phiK_16_eq, ← hK_eq_phiK 16 t ht]
  apply h16_min_ge_three_fourths
  have hch := chord_eq_two_sin t ht
  rw [hch]
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))

private lemma phi16_t1_bounds :
    (1199 / 1000 : ℝ) < phi16 (2 * Real.pi / 7) ∧
    phi16 (2 * Real.pi / 7) < (1200 / 1000 : ℝ) := by
  rcases sin_pi_div_seven_bounds with ⟨hsl, hsr⟩
  have hcos : Real.cos (2 * Real.pi / 7) = 1 - 2 * Real.sin (Real.pi / 7) ^ 2 := by
    have := sin_sq_eq_half_one_sub_cos (Real.pi / 7)
    rw [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at this; linarith
  have hphi : phi16 (2 * Real.pi / 7) =
      1 / (2 * Real.sin (Real.pi / 7)) + Real.sin (Real.pi / 7) ^ 2 / 4 := by
    simp only [phi16, show (2 * Real.pi / 7) / 2 = Real.pi / 7 by ring, hcos]; ring
  rw [hphi]
  have hspos := sin_pi_div_seven_pos
  have hinv_lo : (1 / (2 * (43390 / 100000 : ℝ))) < 1 / (2 * Real.sin (Real.pi / 7)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hinv_hi : 1 / (2 * Real.sin (Real.pi / 7)) < (1 / (2 * (43387 / 100000 : ℝ))) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor <;> nlinarith

private lemma phi16'_t1_bounds :
    (-1100 / 1000 : ℝ) < phi16' (2 * Real.pi / 7) ∧
    phi16' (2 * Real.pi / 7) < (-1097 / 1000 : ℝ) := by
  rcases sin_pi_div_seven_bounds with ⟨hsl, hsr⟩
  rcases cos_two_pi_div_seven_bounds with ⟨hcl, hcr⟩
  have hc_pos : 0 < Real.cos (Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_sq : Real.cos (Real.pi / 7) ^ 2 = 1 - Real.sin (Real.pi / 7) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 7)]
  have hc_lo : (90095 / 100000 : ℝ) < Real.cos (Real.pi / 7) := by nlinarith
  have hc_hi : Real.cos (Real.pi / 7) < (90099 / 100000 : ℝ) := by nlinarith
  have hs2 : Real.sin (2 * Real.pi / 7) = 2 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) := by
    have := Real.sin_two_mul (Real.pi / 7)
    rwa [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at this
  have hphi' : phi16' (2 * Real.pi / 7) =
      -Real.cos (Real.pi / 7) / (4 * Real.sin (Real.pi / 7) ^ 2) +
      Real.sin (2 * Real.pi / 7) / 8 := by
    simp only [phi16', show (2 * Real.pi / 7) / 2 = Real.pi / 7 by ring]
  rw [hphi', hs2]
  have hspos := sin_pi_div_seven_pos
  have hdiv_lo : Real.cos (Real.pi / 7) / (4 * Real.sin (Real.pi / 7) ^ 2) <
      (90099 / 100000 : ℝ) / (4 * (43387 / 100000 : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiv_hi : (90095 / 100000 : ℝ) / (4 * (43390 / 100000 : ℝ) ^ 2) <
      Real.cos (Real.pi / 7) / (4 * Real.sin (Real.pi / 7) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hprod_lo : (43387 / 100000 : ℝ) * (90095 / 100000) < Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) := by
    nlinarith
  have hprod_hi : Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) < (43390 / 100000 : ℝ) * (90099 / 100000) := by
    nlinarith
  have hnum_lo : -(1100 / 1000 : ℝ) <
      -((90099 / 100000 : ℝ) / (4 * (43387 / 100000 : ℝ) ^ 2)) +
      2 * ((43387 / 100000 : ℝ) * (90095 / 100000)) / 8 := by norm_num
  have hnum_hi : -((90095 / 100000 : ℝ) / (4 * (43390 / 100000 : ℝ) ^ 2)) +
      2 * ((43390 / 100000 : ℝ) * (90099 / 100000)) / 8 < (-1097 / 1000 : ℝ) := by norm_num
  have hrew : 2 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) / 8 =
      2 * (Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)) / 8 := by ring
  rw [hrew, neg_div]
  constructor
  · have h1 : -((90099 / 100000 : ℝ) / (4 * (43387 / 100000 : ℝ) ^ 2)) <
        -Real.cos (Real.pi / 7) / (4 * Real.sin (Real.pi / 7) ^ 2) := by
      rw [neg_div]; exact neg_lt_neg hdiv_lo
    have h2 : 2 * ((43387 / 100000 : ℝ) * (90095 / 100000)) / 8 <
        2 * (Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)) / 8 := by linarith [hprod_lo]
    exact lt_trans hnum_lo (add_lt_add h1 h2)
  · have h1 : -Real.cos (Real.pi / 7) / (4 * Real.sin (Real.pi / 7) ^ 2) <
        -((90095 / 100000 : ℝ) / (4 * (43390 / 100000 : ℝ) ^ 2)) := by
      rw [neg_div]; exact neg_lt_neg hdiv_hi
    have h2 : 2 * (Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7)) / 8 <
        2 * ((43390 / 100000 : ℝ) * (90099 / 100000)) / 8 := by linarith [hprod_hi]
    exact lt_trans (add_lt_add h1 h2) hnum_hi

private lemma phi16_quad_lb_r3 {t : ℝ} (ht1 : 3 * Real.pi / 2 < t) (ht2 : t < 2 * Real.pi) :
    phi16 (2 * Real.pi / 7) + phi16' (2 * Real.pi / 7) * (t - 2 * Real.pi / 7) +
      (1 / 5 : ℝ) * (t - 2 * Real.pi / 7) ^ 2 ≤ phi16 t := by
  let t₁ : ℝ := 2 * Real.pi / 7
  let p₀ : ℝ := phi16 t₁
  let p₁ : ℝ := phi16' t₁
  let h : ℝ → ℝ := fun x => phi16 x - p₀ - p₁ * (x - t₁) - (1 / 5 : ℝ) * (x - t₁) ^ 2
  let h' : ℝ → ℝ := fun x => phi16' x - p₁ - (2 / 5 : ℝ) * (x - t₁)
  suffices 0 ≤ h t by
    change 0 ≤ phi16 t - phi16 (2 * Real.pi / 7) - phi16' (2 * Real.pi / 7) * (t - 2 * Real.pi / 7) -
      (1 / 5 : ℝ) * (t - 2 * Real.pi / 7) ^ 2 at this
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  rcases phi16_t1_bounds with ⟨hp0_lo, hp0_hi⟩
  rcases phi16'_t1_bounds with ⟨hp1_lo, hp1_hi⟩
  have hdh : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt h (h' x) x := fun x hx => by
    have h1 := hasDerivAt_phi16 hx
    have hlin := (hasDerivAt_id x).sub_const t₁
    have h2 := hlin.const_mul p₁
    have h3 := (hlin.mul hlin).const_mul (1 / 5 : ℝ)
    have h4 := ((h1.sub_const p₀).sub h2).sub h3
    refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · change phi16 y - p₀ - p₁ * (y - t₁) - (1 / 5 : ℝ) * (y - t₁) ^ 2 =
        phi16 y - p₀ - p₁ * (y - t₁) - (1 / 5 : ℝ) * ((y - t₁) * (y - t₁)); ring
    · change phi16' x - p₁ * 1 - (1 / 5 : ℝ) * (1 * (x - t₁) + (x - t₁) * 1) =
        phi16' x - p₁ - (2 / 5 : ℝ) * (x - t₁); ring
  have hdh' : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt h' (phi16'' x - 2 / 5) x := fun x hx => by
    have h1 := hasDerivAt_phi16' hx
    have h2 := ((hasDerivAt_id x).sub_const t₁).const_mul (2 / 5 : ℝ)
    have h3 := (h1.sub_const p₁).sub h2
    rwa [show phi16'' x - (2 / 5 : ℝ) * 1 = phi16'' x - 2 / 5 by ring] at h3
  have hsin_le : ∀ x : ℝ, 3 * Real.pi / 2 ≤ x → x < 2 * Real.pi →
      Real.sin (x / 2) ≤ 3 / 4 := fun x hx1 hx2 => by
    have hrew : Real.sin (x / 2) = Real.sin ((2 * Real.pi - x) / 2) := by
      rw [show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
    rw [hrew]
    exact sin_half_le_three_fourths_of_Ioc (by linarith) (by linarith)
  have hh'_le : ∀ a b : ℝ, 3 * Real.pi / 2 ≤ a → a ≤ b → b < 2 * Real.pi → h' a ≤ h' b := by
    intro a b ha hab hb
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hmem : ∀ x ∈ Set.Icc a b, x ∈ Set.Ioo 0 (2 * Real.pi) := fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rcases exists_deriv_eq_slope h' hlt
        (fun x hx => (hdh' x (hmem x hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hdh' x (hmem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt)
        with ⟨c, hc, hslope⟩
      have hdc := (hdh' c (hmem c ⟨hc.1.le, hc.2.le⟩)).deriv
      have hge := phi16''_ge_two_fifths (hmem c ⟨hc.1.le, hc.2.le⟩)
        (hsin_le c (by linarith [hc.1]) (by linarith [hc.2]))
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have heq := (div_eq_iff hpos.ne').mp hslope.symm
      nlinarith
  let ts : ℝ := 5 * Real.pi / 3
  have hts_lo : 3 * Real.pi / 2 ≤ ts := by simp only [ts]; linarith
  have hts_hi : ts < 2 * Real.pi := by simp only [ts]; linarith
  have htan : h ts + h' ts * (t - ts) ≤ h t := by
    let g : ℝ → ℝ := fun x => h x - h ts - h' ts * (x - ts)
    have hdg : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt g (h' x - h' ts) x := fun x hx => by
      have hg1 := hdh x hx
      have hg2 := ((hasDerivAt_id x).sub_const ts).const_mul (h' ts)
      have hg3 := (hg1.sub_const (h ts)).sub hg2
      rwa [show h' x - h' ts * 1 = h' x - h' ts by ring] at hg3
    suffices 0 ≤ g t by simp only [g] at this; linarith
    rcases le_total ts t with hle | hle
    · rcases hle.eq_or_lt with rfl | hlt
      · simp [g]
      · have hmem : ∀ x ∈ Set.Icc ts t, x ∈ Set.Ioo 0 (2 * Real.pi) := fun x hx =>
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rcases exists_deriv_eq_slope g hlt
          (fun x hx => (hdg x (hmem x hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hdg x (hmem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt)
          with ⟨c, hc, hslope⟩
        have hdc := (hdg c (hmem c ⟨hc.1.le, hc.2.le⟩)).deriv
        have hge := hh'_le ts c hts_lo hc.1.le (by linarith [hc.2])
        have hg0 : g ts = 0 := by simp [g]
        rw [hg0, sub_zero, hdc] at hslope
        have hpos : 0 < t - ts := sub_pos.mpr hlt
        have heq := (div_eq_iff hpos.ne').mp hslope.symm
        nlinarith
    · rcases hle.eq_or_lt with rfl | hlt
      · simp [g]
      · have hmem : ∀ x ∈ Set.Icc t ts, x ∈ Set.Ioo 0 (2 * Real.pi) := fun x hx =>
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rcases exists_deriv_eq_slope g hlt
          (fun x hx => (hdg x (hmem x hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hdg x (hmem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt)
          with ⟨c, hc, hslope⟩
        have hdc := (hdg c (hmem c ⟨hc.1.le, hc.2.le⟩)).deriv
        have hle' := hh'_le c ts (by linarith [hc.1]) hc.2.le hts_hi
        have hg0 : g ts = 0 := by simp [g]
        rw [hg0, zero_sub, hdc] at hslope
        have hpos : 0 < ts - t := sub_pos.mpr hlt
        have heq := (div_eq_iff hpos.ne').mp hslope.symm
        nlinarith
  have hphi_ts : phi16 ts = 17 / 16 := by
    have hs : Real.sin (ts / 2) = 1 / 2 := by
      rw [show ts / 2 = Real.pi - Real.pi / 6 by simp only [ts]; ring,
        Real.sin_pi_sub, Real.sin_pi_div_six]
    have hc : Real.cos ts = 1 / 2 := by
      rw [show ts = 2 * Real.pi - Real.pi / 3 by simp only [ts]; ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
    simp only [phi16, hs, hc]; norm_num
  have hphi'_ts : phi16' ts = 7 * Real.sqrt 3 / 16 := by
    have hs : Real.sin (ts / 2) = 1 / 2 := by
      rw [show ts / 2 = Real.pi - Real.pi / 6 by simp only [ts]; ring,
        Real.sin_pi_sub, Real.sin_pi_div_six]
    have hc : Real.cos (ts / 2) = -Real.sqrt 3 / 2 := by
      rw [show ts / 2 = Real.pi - Real.pi / 6 by simp only [ts]; ring,
        Real.cos_pi_sub, Real.cos_pi_div_six]; ring
    have hst : Real.sin ts = -Real.sqrt 3 / 2 := by
      rw [show ts = 2 * Real.pi - Real.pi / 3 by simp only [ts]; ring,
        Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
    simp only [phi16', hs, hc, hst]; ring
  have hsq3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (174 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hht : 0 ≤ h ts + h' ts * (t - ts) := by
    simp only [h, h', hphi_ts, hphi'_ts, ts, t₁, p₀, p₁]
    have hd_lo : -(Real.pi / 6) ≤ t - 5 * Real.pi / 3 := by linarith
    have hd_hi : t - 5 * Real.pi / 3 ≤ Real.pi / 3 := by linarith
    nlinarith
  linarith

private lemma phi16_quad_lb {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    phi16 (2 * Real.pi / 7) + phi16' (2 * Real.pi / 7) * (t - 2 * Real.pi / 7) +
      (1 / 5 : ℝ) * (t - 2 * Real.pi / 7) ^ 2 ≤ phi16 t := by
  set t₁ : ℝ := 2 * Real.pi / 7
  set p₀ : ℝ := phi16 t₁
  set p₁ : ℝ := phi16' t₁
  let h : ℝ → ℝ := fun x => phi16 x - p₀ - p₁ * (x - t₁) - (1 / 5 : ℝ) * (x - t₁) ^ 2
  let h' : ℝ → ℝ := fun x => phi16' x - p₁ - (2 / 5 : ℝ) * (x - t₁)
  suffices 0 ≤ h t by
    change 0 ≤ phi16 t - p₀ - p₁ * (t - t₁) - (1 / 5 : ℝ) * (t - t₁) ^ 2 at this
    linarith
  have hdh : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt h (h' x) x := fun x hx => by
    have h1 := hasDerivAt_phi16 hx
    have hlin := (hasDerivAt_id x).sub_const t₁
    have h2 := hlin.const_mul p₁
    have h3 := (hlin.mul hlin).const_mul (1 / 5 : ℝ)
    have h4 := ((h1.sub_const p₀).sub h2).sub h3
    refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · change phi16 y - p₀ - p₁ * (y - t₁) - (1 / 5 : ℝ) * (y - t₁) ^ 2 =
        phi16 y - p₀ - p₁ * (y - t₁) - (1 / 5 : ℝ) * ((y - t₁) * (y - t₁)); ring
    · change phi16' x - p₁ * 1 - (1 / 5 : ℝ) * (1 * (x - t₁) + (x - t₁) * 1) =
        phi16' x - p₁ - (2 / 5 : ℝ) * (x - t₁); ring
  have hdh' : ∀ x ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt h' (phi16'' x - 2 / 5) x := fun x hx => by
    have h1 := hasDerivAt_phi16' hx
    have h2 := ((hasDerivAt_id x).sub_const t₁).const_mul (2 / 5 : ℝ)
    have h3 := (h1.sub_const p₁).sub h2
    rwa [show phi16'' x - (2 / 5 : ℝ) * 1 = phi16'' x - 2 / 5 by ring] at h3
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  rcases phi16_t1_bounds with ⟨hp0_lo, hp0_hi⟩
  rcases phi16'_t1_bounds with ⟨hp1_lo, hp1_hi⟩
  have ht1_mem : t₁ ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by positivity, by simp [t₁]; linarith [Real.pi_pos]⟩
  by_cases h1 : t ≤ Real.pi / 2
  · -- Region 1: t ∈ (0, π/2], h'' ≥ 0, h(t₁) = 0, h'(t₁) = 0
    have hh'_mono : MonotoneOn h' (Set.Ioc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2))
      · exact fun x hx => (hdh' x ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩).continuousAt.continuousWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2, Real.pi_pos]⟩
        exact (hdh' x hxm).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxs := interior_subset hx
        have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hxs.1, by linarith [hxs.2, Real.pi_pos]⟩
        rw [(hdh' x hxm).deriv]
        linarith [phi16''_ge_two_fifths hxm (sin_half_le_three_fourths_of_Ioc hxs.1 hxs.2)]
    have ht1_le : t₁ ≤ Real.pi / 2 := by simp [t₁]; linarith [Real.pi_pos]
    have hh1_0 : h' t₁ = 0 := by simp [h', p₁]
    have hh_0 : h t₁ = 0 := by simp [h, p₀]
    rcases le_total t₁ t with hle | hle
    · have hmono : MonotoneOn h (Set.Icc t₁ t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t)
        · exact fun x hx => (hdh x ⟨by linarith [ht1_mem.1, hx.1], by linarith [ht.2, hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith [ht1_mem.1, (interior_subset hx).1], by linarith [ht.2, (interior_subset hx).2]⟩
          exact (hdh x hxm).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxs := interior_subset hx
          have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith [ht1_mem.1, hxs.1], by linarith [ht.2, hxs.2]⟩
          rw [(hdh x hxm).deriv, ← hh1_0]
          exact hh'_mono ⟨ht1_mem.1, ht1_le⟩ ⟨hxm.1, by linarith [hxs.2, h1]⟩ hxs.1
      rw [← hh_0]; exact hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    · have hanti : AntitoneOn h (Set.Icc t t₁) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t t₁)
        · exact fun x hx => (hdh x ⟨by linarith [ht.1, hx.1], by linarith [ht1_mem.2, hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith [ht.1, (interior_subset hx).1], by linarith [ht1_mem.2, (interior_subset hx).2]⟩
          exact (hdh x hxm).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxs := interior_subset hx
          have hxm : x ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith [ht.1, hxs.1], by linarith [ht1_mem.2, hxs.2]⟩
          rw [(hdh x hxm).deriv, ← hh1_0]
          exact hh'_mono ⟨hxm.1, by linarith [hxs.2, ht1_le]⟩ ⟨ht1_mem.1, ht1_le⟩ hxs.2
      rw [← hh_0]; exact hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  · push Not at h1
    by_cases h2 : t ≤ 3 * Real.pi / 2
    · -- Region 2: t ∈ [π/2, 3π/2], φ₁₆(t) ≥ 3/4 ≥ q(t)
      have hphi := phi16_ge_three_fourths ht
      let q : ℝ → ℝ := fun x => p₀ + p₁ * (x - t₁) + (1 / 5 : ℝ) * (x - t₁) ^ 2
      have hq_le : q t ≤ max (q (Real.pi / 2)) (q (3 * Real.pi / 2)) := by
        have hs : 0 ≤ (t - Real.pi / 2) * (3 * Real.pi / 2 - t) :=
          mul_nonneg (by linarith) (by linarith)
        have hconv : q t ≤ q (Real.pi / 2) * ((3 * Real.pi / 2 - t) / Real.pi) +
            q (3 * Real.pi / 2) * ((t - Real.pi / 2) / Real.pi) := by
          have heq : q (Real.pi / 2) * ((3 * Real.pi / 2 - t) / Real.pi) +
              q (3 * Real.pi / 2) * ((t - Real.pi / 2) / Real.pi) - q t =
              (1 / 5 : ℝ) * (t - Real.pi / 2) * (3 * Real.pi / 2 - t) := by
            simp only [q]; field_simp; ring
          linarith
        have hw1 : 0 ≤ (3 * Real.pi / 2 - t) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
        have hw2 : 0 ≤ (t - Real.pi / 2) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
        have hws : (3 * Real.pi / 2 - t) / Real.pi + (t - Real.pi / 2) / Real.pi = 1 := by
          field_simp; ring
        have hm1 : q (Real.pi / 2) ≤ max (q (Real.pi / 2)) (q (3 * Real.pi / 2)) := le_max_left _ _
        have hm2 : q (3 * Real.pi / 2) ≤ max (q (Real.pi / 2)) (q (3 * Real.pi / 2)) := le_max_right _ _
        calc q t ≤ q (Real.pi / 2) * ((3 * Real.pi / 2 - t) / Real.pi) +
                q (3 * Real.pi / 2) * ((t - Real.pi / 2) / Real.pi) := hconv
          _ ≤ max (q (Real.pi / 2)) (q (3 * Real.pi / 2)) * ((3 * Real.pi / 2 - t) / Real.pi) +
                max (q (Real.pi / 2)) (q (3 * Real.pi / 2)) * ((t - Real.pi / 2) / Real.pi) :=
              add_le_add (mul_le_mul_of_nonneg_right hm1 hw1) (mul_le_mul_of_nonneg_right hm2 hw2)
          _ = max (q (Real.pi / 2)) (q (3 * Real.pi / 2)) := by rw [← mul_add, hws, mul_one]
      have hq1 : q (Real.pi / 2) ≤ 3 / 4 := by
        simp only [q, t₁]; nlinarith
      have hq2 : q (3 * Real.pi / 2) ≤ 3 / 4 := by
        simp only [q, t₁]; nlinarith
      have hqt : q t ≤ 3 / 4 := hq_le.trans (max_le hq1 hq2)
      simp only [h, q] at hqt ⊢; linarith
    · -- Region 3: t ∈ [3π/2, 2π), handled by helper phi16_quad_lb_r3
      push Not at h2
      have h3 := phi16_quad_lb_r3 h2 ht.2
      simp only [h, p₀, p₁, t₁]; linarith

-- Regular heptagon constants c1_16 and c1_12
private noncomputable def c1 (K : ℝ) : ℝ :=
  (2 / 7 : ℝ) * (phiK K (2 * Real.pi / 7) + phiK K (4 * Real.pi / 7) + phiK K (6 * Real.pi / 7))

private lemma h12_gt_c1_12 {r : ℝ} (hr : 0 < r) : c1 12 < hK 12 r := by
  have hc1_lt : c1 12 < 8253 / 10000 := by
    have h1 : phiK 12 (2 * Real.pi / 7) =
        1 / (2 * Real.sin (Real.pi / 7)) + Real.sin (Real.pi / 7) ^ 2 / 3 := by
      have hcos : Real.cos (2 * Real.pi / 7) = 1 - 2 * Real.sin (Real.pi / 7) ^ 2 := by
        have := sin_sq_eq_half_one_sub_cos (Real.pi / 7)
        rw [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at this; linarith
      simp only [phiK, show (2 * Real.pi / 7) / 2 = Real.pi / 7 by ring, hcos]; ring
    have h2 : phiK 12 (4 * Real.pi / 7) =
        1 / (2 * Real.sin (2 * Real.pi / 7)) + Real.sin (2 * Real.pi / 7) ^ 2 / 3 := by
      have hcos : Real.cos (4 * Real.pi / 7) = 1 - 2 * Real.sin (2 * Real.pi / 7) ^ 2 := by
        have := sin_sq_eq_half_one_sub_cos (2 * Real.pi / 7)
        rw [show 2 * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring] at this; linarith
      simp only [phiK, show (4 * Real.pi / 7) / 2 = 2 * Real.pi / 7 by ring, hcos]; ring
    have h3 : phiK 12 (6 * Real.pi / 7) =
        1 / (2 * Real.sin (3 * Real.pi / 7)) + Real.sin (3 * Real.pi / 7) ^ 2 / 3 := by
      have hcos : Real.cos (6 * Real.pi / 7) = 1 - 2 * Real.sin (3 * Real.pi / 7) ^ 2 := by
        have := sin_sq_eq_half_one_sub_cos (3 * Real.pi / 7)
        rw [show 2 * (3 * Real.pi / 7) = 6 * Real.pi / 7 by ring] at this; linarith
      simp only [phiK, show (6 * Real.pi / 7) / 2 = 3 * Real.pi / 7 by ring, hcos]; ring
    rcases sin_pi_div_seven_bounds with ⟨s1l, s1r⟩
    rcases sin_two_pi_div_seven_bounds with ⟨s2l, s2r⟩
    rcases sin_three_pi_div_seven_bounds with ⟨s3l, s3r⟩
    have hi1 : 1 / (2 * Real.sin (Real.pi / 7)) < 1 / (2 * (43387 / 100000 : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hi2 : 1 / (2 * Real.sin (2 * Real.pi / 7)) < 1 / (2 * (78181 / 100000 : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hi3 : 1 / (2 * Real.sin (3 * Real.pi / 7)) < 1 / (2 * (97490 / 100000 : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    simp only [c1, h1, h2, h3]
    nlinarith
  have hamgm : (9 / 16 : ℝ) ≤ hK 12 r ^ 3 := by
    let a : ℝ := 1 / (2 * r)
    let c : ℝ := r ^ 2 / 12
    have hsum : a + a + c = hK 12 r := by simp only [a, c, hK]; ring
    have hprod : a * a * c = 1 / 48 := by simp only [a, c]; field_simp; ring
    have heq : (a + a + c) ^ 3 - 27 * (a * a * c) = (a - c) ^ 2 * (8 * a + c) := by ring
    have hnn : 0 ≤ (a - c) ^ 2 * (8 * a + c) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    rw [hsum, hprod] at heq
    linarith
  have hc1_nn : 0 ≤ c1 12 := by
    simp only [c1, phiK]
    have hs1 := sin_pi_div_seven_pos
    have hs2 := sin_two_pi_div_seven_pos
    have hs3 := sin_three_pi_div_seven_pos
    have h1 : 0 ≤ 1 / (2 * Real.sin (2 * Real.pi / 7 / 2)) + (2 - 2 * Real.cos (2 * Real.pi / 7)) / 12 := by
      have hc : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi / 7) := by linarith [Real.cos_le_one (2 * Real.pi / 7)]
      have hs : 0 < Real.sin (2 * Real.pi / 7 / 2) := by
        rwa [show 2 * Real.pi / 7 / 2 = Real.pi / 7 by ring]
      positivity
    have h2 : 0 ≤ 1 / (2 * Real.sin (4 * Real.pi / 7 / 2)) + (2 - 2 * Real.cos (4 * Real.pi / 7)) / 12 := by
      have hc : 0 ≤ 2 - 2 * Real.cos (4 * Real.pi / 7) := by linarith [Real.cos_le_one (4 * Real.pi / 7)]
      have hs : 0 < Real.sin (4 * Real.pi / 7 / 2) := by
        rwa [show 4 * Real.pi / 7 / 2 = 2 * Real.pi / 7 by ring]
      positivity
    have h3 : 0 ≤ 1 / (2 * Real.sin (6 * Real.pi / 7 / 2)) + (2 - 2 * Real.cos (6 * Real.pi / 7)) / 12 := by
      have hc : 0 ≤ 2 - 2 * Real.cos (6 * Real.pi / 7) := by linarith [Real.cos_le_one (6 * Real.pi / 7)]
      have hs : 0 < Real.sin (6 * Real.pi / 7 / 2) := by
        rwa [show 6 * Real.pi / 7 / 2 = 3 * Real.pi / 7 by ring]
      positivity
    linarith
  have hlt_cube : c1 12 ^ 3 < hK 12 r ^ 3 := by
    have hc2_lt : c1 12 ^ 2 < (8253 / 10000 : ℝ) ^ 2 := by nlinarith
    have hc3_lt : c1 12 ^ 3 < (8253 / 10000 : ℝ) ^ 3 := by nlinarith
    have hnum : (8253 / 10000 : ℝ) ^ 3 < 9 / 16 := by norm_num
    linarith
  by_contra hge; push Not at hge
  have hh_nn : 0 ≤ hK 12 r := by simp only [hK]; positivity
  have hsq : hK 12 r ^ 2 ≤ c1 12 ^ 2 := by nlinarith
  have hcb : hK 12 r ^ 3 ≤ c1 12 ^ 3 := by nlinarith
  linarith

-- ============================================================================
-- Part 4: Regular heptagon circulant spectrum (K = 16)
-- ============================================================================

private lemma reg7_H16_quad_le (m : Fin 7 → ℝ) :
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      m i * m j * phi16 (if i.val < j.val then 2 * Real.pi * (j.val - i.val : ℝ) / 7
                         else 2 * Real.pi * (i.val - j.val : ℝ) / 7) ≤
    c1 16 * (∑ i : Fin 7, m i) ^ 2 := by
  let a : Fin 7 → ℝ := fun d =>
    if d = 0 then 0 else phiK 16 (2 * Real.pi * (d.val : ℝ) / 7)
  have hphiK_sym : ∀ t : ℝ, phiK 16 (2 * Real.pi - t) = phiK 16 t := fun t => by
    simp only [phiK, show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring,
      Real.sin_pi_sub, Real.cos_two_pi_sub]
  have hsym : ∀ d : Fin 7, a (-d) = a d := fun d => by
    fin_cases d
    · simp [a]
    · simp only [a, show -(⟨1, by omega⟩ : Fin 7) = 6 by decide,
        show (6 : Fin 7) ≠ 0 by decide, show (⟨1, by omega⟩ : Fin 7) ≠ 0 by decide, ite_false]
      rw [show (2 * Real.pi * ((6 : Fin 7).val : ℝ) / 7) =
        2 * Real.pi - 2 * Real.pi * ((⟨1, by omega⟩ : Fin 7).val : ℝ) / 7 by norm_num; ring, hphiK_sym]
    · simp only [a, show -(⟨2, by omega⟩ : Fin 7) = 5 by decide,
        show (5 : Fin 7) ≠ 0 by decide, show (⟨2, by omega⟩ : Fin 7) ≠ 0 by decide, ite_false]
      rw [show (2 * Real.pi * ((5 : Fin 7).val : ℝ) / 7) =
        2 * Real.pi - 2 * Real.pi * ((⟨2, by omega⟩ : Fin 7).val : ℝ) / 7 by norm_num; ring, hphiK_sym]
    · simp only [a, show -(⟨3, by omega⟩ : Fin 7) = 4 by decide,
        show (4 : Fin 7) ≠ 0 by decide, show (⟨3, by omega⟩ : Fin 7) ≠ 0 by decide, ite_false]
      rw [show (2 * Real.pi * ((4 : Fin 7).val : ℝ) / 7) =
        2 * Real.pi - 2 * Real.pi * ((⟨3, by omega⟩ : Fin 7).val : ℝ) / 7 by norm_num; ring, hphiK_sym]
    · simp only [a, show -(⟨4, by omega⟩ : Fin 7) = 3 by decide,
        show (3 : Fin 7) ≠ 0 by decide, show (⟨4, by omega⟩ : Fin 7) ≠ 0 by decide, ite_false]
      rw [show (2 * Real.pi * ((3 : Fin 7).val : ℝ) / 7) =
        2 * Real.pi - 2 * Real.pi * ((⟨4, by omega⟩ : Fin 7).val : ℝ) / 7 by norm_num; ring, hphiK_sym]
    · simp only [a, show -(⟨5, by omega⟩ : Fin 7) = 2 by decide,
        show (2 : Fin 7) ≠ 0 by decide, show (⟨5, by omega⟩ : Fin 7) ≠ 0 by decide, ite_false]
      rw [show (2 * Real.pi * ((2 : Fin 7).val : ℝ) / 7) =
        2 * Real.pi - 2 * Real.pi * ((⟨5, by omega⟩ : Fin 7).val : ℝ) / 7 by norm_num; ring, hphiK_sym]
    · simp only [a, show -(⟨6, by omega⟩ : Fin 7) = 1 by decide,
        show (1 : Fin 7) ≠ 0 by decide, show (⟨6, by omega⟩ : Fin 7) ≠ 0 by decide, ite_false]
      rw [show (2 * Real.pi * ((1 : Fin 7).val : ℝ) / 7) =
        2 * Real.pi - 2 * Real.pi * ((⟨6, by omega⟩ : Fin 7).val : ℝ) / 7 by norm_num; ring, hphiK_sym]
  have hlhs : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        m i * m j * phi16 (if i.val < j.val then 2 * Real.pi * (j.val - i.val : ℝ) / 7
                           else 2 * Real.pi * (i.val - j.val : ℝ) / 7) =
      ∑ i : Fin 7, ∑ j : Fin 7, m i * m j * a (j - i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, a, ite_true, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j - i ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj)
    simp only [hne, ite_false, phiK_16_eq]
    congr 1
    by_cases hlt : i.val < j.val
    · rw [if_pos hlt]
      have hval : (j - i).val = j.val - i.val := by
        have hi := i.isLt; have hj := j.isLt
        rw [Fin.val_sub, show 7 - i.val + j.val = j.val - i.val + 7 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval, Nat.cast_sub hlt.le]
    · rw [if_neg hlt]
      have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (sub_eq_zero.mpr (Fin.ext h)))
      have hne' : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hj))
      have hneg : -(i - j) = j - i := by abel
      have hval : (i - j).val = i.val - j.val := by
        have hi := i.isLt; have hj := j.isLt
        rw [Fin.val_sub, show 7 - j.val + i.val = i.val - j.val + 7 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hphi_eq : phiK 16 (2 * Real.pi * ((j - i).val : ℝ) / 7) =
          phiK 16 (2 * Real.pi * ((i - j).val : ℝ) / 7) := by
        have hs := hsym (i - j)
        rw [hneg] at hs
        have hne_l : j - i ≠ 0 := hne
        simp only [a, hne_l, hne', ite_false] at hs
        exact hs
      rw [phiK_16_eq] at hphi_eq
      rw [hphi_eq, hval, Nat.cast_sub hgt.le, phiK_16_eq]
  rw [hlhs, circulant_parseval a hsym m]
  let S : Fin 7 → ℝ := fun k =>
    (∑ j : Fin 7, m j * Real.cos (2 * Real.pi * k.val * j.val / 7)) ^ 2 +
    (∑ j : Fin 7, m j * Real.sin (2 * Real.pi * k.val * j.val / 7)) ^ 2
  have hS_nn : ∀ k : Fin 7, 0 ≤ S k := fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS0 : S 0 = (∑ i : Fin 7, m i) ^ 2 := by
    simp [S]
  have ha1 : a 1 = 1 / (2 * Real.sin (Real.pi / 7)) + Real.sin (Real.pi / 7) ^ 2 / 4 := by
    have hcos : Real.cos (2 * Real.pi / 7) = 1 - 2 * Real.sin (Real.pi / 7) ^ 2 := by
      have := sin_sq_eq_half_one_sub_cos (Real.pi / 7)
      rw [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at this; linarith
    simp only [a, show (1 : Fin 7) ≠ 0 by decide, ite_false, phiK,
      Fin.val_one, Nat.cast_one, mul_one,
      show (2 * Real.pi / 7) / 2 = Real.pi / 7 by ring, hcos]; ring
  have ha2 : a 2 = 1 / (2 * Real.sin (2 * Real.pi / 7)) + Real.sin (2 * Real.pi / 7) ^ 2 / 4 := by
    have hcos : Real.cos (4 * Real.pi / 7) = 1 - 2 * Real.sin (2 * Real.pi / 7) ^ 2 := by
      have := sin_sq_eq_half_one_sub_cos (2 * Real.pi / 7)
      rw [show 2 * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring] at this; linarith
    simp only [a, show (2 : Fin 7) ≠ 0 by decide, ite_false, phiK,
      Fin.val_two, Nat.cast_ofNat,
      show 2 * Real.pi * 2 / 7 = 4 * Real.pi / 7 by ring,
      show (4 * Real.pi / 7) / 2 = 2 * Real.pi / 7 by ring, hcos]; ring
  have ha3 : a 3 = 1 / (2 * Real.sin (3 * Real.pi / 7)) + Real.sin (3 * Real.pi / 7) ^ 2 / 4 := by
    have hcos : Real.cos (6 * Real.pi / 7) = 1 - 2 * Real.sin (3 * Real.pi / 7) ^ 2 := by
      have := sin_sq_eq_half_one_sub_cos (3 * Real.pi / 7)
      rw [show 2 * (3 * Real.pi / 7) = 6 * Real.pi / 7 by ring] at this; linarith
    have hv3 : ((3 : Fin 7).val : ℝ) = 3 := by norm_num
    simp only [a, show (3 : Fin 7) ≠ 0 by decide, ite_false, phiK, hv3,
      show 2 * Real.pi * 3 / 7 = 6 * Real.pi / 7 by ring,
      show (6 * Real.pi / 7) / 2 = 3 * Real.pi / 7 by ring, hcos]; ring
  have ha1_b : (1199 / 1000 : ℝ) < a 1 ∧ a 1 < (1200 / 1000 : ℝ) := by
    rcases sin_pi_div_seven_bounds with ⟨l, r⟩; rw [ha1]
    have h1 := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * Real.sin (Real.pi / 7) < 2 * (43390 / 100000 : ℝ))
    have h2 := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * (43387 / 100000 : ℝ) < 2 * Real.sin (Real.pi / 7))
    constructor <;> nlinarith
  have ha2_b : (792 / 1000 : ℝ) < a 2 ∧ a 2 < (793 / 1000 : ℝ) := by
    rcases sin_two_pi_div_seven_bounds with ⟨l, r⟩; rw [ha2]
    have h1 := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * Real.sin (2 * Real.pi / 7) < 2 * (78185 / 100000 : ℝ))
    have h2 := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * (78181 / 100000 : ℝ) < 2 * Real.sin (2 * Real.pi / 7))
    constructor <;> nlinarith
  have ha3_b : (750 / 1000 : ℝ) < a 3 ∧ a 3 < (751 / 1000 : ℝ) := by
    rcases sin_three_pi_div_seven_bounds with ⟨l, r⟩; rw [ha3]
    have h1 := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * Real.sin (3 * Real.pi / 7) < 2 * (97496 / 100000 : ℝ))
    have h2 := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * (97490 / 100000 : ℝ) < 2 * Real.sin (3 * Real.pi / 7))
    constructor <;> nlinarith
  rcases cos_two_pi_div_seven_bounds with ⟨c1l, c1r⟩
  rcases cos_four_pi_div_seven_bounds with ⟨c2l, c2r⟩
  rcases cos_six_pi_div_seven_bounds with ⟨c3l, c3r⟩
  have hL1 : a 1 * Real.cos (2 * Real.pi / 7) + a 2 * Real.cos (4 * Real.pi / 7) +
      a 3 * Real.cos (6 * Real.pi / 7) ≤ 0 := by nlinarith
  have hL2 : a 1 * Real.cos (4 * Real.pi / 7) + a 2 * Real.cos (6 * Real.pi / 7) +
      a 3 * Real.cos (2 * Real.pi / 7) ≤ 0 := by nlinarith
  have hL3 : a 1 * Real.cos (6 * Real.pi / 7) + a 2 * Real.cos (2 * Real.pi / 7) +
      a 3 * Real.cos (4 * Real.pi / 7) ≤ 0 := by nlinarith
  have hcos_mod : ∀ x : ℝ, Real.cos (2 * Real.pi - x) = Real.cos x := Real.cos_two_pi_sub
  have hc8 : Real.cos (8 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
    rw [show 8 * Real.pi / 7 = 2 * Real.pi - 6 * Real.pi / 7 by ring, hcos_mod]
  have hc10 : Real.cos (10 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
    rw [show 10 * Real.pi / 7 = 2 * Real.pi - 4 * Real.pi / 7 by ring, hcos_mod]
  have hc12 : Real.cos (12 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
    rw [show 12 * Real.pi / 7 = 2 * Real.pi - 2 * Real.pi / 7 by ring, hcos_mod]
  have hc16 : Real.cos (16 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
    rw [show 16 * Real.pi / 7 = 2 * Real.pi / 7 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hc18 : Real.cos (18 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
    rw [show 18 * Real.pi / 7 = 4 * Real.pi / 7 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hc20 : Real.cos (20 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
    rw [show 20 * Real.pi / 7 = 6 * Real.pi / 7 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hc24 : Real.cos (24 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
    rw [show 24 * Real.pi / 7 = 2 * Real.pi - 4 * Real.pi / 7 + 2 * Real.pi by ring, Real.cos_add_two_pi, hcos_mod]
  have hc30 : Real.cos (30 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
    have := Real.cos_add_nat_mul_two_pi (2 * Real.pi / 7) 2
    rwa [show 2 * Real.pi / 7 + (2 : ℕ) * (2 * Real.pi) = 30 * Real.pi / 7 by push_cast; ring] at this
  have hc36 : Real.cos (36 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
    have := Real.cos_add_nat_mul_two_pi (2 * Real.pi - 6 * Real.pi / 7) 2
    rw [show 2 * Real.pi - 6 * Real.pi / 7 + (2 : ℕ) * (2 * Real.pi) = 36 * Real.pi / 7 by push_cast; ring,
      hcos_mod] at this
    exact this
  have hlam0 : (1 / 7 : ℝ) * (2 * (a 1 + a 2 + a 3)) = c1 16 := by
    simp only [c1, a, show (1 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 0 by decide,
      show (3 : Fin 7) ≠ 0 by decide, ite_false,
      Fin.val_one, Fin.val_two, show ((3 : Fin 7).val : ℝ) = 3 by norm_num]; ring_nf
  have hlam_le : ∀ k : Fin 7, k ≠ 0 →
      a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                 a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                 a 3 * Real.cos (6 * Real.pi * k.val / 7)) ≤ 0 := by
    intro k hk
    have ha0 : a 0 = 0 := by simp [a]
    rw [ha0, zero_add]
    fin_cases k
    · exact absurd rfl hk
    · simp only [Fin.val_one, Nat.cast_one, mul_one]; linarith
    · simp only [Fin.val_two, Nat.cast_ofNat,
        show (2 * Real.pi * 2 / 7 : ℝ) = 4 * Real.pi / 7 by ring,
        show (4 * Real.pi * 2 / 7 : ℝ) = 8 * Real.pi / 7 by ring,
        show (6 * Real.pi * 2 / 7 : ℝ) = 12 * Real.pi / 7 by ring,
        hc8, hc12]; linarith
    · rw [show ((⟨3, by omega⟩ : Fin 7).val : ℝ) = 3 by norm_num,
        show (2 * Real.pi * 3 / 7 : ℝ) = 6 * Real.pi / 7 by ring,
        show (4 * Real.pi * 3 / 7 : ℝ) = 12 * Real.pi / 7 by ring,
        show (6 * Real.pi * 3 / 7 : ℝ) = 18 * Real.pi / 7 by ring,
        hc12, hc18]; linarith
    · rw [show ((⟨4, by omega⟩ : Fin 7).val : ℝ) = 4 by norm_num,
        show (2 * Real.pi * 4 / 7 : ℝ) = 8 * Real.pi / 7 by ring,
        show (4 * Real.pi * 4 / 7 : ℝ) = 16 * Real.pi / 7 by ring,
        show (6 * Real.pi * 4 / 7 : ℝ) = 24 * Real.pi / 7 by ring,
        hc8, hc16, hc24]; linarith
    · rw [show ((⟨5, by omega⟩ : Fin 7).val : ℝ) = 5 by norm_num,
        show (2 * Real.pi * 5 / 7 : ℝ) = 10 * Real.pi / 7 by ring,
        show (4 * Real.pi * 5 / 7 : ℝ) = 20 * Real.pi / 7 by ring,
        show (6 * Real.pi * 5 / 7 : ℝ) = 30 * Real.pi / 7 by ring,
        hc10, hc20, hc30]; linarith
    · rw [show ((⟨6, by omega⟩ : Fin 7).val : ℝ) = 6 by norm_num,
        show (2 * Real.pi * 6 / 7 : ℝ) = 12 * Real.pi / 7 by ring,
        show (4 * Real.pi * 6 / 7 : ℝ) = 24 * Real.pi / 7 by ring,
        show (6 * Real.pi * 6 / 7 : ℝ) = 36 * Real.pi / 7 by ring,
        hc12, hc24, hc36]; linarith
  have hterm_le : ∀ k : Fin 7,
      (a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                  a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                  a 3 * Real.cos (6 * Real.pi * k.val / 7))) * S k ≤
      if k = 0 then (2 * (a 1 + a 2 + a 3)) * S 0 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [show a 0 = 0 by simp [a]]
    · rw [if_neg hk]; exact mul_nonpos_of_nonpos_of_nonneg (hlam_le k hk) (hS_nn k)
  calc (1 / 7 : ℝ) * ∑ k : Fin 7,
          (a 0 + 2 * (a 1 * Real.cos (2 * Real.pi * k.val / 7) +
                      a 2 * Real.cos (4 * Real.pi * k.val / 7) +
                      a 3 * Real.cos (6 * Real.pi * k.val / 7))) * S k
      ≤ (1 / 7 : ℝ) * ∑ k : Fin 7, (if k = 0 then (2 * (a 1 + a 2 + a 3)) * S 0 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm_le k) (by norm_num)
    _ = (1 / 7 : ℝ) * (2 * (a 1 + a 2 + a 3)) * S 0 := by simp; ring
    _ = c1 16 * (∑ i : Fin 7, m i) ^ 2 := by rw [hlam0, hS0]

-- ============================================================================
-- Part 5: Global minimum of E16 and E12 over all ordered 7-tuples
-- ============================================================================

private lemma E16_minus_reg_ge_wirtinger (θ : Fin 7 → ℝ)
    (hord : ∀ i j : Fin 7, i.val < j.val → θ j - θ i ∈ Set.Ioo 0 (2 * Real.pi))
    (hwrap : θ 0 + 2 * Real.pi - θ 6 ∈ Set.Ioo 0 (2 * Real.pi))
    (hwrap2 : ∀ i : Fin 7, ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      (θ ⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩ + (if i.val + d < 7 then 0 else 2 * Real.pi)) - θ i ∈
        Set.Ioo 0 (2 * Real.pi)) :
    (8 / 5 : ℝ) * Real.sin (Real.pi / 7) ^ 2 *
      ∑ j : Fin 7, ((θ j - (∑ k : Fin 7, (θ k - 2 * Real.pi * k.val / 7)) / 7) -
        2 * Real.pi * j.val / 7) ^ 2 ≤
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      phi16 (if i.val < j.val then θ j - θ i else θ i - θ j)) - 49 * c1 16 := by
  let θext : ℕ → ℝ := fun k =>
    θ ⟨k % 7, Nat.mod_lt _ (by omega)⟩ + (if k < 7 then 0 else 2 * Real.pi)
  have hθext_eq : ∀ (i : Fin 7) (d : ℕ), 1 ≤ d → d ≤ 3 →
      θext (i.val + d) - θ i ∈ Set.Ioo 0 (2 * Real.pi) := hwrap2
  have hsplit : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      phi16 (if i.val < j.val then θ j - θ i else θ i - θ j) =
      2 * (∑ i : Fin 7, phi16 (θext (i.val + 1) - θ i) +
           ∑ i : Fin 7, phi16 (θext (i.val + 2) - θ i) +
           ∑ i : Fin 7, phi16 (θext (i.val + 3) - θ i)) := by
    have hphi_sym : ∀ t : ℝ, phi16 (2 * Real.pi - t) = phi16 t := fun t => by
      simp only [phi16, show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring,
        Real.sin_pi_sub, Real.cos_two_pi_sub]
    have hper : ∀ i j : Fin 7, i ≠ j →
        phi16 (if i.val < j.val then θ j - θ i else θ i - θ j) =
        phi16 (θext (i.val + (j - i).val) - θ i) := fun i j hne => by
      by_cases hlt : i.val < j.val
      · rw [if_pos hlt]; have hv : (j - i).val = j.val - i.val := by
          have hi := i.isLt; have hj := j.isLt
          rw [Fin.val_sub, show 7 - i.val + j.val = j.val - i.val + 7 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hadd : i.val + (j - i).val = j.val := by omega
        simp [θext, hadd, j.isLt, Nat.mod_eq_of_lt j.isLt]
      · rw [if_neg hlt]
        have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h).symm)
        have hv : (j - i).val = 7 - (i.val - j.val) := by
          have := i.isLt; have := j.isLt
          rw [Fin.val_sub, show 7 - i.val + j.val = 7 - (i.val - j.val) by omega, Nat.mod_eq_of_lt (by omega)]
        have hadd : i.val + (j - i).val = j.val + 7 := by omega
        have hnot : ¬ (j.val + 7 < 7) := by omega
        have hmod : (j.val + 7) % 7 = j.val := by omega
        simp only [θext, hadd, hnot, ite_false, hmod, Fin.eta]
        rw [show θ j + 2 * Real.pi - θ i = 2 * Real.pi - (θ i - θ j) by ring, hphi_sym]
    have hreidx : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          phi16 (if i.val < j.val then θ j - θ i else θ i - θ j) =
        ∑ i : Fin 7, ∑ d ∈ Finset.univ.erase (0 : Fin 7), phi16 (θext (i.val + d.val) - θ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact sub_left_inj.mp h
      · intro d hd
        exact ⟨i + d, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hd) (by simpa using congrArg (· - i) h),
          Finset.mem_univ _⟩, by abel⟩
      · intro j hj; exact hper i j (Finset.ne_of_mem_erase hj).symm
    rw [hreidx]
    have hpair : ∀ d : Fin 7, d ≠ 0 →
        ∑ i : Fin 7, phi16 (θext (i.val + (7 - d.val)) - θ i) =
        ∑ i : Fin 7, phi16 (θext (i.val + d.val) - θ i) := fun d hd => by
      let nd : Fin 7 := ⟨7 - d.val, by have := d.isLt; have : 0 < d.val := Nat.pos_of_ne_zero (fun hz => hd (Fin.ext hz)); omega⟩
      have hsh := Equiv.sum_comp (Equiv.addRight d) (fun i : Fin 7 => phi16 (θext (i.val + (7 - d.val)) - θ i))
      rw [← hsh]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun hz => hd (Fin.ext hz))
      have hd_lt : d.val < 7 := d.isLt
      by_cases hlt : i.val + d.val < 7
      · have hv : (i + d).val = i.val + d.val := by rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
        have hsum : (i + d).val + (7 - d.val) = i.val + 7 := by omega
        have hlt_eq : (i + d).val = i.val + d.val := hv
        change phi16 (θext ((i + d).val + (7 - d.val)) - θ (i + d)) = phi16 (θext (i.val + d.val) - θ i)
        simp only [θext, hsum, show ¬ (i.val + 7 < 7) by omega, ite_false,
          show (i.val + 7) % 7 = i.val by omega, Fin.eta, hlt, ite_true,
          show (i.val + d.val) % 7 = i.val + d.val by omega]
        have hi_eq : (i + d) = ⟨i.val + d.val, hlt⟩ := Fin.ext hv
        rw [hi_eq, show θ i + 2 * Real.pi - θ ⟨i.val + d.val, hlt⟩ =
            2 * Real.pi - (θ ⟨i.val + d.val, hlt⟩ + 0 - θ i) by ring, hphi_sym]
      · have hv : (i + d).val = i.val + d.val - 7 := by rw [Fin.val_add]; omega
        have hsum : (i + d).val + (7 - d.val) = i.val := by omega
        have hmod : (i.val + d.val) % 7 = i.val + d.val - 7 := by omega
        change phi16 (θext ((i + d).val + (7 - d.val)) - θ (i + d)) = phi16 (θext (i.val + d.val) - θ i)
        simp only [θext, hsum, i.isLt, ite_true, Nat.mod_eq_of_lt i.isLt, Fin.eta,
          hlt, ite_false, hmod]
        have hi_eq : (i + d) = ⟨i.val + d.val - 7, by omega⟩ := Fin.ext hv
        rw [hi_eq, add_zero, show θ i - θ ⟨i.val + d.val - 7, by omega⟩ =
            2 * Real.pi - (θ ⟨i.val + d.val - 7, by omega⟩ + 2 * Real.pi - θ i) by ring, hphi_sym]
    rw [Finset.sum_comm]
    have hset : (Finset.univ.erase (0 : Fin 7)) = ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
    rw [hset]
    simp only [Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7))),
      Finset.sum_insert (by decide : (2 : Fin 7) ∉ ({3, 4, 5, 6} : Finset (Fin 7))),
      Finset.sum_insert (by decide : (3 : Fin 7) ∉ ({4, 5, 6} : Finset (Fin 7))),
      Finset.sum_insert (by decide : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
      Finset.sum_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
      Finset.sum_singleton]
    have hv1 : (1 : Fin 7).val = 1 := rfl
    have hv2 : (2 : Fin 7).val = 2 := rfl
    have hv3 : (3 : Fin 7).val = 3 := by decide
    have hv4 : (4 : Fin 7).val = 4 := by decide
    have hv5 : (5 : Fin 7).val = 5 := by decide
    have hv6 : (6 : Fin 7).val = 6 := by decide
    rw [hv1, hv2, hv3, hv4, hv5, hv6]
    have hp4 := hpair 3 (by decide)
    have hp5 := hpair 2 (by decide)
    have hp6 := hpair 1 (by decide)
    rw [hv3] at hp4; rw [hv2] at hp5; rw [hv1] at hp6
    norm_num at hp4 hp5 hp6
    linarith
  have hsum_d : ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      ∑ i : Fin 7, (θext (i.val + d) - θ i - 2 * Real.pi * d / 7) = 0 := fun d hd1 hd3 => by
    have hsum_ext : ∑ i : Fin 7, (θext (i.val + d) - θ i) = 2 * Real.pi * d := by
      have hsub : ∀ i : Fin 7,
          θext (i.val + d) - θ i =
          (θ ⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩ - θ i) +
          (if i.val + d < 7 then 0 else 2 * Real.pi) := fun i => by simp [θext]; ring
      simp only [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hperm : ∑ i : Fin 7, θ ⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩ = ∑ i : Fin 7, θ i := by
        let df : Fin 7 := ⟨d, by omega⟩
        have := Equiv.sum_comp (Equiv.addRight df) θ
        rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_
        exact congrArg θ (Fin.ext (by simp [Fin.val_add, df]))
      rw [hperm, sub_self, zero_add]
      interval_cases d
      · simp [Fin.sum_univ_seven]
      · simp [Fin.sum_univ_seven]; ring
      · simp [Fin.sum_univ_seven]; ring
    rw [Finset.sum_sub_distrib, hsum_ext]; simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hd1 : (1 / 5 : ℝ) * ∑ i : Fin 7, (θext (i.val + 1) - θ i - 2 * Real.pi / 7) ^ 2 ≤
      ∑ i : Fin 7, phi16 (θext (i.val + 1) - θ i) - 7 * phi16 (2 * Real.pi / 7) := by
    have hpt : ∀ i : Fin 7,
        phi16 (2 * Real.pi / 7) + phi16' (2 * Real.pi / 7) * (θext (i.val + 1) - θ i - 2 * Real.pi / 7) +
        (1 / 5 : ℝ) * (θext (i.val + 1) - θ i - 2 * Real.pi / 7) ^ 2 ≤
        phi16 (θext (i.val + 1) - θ i) := fun i => phi16_quad_lb (hθext_eq i 1 (by omega) (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hz := hsum_d 1 (by omega) (by omega)
    rw [show 2 * Real.pi * (1 : ℕ) / 7 = 2 * Real.pi / 7 by push_cast; ring] at hz
    rw [hz, mul_zero, add_zero] at hsum
    push_cast at hsum
    linarith
  have hd2 : 7 * phi16 (4 * Real.pi / 7) ≤ ∑ i : Fin 7, phi16 (θext (i.val + 2) - θ i) := by
    have ht0 : (4 * Real.pi / 7 : ℝ) ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hpt : ∀ i : Fin 7,
        phi16 (4 * Real.pi / 7) + phi16' (4 * Real.pi / 7) * (θext (i.val + 2) - θ i - 4 * Real.pi / 7) ≤
        phi16 (θext (i.val + 2) - θ i) := fun i =>
      phi16_tangent_le ht0 (hθext_eq i 2 (by omega) (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hz := hsum_d 2 (by omega) (by omega)
    rw [show 2 * Real.pi * (2 : ℕ) / 7 = 4 * Real.pi / 7 by ring] at hz
    rw [hz, mul_zero, add_zero] at hsum
    push_cast at hsum
    linarith
  have hd3 : 7 * phi16 (6 * Real.pi / 7) ≤ ∑ i : Fin 7, phi16 (θext (i.val + 3) - θ i) := by
    have ht0 : (6 * Real.pi / 7 : ℝ) ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hpt : ∀ i : Fin 7,
        phi16 (6 * Real.pi / 7) + phi16' (6 * Real.pi / 7) * (θext (i.val + 3) - θ i - 6 * Real.pi / 7) ≤
        phi16 (θext (i.val + 3) - θ i) := fun i =>
      phi16_tangent_le ht0 (hθext_eq i 3 (by omega) (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hz := hsum_d 3 (by omega) (by omega)
    rw [show 2 * Real.pi * (3 : ℕ) / 7 = 6 * Real.pi / 7 by ring] at hz
    rw [hz, mul_zero, add_zero] at hsum
    push_cast at hsum
    linarith
  have hc1_eq : 49 * c1 16 =
      2 * (7 * phi16 (2 * Real.pi / 7) + 7 * phi16 (4 * Real.pi / 7) + 7 * phi16 (6 * Real.pi / 7)) := by
    simp only [c1, phiK_16_eq]; ring
  let sft : ℝ := (∑ k : Fin 7, (θ k - 2 * Real.pi * k.val / 7)) / 7
  let δ : Fin 7 → ℝ := fun j => (θ j - sft) - 2 * Real.pi * j.val / 7
  have hδ_sum : ∑ j : Fin 7, δ j = 0 := by
    simp only [δ, sft, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hdiff_eq : ∀ i : Fin 7, θext (i.val + 1) - θ i - 2 * Real.pi / 7 = δ (i + 1) - δ i := by
    intro i
    fin_cases i <;> simp [θext, δ, Fin.val_add] <;> ring
  have hwirt := wirtinger_seven δ hδ_sum
  have hsum_sq_eq : ∑ i : Fin 7, (θext (i.val + 1) - θ i - 2 * Real.pi / 7) ^ 2 =
      ∑ i : Fin 7, (δ (i + 1) - δ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hdiff_eq]
  rw [hsplit, hc1_eq]
  linarith

private lemma E12_ge_reg (θ : Fin 7 → ℝ)
    (hord : ∀ i j : Fin 7, i.val < j.val → θ j - θ i ∈ Set.Ioo 0 (2 * Real.pi))
    (hwrap : θ 0 + 2 * Real.pi - θ 6 ∈ Set.Ioo 0 (2 * Real.pi))
    (hwrap2 : ∀ i : Fin 7, ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      (θ ⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩ + (if i.val + d < 7 then 0 else 2 * Real.pi)) - θ i ∈
        Set.Ioo 0 (2 * Real.pi)) :
    49 * c1 12 ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      phiK 12 (if i.val < j.val then θ j - θ i else θ i - θ j) := by
  let sft : ℝ := (∑ k : Fin 7, (θ k - 2 * Real.pi * k.val / 7)) / 7
  let θ' : Fin 7 → ℝ := fun j => θ j - sft
  let δ : Fin 7 → ℝ := fun j => θ' j - 2 * Real.pi * j.val / 7
  have hE16 := E16_minus_reg_ge_wirtinger θ hord hwrap hwrap2
  have hcom := com_norm_sq_le θ'
  have hdiff_K : ∀ t : ℝ, phiK 12 t = phi16 t + (1 / 48 : ℝ) * (2 - 2 * Real.cos t) := fun t => by
    simp only [phiK, phi16]; ring
  have hsum_r2 : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        (2 - 2 * Real.cos (if i.val < j.val then θ j - θ i else θ i - θ j)) =
      98 - 2 * ((∑ j : Fin 7, Real.cos (θ' j)) ^ 2 + (∑ j : Fin 7, Real.sin (θ' j)) ^ 2) := by
    have hcos_eq : ∀ i j : Fin 7,
        Real.cos (if i.val < j.val then θ j - θ i else θ i - θ j) = Real.cos (θ' j - θ' i) := by
      intro i j
      by_cases hlt : i.val < j.val
      · rw [if_pos hlt]; congr 1; simp [θ']
      · rw [if_neg hlt, ← Real.cos_neg]; congr 1; simp [θ']
    have hfull : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, (2 - 2 * Real.cos (θ' j - θ' i)) =
        ∑ i : Fin 7, ∑ j : Fin 7, (2 - 2 * Real.cos (θ' j - θ' i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp
    simp only [hcos_eq]
    rw [hfull]
    have hsq : ∑ i : Fin 7, ∑ j : Fin 7, (2 - 2 * Real.cos (θ' j - θ' i)) =
        98 - 2 * ∑ i : Fin 7, ∑ j : Fin 7, (Real.cos (θ' j) * Real.cos (θ' i) +
          Real.sin (θ' j) * Real.sin (θ' i)) := by
      have h2cos : ∀ i j : Fin 7, 2 - 2 * Real.cos (θ' j - θ' i) =
          2 - 2 * (Real.cos (θ' j) * Real.cos (θ' i) + Real.sin (θ' j) * Real.sin (θ' i)) :=
        fun i j => by rw [Real.cos_sub]
      simp only [h2cos, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsq]
    have hfact : ∑ i : Fin 7, ∑ j : Fin 7, (Real.cos (θ' j) * Real.cos (θ' i) +
          Real.sin (θ' j) * Real.sin (θ' i)) =
        (∑ j : Fin 7, Real.cos (θ' j)) ^ 2 + (∑ j : Fin 7, Real.sin (θ' j)) ^ 2 := by
      have h1 : ∀ i : Fin 7, ∑ j : Fin 7, (Real.cos (θ' j) * Real.cos (θ' i) +
            Real.sin (θ' j) * Real.sin (θ' i)) =
          (∑ j : Fin 7, Real.cos (θ' j)) * Real.cos (θ' i) +
          (∑ j : Fin 7, Real.sin (θ' j)) * Real.sin (θ' i) := fun i => by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sq]
    rw [hfact]
  have hE12_eq : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        phiK 12 (if i.val < j.val then θ j - θ i else θ i - θ j) =
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        phi16 (if i.val < j.val then θ j - θ i else θ i - θ j)) +
      (49 / 24 : ℝ) - (1 / 24 : ℝ) *
        ((∑ j : Fin 7, Real.cos (θ' j)) ^ 2 + (∑ j : Fin 7, Real.sin (θ' j)) ^ 2) := by
    simp only [hdiff_K, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_r2]; ring
  have hc1_diff : 49 * c1 12 = 49 * c1 16 + 49 / 24 := by
    have hcos_d : ∀ t : ℝ, phiK 12 t = phiK 16 t + (1 / 48 : ℝ) * (2 - 2 * Real.cos t) := fun t => by
      simp only [phiK]; ring
    have hcsum : Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7) = -1 / 2 := by
      have h := sum_cos_reg7
      simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 7).val : ℝ) = 3 by norm_num,
        show ((4 : Fin 7).val : ℝ) = 4 by norm_num,
        show ((5 : Fin 7).val : ℝ) = 5 by norm_num,
        show ((6 : Fin 7).val : ℝ) = 6 by norm_num,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero,
        mul_one] at h
      rw [show (2 * Real.pi * 2 / 7 : ℝ) = 4 * Real.pi / 7 by ring,
          show (2 * Real.pi * 3 / 7 : ℝ) = 6 * Real.pi / 7 by ring,
          show (2 * Real.pi * 4 / 7 : ℝ) = 2 * Real.pi - 6 * Real.pi / 7 by ring,
          show (2 * Real.pi * 5 / 7 : ℝ) = 2 * Real.pi - 4 * Real.pi / 7 by ring,
          show (2 * Real.pi * 6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi / 7 by ring,
          Real.cos_two_pi_sub, Real.cos_two_pi_sub, Real.cos_two_pi_sub] at h
      linarith
    simp only [c1, hcos_d]; linarith
  have hcoef : (7 / 24 : ℝ) ≤ (8 / 5 : ℝ) * Real.sin (Real.pi / 7) ^ 2 := by
    rcases sin_pi_div_seven_bounds with ⟨hsl, _⟩; nlinarith
  have hnn_d : 0 ≤ ∑ j : Fin 7, δ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hE12_eq, hc1_diff]
  change (∑ j : Fin 7, Real.cos (θ' j)) ^ 2 + (∑ j : Fin 7, Real.sin (θ' j)) ^ 2 ≤
    7 * ∑ j : Fin 7, δ j ^ 2 at hcom
  change (8 / 5 : ℝ) * Real.sin (Real.pi / 7) ^ 2 * ∑ j : Fin 7, δ j ^ 2 ≤
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      phi16 (if i.val < j.val then θ j - θ i else θ i - θ j)) - 49 * c1 16 at hE16
  nlinarith

-- ============================================================================
-- Part 6: Main Theorem
-- ============================================================================

private lemma unit_vec_angle (v : Vec2) (hv : ‖v‖ = 1) :
    ∃ α : ℝ, α ∈ Set.Ico 0 (2 * Real.pi) ∧
      v = WithLp.toLp 2 ![Real.cos α, Real.sin α] := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hcsq : ‖z‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    nlinarith [norm_nonneg z]
  have harg := Complex.norm_mul_exp_arg_mul_I z
  rw [hz_norm, Complex.ofReal_one, one_mul] at harg
  have hcos : Real.cos z.arg = v 0 := by
    have := congrArg Complex.re harg
    rwa [Complex.exp_ofReal_mul_I_re] at this
  have hsin : Real.sin z.arg = v 1 := by
    have := congrArg Complex.im harg
    rwa [Complex.exp_ofReal_mul_I_im] at this
  by_cases hnonneg : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hnonneg, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, ?_⟩
    ext i; fin_cases i <;> simp [hcos, hsin]
  · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]

private lemma sort_angles (α : Fin 7 → ℝ) (hinj : Function.Injective α) :
    ∃ σ : Equiv.Perm (Fin 7), StrictMono (α ∘ σ) := by
  let e : Fin 7 ≃o Finset.univ.image α :=
    (Finset.univ.image α).orderIsoOfFin (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
  have hf : ∀ i : Fin 7, ∃ j : Fin 7, α j = (e i).val := fun i => by
    have hm := (e i).property
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose g hg using hf
  have hginj : Function.Injective g := fun i₁ i₂ h =>
    e.injective (Subtype.ext (by rw [← hg i₁, ← hg i₂, h]))
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨σ, fun i₁ i₂ hlt => ?_⟩
  simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, hg]
  exact e.strictMono hlt

private lemma sum_erase_swap (f : Fin 7 → Fin 7 → ℝ) :
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, f i j =
    ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, f j i := by
  have heq : ∀ g : Fin 7 → Fin 7 → ℝ,
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, g i j =
      ∑ i : Fin 7, ∑ j : Fin 7, if i = j then 0 else g i j := fun g =>
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  rw [heq f, heq (fun i j => f j i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma vec2_sum_erase_apply (s : Finset (Fin 7)) (f : Fin 7 → Vec2) (k : Fin 2) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, (f j) k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => simp [Finset.sum_cons, ih]

private lemma cc_coord_eq (m' : Fin 7 → ℝ) (q' : Fin 7 → Vec2) (θ : Fin 7 → ℝ) (lam : ℝ)
    (hq'_eq : ∀ i : Fin 7, q' i = WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)])
    (hcc' : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i, (m' j / ‖q' j - q' i‖ ^ 3) • (q' j - q' i) = (-lam) • q' i)
    (i : Fin 7) :
    (∑ j ∈ Finset.univ.erase i, m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ j) - Real.cos (θ i)) =
      -lam * Real.cos (θ i)) ∧
    (∑ j ∈ Finset.univ.erase i, m' j / ‖q' j - q' i‖ ^ 3 * (Real.sin (θ j) - Real.sin (θ i)) =
      -lam * Real.sin (θ i)) := by
  constructor
  · have h0 := congrArg (fun v : Vec2 => v 0) (hcc' i)
    rw [vec2_sum_erase_apply, PiLp.smul_apply, smul_eq_mul, hq'_eq i] at h0
    simp only [Matrix.cons_val_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hq'_eq j, hq'_eq i]; simp
  · have h1 := congrArg (fun v : Vec2 => v 1) (hcc' i)
    rw [vec2_sum_erase_apply, PiLp.smul_apply, smul_eq_mul, hq'_eq i] at h1
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hq'_eq j, hq'_eq i]; simp

private lemma main_proof :
    ∀ (m : Fin 7 → ℝ) (q : Fin 7 → Vec2),
      IsCenteredCocircularCC7 m q → IsEqualMassRegularHeptagon m q := by
  intro m q ⟨hm_pos, hq_norm, hq_inj, hcom, lam, hcc⟩
  -- Step A: Parameterize q_i = (cos α_i, sin α_i) with α_i ∈ [0, 2π) and sort
  choose α hα_mem hα_eq using fun i => unit_vec_angle (q i) (hq_norm i)
  have hα_inj : Function.Injective α := fun i j h => hq_inj (by rw [hα_eq i, hα_eq j, h])
  rcases sort_angles α hα_inj with ⟨σ, hmono⟩
  let m' : Fin 7 → ℝ := m ∘ σ
  let q' : Fin 7 → Vec2 := q ∘ σ
  let θ : Fin 7 → ℝ := α ∘ σ
  have hm'_pos : ∀ i : Fin 7, 0 < m' i := fun i => hm_pos (σ i)
  have hq'_eq : ∀ i : Fin 7, q' i = WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)] :=
    fun i => hα_eq (σ i)
  have hθ_mem : ∀ i : Fin 7, θ i ∈ Set.Ico 0 (2 * Real.pi) := fun i => hα_mem (σ i)
  have hord : ∀ i j : Fin 7, i.val < j.val → θ j - θ i ∈ Set.Ioo 0 (2 * Real.pi) :=
    fun i j hlt => ⟨sub_pos.mpr (hmono hlt), by linarith [(hθ_mem i).1, (hθ_mem j).2]⟩
  have hwrap : θ 0 + 2 * Real.pi - θ 6 ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by linarith [(hθ_mem 0).1, (hθ_mem 6).2], by linarith [hmono (by decide : (0 : Fin 7) < 6)]⟩
  have hwrap2 : ∀ i : Fin 7, ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      (θ ⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩ + (if i.val + d < 7 then 0 else 2 * Real.pi)) - θ i ∈
        Set.Ioo 0 (2 * Real.pi) := by
    intro i d hd1 hd3
    by_cases hlt : i.val + d < 7
    · simp only [hlt, ite_true, add_zero, Nat.mod_eq_of_lt hlt]
      exact hord i ⟨i.val + d, hlt⟩ (by change i.val < i.val + d; omega)
    · simp only [hlt, ite_false]
      have hmod : (i.val + d) % 7 < i.val := by
        have hi := i.isLt
        have hd_le : d ≤ 3 := hd3
        have hsub : (i.val + d) % 7 = i.val + d - 7 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hlt' := hmono (show (⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) < i from hmod)
      have h0 := (hθ_mem ⟨(i.val + d) % 7, Nat.mod_lt _ (by omega)⟩).1
      have h6 := (hθ_mem i).2
      exact ⟨by linarith, by linarith⟩
  have hcom' : ∑ i : Fin 7, m' i • q' i = 0 := by
    simpa [m', q'] using (Equiv.sum_comp σ (fun i => m i • q i)).trans hcom
  have hcom_x : ∑ i : Fin 7, m' i * Real.cos (θ i) = 0 := by
    have := congrArg (fun v : Vec2 => v 0) hcom'
    simpa [hq'_eq, Finset.sum_apply] using this
  have hcom_y : ∑ i : Fin 7, m' i * Real.sin (θ i) = 0 := by
    have := congrArg (fun v : Vec2 => v 1) hcom'
    simpa [hq'_eq, Finset.sum_apply] using this
  have hcc' : ∀ i : Fin 7,
      ∑ j ∈ Finset.univ.erase i, (m' j / ‖q' j - q' i‖ ^ 3) • (q' j - q' i) = (-lam) • q' i := by
    intro i
    have hreidx : ∑ j ∈ Finset.univ.erase i, (m' j / ‖q' j - q' i‖ ^ 3) • (q' j - q' i) =
        ∑ k ∈ Finset.univ.erase (σ i), (m k / ‖q k - q (σ i)‖ ^ 3) • (q k - q (σ i)) := by
      refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (σ.injective h), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro k hk
        exact ⟨σ.symm k, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hk) (by simpa using congrArg σ h), Finset.mem_univ _⟩, by simp⟩
      · intro j _; rfl
    rw [hreidx, hcc (σ i)]; rfl
  -- Step B: Chord length identities
  have hr_sq : ∀ i j : Fin 7, ‖q' j - q' i‖ ^ 2 = 2 - 2 * Real.cos (θ j - θ i) := by
    intro i j
    have : ‖q' j - q' i‖ ^ 2 = (Real.cos (θ j) - Real.cos (θ i)) ^ 2 +
        (Real.sin (θ j) - Real.sin (θ i)) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hq'_eq, Real.norm_eq_abs, sq_abs]
    rw [this, chord_sq]
  have hr_pos : ∀ i j : Fin 7, i ≠ j → 0 < ‖q' j - q' i‖ := fun i j hne =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (σ.injective (hq_inj h)).symm))
  have hr_eq_phi : ∀ (K : ℝ) (i j : Fin 7), i ≠ j →
      hK K ‖q' j - q' i‖ = phiK K (if i.val < j.val then θ j - θ i else θ i - θ j) := by
    intro K i j hne
    have hsqrt : ‖q' j - q' i‖ = Real.sqrt (2 - 2 * Real.cos (if i.val < j.val then θ j - θ i else θ i - θ j)) := by
      have hsq := hr_sq i j
      have hcos_eq : Real.cos (if i.val < j.val then θ j - θ i else θ i - θ j) = Real.cos (θ j - θ i) := by
        split_ifs with hlt
        · rfl
        · rw [← Real.cos_neg]; congr 1; ring
      rw [hcos_eq, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt]
    apply hK_eq_phiK
    by_cases hlt : i.val < j.val
    · rw [if_pos hlt]; exact hord i j hlt
    · rw [if_neg hlt]
      exact hord j i (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h).symm))
  -- Step C: Radial equation, CoM equation, and constant row sums H_K m' = c_K M 1
  let M : ℝ := ∑ i : Fin 7, m' i
  have hM_pos : 0 < M := Finset.sum_pos (fun i _ => hm'_pos i) Finset.univ_nonempty
  have hrad : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' j / ‖q' j - q' i‖ = 2 * lam := by
    intro i
    rcases cc_coord_eq m' q' θ lam hq'_eq hcc' i with ⟨hx, hy⟩
    have hdot : Real.cos (θ i) * (∑ j ∈ Finset.univ.erase i,
          m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ j) - Real.cos (θ i))) +
        Real.sin (θ i) * (∑ j ∈ Finset.univ.erase i,
          m' j / ‖q' j - q' i‖ ^ 3 * (Real.sin (θ j) - Real.sin (θ i))) = -lam := by
      rw [hx, hy]; linear_combination -lam * Real.sin_sq_add_cos_sq (θ i)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at hdot
    have hterm : ∀ j ∈ Finset.univ.erase i,
        Real.cos (θ i) * (m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ j) - Real.cos (θ i))) +
        Real.sin (θ i) * (m' j / ‖q' j - q' i‖ ^ 3 * (Real.sin (θ j) - Real.sin (θ i))) =
        -(1 / 2 : ℝ) * (m' j / ‖q' j - q' i‖) := fun j hj => by
      have hp := hr_pos i j (Finset.ne_of_mem_erase hj).symm
      have hsq := hr_sq i j
      have hcd := Real.cos_sub (θ j) (θ i)
      have h1 : Real.cos (θ i) * (Real.cos (θ j) - Real.cos (θ i)) +
          Real.sin (θ i) * (Real.sin (θ j) - Real.sin (θ i)) = Real.cos (θ j - θ i) - 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (θ i)]
      have h2 : Real.cos (θ j - θ i) - 1 = -(1 / 2 : ℝ) * ‖q' j - q' i‖ ^ 2 := by linarith
      calc Real.cos (θ i) * (m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ j) - Real.cos (θ i))) +
              Real.sin (θ i) * (m' j / ‖q' j - q' i‖ ^ 3 * (Real.sin (θ j) - Real.sin (θ i)))
          = m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ i) * (Real.cos (θ j) - Real.cos (θ i)) +
              Real.sin (θ i) * (Real.sin (θ j) - Real.sin (θ i))) := by ring
        _ = m' j / ‖q' j - q' i‖ ^ 3 * (-(1 / 2 : ℝ) * ‖q' j - q' i‖ ^ 2) := by rw [h1, h2]
        _ = -(1 / 2 : ℝ) * (m' j / ‖q' j - q' i‖) := by field_simp
    have hsum_eq := Finset.sum_congr rfl hterm
    rw [hsum_eq, ← Finset.mul_sum] at hdot
    linarith
  have hcom_r2 : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' j * ‖q' j - q' i‖ ^ 2 = 2 * M := by
    intro i
    have hfull : ∑ j ∈ Finset.univ.erase i, m' j * ‖q' j - q' i‖ ^ 2 =
        ∑ j : Fin 7, m' j * ‖q' j - q' i‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
    rw [hfull]
    have : ∀ j : Fin 7, m' j * ‖q' j - q' i‖ ^ 2 =
        2 * m' j - 2 * Real.cos (θ i) * (m' j * Real.cos (θ j)) -
        2 * Real.sin (θ i) * (m' j * Real.sin (θ j)) := fun j => by
      rw [hr_sq i j, Real.cos_sub]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hcom_x, hcom_y]
    simp [M]
  let cK : ℝ → ℝ := fun K => 2 * lam / M + 2 / K
  have hrow_K : ∀ (K : ℝ), K ≠ 0 → ∀ i : Fin 7,
      ∑ j ∈ Finset.univ.erase i, m' j * hK K ‖q' j - q' i‖ = cK K * M := by
    intro K hKne i
    simp only [hK, mul_add, mul_div_assoc', Finset.sum_add_distrib, ← Finset.sum_div,
      show ∀ j : Fin 7, m' j * (1 / ‖q' j - q' i‖) = m' j / ‖q' j - q' i‖ from fun j => by ring,
      hrad i, hcom_r2 i]
    simp only [cK]; field_simp
  have hquad_K : ∀ (K : ℝ), K ≠ 0 →
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * hK K ‖q' j - q' i‖ =
      cK K * M ^ 2 := by
    intro K hKne
    calc ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * hK K ‖q' j - q' i‖
        = ∑ i : Fin 7, m' i * ∑ j ∈ Finset.univ.erase i, m' j * hK K ‖q' j - q' i‖ :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 7, m' i * (cK K * M) := Finset.sum_congr rfl fun i _ => by rw [hrow_K K hKne i]
      _ = cK K * M ^ 2 := by rw [← Finset.sum_mul]; ring
  -- Step D: Tangential equation and Step 1 (convexity of φ_16)
  have htang : ∀ i : Fin 7,
      ∑ j ∈ Finset.univ.erase i, m' j *
        (if i.val < j.val then phi16' (θ j - θ i) else -phi16' (θ i - θ j)) = 0 := by
    intro i
    rcases cc_coord_eq m' q' θ lam hq'_eq hcc' i with ⟨hx, hy⟩
    have hperp : -Real.sin (θ i) * (∑ j ∈ Finset.univ.erase i,
          m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ j) - Real.cos (θ i))) +
        Real.cos (θ i) * (∑ j ∈ Finset.univ.erase i,
          m' j / ‖q' j - q' i‖ ^ 3 * (Real.sin (θ j) - Real.sin (θ i))) = 0 := by
      rw [hx, hy]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at hperp
    have hsin_sum : ∑ j ∈ Finset.univ.erase i, m' j * Real.sin (θ j - θ i) = 0 := by
      have hfull : ∑ j ∈ Finset.univ.erase i, m' j * Real.sin (θ j - θ i) =
          ∑ j : Fin 7, m' j * Real.sin (θ j - θ i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
      rw [hfull]
      have : ∀ j : Fin 7, m' j * Real.sin (θ j - θ i) =
          Real.cos (θ i) * (m' j * Real.sin (θ j)) - Real.sin (θ i) * (m' j * Real.cos (θ j)) :=
        fun j => by rw [Real.sin_sub]; ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hcom_x, hcom_y]; ring
    have hterm : ∀ j ∈ Finset.univ.erase i,
        -Real.sin (θ i) * (m' j / ‖q' j - q' i‖ ^ 3 * (Real.cos (θ j) - Real.cos (θ i))) +
        Real.cos (θ i) * (m' j / ‖q' j - q' i‖ ^ 3 * (Real.sin (θ j) - Real.sin (θ i))) =
        m' j * (Real.sin (θ j - θ i) / ‖q' j - q' i‖ ^ 3) := fun j _ => by
      rw [Real.sin_sub]; ring
    rw [Finset.sum_congr rfl hterm] at hperp
    have hmatch : ∀ j ∈ Finset.univ.erase i,
        (if i.val < j.val then phi16' (θ j - θ i) else -phi16' (θ i - θ j)) =
        -(Real.sin (θ j - θ i) / ‖q' j - q' i‖ ^ 3) + Real.sin (θ j - θ i) / 8 := fun j hj => by
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      by_cases hlt : i.val < j.val
      · rw [if_pos hlt]
        have hm := hord i j hlt
        have hch : ‖q' j - q' i‖ = 2 * Real.sin ((θ j - θ i) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hr_sq i j]; exact chord_eq_two_sin _ hm
        have hspos : 0 < Real.sin ((θ j - θ i) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2])
        have hsd : Real.sin (θ j - θ i) = 2 * Real.sin ((θ j - θ i) / 2) * Real.cos ((θ j - θ i) / 2) := by
          have := Real.sin_two_mul ((θ j - θ i) / 2)
          rwa [show 2 * ((θ j - θ i) / 2) = θ j - θ i by ring] at this
        simp only [phi16', hch, hsd]; field_simp; ring
      · rw [if_neg hlt]
        have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h).symm)
        have hm := hord j i hgt
        have hch : ‖q' j - q' i‖ = 2 * Real.sin ((θ i - θ j) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hr_sq i j,
            show Real.cos (θ j - θ i) = Real.cos (θ i - θ j) by rw [← Real.cos_neg]; congr 1; ring]
          exact chord_eq_two_sin _ hm
        have hspos : 0 < Real.sin ((θ i - θ j) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2])
        have hsd : Real.sin (θ j - θ i) = -(2 * Real.sin ((θ i - θ j) / 2) * Real.cos ((θ i - θ j) / 2)) := by
          have : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by rw [← Real.sin_neg]; congr 1; ring
          rw [this]; congr 1
          have h2 := Real.sin_two_mul ((θ i - θ j) / 2)
          rwa [show 2 * ((θ i - θ j) / 2) = θ i - θ j by ring] at h2
        have hst : Real.sin (θ i - θ j) = -Real.sin (θ j - θ i) := by rw [← Real.sin_neg]; congr 1; ring
        simp only [phi16', hch, hsd, hst]; field_simp; ring
    have hsum_m : ∑ j ∈ Finset.univ.erase i,
          m' j * (if i.val < j.val then phi16' (θ j - θ i) else -phi16' (θ i - θ j)) =
        -(∑ j ∈ Finset.univ.erase i, m' j * (Real.sin (θ j - θ i) / ‖q' j - q' i‖ ^ 3)) +
        (∑ j ∈ Finset.univ.erase i, m' j * Real.sin (θ j - θ i)) / 8 := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => by rw [hmatch j hj]; ring
    rw [hsum_m, hperp, hsin_sum]; ring
  -- Step 1: By convexity of phi16, m'^T H16(θ) m' ≤ m'^T H16(θ₁) m'
  let θ₁ : Fin 7 → ℝ := fun i => 2 * Real.pi * (i.val : ℝ) / 7
  have hstep1 : cK 16 * M ^ 2 ≤
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        m' i * m' j * phi16 (if i.val < j.val then θ₁ j - θ₁ i else θ₁ i - θ₁ j) := by
    rw [← hquad_K 16 (by norm_num)]
    have hlhs : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * hK 16 ‖q' j - q' i‖ =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          m' i * m' j * phi16 (if i.val < j.val then θ j - θ i else θ i - θ j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
        rw [hr_eq_phi 16 i j (Finset.ne_of_mem_erase hj).symm, phiK_16_eq]
    rw [hlhs]
    let tdiff : Fin 7 → Fin 7 → ℝ := fun i j => if i.val < j.val then θ j - θ i else θ i - θ j
    let tdiff1 : Fin 7 → Fin 7 → ℝ := fun i j => if i.val < j.val then θ₁ j - θ₁ i else θ₁ i - θ₁ j
    have hpt : ∀ i : Fin 7, ∀ j ∈ Finset.univ.erase i,
        m' i * m' j * phi16 (tdiff i j) +
        m' i * m' j * (if i.val < j.val then phi16' (θ j - θ i) else -phi16' (θ i - θ j)) *
          ((θ₁ j - θ j) - (θ₁ i - θ i)) ≤
        m' i * m' j * phi16 (tdiff1 i j) := by
      intro i j hj
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hm_nn : 0 ≤ m' i * m' j := mul_nonneg (hm'_pos i).le (hm'_pos j).le
      by_cases hlt : i.val < j.val
      · have h0 := hord i j hlt
        have h1 : θ₁ j - θ₁ i ∈ Set.Ioo 0 (2 * Real.pi) := by
          have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
          have : (j.val : ℝ) < 7 := by exact_mod_cast j.isLt
          have : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
          exact ⟨by simp only [θ₁]; nlinarith [Real.pi_pos], by simp only [θ₁]; nlinarith [Real.pi_pos]⟩
        have htan := phi16_tangent_le h0 h1
        have hd_eq : tdiff i j = θ j - θ i := if_pos hlt
        have hd1_eq : tdiff1 i j = θ₁ j - θ₁ i := if_pos hlt
        rw [hd_eq, hd1_eq, if_pos hlt]
        have harg : (θ₁ j - θ j) - (θ₁ i - θ i) = (θ₁ j - θ₁ i) - (θ j - θ i) := by ring
        rw [harg]; nlinarith
      · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h).symm)
        have h0 := hord j i hgt
        have h1 : θ₁ i - θ₁ j ∈ Set.Ioo 0 (2 * Real.pi) := by
          have : (j.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hgt
          have : (i.val : ℝ) < 7 := by exact_mod_cast i.isLt
          have : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
          exact ⟨by simp only [θ₁]; nlinarith [Real.pi_pos], by simp only [θ₁]; nlinarith [Real.pi_pos]⟩
        have htan := phi16_tangent_le h0 h1
        have hd_eq : tdiff i j = θ i - θ j := if_neg hlt
        have hd1_eq : tdiff1 i j = θ₁ i - θ₁ j := if_neg hlt
        rw [hd_eq, hd1_eq, if_neg hlt]
        have harg : -((θ₁ j - θ j) - (θ₁ i - θ i)) = (θ₁ i - θ₁ j) - (θ i - θ j) := by ring
        nlinarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum fun j hj => hpt i j hj
    have hlin_zero : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        m' i * m' j * (if i.val < j.val then phi16' (θ j - θ i) else -phi16' (θ i - θ j)) *
          ((θ₁ j - θ j) - (θ₁ i - θ i)) = 0 := by
      let g : Fin 7 → Fin 7 → ℝ := fun i j =>
        if i.val < j.val then phi16' (θ j - θ i) else -phi16' (θ i - θ j)
      have hgsym : ∀ i j : Fin 7, i ≠ j → g j i = -g i j := fun i j hne => by
        by_cases hlt : i.val < j.val
        · simp only [g, if_pos hlt, if_neg (not_lt.mpr hlt.le)]
        · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h).symm)
          simp only [g, if_neg hlt, if_pos hgt, neg_neg]
      have h1 : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
            m' i * m' j * g i j * (θ₁ j - θ j) =
          -(∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
            m' i * m' j * g i j * (θ₁ i - θ i)) := by
        rw [sum_erase_swap (fun i j => m' i * m' j * g i j * (θ₁ j - θ j))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hgsym i j (Finset.ne_of_mem_erase hj).symm]; ring
      have h2 : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * g i j * (θ₁ i - θ i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        calc ∑ j ∈ Finset.univ.erase i, m' i * m' j * g i j * (θ₁ i - θ i)
            = m' i * (θ₁ i - θ i) * ∑ j ∈ Finset.univ.erase i, m' j * g i j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [htang i, mul_zero]
      have hsplit : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
            m' i * m' j * g i j * ((θ₁ j - θ j) - (θ₁ i - θ i)) =
          (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * g i j * (θ₁ j - θ j)) -
          (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * g i j * (θ₁ i - θ i)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      change ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          m' i * m' j * g i j * ((θ₁ j - θ j) - (θ₁ i - θ i)) = 0
      rw [hsplit, h1, h2]; ring
    simp only [Finset.sum_add_distrib] at hsum
    linarith
  -- Step 2: Circulant spectrum of H16(θ₁) gives cK 16 ≤ c1 16, hence cK 12 ≤ c1 12
  have hstep2_16 : cK 16 ≤ c1 16 := by
    have hreg := reg7_H16_quad_le m'
    have hmatch : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          m' i * m' j * phi16 (if i.val < j.val then θ₁ j - θ₁ i else θ₁ i - θ₁ j) =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          m' i * m' j * phi16 (if i.val < j.val then 2 * Real.pi * (j.val - i.val : ℝ) / 7
                             else 2 * Real.pi * (i.val - j.val : ℝ) / 7) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 2; split_ifs <;> simp only [θ₁] <;> ring
    rw [hmatch] at hstep1
    nlinarith [sq_pos_of_pos hM_pos]
  have hstep2_12 : cK 12 ≤ c1 12 := by
    have hdiff : c1 12 - c1 16 = 1 / 24 := by
      have hcos_d : ∀ t : ℝ, phiK 12 t = phiK 16 t + (1 / 48 : ℝ) * (2 - 2 * Real.cos t) := fun t => by
        simp only [phiK]; ring
      have hcsum : Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7) = -1 / 2 := by
        have h := sum_cos_reg7
        simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 7).val : ℝ) = 3 by norm_num,
          show ((4 : Fin 7).val : ℝ) = 4 by norm_num,
          show ((5 : Fin 7).val : ℝ) = 5 by norm_num,
          show ((6 : Fin 7).val : ℝ) = 6 by norm_num,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero,
          mul_one] at h
        rw [show (2 * Real.pi * 2 / 7 : ℝ) = 4 * Real.pi / 7 by ring,
            show (2 * Real.pi * 3 / 7 : ℝ) = 6 * Real.pi / 7 by ring,
            show (2 * Real.pi * 4 / 7 : ℝ) = 2 * Real.pi - 6 * Real.pi / 7 by ring,
            show (2 * Real.pi * 5 / 7 : ℝ) = 2 * Real.pi - 4 * Real.pi / 7 by ring,
            show (2 * Real.pi * 6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi / 7 by ring,
            Real.cos_two_pi_sub, Real.cos_two_pi_sub, Real.cos_two_pi_sub] at h
        linarith
      simp only [c1, hcos_d]; linarith
    have hcK_diff : cK 12 - cK 16 = 1 / 24 := by simp only [cK]; ring
    linarith
  -- Step 3: Global minimum of E12 gives 49 * cK 12 ≤ 1^T H12(θ) 1
  have hE12 := E12_ge_reg θ hord hwrap hwrap2
  have hstep3 : 49 * cK 12 ≤
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, hK 12 ‖q' j - q' i‖ := by
    have : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, hK 12 ‖q' j - q' i‖ =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          phiK 12 (if i.val < j.val then θ j - θ i else θ i - θ j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        hr_eq_phi 12 i j (Finset.ne_of_mem_erase hj).symm
    rw [this]; linarith
  -- Step 4: Laplacian identity with K = 12 forces all masses equal!
  have hlap_eq :
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) =
      49 * cK 12 - ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, hK 12 ‖q' j - q' i‖ := by
    have hsplit : ∀ i j : Fin 7,
        (m' i - m' j) ^ 2 / (2 * m' i * m' j) = m' j / (2 * m' i) + m' i / (2 * m' j) - 1 := by
      intro i j
      have hi := (hm'_pos i).ne'
      have hj := (hm'_pos j).ne'
      field_simp; ring
    have hsym_sum : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          (m' i / (2 * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          (m' j / (2 * m' i)) * (hK 12 ‖q' j - q' i‖ - cK 12) := by
      rw [sum_erase_swap (fun i j => (m' i / (2 * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sub_rev]
    have h1 : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) =
        (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          (m' j / m' i) * (hK 12 ‖q' j - q' i‖ - cK 12)) -
        (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, (hK 12 ‖q' j - q' i‖ - cK 12)) := by
      have hexp : ∀ i j : Fin 7,
          ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) =
          (m' j / (2 * m' i)) * (hK 12 ‖q' j - q' i‖ - cK 12) +
          (m' i / (2 * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) -
          (hK 12 ‖q' j - q' i‖ - cK 12) := fun i j => by rw [hsplit i j]; ring
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym_sum]
      rw [← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hfirst : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          (m' j / m' i) * (hK 12 ‖q' j - q' i‖ - cK 12) = 7 * cK 12 := by
      have hi : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
            (m' j / m' i) * (hK 12 ‖q' j - q' i‖ - cK 12) = cK 12 := fun i => by
        have hmi := (hm'_pos i).ne'
        have hms : ∑ j ∈ Finset.univ.erase i, m' j = M - m' i := by
          have := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i)
          linarith
        calc ∑ j ∈ Finset.univ.erase i, (m' j / m' i) * (hK 12 ‖q' j - q' i‖ - cK 12)
            = (∑ j ∈ Finset.univ.erase i, m' j * hK 12 ‖q' j - q' i‖ -
               cK 12 * ∑ j ∈ Finset.univ.erase i, m' j) / m' i := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = (cK 12 * M - cK 12 * (M - m' i)) / m' i := by rw [hrow_K 12 (by norm_num) i, hms]
          _ = cK 12 := by field_simp; ring
      simp [hi]
    have hsecond : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, (hK 12 ‖q' j - q' i‖ - cK 12) =
        (∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, hK 12 ‖q' j - q' i‖) - 42 * cK 12 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
    rw [hfirst, hsecond]; ring
  have hterm_nn : ∀ i : Fin 7, ∀ j ∈ Finset.univ.erase i,
      0 ≤ ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) := by
    intro i j hj
    have hpos_h : 0 < hK 12 ‖q' j - q' i‖ - cK 12 := by
      linarith [h12_gt_c1_12 (hr_pos i j (Finset.ne_of_mem_erase hj).symm), hstep2_12]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity [hm'_pos i, hm'_pos j])) hpos_h.le
  have hlap_le : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) ≤ 0 := by
    linarith [hlap_eq, hstep3]
  have hlap_zero : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
        ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) = 0 :=
    le_antisymm hlap_le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => hterm_nn i j hj)
  have hm'_eq : ∀ i j : Fin 7, m' i = m' j := by
    intro i j
    by_cases hne : i = j
    · rw [hne]
    · have hi0 : ∑ k ∈ Finset.univ.erase i,
          ((m' i - m' k) ^ 2 / (2 * m' i * m' k)) * (hK 12 ‖q' k - q' i‖ - cK 12) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b hb => hterm_nn a b hb).mp
          hlap_zero i (Finset.mem_univ i)
      have hj0 : ((m' i - m' j) ^ 2 / (2 * m' i * m' j)) * (hK 12 ‖q' j - q' i‖ - cK 12) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b hb => hterm_nn i b hb).mp
          hi0 j (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
      have hpos_h : 0 < hK 12 ‖q' j - q' i‖ - cK 12 := by
        linarith [h12_gt_c1_12 (hr_pos i j hne), hstep2_12]
      have hdiv0 : (m' i - m' j) ^ 2 / (2 * m' i * m' j) = 0 :=
        (mul_eq_zero.mp hj0).resolve_right hpos_h.ne'
      have hsq0 : (m' i - m' j) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right (by positivity [hm'_pos i, hm'_pos j])
      linarith [sq_eq_zero_iff.mp hsq0]
  -- Step 5: Equal masses + Step 1 + E16 Wirtinger forces regular heptagon!
  refine ⟨fun i j => by simpa [m'] using hm'_eq (σ.symm i) (σ.symm j), ?_⟩
  let m₀ : ℝ := m' 0
  have hm₀_pos : 0 < m₀ := hm'_pos 0
  have hm'_const : ∀ i : Fin 7, m' i = m₀ := fun i => hm'_eq i 0
  have hM_eq : M = 7 * m₀ := by simp [M, hm'_const]
  have hE16_le : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
      phi16 (if i.val < j.val then θ j - θ i else θ i - θ j) ≤ 49 * c1 16 := by
    have h1 := hquad_K 16 (by norm_num)
    have h2 : ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i, m' i * m' j * hK 16 ‖q' j - q' i‖ =
        m₀ ^ 2 * ∑ i : Fin 7, ∑ j ∈ Finset.univ.erase i,
          phi16 (if i.val < j.val then θ j - θ i else θ i - θ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hm'_const i, hm'_const j, hr_eq_phi 16 i j (Finset.ne_of_mem_erase hj).symm, phiK_16_eq]; ring
    rw [h2, hM_eq] at h1
    nlinarith [sq_pos_of_pos hm₀_pos, hstep2_16]
  have hwirt := E16_minus_reg_ge_wirtinger θ hord hwrap hwrap2
  let θ₀ : ℝ := (∑ k : Fin 7, (θ k - 2 * Real.pi * k.val / 7)) / 7
  have hδ_sum0 : ∑ j : Fin 7, ((θ j - θ₀) - 2 * Real.pi * j.val / 7) ^ 2 = 0 := by
    have hpos_s : 0 < (8 / 5 : ℝ) * Real.sin (Real.pi / 7) ^ 2 := by
      positivity [sin_pi_div_seven_pos]
    have hle0 : (8 / 5 : ℝ) * Real.sin (Real.pi / 7) ^ 2 *
        ∑ j : Fin 7, ((θ j - θ₀) - 2 * Real.pi * j.val / 7) ^ 2 ≤ 0 := by linarith
    exact le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨θ₀, σ, fun i => ?_⟩
  have hi0 : ((θ i - θ₀) - 2 * Real.pi * i.val / 7) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hδ_sum0 i (Finset.mem_univ i)
  have hθ_eq : θ i = θ₀ + 2 * Real.pi * i.val / 7 := by linarith [sq_eq_zero_iff.mp hi0]
  rw [show q (σ i) = q' i from rfl, hq'_eq i, hθ_eq]

end OMA.CenteredCocircular7

theorem OMA.solution : type_of% @OMA.S_centered_cocircular_central_configurations_seven_bodies.main :=
  OMA.CenteredCocircular7.main_proof
