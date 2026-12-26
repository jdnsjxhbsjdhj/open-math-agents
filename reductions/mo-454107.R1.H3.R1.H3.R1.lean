import OMAReductions.R_mo_454107_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite-Degree Compactness and Circle-Laplace Reduction of mo-454107.R1.H3.R1.H3

We reduce the existence of a sharp complex-Gaussian Laplace certificate for the planar
hexagonal lattice (OMA.R_mo_454107_R1_H3_R1.H3) to three cleanly decoupled components:
- H1: The Cauchy-Laguerre circle integral identity for 0 < r < 1 and u >= 0, which also
      yields the Fourier dual identity via the half-period shift s -> s + 1/2 and the
      uniform linear-in-k bound |L_k(u)| exp(-u/2) <= 6(k+1).
- H2: Compactness of the weighted l1 embedding from weight (k+1)^4 to weight (k+1)^3.
- H3: Existence of uniformly (k+1)^4-bounded finite-degree approximate 2D Cohn-Elkies
      Laguerre polynomials achieving arbitrarily small error eps > 0.

From the limit Laguerre sequence c extracted by H2 from H3, we assemble an explicit
piecewise-circle complex-Gaussian Laplace kernel (w, z) supported on [k, k+1) with
radii r_k = (k+1)/(k+4). On each interval [k, k+1), all factors of |1 - zeta| cancel
identically in the envelope ||w|| * ||z + 1||^5 / (Re z)^3, reducing integrability
directly to sum (k+1)^3 |c_k| < infinity.
-/

namespace OMA.R_mo_454107_R1_H3_R1_H3_R1

open MeasureTheory Real Filter Topology

/-- Standard Laguerre polynomial L_k(u), matching OMA.R_mo_454107_R1.H3. -/
private noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private lemma laguerre_zero (k : ℕ) : laguerre k 0 = 1 := by
  unfold laguerre
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma norm_exp_two_pi_I_mul (s : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (s : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma norm_exp_neg_two_pi_I_mul (k : ℕ) (s : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma cayley_properties {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    1 - ζ ≠ 0 ∧
    1 + ζ ≠ 0 ∧
    ((1 + ζ) / (1 - ζ)) + 1 = 2 / (1 - ζ) ∧
    ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 ∧
    0 < ((1 + ζ) / (1 - ζ)).re := by
  have h1m : 1 - ζ ≠ 0 := by
    intro h0
    have heq : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hζ
    exact lt_irrefl 1 hζ
  have h1p : 1 + ζ ≠ 0 := by
    intro h0
    have heq : ζ = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hζ
    exact lt_irrefl 1 hζ
  have hadd : ((1 + ζ) / (1 - ζ)) + 1 = 2 / (1 - ζ) := by
    field_simp [h1m]
    ring
  have hre : ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
    rw [Complex.div_re]
    have hns1 : Complex.normSq (1 - ζ) = ‖1 - ζ‖ ^ 2 := (Complex.sq_norm (1 - ζ)).symm
    have hns2 : Complex.normSq ζ = ‖ζ‖ ^ 2 := (Complex.sq_norm ζ).symm
    rw [hns1]
    have hnum : (1 + ζ).re * (1 - ζ).re + (1 + ζ).im * (1 - ζ).im = 1 - ‖ζ‖ ^ 2 := by
      rw [← hns2, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have hne : ‖1 - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1m)
    field_simp [hne]
    linarith
  have hpos : 0 < ((1 + ζ) / (1 - ζ)).re := by
    rw [hre]
    have hnum_pos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hden_pos : 0 < ‖1 - ζ‖ ^ 2 := pow_pos (norm_pos_iff.mpr h1m) 2
    exact div_pos hnum_pos hden_pos
  exact ⟨h1m, h1p, hadd, hre, hpos⟩

private lemma circle_radius_bounds (k : ℕ) :
    let r : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 4)
    0 < r ∧ r < 1 ∧ 32 / (r ^ k * (1 - r ^ 2) ^ 3) ≤ 32 * Real.exp 3 * (4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
  intro r
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hr0 : 0 < r := div_pos hk1 hk4
  have hr1 : r < 1 := by
    rw [div_lt_one hk4]
    linarith
  have h1mr : 3 / (4 * ((k : ℝ) + 1)) ≤ 1 - r ^ 2 := by
    have h1 : 1 - r = 3 / ((k : ℝ) + 4) := by
      dsimp [r]
      field_simp [hk4.ne']
      ring
    have h2 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    have h3 : (k : ℝ) + 4 ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h4 : 3 / (4 * ((k : ℝ) + 1)) ≤ 3 / ((k : ℝ) + 4) := by
      gcongr
    linarith
  have hinv_pow : (r ^ k)⁻¹ ≤ Real.exp 3 := by
    have hinv : r⁻¹ = 1 + 3 / ((k : ℝ) + 1) := by
      dsimp [r]
      field_simp [hk1.ne', hk4.ne']
      ring
    rw [← inv_pow, hinv]
    have hexp1 : 1 + 3 / ((k : ℝ) + 1) ≤ Real.exp (3 / ((k : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (3 / ((k : ℝ) + 1))]
    have hpow : (1 + 3 / ((k : ℝ) + 1)) ^ k ≤ (Real.exp (3 / ((k : ℝ) + 1))) ^ k :=
      pow_le_pow_left₀ (by positivity) hexp1 k
    rw [← Real.exp_nat_mul] at hpow
    have hle3 : (k : ℝ) * (3 / ((k : ℝ) + 1)) ≤ 3 := by
      rw [mul_div_assoc', div_le_iff₀ hk1]
      linarith
    exact hpow.trans (Real.exp_le_exp.mpr hle3)
  have h1mr_pos : 0 < 3 / (4 * ((k : ℝ) + 1)) := by positivity
  have hcube : (3 / (4 * ((k : ℝ) + 1))) ^ 3 ≤ (1 - r ^ 2) ^ 3 :=
    pow_le_pow_left₀ h1mr_pos.le h1mr 3
  have hinv_cube : ((1 - r ^ 2) ^ 3)⁻¹ ≤ (4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
    have hle := inv_anti₀ (pow_pos h1mr_pos 3) hcube
    have hsimp : ((3 / (4 * ((k : ℝ) + 1))) ^ 3)⁻¹ = (4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
      field_simp [hk1.ne']
    linarith
  have hbound : 32 / (r ^ k * (1 - r ^ 2) ^ 3) ≤ 32 * Real.exp 3 * (4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
    rw [div_eq_mul_inv, mul_inv]
    have h1 : 0 ≤ (r ^ k)⁻¹ := by positivity
    have h1mr2_pos : 0 < 1 - r ^ 2 := lt_of_lt_of_le h1mr_pos h1mr
    have h2 : 0 ≤ ((1 - r ^ 2) ^ 3)⁻¹ := by positivity
    calc
      32 * ((r ^ k)⁻¹ * ((1 - r ^ 2) ^ 3)⁻¹)
          ≤ 32 * (Real.exp 3 * ((4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3)) := by
            gcongr
      _ = 32 * Real.exp 3 * (4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3 := by ring
  exact ⟨hr0, hr1, hbound⟩

private lemma one_le_weight_factor {z : ℂ} (hz : 0 < z.re) :
    1 ≤ ‖z + 1‖ ^ 5 / z.re ^ 3 ∧ 1 / z.re ≤ ‖z + 1‖ ^ 5 / z.re ^ 3 := by
  have hre_le : z.re + 1 ≤ ‖z + 1‖ := by
    have h1 : (z + 1).re ≤ ‖z + 1‖ := Complex.re_le_norm (z + 1)
    simpa using h1
  have hpow5 : (z.re + 1) ^ 5 ≤ ‖z + 1‖ ^ 5 :=
    pow_le_pow_left₀ (by linarith) hre_le 5
  have hpoly1 : z.re ^ 3 ≤ (z.re + 1) ^ 5 := by
    have hnn : 0 ≤ z.re ^ 5 + 5 * z.re ^ 4 + 9 * z.re ^ 3 + 10 * z.re ^ 2 + 5 * z.re + 1 := by
      positivity
    linarith
  have hpoly2 : z.re ^ 2 ≤ (z.re + 1) ^ 5 := by
    have hnn : 0 ≤ z.re ^ 5 + 5 * z.re ^ 4 + 10 * z.re ^ 3 + 9 * z.re ^ 2 + 5 * z.re + 1 := by
      positivity
    linarith
  constructor
  · rw [le_div_iff₀ (pow_pos hz 3)]
    linarith
  · rw [div_le_div_iff₀ hz (pow_pos hz 3)]
    have hmul : z.re ^ 3 ≤ z.re * ‖z + 1‖ ^ 5 := by
      have hle : z.re ^ 2 ≤ ‖z + 1‖ ^ 5 := le_trans hpoly2 hpow5
      nlinarith
    nlinarith

private lemma iUnion_Ico_nat_eq_Ici :
    (⋃ k : ℕ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.Ici (0 : ℝ) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨k, hk1, _⟩
    exact le_trans (Nat.cast_nonneg k) hk1
  · intro ht
    refine ⟨⌊t⌋₊, Nat.floor_le ht, Nat.lt_floor_add_one t⟩

private lemma succ_le_cube (k : ℕ) :
    (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 ∧ (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by
  have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma pairwise_disjoint_Ico_nat :
    Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro i j hij
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro t hti htj
  have hi : ⌊t⌋₊ = i := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hti.1)).mpr hti
  have hj : ⌊t⌋₊ = j := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) htj.1)).mpr htj
  exact hij (hi.symm.trans hj)

/-- H1: Cauchy-Laguerre circle integral identity for 0 < r < 1 and u >= 0. -/
def H1 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ (k : ℕ) (r u : ℝ), 0 < r → r < 1 → 0 ≤ u →
    (∫ s in (0 : ℝ)..1,
      let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
      let z : ℂ := (1 + ζ) / (1 - ζ)
      (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
        Complex.exp (-(z * (u : ℂ) / 2))) =
    (((r ^ k * L k u * Real.exp (-(u / 2))) : ℝ) : ℂ)

/-- H2: Compactness of the weighted l1 embedding from weight (k+1)^4 to weight (k+1)^3. -/
def H2 : Prop :=
  ∀ (B : ℝ) (seq : ℕ → ℕ → ℝ),
    0 ≤ B →
    (∀ n : ℕ, Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 4 * |seq n k|) ∧
      (∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * |seq n k|) ≤ B) →
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ),
      StrictMono φ ∧
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * |c k|) ∧
      Filter.Tendsto
        (fun n : ℕ => ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|)
        Filter.atTop (nhds 0)

/-- H3: Existence of uniformly (k+1)^4-bounded finite-degree approximate 2D Cohn-Elkies
Laguerre polynomials achieving arbitrarily small error eps > 0. -/
def H3 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (c : ℕ → ℝ),
      (∀ k : ℕ, N < k → c k = 0) ∧
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c k|) ≤ B ∧
      (∑ k ∈ Finset.range (N + 1), c k) = 1 ∧
      |(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k) - 1| ≤ ε ∧
      (∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u →
        (∑ k ∈ Finset.range (N + 1), c k * L k u * Real.exp (-(u / 2))) ≤ ε) ∧
      (∀ u : ℝ, 0 ≤ u →
        -ε ≤ (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * L k u * Real.exp (-(u / 2))))

theorem main : H1 → H2 → H3 → OMA.R_mo_454107_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3
  have dual_circle_integral :
      ∀ {k : ℕ} {r u : ℝ}, 0 < r → r < 1 → 0 ≤ u →
      (∫ s in (0 : ℝ)..1,
        let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
        let z : ℂ := (1 + ζ) / (1 - ζ)
        ((Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) / z) *
          Complex.exp (-((u : ℂ) / (2 * z)))) =
      ((((-1 : ℝ) ^ k * (r ^ k * laguerre k u * Real.exp (-(u / 2)))) : ℝ) : ℂ) := by
    intro k r u hr0 hr1 hu
    let f : ℝ → ℂ := fun s =>
      let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
      let z : ℂ := (1 + ζ) / (1 - ζ)
      (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
        Complex.exp (-(z * (u : ℂ) / 2))
    have hf_per : Function.Periodic f 1 := by
      intro s
      dsimp only [f]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * ((s + 1 : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) := by
        have harg : 2 * Real.pi * Complex.I * ((s + 1 : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (s : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h2 : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((s + 1 : ℝ) : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) := by
        have harg : -(2 * Real.pi * Complex.I * (k : ℂ) * ((s + 1 : ℝ) : ℂ)) =
            -(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) + (-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1, h2]
    have hf_shift : ∀ s : ℝ,
        f (s + 1 / 2) =
          ((-1 : ℂ) ^ k) *
            (let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
             let z : ℂ := (1 + ζ) / (1 - ζ)
             ((Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) / z) *
               Complex.exp (-((u : ℂ) / (2 * z)))) := by
      intro s
      dsimp only [f]
      set ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
      have hζ_norm : ‖ζ‖ < 1 := by
        dsimp only [ζ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul, mul_one]
        exact hr1
      obtain ⟨h1m, h1p, _, _, _⟩ := cayley_properties hζ_norm
      have hζ_half : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((s + 1 / 2 : ℝ) : ℂ)) = -ζ := by
        have harg : 2 * Real.pi * Complex.I * ((s + 1 / 2 : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (s : ℂ) + Real.pi * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
        dsimp only [ζ]
        ring
      have hek_half : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((s + 1 / 2 : ℝ) : ℂ))) =
          (-1 : ℂ) ^ k * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) := by
        have harg : -(2 * Real.pi * Complex.I * (k : ℂ) * ((s + 1 / 2 : ℝ) : ℂ)) =
            -(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) + (k : ℂ) * (-(Real.pi * Complex.I)) := by
          push_cast; ring
        have hpi : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        rw [harg, Complex.exp_add, Complex.exp_nat_mul, hpi]
        ring
      rw [hζ_half, hek_half]
      have h1 : 1 - -ζ = 1 + ζ := by ring
      have h2 : 1 + -ζ = 1 - ζ := by ring
      rw [h1, h2]
      have harg_eq : -((1 - ζ) / (1 + ζ) * (u : ℂ) / 2) = -((u : ℂ) / (2 * ((1 + ζ) / (1 - ζ)))) := by
        field_simp [h1m, h1p]
      rw [harg_eq]
      field_simp [h1m, h1p]
    have hint_shift : (∫ s in (0 : ℝ)..1, f (s + 1 / 2)) = ∫ s in (0 : ℝ)..1, f s := by
      rw [intervalIntegral.integral_comp_add_right (f := f) (1 / 2 : ℝ)]
      have h1 := hf_per.intervalIntegral_add_eq (0 + 1 / 2) 0
      have h2 : 0 + (1 : ℝ) / 2 + 1 = 1 + 1 / 2 := by ring
      have h3 : (0 : ℝ) + 1 = 1 := by ring
      rw [h2, h3] at h1
      exact h1
    have hprimal : (∫ s in (0 : ℝ)..1, f s) = (((r ^ k * laguerre k u * Real.exp (-(u / 2))) : ℝ) : ℂ) := by
      simpa [f, laguerre] using hH1 k r u hr0 hr1 hu
    have hmul : ((-1 : ℂ) ^ k) * (∫ s in (0 : ℝ)..1,
        let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
        let z : ℂ := (1 + ζ) / (1 - ζ)
        ((Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) / z) *
          Complex.exp (-((u : ℂ) / (2 * z)))) =
        (((r ^ k * laguerre k u * Real.exp (-(u / 2))) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcongr : (∫ s in (0 : ℝ)..1,
          (-1 : ℂ) ^ k *
            (let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
             let z : ℂ := (1 + ζ) / (1 - ζ)
             ((Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) / z) *
               Complex.exp (-((u : ℂ) / (2 * z))))) =
          ∫ s in (0 : ℝ)..1, f (s + 1 / 2) :=
        intervalIntegral.integral_congr fun s _ => (hf_shift s).symm
      rw [hcongr, hint_shift, hprimal]
    have hneg_sq : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
      rw [← mul_pow]
      norm_num
    have hres := congrArg (fun x : ℂ => ((-1 : ℂ) ^ k) * x) hmul
    dsimp only at hres
    rw [← mul_assoc, hneg_sq, one_mul] at hres
    rw [hres]
    push_cast
    ring
  have laguerre_bound : ∀ (k : ℕ) {u : ℝ}, 0 ≤ u →
      |laguerre k u * Real.exp (-(u / 2))| ≤ 6 * ((k : ℝ) + 1) := by
    intro k u hu
    let r : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hr0 : 0 < r := div_pos hk1 hk2
    have hr1 : r < 1 := by
      rw [div_lt_one hk2]
      linarith
    have heq : (((r ^ k * laguerre k u * Real.exp (-(u / 2))) : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..1,
          let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
          let z : ℂ := (1 + ζ) / (1 - ζ)
          (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
            Complex.exp (-(z * (u : ℂ) / 2)) := by
      symm
      simpa [laguerre] using hH1 k r u hr0 hr1 hu
    have hnorm_le : ‖(((r ^ k * laguerre k u * Real.exp (-(u / 2))) : ℝ) : ℂ)‖ ≤ ((k : ℝ) + 2) := by
      rw [heq]
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (k : ℝ) + 2) (f := fun s : ℝ =>
          let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
          let z : ℂ := (1 + ζ) / (1 - ζ)
          (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
            Complex.exp (-(z * (u : ℂ) / 2)))
        (fun s _ => by
          dsimp only
          set ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
          have hζ_norm : ‖ζ‖ = r := by
            dsimp only [ζ]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul, mul_one]
          obtain ⟨_, _, _, _, hz_pos⟩ := cayley_properties (by rw [hζ_norm]; exact hr1)
          have h1m_ge : 1 - r ≤ ‖1 - ζ‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) ζ
            rw [norm_one, hζ_norm] at htri
            exact htri
          have hexp_le : ‖Complex.exp (-(((1 + ζ) / (1 - ζ)) * (u : ℂ) / 2))‖ ≤ 1 := by
            rw [Complex.norm_exp]
            have hre_le : (-(((1 + ζ) / (1 - ζ)) * (u : ℂ) / 2)).re ≤ 0 := by
              have hre_eq : (-(((1 + ζ) / (1 - ζ)) * (u : ℂ) / 2)).re =
                  -((1 + ζ) / (1 - ζ)).re * u / 2 := by
                simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
                ring
              rw [hre_eq]
              nlinarith
            exact Real.exp_le_one_iff.mpr hre_le
          rw [norm_mul, norm_div, norm_exp_neg_two_pi_I_mul]
          have h1mr_eq : 1 - r = 1 / ((k : ℝ) + 2) := by
            dsimp only [r]
            field_simp [hk2.ne']
            ring
          have hinv_le : 1 / ‖1 - ζ‖ ≤ (k : ℝ) + 2 := by
            have hpos : 0 < 1 - r := sub_pos.mpr hr1
            have hle := one_div_le_one_div_of_le hpos h1m_ge
            rw [h1mr_eq, one_div_one_div] at hle
            exact hle
          calc
            1 / ‖1 - ζ‖ * ‖Complex.exp (-(((1 + ζ) / (1 - ζ)) * (u : ℂ) / 2))‖
                ≤ ((k : ℝ) + 2) * 1 := by
                  gcongr
            _ = (k : ℝ) + 2 := mul_one _)
      simpa using hconst
    rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, abs_mul,
      abs_of_pos (pow_pos hr0 k)] at hnorm_le
    have hinv_pow : (r ^ k)⁻¹ ≤ 3 := by
      have hinv : r⁻¹ = 1 + 1 / ((k : ℝ) + 1) := by
        dsimp only [r]
        field_simp [hk1.ne', hk2.ne']
        ring
      rw [← inv_pow, hinv]
      have hexp1 : 1 + 1 / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]
      have hpow : (1 + 1 / ((k : ℝ) + 1)) ^ k ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ k :=
        pow_le_pow_left₀ (by positivity) hexp1 k
      rw [← Real.exp_nat_mul] at hpow
      have hle1 : (k : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hk1]
        linarith
      have he3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      exact hpow.trans ((Real.exp_le_exp.mpr hle1).trans he3)
    have h1 : |laguerre k u * Real.exp (-(u / 2))| ≤ (r ^ k)⁻¹ * ((k : ℝ) + 2) := by
      have hrk_pos : 0 < r ^ k := pow_pos hr0 k
      rw [← div_eq_inv_mul, le_div_iff₀' hrk_pos]
      exact hnorm_le
    have h2 : (r ^ k)⁻¹ * ((k : ℝ) + 2) ≤ 3 * ((k : ℝ) + 2) := by gcongr
    have h3 : 3 * ((k : ℝ) + 2) ≤ 6 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  rcases hH3 with ⟨B, hB_pos, happrox⟩
  -- Step 1: Extract approximating sequence at eps_n = 1 / (n + 1)
  have hex : ∀ n : ℕ, ∃ (N : ℕ) (c : ℕ → ℝ),
      (∀ k : ℕ, N < k → c k = 0) ∧
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c k|) ≤ B ∧
      (∑ k ∈ Finset.range (N + 1), c k) = 1 ∧
      |(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k) - 1| ≤ 1 / ((n : ℝ) + 1) ∧
      (∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u →
        (∑ k ∈ Finset.range (N + 1), c k * laguerre k u * Real.exp (-(u / 2))) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ u : ℝ, 0 ≤ u →
        -(1 / ((n : ℝ) + 1)) ≤
          (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2)))) := by
    intro n
    simpa [laguerre] using happrox (1 / ((n : ℝ) + 1)) (by positivity)
  choose N seq hsupp hbound hval0 hfval0 hle_n hge_n using hex
  -- Step 2: Apply H2 compactness to obtain limit coefficients c
  have hseq_wt4 : ∀ n : ℕ,
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 4 * |seq n k|) ∧
      (∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * |seq n k|) ≤ B := by
    intro n
    have hzero : ∀ k ∉ Finset.range (N n + 1), ((k : ℝ) + 1) ^ 4 * |seq n k| = 0 := by
      intro k hk
      have hgt : N n < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      simp [hsupp n k hgt]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [tsum_eq_sum hzero]
    exact hbound n
  obtain ⟨φ, c, hφ_mono, hc_wt3, hconv⟩ := hH2 B seq hB_pos.le hseq_wt4
  have hc_abs : Summable (fun k : ℕ => |c k|) := by
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hc_wt3
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).1
    nlinarith [abs_nonneg (c k)]
  have hc_sum : Summable c := hc_abs.of_abs
  have hc_alt_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * c k) := by
    refine Summable.of_norm_bounded hc_abs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hseq_sum_eq : ∀ n : ℕ, (∑' k : ℕ, seq n k) = 1 := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (N n + 1))]
    · exact hval0 n
    · intro k hk
      exact hsupp n k (by simp only [Finset.mem_range, not_lt] at hk; omega)
  have hseq_alt_eq : ∀ n : ℕ, |(∑' k : ℕ, (-1 : ℝ) ^ k * seq n k) - 1| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (N n + 1))]
    · exact hfval0 n
    · intro k hk
      simp [hsupp n k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
  have hseq_sum_able : ∀ n : ℕ, Summable (seq n) := fun n =>
    summable_of_ne_finset_zero (s := Finset.range (N n + 1)) fun k hk =>
      hsupp n k (by simp only [Finset.mem_range, not_lt] at hk; omega)
  have hseq_alt_able : ∀ n : ℕ, Summable (fun k : ℕ => (-1 : ℝ) ^ k * seq n k) := fun n =>
    summable_of_ne_finset_zero (s := Finset.range (N n + 1)) fun k hk => by
      simp [hsupp n k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
  have hdiff_wt3 : ∀ n : ℕ, Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) := by
    intro n
    have hseq3 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * |seq (φ n) k|) :=
      summable_of_ne_finset_zero (s := Finset.range (N (φ n) + 1)) fun k hk => by
        simp [hsupp (φ n) k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hseq3.add hc_wt3)
    have htri : |seq (φ n) k - c k| ≤ |seq (φ n) k| + |c k| := abs_sub _ _
    have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by positivity
    nlinarith
  have hinv_tendsto : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_mono.tendsto_atTop
  -- Limit values of c at u = 0
  have hc_val0 : (∑' k : ℕ, c k) = 1 := by
    have hle_err : ∀ n : ℕ, |(∑' k : ℕ, c k) - 1| ≤
        ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k| := by
      intro n
      have hdiff_eq : (∑' k : ℕ, c k) - 1 = ∑' k : ℕ, (c k - seq (φ n) k) := by
        rw [← hseq_sum_eq (φ n), ← hc_sum.tsum_sub (hseq_sum_able (φ n))]
      rw [hdiff_eq]
      have hdiff_abs : Summable (fun k : ℕ => |c k - seq (φ n) k|) := by
        refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hdiff_wt3 n)
        rw [abs_sub_comm]
        have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).1
        nlinarith [abs_nonneg (seq (φ n) k - c k)]
      calc
        |∑' k : ℕ, (c k - seq (φ n) k)|
            = ‖∑' k : ℕ, (c k - seq (φ n) k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖c k - seq (φ n) k‖ := norm_tsum_le_tsum_norm hdiff_abs
        _ = ∑' k : ℕ, |seq (φ n) k - c k| := by
            congr 1 with k
            rw [Real.norm_eq_abs, abs_sub_comm]
        _ ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k| := by
            refine Summable.tsum_le_tsum (fun k => ?_) (by simpa [abs_sub_comm] using hdiff_abs) (hdiff_wt3 n)
            have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).1
            nlinarith [abs_nonneg (seq (φ n) k - c k)]
    have h0 : |(∑' k : ℕ, c k) - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hconv hle_err
    linarith [abs_nonneg ((∑' k : ℕ, c k) - 1), abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))]
  have hc_fval0 : (∑' k : ℕ, (-1 : ℝ) ^ k * c k) = 1 := by
    have hle_err : ∀ n : ℕ, |(∑' k : ℕ, (-1 : ℝ) ^ k * c k) - 1| ≤
        (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) + 1 / ((φ n : ℝ) + 1) := by
      intro n
      have htri : |(∑' k : ℕ, (-1 : ℝ) ^ k * c k) - 1| ≤
          |(∑' k : ℕ, (-1 : ℝ) ^ k * c k) - (∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k)| +
          |(∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k) - 1| := by
        have hsplit : (∑' k : ℕ, (-1 : ℝ) ^ k * c k) - 1 =
            ((∑' k : ℕ, (-1 : ℝ) ^ k * c k) - (∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k)) +
            ((∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k) - 1) := by ring
        rw [hsplit]
        exact abs_add_le _ _
      have hdiff_le : |(∑' k : ℕ, (-1 : ℝ) ^ k * c k) - (∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k)| ≤
          ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k| := by
        rw [← hc_alt_sum.tsum_sub (hseq_alt_able (φ n))]
        have hsub_eq : (fun k : ℕ => (-1 : ℝ) ^ k * c k - (-1 : ℝ) ^ k * seq (φ n) k) =
            fun k : ℕ => (-1 : ℝ) ^ k * (c k - seq (φ n) k) := by
          ext k; ring
        rw [hsub_eq]
        have habs_sum : Summable (fun k : ℕ => |(-1 : ℝ) ^ k * (c k - seq (φ n) k)|) := by
          refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hdiff_wt3 n)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
          have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).1
          nlinarith [abs_nonneg (seq (φ n) k - c k)]
        calc
          |∑' k : ℕ, (-1 : ℝ) ^ k * (c k - seq (φ n) k)|
              = ‖∑' k : ℕ, (-1 : ℝ) ^ k * (c k - seq (φ n) k)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' k : ℕ, ‖(-1 : ℝ) ^ k * (c k - seq (φ n) k)‖ := norm_tsum_le_tsum_norm habs_sum
          _ ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k| := by
              refine Summable.tsum_le_tsum (fun k => ?_) habs_sum (hdiff_wt3 n)
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
              have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).1
              nlinarith [abs_nonneg (seq (φ n) k - c k)]
      linarith [hseq_alt_eq (φ n)]
    have htend : Tendsto (fun n : ℕ =>
        (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) + 1 / ((φ n : ℝ) + 1))
        atTop (nhds 0) := by
      simpa using hconv.add hinv_tendsto
    have h0 : |(∑' k : ℕ, (-1 : ℝ) ^ k * c k) - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_err
    linarith [abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))]
  -- Limit sign conditions on c
  have hc_le : ∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u →
      (∑' k : ℕ, c k * laguerre k u * Real.exp (-(u / 2))) ≤ 0 := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    have hL_sum : Summable (fun k : ℕ => c k * laguerre k u * Real.exp (-(u / 2))) := by
      refine Summable.of_norm_bounded (hc_wt3.mul_left 6) fun k => ?_
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      have hLb := laguerre_bound k hu0
      have hk_le : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).2
      calc
        |c k| * |laguerre k u * Real.exp (-(u / 2))|
            ≤ |c k| * (6 * ((k : ℝ) + 1)) := by gcongr
        _ ≤ |c k| * (6 * ((k : ℝ) + 1) ^ 3) := by gcongr
        _ = 6 * (((k : ℝ) + 1) ^ 3 * |c k|) := by ring
    have hle_err : ∀ n : ℕ, (∑' k : ℕ, c k * laguerre k u * Real.exp (-(u / 2))) ≤
        6 * (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) + 1 / ((φ n : ℝ) + 1) := by
      intro n
      have hseq_L_able : Summable (fun k : ℕ => seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) :=
        summable_of_ne_finset_zero (s := Finset.range (N (φ n) + 1)) fun k hk => by
          simp [hsupp (φ n) k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
      have hseq_L_eq : (∑' k : ℕ, seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) =
          ∑ k ∈ Finset.range (N (φ n) + 1), seq (φ n) k * laguerre k u * Real.exp (-(u / 2)) :=
        tsum_eq_sum fun k hk => by
          simp [hsupp (φ n) k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
      have hdiff_le : (∑' k : ℕ, c k * laguerre k u * Real.exp (-(u / 2))) -
          (∑' k : ℕ, seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) ≤
          6 * (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) := by
        rw [← hL_sum.tsum_sub hseq_L_able, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_) (hL_sum.sub hseq_L_able) ((hdiff_wt3 n).mul_left 6)
        have hfac : c k * laguerre k u * Real.exp (-(u / 2)) -
            seq (φ n) k * laguerre k u * Real.exp (-(u / 2)) =
            (c k - seq (φ n) k) * (laguerre k u * Real.exp (-(u / 2))) := by ring
        rw [hfac]
        have hLb := laguerre_bound k hu0
        have hk_le : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).2
        calc
          (c k - seq (φ n) k) * (laguerre k u * Real.exp (-(u / 2)))
              ≤ |(c k - seq (φ n) k) * (laguerre k u * Real.exp (-(u / 2)))| := le_abs_self _
          _ = |seq (φ n) k - c k| * |laguerre k u * Real.exp (-(u / 2))| := by
              rw [abs_mul, abs_sub_comm]
          _ ≤ |seq (φ n) k - c k| * (6 * ((k : ℝ) + 1)) := by gcongr
          _ ≤ |seq (φ n) k - c k| * (6 * ((k : ℝ) + 1) ^ 3) := by gcongr
          _ = 6 * (((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) := by ring
      have hseq_le : (∑' k : ℕ, seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) ≤
          1 / ((φ n : ℝ) + 1) := by
        rw [hseq_L_eq]
        exact hle_n (φ n) u hu
      linarith
    have htend : Tendsto (fun n : ℕ =>
        6 * (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) + 1 / ((φ n : ℝ) + 1))
        atTop (nhds 0) := by
      simpa using (hconv.const_mul 6).add hinv_tendsto
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_err
  have hc_ge : ∀ u : ℝ, 0 ≤ u →
      0 ≤ (∑' k : ℕ, (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) := by
    intro u hu0
    have hL_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) := by
      refine Summable.of_norm_bounded (hc_wt3.mul_left 6) fun k => ?_
      rw [Real.norm_eq_abs]
      have hfac : (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2)) =
          (-1 : ℝ) ^ k * (c k * (laguerre k u * Real.exp (-(u / 2)))) := by ring
      rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
      have hLb := laguerre_bound k hu0
      have hk_le : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).2
      calc
        |c k| * |laguerre k u * Real.exp (-(u / 2))|
            ≤ |c k| * (6 * ((k : ℝ) + 1)) := by gcongr
        _ ≤ |c k| * (6 * ((k : ℝ) + 1) ^ 3) := by gcongr
        _ = 6 * (((k : ℝ) + 1) ^ 3 * |c k|) := by ring
    have hge_err : ∀ n : ℕ,
        -(6 * (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) + 1 / ((φ n : ℝ) + 1)) ≤
          (∑' k : ℕ, (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) := by
      intro n
      have hseq_L_able : Summable (fun k : ℕ =>
          (-1 : ℝ) ^ k * seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) :=
        summable_of_ne_finset_zero (s := Finset.range (N (φ n) + 1)) fun k hk => by
          simp [hsupp (φ n) k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
      have hseq_L_eq : (∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) =
          ∑ k ∈ Finset.range (N (φ n) + 1),
            (-1 : ℝ) ^ k * seq (φ n) k * laguerre k u * Real.exp (-(u / 2)) :=
        tsum_eq_sum fun k hk => by
          simp [hsupp (φ n) k (by simp only [Finset.mem_range, not_lt] at hk; omega)]
      have hdiff_le : (∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) -
          (∑' k : ℕ, (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) ≤
          6 * (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) := by
        rw [← hseq_L_able.tsum_sub hL_sum, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_) (hseq_L_able.sub hL_sum) ((hdiff_wt3 n).mul_left 6)
        have hfac : (-1 : ℝ) ^ k * seq (φ n) k * laguerre k u * Real.exp (-(u / 2)) -
            (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2)) =
            (-1 : ℝ) ^ k * ((seq (φ n) k - c k) * (laguerre k u * Real.exp (-(u / 2)))) := by ring
        rw [hfac]
        have hLb := laguerre_bound k hu0
        have hk_le : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := (succ_le_cube k).2
        calc
          (-1 : ℝ) ^ k * ((seq (φ n) k - c k) * (laguerre k u * Real.exp (-(u / 2))))
              ≤ |(-1 : ℝ) ^ k * ((seq (φ n) k - c k) * (laguerre k u * Real.exp (-(u / 2))))| :=
                le_abs_self _
          _ = |seq (φ n) k - c k| * |laguerre k u * Real.exp (-(u / 2))| := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
          _ ≤ |seq (φ n) k - c k| * (6 * ((k : ℝ) + 1)) := by gcongr
          _ ≤ |seq (φ n) k - c k| * (6 * ((k : ℝ) + 1) ^ 3) := by gcongr
          _ = 6 * (((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) := by ring
      have hseq_ge : -(1 / ((φ n : ℝ) + 1)) ≤
          (∑' k : ℕ, (-1 : ℝ) ^ k * seq (φ n) k * laguerre k u * Real.exp (-(u / 2))) := by
        rw [hseq_L_eq]
        exact hge_n (φ n) u hu0
      linarith
    have htend : Tendsto (fun n : ℕ =>
        -(6 * (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) + 1 / ((φ n : ℝ) + 1)))
        atTop (nhds 0) := by
      simpa using ((hconv.const_mul 6).add hinv_tendsto).neg
    exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds hge_err
  -- Step 3: Build piecewise-circle complex-Gaussian Laplace kernel (w, z)
  let rOf : ℕ → ℝ := fun k => ((k : ℝ) + 1) / ((k : ℝ) + 4)
  let zetaOf : ℝ → ℂ := fun t =>
    let k := ⌊t⌋₊
    let s : ℝ := t - (k : ℝ)
    ((rOf k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
  let z : ℝ → ℂ := fun t =>
    if 0 ≤ t then (1 + zetaOf t) / (1 - zetaOf t) else 1
  let w : ℝ → ℂ := fun t =>
    if 0 ≤ t then
      let k := ⌊t⌋₊
      let s : ℝ := t - (k : ℝ)
      ((c k : ℝ) : ℂ) * (((rOf k : ℝ) : ℂ) ^ k)⁻¹ *
        (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - zetaOf t))
    else 0
  have hfloor_meas : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
  have hnat_to_c : ∀ f : ℕ → ℂ, Measurable (fun t : ℝ => f ⌊t⌋₊) := fun f =>
    (measurable_of_countable f).comp hfloor_meas
  have hs_meas : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (measurable_id.sub ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hfloor_meas))
  have hzeta_meas : Measurable zetaOf := by
    refine (hnat_to_c (fun k => ((rOf k : ℝ) : ℂ))).mul ?_
    exact Complex.measurable_exp.comp (measurable_const.mul hs_meas)
  have hz_meas : AEStronglyMeasurable z volume := by
    have hm : Measurable z :=
      Measurable.ite measurableSet_Ici
        ((measurable_const.add hzeta_meas).div (measurable_const.sub hzeta_meas))
        measurable_const
    exact hm.aestronglyMeasurable
  have hw_meas : AEStronglyMeasurable w volume := by
    have hm : Measurable w := by
      refine Measurable.ite measurableSet_Ici ?_ measurable_const
      have h1 : Measurable (fun t : ℝ => ((c ⌊t⌋₊ : ℝ) : ℂ) * (((rOf ⌊t⌋₊ : ℝ) : ℂ) ^ ⌊t⌋₊)⁻¹) :=
        hnat_to_c (fun k => ((c k : ℝ) : ℂ) * (((rOf k : ℝ) : ℂ) ^ k)⁻¹)
      have h2 : Measurable (fun t : ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * ((⌊t⌋₊ : ℝ) : ℂ) * ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)))) := by
        refine Complex.measurable_exp.comp ?_
        refine Measurable.neg ?_
        exact ((measurable_const.mul (hnat_to_c (fun k => ((k : ℝ) : ℂ)))).mul hs_meas)
      have h2' : Measurable (fun t : ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (⌊t⌋₊ : ℂ) * ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)))) := by
        simpa using h2
      exact h1.mul (h2'.div (measurable_const.sub hzeta_meas))
    exact hm.aestronglyMeasurable
  have hzeta_norm : ∀ t : ℝ, 0 ≤ t → ‖zetaOf t‖ = rOf ⌊t⌋₊ := by
    intro t _
    dsimp only [zetaOf]
    obtain ⟨hr0, _, _⟩ := circle_radius_bounds ⌊t⌋₊
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul, mul_one]
  have hz_re : ∀ t : ℝ, 0 < (z t).re := by
    intro t
    dsimp only [z]
    split_ifs with ht
    · obtain ⟨_, hr1, _⟩ := circle_radius_bounds ⌊t⌋₊
      have hlt : ‖zetaOf t‖ < 1 := by rw [hzeta_norm t ht]; exact hr1
      exact (cayley_properties hlt).2.2.2.2
    · norm_num
  -- Step 4: Integrability of M(t) = ||w t|| * ||z t + 1||^5 / (z t).re^3
  let M : ℝ → ℝ := fun t => ‖w t‖ * ‖z t + 1‖ ^ 5 / (z t).re ^ 3
  have hM_Iio : ∀ t ∈ Set.Iio (0 : ℝ), M t = 0 := by
    intro t ht
    have hnot : ¬ (0 ≤ t) := not_le.mpr ht
    simp [M, w, hnot]
  have hM_Ico : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) →
      M t = 32 * |c k| / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3) := by
    intro k t ht
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
    have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht0).mpr ht
    obtain ⟨hr0, hr1, _⟩ := circle_radius_bounds k
    have hr0' : 0 < rOf k := hr0
    have hr1' : rOf k < 1 := hr1
    have hζ_norm : ‖zetaOf t‖ = rOf k := by rw [hzeta_norm t ht0, hfl]
    have hζ_lt : ‖zetaOf t‖ < 1 := by rw [hζ_norm]; exact hr1'
    obtain ⟨h1m, _, hadd, hre, _⟩ := cayley_properties hζ_lt
    have h1m_pos : 0 < ‖1 - zetaOf t‖ := norm_pos_iff.mpr h1m
    have h1mr2_pos : 0 < 1 - rOf k ^ 2 := by nlinarith
    have hw_norm : ‖w t‖ = |c k| / (rOf k ^ k * ‖1 - zetaOf t‖) := by
      dsimp only [w]
      rw [if_pos ht0, hfl]
      rw [norm_mul, norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hr0'.le, norm_exp_neg_two_pi_I_mul]
      field_simp [(pow_pos hr0' k).ne', h1m_pos.ne']
    have hz1_norm : ‖z t + 1‖ = 2 / ‖1 - zetaOf t‖ := by
      dsimp only [z]
      rw [if_pos ht0, hadd, norm_div]
      norm_num
    have hzre_eq : (z t).re = (1 - rOf k ^ 2) / ‖1 - zetaOf t‖ ^ 2 := by
      dsimp only [z]
      rw [if_pos ht0, hre, hζ_norm]
    dsimp only [M]
    rw [hw_norm, hz1_norm, hzre_eq]
    field_simp [(pow_pos hr0' k).ne', h1m_pos.ne', h1mr2_pos.ne']
    ring
  have hM_int_Ico : ∀ k : ℕ, IntegrableOn M (Set.Ico (k : ℝ) ((k : ℝ) + 1)) volume := by
    intro k
    have hconst : IntegrableOn (fun _ : ℝ => 32 * |c k| / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3))
        (Set.Ico (k : ℝ) ((k : ℝ) + 1)) volume := by
      simp
    exact hconst.congr_fun (fun t ht => (hM_Ico k t ht).symm) measurableSet_Ico
  have hM_norm_Ico : ∀ k : ℕ,
      (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖M t‖) =
        32 * |c k| / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3) := by
    intro k
    have hcongr : (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖M t‖) =
        ∫ _ in Set.Ico (k : ℝ) ((k : ℝ) + 1),
          (32 * |c k| / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3)) := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      rw [hM_Ico k t ht, Real.norm_eq_abs, abs_of_nonneg]
      obtain ⟨hr0, hr1, _⟩ := circle_radius_bounds k
      have hr0' : 0 < rOf k := hr0
      have hr1' : rOf k < 1 := hr1
      have h1mr2 : 0 < 1 - rOf k ^ 2 := by nlinarith
      positivity
    rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ico]
    simp
  have hM_summable : Summable (fun k : ℕ => ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖M t‖) := by
    simp_rw [hM_norm_Ico]
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (hc_wt3.mul_left (32 * Real.exp 3 * (4 / 3) ^ 3))
    · obtain ⟨hr0, hr1, _⟩ := circle_radius_bounds k
      have hr0' : 0 < rOf k := hr0
      have hr1' : rOf k < 1 := hr1
      have : 0 < 1 - rOf k ^ 2 := by nlinarith
      positivity
    · obtain ⟨_, _, hbd⟩ := circle_radius_bounds k
      have hrew : 32 * |c k| / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3) =
          (32 / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3)) * |c k| := by ring
      rw [hrew]
      calc
        (32 / (rOf k ^ k * (1 - rOf k ^ 2) ^ 3)) * |c k|
            ≤ (32 * Real.exp 3 * (4 / 3) ^ 3 * ((k : ℝ) + 1) ^ 3) * |c k| := by gcongr
        _ = 32 * Real.exp 3 * (4 / 3) ^ 3 * (((k : ℝ) + 1) ^ 3 * |c k|) := by ring
  have hM_int_Ici : IntegrableOn M (Set.Ici (0 : ℝ)) volume := by
    rw [← iUnion_Ico_nat_eq_Ici]
    exact integrableOn_iUnion_of_summable_integral_norm hM_int_Ico hM_summable
  have hM_int_Iio : IntegrableOn M (Set.Iio (0 : ℝ)) volume :=
    (integrableOn_zero (s := Set.Iio (0 : ℝ)) (μ := volume)).congr_fun
      (fun t ht => (hM_Iio t ht).symm) measurableSet_Iio
  have hM_int : Integrable M volume := by
    rw [← integrableOn_univ]
    have huniv : (Set.univ : Set ℝ) = Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) :=
      (Set.Iio_union_Ici (a := (0 : ℝ))).symm
    rw [huniv]
    exact hM_int_Iio.union hM_int_Ici
  -- Step 5: Evaluate primal and dual integrals via H1 and dual_circle_integral
  have hprimal_eval : ∀ u : ℝ, 0 ≤ u →
      (∫ t : ℝ, (w t * Complex.exp (-(z t * (u : ℂ) / 2))).re) =
        ∑' k : ℕ, c k * laguerre k u * Real.exp (-(u / 2)) := by
    intro u hu
    let F : ℝ → ℂ := fun t => w t * Complex.exp (-(z t * (u : ℂ) / 2))
    have hF_meas : AEStronglyMeasurable F volume := by
      have hexp : AEMeasurable (fun t : ℝ => Complex.exp (-(z t * (u : ℂ) / 2))) volume :=
        Complex.measurable_exp.comp_aemeasurable
          (((hz_meas.aemeasurable.mul aemeasurable_const).div aemeasurable_const).neg)
      exact (hw_meas.aemeasurable.mul hexp).aestronglyMeasurable
    have hF_dom : ∀ t : ℝ, ‖F t‖ ≤ M t := by
      intro t
      dsimp only [F, M]
      have hexp_le : ‖Complex.exp (-(z t * (u : ℂ) / 2))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-(z t * (u : ℂ) / 2)).re = -(z t).re * u / 2 := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hz_re t])
      have hfac := (one_le_weight_factor (hz_re t)).1
      rw [norm_mul]
      calc
        ‖w t‖ * ‖Complex.exp (-(z t * (u : ℂ) / 2))‖ ≤ ‖w t‖ * 1 := by gcongr
        _ = ‖w t‖ := mul_one _
        _ ≤ ‖w t‖ * (‖z t + 1‖ ^ 5 / (z t).re ^ 3) := by
            have := norm_nonneg (w t)
            nlinarith
        _ = ‖w t‖ * ‖z t + 1‖ ^ 5 / (z t).re ^ 3 := by ring
    have hF_int : Integrable F volume :=
      hM_int.mono' hF_meas (Eventually.of_forall hF_dom)
    have hFre_int : Integrable (fun t : ℝ => (F t).re) volume :=
      Complex.reCLM.integrable_comp hF_int
    rw [← intervalIntegral.integral_Iio_add_Ici hFre_int.integrableOn hFre_int.integrableOn]
    have hIio_zero : (∫ t in Set.Iio (0 : ℝ), (F t).re) = 0 := by
      have hzero : ∀ t ∈ Set.Iio (0 : ℝ), (F t).re = 0 := by
        intro t ht
        have hnot : ¬ (0 ≤ t) := not_le.mpr ht
        simp [F, w, hnot]
      rw [setIntegral_congr_fun measurableSet_Iio hzero, integral_zero]
    rw [hIio_zero, zero_add, ← iUnion_Ico_nat_eq_Ici,
      MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) pairwise_disjoint_Ico_nat
        (by rw [iUnion_Ico_nat_eq_Ici]; exact hFre_int.integrableOn)]
    congr 1 with k
    have hre_comm : (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), (F t).re) =
        (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), F t).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hF_int.integrableOn
    rw [hre_comm, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
    have hshift : (∫ t in (k : ℝ)..((k : ℝ) + 1), F t) = ∫ s in (0 : ℝ)..1, F ((k : ℝ) + s) := by
      have hcomp := intervalIntegral.integral_comp_add_left (f := F) (a := (0 : ℝ)) (b := 1) (k : ℝ)
      simp only [add_zero] at hcomp
      exact hcomp.symm
    rw [hshift]
    obtain ⟨hr0, hr1, _⟩ := circle_radius_bounds k
    have hr0' : 0 < rOf k := hr0
    have hr1' : rOf k < 1 := hr1
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        F ((k : ℝ) + s) =
          (((c k : ℝ) : ℂ) * (((rOf k : ℝ) : ℂ) ^ k)⁻¹) *
            (let ζ : ℂ := ((rOf k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
             let z0 : ℂ := (1 + ζ) / (1 - ζ)
             (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
               Complex.exp (-(z0 * (u : ℂ) / 2))) := by
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne1] with s hs_ne1 hs_mem
      rw [Set.uIoc_of_le zero_le_one] at hs_mem
      have hs0 : 0 ≤ s := hs_mem.1.le
      have hs1 : s < 1 := lt_of_le_of_ne hs_mem.2 hs_ne1
      have hks0 : 0 ≤ (k : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfl : ⌊(k : ℝ) + s⌋₊ = k := by
        rw [Nat.floor_eq_iff hks0]
        constructor <;> linarith
      have hsub : (k : ℝ) + s - (k : ℝ) = s := by ring
      dsimp only [F, w, z, zetaOf]
      rw [if_pos hks0, if_pos hks0, hfl, hsub]
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    have hh1 := hH1 k (rOf k) u hr0' hr1' hu
    dsimp only [laguerre] at *
    rw [hh1]
    have hrk_ne : ((rOf k : ℝ) : ℂ) ^ k ≠ 0 := by
      exact_mod_cast (pow_pos hr0' k).ne'
    have hprod : ((c k : ℝ) : ℂ) * (((rOf k : ℝ) : ℂ) ^ k)⁻¹ *
        (((rOf k ^ k * (∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) *
          Real.exp (-(u / 2))) : ℝ) : ℂ) =
        (((c k * (∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) *
          Real.exp (-(u / 2))) : ℝ) : ℂ) := by
      push_cast
      field_simp [hrk_ne]
    rw [hprod, Complex.ofReal_re]
  have hdual_eval : ∀ u : ℝ, 0 ≤ u →
      (∫ t : ℝ, (w t / z t * Complex.exp (-((u : ℂ) / (2 * z t)))).re) =
        ∑' k : ℕ, (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2)) := by
    intro u hu
    let F : ℝ → ℂ := fun t => w t / z t * Complex.exp (-((u : ℂ) / (2 * z t)))
    have hF_meas : AEStronglyMeasurable F volume := by
      have hexp : AEMeasurable (fun t : ℝ => Complex.exp (-((u : ℂ) / (2 * z t)))) volume :=
        Complex.measurable_exp.comp_aemeasurable
          ((aemeasurable_const.div (aemeasurable_const.mul hz_meas.aemeasurable)).neg)
      exact ((hw_meas.aemeasurable.div hz_meas.aemeasurable).mul hexp).aestronglyMeasurable
    have hF_dom : ∀ t : ℝ, ‖F t‖ ≤ M t := by
      intro t
      dsimp only [F, M]
      have hz_pos := hz_re t
      have hz_ne : z t ≠ 0 := by
        intro h0
        rw [h0] at hz_pos
        simp at hz_pos
      have hinv_re : 0 < (z t)⁻¹.re := by
        rw [Complex.inv_re]
        exact div_pos hz_pos (Complex.normSq_pos.mpr hz_ne)
      have hexp_le : ‖Complex.exp (-((u : ℂ) / (2 * z t)))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have harg : -((u : ℂ) / (2 * z t)) = -(((u / 2 : ℝ) : ℂ) * (z t)⁻¹) := by
          push_cast; field_simp [hz_ne]
        rw [harg]
        have hre : (-(((u / 2 : ℝ) : ℂ) * (z t)⁻¹)).re = -(u / 2) * (z t)⁻¹.re := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hz_norm_ge : (z t).re ≤ ‖z t‖ := Complex.re_le_norm (z t)
      have hdiv_le : ‖w t / z t‖ ≤ ‖w t‖ / (z t).re := by
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hz_pos hz_norm_ge
      have hfac := (one_le_weight_factor hz_pos).2
      rw [norm_mul]
      calc
        ‖w t / z t‖ * ‖Complex.exp (-((u : ℂ) / (2 * z t)))‖
            ≤ (‖w t‖ / (z t).re) * 1 := by gcongr
        _ = ‖w t‖ * (1 / (z t).re) := by ring
        _ ≤ ‖w t‖ * (‖z t + 1‖ ^ 5 / (z t).re ^ 3) := by gcongr
        _ = ‖w t‖ * ‖z t + 1‖ ^ 5 / (z t).re ^ 3 := by ring
    have hF_int : Integrable F volume :=
      hM_int.mono' hF_meas (Eventually.of_forall hF_dom)
    have hFre_int : Integrable (fun t : ℝ => (F t).re) volume :=
      Complex.reCLM.integrable_comp hF_int
    rw [← intervalIntegral.integral_Iio_add_Ici hFre_int.integrableOn hFre_int.integrableOn]
    have hIio_zero : (∫ t in Set.Iio (0 : ℝ), (F t).re) = 0 := by
      have hzero : ∀ t ∈ Set.Iio (0 : ℝ), (F t).re = 0 := by
        intro t ht
        have hnot : ¬ (0 ≤ t) := not_le.mpr ht
        simp [F, w, hnot]
      rw [setIntegral_congr_fun measurableSet_Iio hzero, integral_zero]
    rw [hIio_zero, zero_add, ← iUnion_Ico_nat_eq_Ici,
      MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) pairwise_disjoint_Ico_nat
        (by rw [iUnion_Ico_nat_eq_Ici]; exact hFre_int.integrableOn)]
    congr 1 with k
    have hre_comm : (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), (F t).re) =
        (∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), F t).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hF_int.integrableOn
    rw [hre_comm, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
    have hshift : (∫ t in (k : ℝ)..((k : ℝ) + 1), F t) = ∫ s in (0 : ℝ)..1, F ((k : ℝ) + s) := by
      have hcomp := intervalIntegral.integral_comp_add_left (f := F) (a := (0 : ℝ)) (b := 1) (k : ℝ)
      simp only [add_zero] at hcomp
      exact hcomp.symm
    rw [hshift]
    obtain ⟨hr0, hr1, _⟩ := circle_radius_bounds k
    have hr0' : 0 < rOf k := hr0
    have hr1' : rOf k < 1 := hr1
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        F ((k : ℝ) + s) =
          (((c k : ℝ) : ℂ) * (((rOf k : ℝ) : ℂ) ^ k)⁻¹) *
            (let ζ : ℂ := ((rOf k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
             let z0 : ℂ := (1 + ζ) / (1 - ζ)
             ((Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) / z0) *
               Complex.exp (-((u : ℂ) / (2 * z0)))) := by
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne1] with s hs_ne1 hs_mem
      rw [Set.uIoc_of_le zero_le_one] at hs_mem
      have hs0 : 0 ≤ s := hs_mem.1.le
      have hs1 : s < 1 := lt_of_le_of_ne hs_mem.2 hs_ne1
      have hks0 : 0 ≤ (k : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfl : ⌊(k : ℝ) + s⌋₊ = k := by
        rw [Nat.floor_eq_iff hks0]
        constructor <;> linarith
      have hsub : (k : ℝ) + s - (k : ℝ) = s := by ring
      dsimp only [F, w, z, zetaOf]
      rw [if_pos hks0, if_pos hks0, hfl, hsub]
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    rw [dual_circle_integral hr0' hr1' hu]
    have hrk_ne : ((rOf k : ℝ) : ℂ) ^ k ≠ 0 := by
      exact_mod_cast (pow_pos hr0' k).ne'
    have hprod : ((c k : ℝ) : ℂ) * (((rOf k : ℝ) : ℂ) ^ k)⁻¹ *
        ((((-1 : ℝ) ^ k * (rOf k ^ k * laguerre k u * Real.exp (-(u / 2)))) : ℝ) : ℂ) =
        ((((-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) : ℝ) : ℂ) := by
      push_cast
      field_simp [hrk_ne]
    rw [hprod, Complex.ofReal_re]
  -- Step 6: Conclude OMA.R_mo_454107_R1_H3_R1.H3
  refine ⟨w, z, hw_meas, hz_meas, hz_re, hM_int, ?_, ?_, ?_, ?_⟩
  · have h0 := hprimal_eval 0 le_rfl
    simp only [laguerre_zero, mul_one, zero_div, neg_zero, Real.exp_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    exact h0.trans hc_val0
  · have h0 := hdual_eval 0 le_rfl
    simp only [laguerre_zero, mul_one, zero_div, neg_zero, Real.exp_zero,
      Complex.ofReal_zero, Complex.exp_zero] at h0
    exact h0.trans hc_fval0
  · intro u hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    rw [hprimal_eval u hu0]
    exact hc_le u hu
  · intro u hu
    rw [hdual_eval u hu]
    exact hc_ge u hu

end OMA.R_mo_454107_R1_H3_R1_H3_R1
