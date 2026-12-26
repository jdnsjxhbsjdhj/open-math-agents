-- Credit: @GusEllerm
import OMAReductions.R_Green23_green_23_R3_H2_R1

/-!
# Proof of `Green23.green_23.R3.H2.R1.H3`

Proves non-Archimedean pretentious vanishing after averaging over multiplicative Følner boxes
(Frantzikinakis–Klurman–Moreira 2025, Lemma 3.2) via:
1. Halász's theorem in arithmetic progressions (`OMA.G23H3.Halasz.not_aperiodic_implies_pretentious`),
   proved elementarily via Gaussian smoothing, shifted-Gaussian dyadic Parseval, Euler product
   compactness, and Dirichlet character orthogonality.
2. Two-variable linear Turán–Kubilius concentration along `Q * k + 1` (`OMA.G23H3.TK.concentration_linear`),
   geometric-sum vanishing over multiplicative Følner boxes `Phi K`, and Reverse Fatou + Dominated
   Convergence (`OMA.G23H3.TK.H3_of_halasz`).
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.G23H3.Halasz

/- ### Section 1: Elementary Gaussian and Calculus Helpers -/

private lemma gaussian_fourier {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ t : ℝ, Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (y : ℂ) * (t : ℂ)) =
      ((Real.pi / a).sqrt : ℂ) * Complex.exp (-((y ^ 2 / (4 * a) : ℝ) : ℂ)) := by
  have h1 := integral_cexp_quadratic (b := -(a : ℂ)) (by simp [ha]) (Complex.I * (y : ℂ)) 0
  have h2 : (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (y : ℂ) * (t : ℂ))) =
      (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (y : ℂ) * (t : ℂ) + 0)) := by
    ext t; simp
  rw [h2, h1]
  have hpi : (↑Real.pi / -(-(a : ℂ))) ^ (1 / 2 : ℂ) = ((Real.pi / a).sqrt : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_div]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le), Real.sqrt_eq_rpow]
  rw [hpi]
  congr 1
  congr 1
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp [ha0]
  ring_nf
  simp [Complex.I_sq]

private lemma gaussian_fourier_shifted {a : ℝ} (ha : 0 < a) (k y : ℝ) :
    ∫ t : ℝ, Complex.exp (-(a : ℂ) * ((t - k : ℝ) : ℂ) ^ 2 + Complex.I * (y : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) *
        ((Real.pi / a).sqrt : ℂ) * Complex.exp (-((y ^ 2 / (4 * a) : ℝ) : ℂ)) := by
  have hsub := integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => Complex.exp (-(a : ℂ) * ((t - k : ℝ) : ℂ) ^ 2 + Complex.I * (y : ℂ) * (t : ℂ))) k
  rw [← hsub]
  have heq : (fun t : ℝ => Complex.exp (-(a : ℂ) * ((t + k - k : ℝ) : ℂ) ^ 2 +
        Complex.I * (y : ℂ) * ((t + k : ℝ) : ℂ))) =
      (fun t : ℝ => Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) *
        Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (y : ℂ) * (t : ℂ))) := by
    ext t
    rw [add_sub_cancel_right, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, integral_const_mul, gaussian_fourier ha y]
  ring

private lemma gaussian_density_integral {δ : ℝ} (hδ : 0 < δ) (σ : ℝ) :
    ∫ v : ℝ, Real.exp (σ * v) * (Real.exp (-v ^ 2 / (2 * δ ^ 2)) / (Real.sqrt (2 * Real.pi) * δ)) =
      Real.exp (σ ^ 2 * δ ^ 2 / 2) := by
  have h1 : ∀ v : ℝ, Real.exp (σ * v) * (Real.exp (-v ^ 2 / (2 * δ ^ 2)) / (Real.sqrt (2 * Real.pi) * δ)) =
      (Real.exp (σ ^ 2 * δ ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * δ)) *
        Real.exp (-(1 / (2 * δ ^ 2)) * (v - σ * δ ^ 2) ^ 2) := by
    intro v
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hd : Real.sqrt (2 * Real.pi) * δ ≠ 0 := by positivity
    rw [mul_div_assoc', div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    congr 1
    congr 1
    field_simp [hδ0]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun v : ℝ => Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2)) (σ * δ ^ 2)
  rw [hshift, integral_gaussian (1 / (2 * δ ^ 2))]
  have hsq : Real.sqrt (Real.pi / (1 / (2 * δ ^ 2))) = Real.sqrt (2 * Real.pi) * δ := by
    have hdiv : Real.pi / (1 / (2 * δ ^ 2)) = 2 * Real.pi * δ ^ 2 := by
      field_simp [hδ.ne']
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
  rw [hsq, div_mul_cancel₀]
  positivity

private lemma integrable_gaussian_real {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun v : ℝ => Real.exp (-a * v ^ 2 + c * v)) := by
  have heq : (fun v : ℝ => Real.exp (-a * v ^ 2 + c * v)) =
      (fun v : ℝ => Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * (v - c / (2 * a)) ^ 2)) := by
    ext v
    rw [← Real.exp_add]
    congr 1
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (c / (2 * a))).const_mul _

private lemma integrable_abs_mul_gaussian {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun v : ℝ => |v| * Real.exp (-a * v ^ 2 + c * v)) := by
  have hdom : Integrable (fun v : ℝ => Real.exp (-a * v ^ 2 + (c + 1) * v) +
      Real.exp (-a * v ^ 2 + (c - 1) * v)) :=
    (integrable_gaussian_real ha (c + 1)).add (integrable_gaussian_real ha (c - 1))
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg v) (Real.exp_pos _).le)]
  have habs : |v| ≤ Real.exp v + Real.exp (-v) := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
      have h1 : v + 1 ≤ Real.exp v := Real.add_one_le_exp v
      have h2 : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
      linarith
    · rw [abs_of_nonpos hv]
      have h1 : -v + 1 ≤ Real.exp (-v) := Real.add_one_le_exp (-v)
      have h2 : 0 ≤ Real.exp v := (Real.exp_pos _).le
      linarith
  calc |v| * Real.exp (-a * v ^ 2 + c * v)
      ≤ (Real.exp v + Real.exp (-v)) * Real.exp (-a * v ^ 2 + c * v) := by gcongr
    _ = Real.exp (-a * v ^ 2 + (c + 1) * v) + Real.exp (-a * v ^ 2 + (c - 1) * v) := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> ring

private lemma integral_exp_neg_mul_Ioi {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) =
      ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 0 < s.re := by simp [s, hσ]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -s⁻¹ * Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
    have h2 := (h1.cexp).const_mul (-s⁻¹)
    have heq : -s⁻¹ * (Complex.exp (-s * (u : ℂ)) * -s) = Complex.exp (-s * (u : ℂ)) := by
      rw [mul_comm (Complex.exp _) (-s), ← mul_assoc, neg_mul, mul_neg, neg_neg,
        inv_mul_cancel₀ hs0, one_mul]
    rwa [heq] at h2
  have htend_top : Tendsto (fun x : ℝ => -s⁻¹ * Complex.exp (-s * (x : ℂ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖-s⁻¹ * Complex.exp (-s * (x : ℂ))‖) =
        (fun x : ℝ => ‖s⁻¹‖ * Real.exp (-σ * x)) := by
      ext x
      rw [norm_mul, norm_neg, Complex.norm_exp]
      congr 1
      simp [s]
    rw [hnorm]
    have h1 : Tendsto (fun x : ℝ => -σ * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ‖s⁻¹‖
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-s * (u : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono' (g := fun u : ℝ => Real.exp (-σ * u))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0) (by fun_prop)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Complex.norm_exp]
    simp [s]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend_top
  rw [show (-s⁻¹ * Complex.exp (-s * ((0 : ℝ) : ℂ))) = -s⁻¹ by simp] at hftc
  simpa using hftc

private lemma sum_log_sub_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ)) ≤ (N : ℝ) := by
  have h1 : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    induction N with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have ih' := ih (Nat.one_le_iff_ne_zero.mpr hk)
        have hsum : ∑ n ∈ Finset.Icc 1 (k + 1), Real.log (n : ℝ) =
            (∑ n ∈ Finset.Icc 1 k, Real.log (n : ℝ)) + Real.log ((k + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hsum]
        have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
          rw [← Real.log_div (by positivity) hkpos.ne']
          have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
            push_cast; field_simp [hkpos.ne']
          rw [hdiv]
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (k : ℝ))
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog hkpos.le
        rw [mul_one_div_cancel hkpos.ne'] at hmul
        push_cast at hmul ⊢
        linarith
  have hcard : ∑ _n ∈ Finset.Icc 1 N, Real.log (N : ℝ) = (N : ℝ) * Real.log (N : ℝ) := by
    simp [Finset.sum_const, Nat.card_Icc]
  rw [Finset.sum_sub_distrib, hcard]
  linarith

private lemma integrable_one_add_sq_rpow_neg_three_fourths :
    Integrable (fun u : ℝ => ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹) := by
  have hcont : Continuous (fun u : ℝ => ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹) := by
    refine Continuous.inv₀ ?_ fun u => (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity : (1 + u ^ 2) ≠ 0))
  have h1 : IntegrableOn (fun u : ℝ => ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹) (Set.Icc (-1 : ℝ) 1) :=
    hcont.integrableOn_Icc
  have h2 : IntegrableOn (fun u : ℝ => ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (show (-3 / 2 : ℝ) < -1 by norm_num) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))]
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hu0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hu0 _) ?_
    have hsq : u ^ (3 / 2 : ℝ) = (u ^ 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
      norm_num
    rw [hsq]
    exact Real.rpow_le_rpow (sq_nonneg u) (by linarith) (by norm_num)
  have h3 : IntegrableOn (fun u : ℝ => ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹) (Set.Iio (-1 : ℝ)) := by
    have hcomp := h2.comp_neg
    have hpre : -Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
      ext u; simp
    rw [hpre] at hcomp
    simpa [neg_sq] using hcomp
  have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext u; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hlt : u < -1
    · left; left; exact hlt
    · by_cases hle : u ≤ 1
      · left; right; exact ⟨by linarith, hle⟩
      · right; linarith
  rw [← integrableOn_univ, ← hunion]
  exact (h3.union h1).union h2

/- ### Section 2: Dirichlet Series and Elementary Zeta Bounds -/

private noncomputable def dirTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else a n * (n : ℂ) ^ (-s)

private noncomputable def dirSum (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, dirTerm a s n

private noncomputable def zetaSum (s : ℂ) : ℂ :=
  dirSum (fun _ => 1) s

private lemma norm_nat_cpow_neg {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

private lemma norm_dirTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖dirTerm a s n‖ = if n = 0 then 0 else ‖a n‖ * (n : ℝ) ^ (-s.re) := by
  unfold dirTerm
  split_ifs with hn
  · simp
  · rw [norm_mul, norm_nat_cpow_neg hn]

private lemma summable_nat_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow_inv.mpr hσ
  refine h.congr fun n => ?_
  split_ifs with hn
  · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · rw [Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_dirTerm_of_le {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, 0 < n → ‖a n‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖dirTerm a s n‖) := by
  refine ((summable_nat_rpow_neg hs).mul_left (max C 0)).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => ?_
  rw [norm_dirTerm]
  split_ifs with hn
  · simp
  · have hpos := Nat.pos_of_ne_zero hn
    exact mul_le_mul_of_nonneg_right ((hC n hpos).trans (le_max_left _ _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma summable_log_mul_nat_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
  set ε : ℝ := (σ - 1) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hσ' : 1 < σ - ε := by rw [hε_def]; linarith
  refine ((summable_nat_rpow_neg hσ').mul_left (1 / ε)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · split_ifs with hn
    · exact le_rfl
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · split_ifs with hn
    · simp
    · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hpos.le hε
      calc Real.log (n : ℝ) * (n : ℝ) ^ (-σ)
          ≤ ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ) := by gcongr
        _ = (1 / ε) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-σ)) := by ring
        _ = (1 / ε) * (n : ℝ) ^ (-(σ - ε)) := by
            rw [← Real.rpow_add hpos]; congr 2; ring

private lemma Ioi_one_eq_iUnion_Ioc :
    Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
  ext u
  simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · intro hu
    have h2 : 2 ≤ ⌈u⌉₊ := by
      have h1 : 1 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hu)
      omega
    refine ⟨⌈u⌉₊ - 2, ?_, ?_⟩
    · have hcast : ((⌈u⌉₊ - 2 + 1 : ℕ) : ℝ) = ((⌈u⌉₊ - 1 : ℕ) : ℝ) := by congr 1; omega
      rw [hcast, Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ u)]
    · have hcast : ((⌈u⌉₊ - 2 + 2 : ℕ) : ℝ) = (⌈u⌉₊ : ℝ) := by congr 1; omega
      rw [hcast]; exact Nat.le_ceil u
  · rintro ⟨n, hn, _⟩; exact lt_of_le_of_lt (by norm_cast; omega) hn

private lemma pairwise_disjoint_Ioc_nat :
    Pairwise (fun i j : ℕ => Disjoint (Set.Ioc ((i + 1 : ℕ) : ℝ) ((i + 2 : ℕ) : ℝ))
      (Set.Ioc ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by norm_cast; omega
    linarith [hi.2, hj.1]
  · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by norm_cast; omega
    linarith [hj.2, hi.1]

private lemma zetaSum_real_norm_le {σ : ℝ} (hσ : 1 < σ) :
    ‖zetaSum (σ : ℂ)‖ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    summable_nat_rpow_neg hσ
  have hnorm : ‖zetaSum (σ : ℂ)‖ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    refine (norm_tsum_le_tsum_norm (summable_dirTerm_of_le (C := 1) (fun _ _ => by simp)
      (by simp [hσ]))).trans_eq ?_
    congr 1; ext n; rw [norm_dirTerm]; simp
  refine hnorm.trans ?_
  have hsplit : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
      (1 : ℝ) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
    have h0 := hs.tsum_eq_zero_add
    simp only [↓reduceIte, zero_add] at h0
    rw [h0]
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
      (hs.comp_injective (add_left_injective 1)).congr fun n => by simp
    have h1 := hshift.tsum_eq_zero_add
    have heq : (∑' b : ℕ, if b + 1 = 0 then (0 : ℝ) else ((b + 1 : ℕ) : ℝ) ^ (-σ)) =
        ∑' b : ℕ, ((b + 1 : ℕ) : ℝ) ^ (-σ) :=
      tsum_congr fun b => by simp
    rw [heq, h1]
    simp only [zero_add, Nat.cast_one, Real.one_rpow, Nat.add_assoc]
  rw [hsplit]
  have hterm : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤
      ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), u ^ (-σ) := by
    intro n
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-σ)) volume ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      rw [Set.uIcc_of_le hle] at hu
      have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu.1
      exact (Real.continuousAt_rpow_const u (-σ) (Or.inl hu0.ne')).continuousWithinAt
    calc ((n + 2 : ℕ) : ℝ) ^ (-σ)
        = ∫ _u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
          rw [intervalIntegral.integral_const]; push_cast; ring
      _ ≤ ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), u ^ (-σ) := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun u hu => ?_
          have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
          exact Real.rpow_le_rpow_of_nonpos hu0 hu.2 (by linarith)
  have hint_all : IntegrableOn (fun u : ℝ => u ^ (-σ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint_sum : ∑' n : ℕ, ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), u ^ (-σ) =
      ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) := by
    have h1 := integral_iUnion (fun n => measurableSet_Ioc) pairwise_disjoint_Ioc_nat
      (Ioi_one_eq_iUnion_Ioc ▸ hint_all)
    rw [← Ioi_one_eq_iUnion_Ioc] at h1
    rw [h1]
    congr 1; ext n
    rw [intervalIntegral.integral_of_le (by norm_cast; omega)]
  have hs_rhs : Summable (fun n : ℕ => ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), u ^ (-σ)) := by
    refine (hasSum_integral_iUnion (fun n => measurableSet_Ioc) pairwise_disjoint_Ioc_nat
      (Ioi_one_eq_iUnion_Ioc ▸ hint_all)).summable.congr fun n => ?_
    rw [intervalIntegral.integral_of_le (by norm_cast; omega)]
  have hs_lhs : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-σ)) :=
    (hs.comp_injective (add_left_injective 2)).congr fun n => by simp
  have htsum_le : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) := by
    rw [← hint_sum]
    exact hs_lhs.tsum_le_tsum hterm hs_rhs
  have hint_val : ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) = 1 / (σ - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    have h1 : 1 - σ = -(σ - 1) := by ring
    rw [Real.one_rpow, show -σ + 1 = 1 - σ by ring, h1, neg_div_neg_eq]
  linarith

private lemma integral_Ioi_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s) = (s - 1)⁻¹ := by
  have hs1 : -s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s + 1) / (-s + 1)) ((u : ℂ) ^ (-s)) u := by
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
    exact hasDerivAt_ofReal_cpow_const' hu0 hs1
  have htend : Tendsto (fun x : ℝ => (x : ℂ) ^ (-s + 1) / (-s + 1)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ x : ℝ in atTop,
        ‖(x : ℂ) ^ (-s + 1) / (-s + 1)‖ = x ^ (-(s.re - 1)) / ‖-s + 1‖ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp [sub_eq_add_neg, add_comm]
    rw [tendsto_congr' hnorm]
    simpa using (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).div_const ‖-s + 1‖
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := by
    refine Integrable.mono' (g := fun u : ℝ => u ^ (-s.re))
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      (ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi) ?_
    · exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (lt_trans zero_lt_one hu).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hu), Complex.neg_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hftc]
  simp only [Complex.ofReal_one, Complex.one_cpow, zero_sub]
  rw [← div_neg, one_div]
  congr 1
  ring

private lemma zetaSum_bound {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖zetaSum ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      1 / Real.sqrt ((σ - 1) ^ 2 + t ^ 2) + σ + |t| := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs1 : 1 < s.re := hs_re ▸ hσ
  have hs0 : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hint_c : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := by
    refine Integrable.mono' (g := fun u : ℝ => u ^ (-σ))
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      (ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi) ?_
    · exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (lt_trans zero_lt_one hu).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hu), Complex.neg_re, hs_re]
  have hint_eq : (s - 1)⁻¹ = ∑' n : ℕ, ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s) := by
    rw [← integral_Ioi_cpow_neg hs1]
    have h1 := integral_iUnion (fun n => measurableSet_Ioc) pairwise_disjoint_Ioc_nat
      (Ioi_one_eq_iUnion_Ioc ▸ hint_c)
    rw [← Ioi_one_eq_iUnion_Ioc] at h1
    rw [h1]
    congr 1; ext n
    rw [intervalIntegral.integral_of_le (by norm_cast; omega)]
  have hsum_int : Summable (fun n : ℕ => ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s)) := by
    refine (hasSum_integral_iUnion (fun n => measurableSet_Ioc) pairwise_disjoint_Ioc_nat
      (Ioi_one_eq_iUnion_Ioc ▸ hint_c)).summable.congr fun n => ?_
    rw [intervalIntegral.integral_of_le (by norm_cast; omega)]
  have hzeta_shift : zetaSum s = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    unfold zetaSum dirSum
    have hs_dir := (summable_dirTerm_of_le (a := fun _ => 1) (C := 1) (fun _ _ => by simp) hs1).of_norm
    rw [hs_dir.tsum_eq_zero_add]
    simp [dirTerm]
  have hsum_n : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hs_dir := (summable_dirTerm_of_le (a := fun _ => 1) (C := 1) (fun _ _ => by simp) hs1).of_norm
    refine (hs_dir.comp_injective (add_left_injective 1)).congr fun n => by simp [dirTerm]
  have hdiff : zetaSum s - (s - 1)⁻¹ =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) ^ (-s) -
        ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s)) := by
    rw [hzeta_shift, hint_eq, ← hsum_n.tsum_sub hsum_int]
  have hterm_bound : ∀ n : ℕ,
      ‖((n + 1 : ℕ) : ℂ) ^ (-s) -
          ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖ ≤
        ‖s‖ * ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-σ - 1) := by
    intro n
    set a : ℝ := ((n + 1 : ℕ) : ℝ)
    set b : ℝ := ((n + 2 : ℕ) : ℝ)
    have ha : (0 : ℝ) < a := by positivity
    have hab : a ≤ b := by
      show ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ)
      exact_mod_cast (show n + 1 ≤ n + 2 by omega)
    have hba : b - a = 1 := by simp [a, b]; ring
    have hint_u : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume a b := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      rw [Set.uIcc_of_le hab] at hu
      exact (Complex.continuousAt_ofReal_cpow_const u (-s)
        (Or.inr (lt_of_lt_of_le ha hu.1).ne')).continuousWithinAt
    have hsub_int : (a : ℂ) ^ (-s) - ∫ u in a..b, (u : ℂ) ^ (-s) =
        ∫ u in a..b, ((a : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_u,
        intervalIntegral.integral_const, hba, one_smul]
    have ha_cast : ((n + 1 : ℕ) : ℂ) = (a : ℂ) := by simp [a]
    rw [ha_cast, hsub_int]
    have hpoint : ∀ u ∈ Set.Icc a b,
        ‖(a : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * ∫ x in a..b, x ^ (-σ - 1) := by
      intro u hu
      have hderiv : ∀ x ∈ Set.uIcc a u,
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) x := by
        intro x hx
        rw [Set.uIcc_of_le hu.1] at hx
        exact hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le ha hx.1).ne' hs0
      have hint_d : IntervalIntegrable (fun x : ℝ => -s * (x : ℂ) ^ (-s - 1)) volume a u := by
        refine (ContinuousOn.intervalIntegrable fun x hx => ?_).const_mul (-s)
        rw [Set.uIcc_of_le hu.1] at hx
        exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
          (Or.inr (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d
      have hrew : (a : ℂ) ^ (-s) - (u : ℂ) ^ (-s) = -∫ x in a..u, -s * (x : ℂ) ^ (-s - 1) := by
        rw [hftc]; ring
      rw [hrew, norm_neg]
      have hint_r : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a b := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le hab] at hx
        exact (Real.continuousAt_rpow_const x (-σ - 1)
          (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
      calc ‖∫ x in a..u, -s * (x : ℂ) ^ (-s - 1)‖
          ≤ ∫ x in a..u, ‖-s * (x : ℂ) ^ (-s - 1)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hu.1
        _ = ‖s‖ * ∫ x in a..u, x ^ (-σ - 1) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le hu.1] at hx
            have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
            rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            simp [s]
        _ ≤ ‖s‖ * ∫ x in a..b, x ^ (-σ - 1) := by
            gcongr
            rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hab]
            refine setIntegral_mono_set hint_r.1 ?_ (Filter.Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans hu.2⟩)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact Real.rpow_nonneg (lt_of_lt_of_le ha hx.1.le).le _
    calc ‖∫ u in a..b, ((a : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ (‖s‖ * ∫ x in a..b, x ^ (-σ - 1)) * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
            rw [Set.uIoc_of_le hab] at hu
            exact hpoint u ⟨hu.1.le, hu.2⟩
      _ = ‖s‖ * ∫ x in a..b, x ^ (-σ - 1) := by rw [hba, abs_one, mul_one]
  have hint_r_all : IntegrableOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hsum_r : Summable (fun n : ℕ => ‖s‖ * ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-σ - 1)) := by
    refine ((hasSum_integral_iUnion (fun n => measurableSet_Ioc) pairwise_disjoint_Ioc_nat
      (Ioi_one_eq_iUnion_Ioc ▸ hint_r_all)).summable.congr
      fun n => by rw [intervalIntegral.integral_of_le (by norm_cast; omega)]).mul_left ‖s‖
  have hdiff_le : ‖zetaSum s - (s - 1)⁻¹‖ ≤ ‖s‖ / σ := by
    rw [hdiff]
    have hnorm_sum : Summable (fun n : ℕ =>
        ‖((n + 1 : ℕ) : ℂ) ^ (-s) -
          ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖) :=
      hsum_r.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound
    calc ‖∑' n : ℕ, (((n + 1 : ℕ) : ℂ) ^ (-s) -
            ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s))‖
        ≤ ∑' n : ℕ, ‖((n + 1 : ℕ) : ℂ) ^ (-s) -
            ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, ‖s‖ * ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-σ - 1) :=
          hnorm_sum.tsum_le_tsum hterm_bound hsum_r
      _ = ‖s‖ * ∫ x in Set.Ioi (1 : ℝ), x ^ (-σ - 1) := by
          rw [tsum_mul_left]
          congr 1
          have h1 := integral_iUnion (fun n => measurableSet_Ioc) pairwise_disjoint_Ioc_nat
            (Ioi_one_eq_iUnion_Ioc ▸ hint_r_all)
          rw [← Ioi_one_eq_iUnion_Ioc] at h1
          rw [h1]
          congr 1; ext n
          rw [intervalIntegral.integral_of_le (by norm_cast; omega)]
      _ = ‖s‖ / σ := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
          simp only [Real.one_rpow]
          have hσ0 : σ ≠ 0 := by linarith
          field_simp [hσ0]
          ring
  have hs_norm : ‖s‖ ≤ σ + |t| := by
    calc ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = σ + |t| := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos (by linarith), Real.norm_eq_abs]
  have hs_div : ‖s‖ / σ ≤ ‖s‖ := div_le_self (norm_nonneg _) hσ.le
  have hinv_norm : ‖(s - 1)⁻¹‖ = 1 / Real.sqrt ((σ - 1) ^ 2 + t ^ 2) := by
    rw [norm_inv, one_div, Complex.norm_def]
    congr 1; congr 1
    simp [Complex.normSq_apply, s, sq]
  calc ‖zetaSum s‖
      = ‖(s - 1)⁻¹ + (zetaSum s - (s - 1)⁻¹)‖ := by ring_nf
    _ ≤ ‖(s - 1)⁻¹‖ + ‖zetaSum s - (s - 1)⁻¹‖ := norm_add_le _ _
    _ ≤ 1 / Real.sqrt ((σ - 1) ^ 2 + t ^ 2) + (σ + |t|) := by linarith
    _ = 1 / Real.sqrt ((σ - 1) ^ 2 + t ^ 2) + σ + |t| := by ring

/- ### Section 3: Three-Quarter Power Series and Euler Products -/

private noncomputable def c34 : ℕ → ℝ
  | 0 => 1
  | k + 1 => c34 k * ((k : ℝ) + 3 / 4) / ((k : ℝ) + 1)

private lemma c34_pos_and_le_one (k : ℕ) : 0 < c34 k ∧ c34 k ≤ 1 := by
  induction k with
  | zero => simp [c34]
  | succ k ih =>
    unfold c34
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    constructor
    · exact div_pos (mul_pos ih.1 (by positivity)) hpos
    · rw [div_le_iff₀ hpos]
      nlinarith [ih.1, ih.2]

private noncomputable def E34 (z : ℂ) : ℂ :=
  ∑' k : ℕ, (c34 k : ℂ) * z ^ k

private lemma summable_norm_E34 {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖(c34 k : ℂ) * z ^ k‖) := by
  refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c34_pos_and_le_one k).1.le, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k) (c34_pos_and_le_one k).2

private lemma summable_norm_cauchy_range {a b : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    Summable (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖) := by
  refine summable_of_sum_le (c := (∑' k, ‖a k‖) * (∑' l, ‖b l‖))
    (fun n => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s => ?_
  set N := s.sup id + 1
  have hle1 : ∑ n ∈ s, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ ≤
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle2 : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ ≤
      (∑ k ∈ Finset.range N, ‖a k‖) * (∑ l ∈ Finset.range N, ‖b l‖) := by
    rw [Finset.sum_mul_sum]
    calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖
        = ∑ k ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (k ≤ ·), ‖a k‖ * ‖b (n - k)‖ := by
            have hrew : ∀ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ =
                ∑ k ∈ Finset.range N, if k ≤ n then ‖a k‖ * ‖b (n - k)‖ else 0 := by
              intro n hn
              have hn' : n < N := Finset.mem_range.mp hn
              rw [← Finset.sum_filter]
              congr 1; ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
            rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
      _ ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖a k‖ * ‖b l‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hbij : ∑ n ∈ (Finset.range N).filter (k ≤ ·), ‖a k‖ * ‖b (n - k)‖ =
                ∑ l ∈ Finset.range (N - k), ‖a k‖ * ‖b l‖ := by
              refine Finset.sum_nbij' (fun n => n - k) (fun l => l + k) ?_ ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
              · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega
              · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn; omega
              · intro l _; omega
              · intro _ _; rfl
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N k))
              fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (hle1.trans hle2).trans (mul_le_mul (ha.sum_le_tsum _ (fun _ _ => norm_nonneg _))
    (hb.sum_le_tsum _ (fun _ _ => norm_nonneg _))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (tsum_nonneg fun _ => norm_nonneg _))

private lemma powerSeries_eval_mul {f g : PowerSeries ℂ} {z : ℂ}
    (hf : Summable (fun n : ℕ => ‖PowerSeries.coeff n f * z ^ n‖))
    (hg : Summable (fun n : ℕ => ‖PowerSeries.coeff n g * z ^ n‖)) :
    Summable (fun n : ℕ => ‖PowerSeries.coeff n (f * g) * z ^ n‖) ∧
      (∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n) =
        (∑' n : ℕ, PowerSeries.coeff n f * z ^ n) * (∑' n : ℕ, PowerSeries.coeff n g * z ^ n) := by
  have hsum_range := summable_norm_cauchy_range hf hg
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (f * g) * z ^ n =
      ∑ k ∈ Finset.range (n + 1), (PowerSeries.coeff k f * z ^ k) * (PowerSeries.coeff (n - k) g * z ^ (n - k)) := by
    intro n
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => PowerSeries.coeff k f * PowerSeries.coeff l g),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    calc PowerSeries.coeff k f * PowerSeries.coeff (n - k) g * z ^ n
        = PowerSeries.coeff k f * PowerSeries.coeff (n - k) g * (z ^ k * z ^ (n - k)) := by rw [hpow]
      _ = (PowerSeries.coeff k f * z ^ k) * (PowerSeries.coeff (n - k) g * z ^ (n - k)) := by ring
  constructor
  · refine hsum_range.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [hcoeff n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
  · rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
    exact tsum_congr hcoeff

private lemma E34_pow_four {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) ^ 3 * (E34 z) ^ 4 = 1 := by
  set P : PowerSeries ℂ := PowerSeries.mk (fun k => (c34 k : ℂ))
  have hP_coeff : ∀ k, PowerSeries.coeff k P = (c34 k : ℂ) := fun k => PowerSeries.coeff_mk k _
  have hode : (1 - PowerSeries.X) * PowerSeries.derivative ℂ P = PowerSeries.C (3 / 4 : ℂ) * P := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, hP_coeff]
    cases k with
    | zero =>
      simp [PowerSeries.coeff_zero_X_mul, c34, hP_coeff]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hP_coeff]
      have hc : c34 (m + 1 + 1) = c34 (m + 1) * (((m + 1 : ℕ) : ℝ) + 3 / 4) / (((m + 1 : ℕ) : ℝ) + 1) := rfl
      rw [hc]
      push_cast
      have hm : ((m : ℂ) + 1) + 1 ≠ 0 := by exact_mod_cast (show m + 1 + 1 ≠ 0 by omega)
      field_simp [hm]
      ring
  set Q : PowerSeries ℂ := (1 - PowerSeries.X) ^ 3 * P ^ 4
  have hQ_deriv : PowerSeries.derivative ℂ Q = 0 := by
    have hd1 : PowerSeries.derivative ℂ (1 - PowerSeries.X : PowerSeries ℂ) = -1 := by
      simp [PowerSeries.derivative_X]
    simp only [Q, Derivation.leibniz, PowerSeries.derivative_pow, hd1, smul_eq_mul]
    norm_num only
    have h1 : (1 - PowerSeries.X) ^ 3 * ((4 : PowerSeries ℂ) * P ^ 3 * PowerSeries.derivative ℂ P) =
        (1 - PowerSeries.X) ^ 2 * ((4 : PowerSeries ℂ) * P ^ 3 * ((1 - PowerSeries.X) * PowerSeries.derivative ℂ P)) := by
      ring
    rw [h1, hode]
    have h4 : (4 : PowerSeries ℂ) * PowerSeries.C (3 / 4 : ℂ) = 3 := by
      rw [show (4 : PowerSeries ℂ) = PowerSeries.C 4 by simp [map_ofNat], ← map_mul]
      norm_num
      simp [map_ofNat]
    calc (1 - PowerSeries.X) ^ 2 * (4 * P ^ 3 * (PowerSeries.C (3 / 4 : ℂ) * P)) +
          P ^ 4 * (3 * (1 - PowerSeries.X) ^ 2 * -1)
        = (1 - PowerSeries.X) ^ 2 * P ^ 4 * (4 * PowerSeries.C (3 / 4 : ℂ) - 3) := by ring
      _ = 0 := by rw [h4, sub_self, mul_zero]
  have hQ_const : PowerSeries.constantCoeff Q = 1 := by
    simp [Q, P, c34]
  have hQ_eq : Q = 1 := by
    apply PowerSeries.derivative.ext
    · rw [hQ_deriv, PowerSeries.derivative_one]
    · rw [hQ_const, map_one]
  have hsumP : Summable (fun n : ℕ => ‖PowerSeries.coeff n P * z ^ n‖) := by
    simpa [hP_coeff] using summable_norm_E34 hz
  have hsum1X : Summable (fun n : ℕ => ‖PowerSeries.coeff n (1 - PowerSeries.X : PowerSeries ℂ) * z ^ n‖) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, hn.1, hn.2]
  have heval1X : (∑' n : ℕ, PowerSeries.coeff n (1 - PowerSeries.X : PowerSeries ℂ) * z ^ n) = 1 - z := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [PowerSeries.coeff_one, PowerSeries.coeff_X, sub_eq_add_neg]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, hn.1, hn.2]
  have hevalP : (∑' n : ℕ, PowerSeries.coeff n P * z ^ n) = E34 z := by
    simp [E34, hP_coeff]
  have hP2 := powerSeries_eval_mul hsumP hsumP
  have hP4 := powerSeries_eval_mul hP2.1 hP2.1
  have h1X2 := powerSeries_eval_mul hsum1X hsum1X
  have h1X3 := powerSeries_eval_mul h1X2.1 hsum1X
  have hQeval := powerSeries_eval_mul h1X3.1 hP4.1
  have hQ_pow : (1 - PowerSeries.X) * (1 - PowerSeries.X) * (1 - PowerSeries.X) *
      (P * P * (P * P)) = Q := by simp only [Q]; ring
  have h1eval : (∑' n : ℕ, PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [PowerSeries.coeff_one, hn]
  have hfinal := hQeval.2
  rw [hQ_pow, hQ_eq, h1eval, h1X3.2, h1X2.2, hP4.2, hP2.2, heval1X, hevalP] at hfinal
  linear_combination -hfinal

private noncomputable def h34 (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (c34 (n.factorization p) : ℂ) * (g p) ^ (n.factorization p)

private noncomputable def d34 (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, c34 (n.factorization p)

private lemma d34_nonneg_and_le_one (n : ℕ) : 0 ≤ d34 n ∧ d34 n ≤ 1 := by
  unfold d34
  split_ifs with hn
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · exact Finset.prod_nonneg fun p _ => (c34_pos_and_le_one _).1.le
    · exact Finset.prod_le_one (fun p _ => (c34_pos_and_le_one _).1.le)
        (fun p _ => (c34_pos_and_le_one _).2)

private lemma norm_h34_le_d34 {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (n : ℕ) :
    ‖h34 g n‖ ≤ d34 n := by
  unfold h34 d34
  split_ifs with hn
  · simp
  · rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c34_pos_and_le_one _).1.le, norm_pow]
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    exact mul_le_of_le_one_right (c34_pos_and_le_one _).1.le (pow_le_one₀ (norm_nonneg _) (hg p hp_pos))

private lemma h34_one (g : ℕ → ℂ) : h34 g 1 = 1 := by simp [h34]

private lemma h34_mul_coprime (g : ℕ → ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    h34 g (m * n) = h34 g m * h34 g n := by
  by_cases hm : m = 0
  · subst hm; simp [h34]
  by_cases hn : n = 0
  · subst hn; simp [h34]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [h34, hm, hn, hmn0, ↓reduceIte]
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hmn)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors hmn) hp
    have hfn : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp (Nat.Coprime.disjoint_primeFactors hmn) hp
    have hfm : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add]

private lemma h34_prime_pow (g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    h34 g (p ^ e) = (c34 e : ℂ) * (g p) ^ e := by
  cases e with
  | zero => simp [h34, c34]
  | succ k =>
    have hne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [h34, hne, ↓reduceIte, Nat.primeFactors_pow p (Nat.succ_ne_zero k),
      hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma d34_coe_eq_h34_one (n : ℕ) : (d34 n : ℂ) = h34 (fun _ => 1) n := by
  unfold d34 h34
  split_ifs with hn
  · simp
  · push_cast; simp

private lemma dirSum_h34_pow_four {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    (dirSum (h34 g) s) ^ 4 = (dirSum g s) ^ 3 := by
  -- Euler product for `dirSum (h34 g) s`
  have h1 : dirTerm (h34 g) s 1 = 1 := by simp [dirTerm, h34_one]
  have h0 : dirTerm (h34 g) s 0 = 0 := by simp [dirTerm]
  have hcop : ∀ {m n : ℕ}, m.Coprime n →
      dirTerm (h34 g) s (m * n) = dirTerm (h34 g) s m * dirTerm (h34 g) s n := by
    intro m n hmn
    by_cases hm : m = 0
    · subst hm; simp [dirTerm]
    by_cases hn : n = 0
    · subst hn; simp [dirTerm]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [dirTerm, hm, hn, hmn0, ↓reduceIte, h34_mul_coprime g hmn]
    rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hsum_h : Summable (fun n => ‖dirTerm (h34 g) s n‖) :=
    summable_dirTerm_of_le (C := 1) (fun n _ => (norm_h34_le_d34 hnorm n).trans (d34_nonneg_and_le_one n).2) hs
  have heuler_h := EulerProduct.eulerProduct h1 hcop hsum_h h0
  -- Euler product for `dirSum g s`
  let fhom : ℕ →*₀ ℂ := {
    toFun := dirTerm g s
    map_zero' := by simp [dirTerm]
    map_one' := by simp [dirTerm, hg1]
    map_mul' := fun m n => by
      by_cases hm : m = 0
      · subst hm; simp [dirTerm]
      by_cases hn : n = 0
      · subst hn; simp [dirTerm]
      have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
      simp only [dirTerm, hm, hn, hmn0, ↓reduceIte,
        hmul m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
      rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      ring
  }
  have hsum_g : Summable (fun n => ‖fhom n‖) := summable_dirTerm_of_le (C := 1) hnorm hs
  have heuler_g := EulerProduct.eulerProduct_completely_multiplicative hsum_g
  -- Compare 4th power of first partial product with 3rd power of second partial product
  have hpow_eq : ∀ N : ℕ,
      (∏ p ∈ N.primesBelow, ∑' e : ℕ, dirTerm (h34 g) s (p ^ e)) ^ 4 =
        (∏ p ∈ N.primesBelow, (1 - fhom p)⁻¹) ^ 3 := by
    intro N
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hp0 : p ≠ 0 := hprime.ne_zero
    have hlt1 : ‖g p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, norm_nat_cpow_neg hp0]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hpow_lt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) (hnorm p hprime.pos)).trans_lt hpow_lt
    have htsum : (∑' e : ℕ, dirTerm (h34 g) s (p ^ e)) = E34 (g p * (p : ℂ) ^ (-s)) := by
      unfold E34
      congr 1; ext e
      have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp0
      simp only [dirTerm, hpe0, ↓reduceIte, h34_prime_pow g hprime e, mul_pow]
      have hcpow : ((p ^ e : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ e := by
        clear hpe0 hlt1
        induction e with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (p ^ k), ← Complex.ofReal_natCast p,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
      rw [hcpow]
      ring
    rw [htsum]
    have hfhom_p : fhom p = g p * (p : ℂ) ^ (-s) := by simp [fhom, dirTerm, hp0]
    rw [hfhom_p]
    have hE := E34_pow_four hlt1
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right hE
  have ht1 : Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, ∑' e : ℕ, dirTerm (h34 g) s (p ^ e)) ^ 4)
      atTop (nhds ((dirSum (h34 g) s) ^ 4)) := heuler_h.pow 4
  have ht2 : Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - fhom p)⁻¹) ^ 3)
      atTop (nhds ((dirSum g s) ^ 3)) := heuler_g.pow 3
  simp_rw [hpow_eq] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma norm_dirSum_h34 {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖dirSum (h34 g) s‖ = ‖dirSum g s‖ ^ (3 / 4 : ℝ) := by
  have h4 := congrArg norm (dirSum_h34_pow_four hg1 hmul hnorm hs)
  simp only [norm_pow] at h4
  have h1 : ‖dirSum (h34 g) s‖ ^ (4 : ℝ) = ‖dirSum g s‖ ^ (3 : ℝ) := by
    exact_mod_cast h4
  have h2 := congrArg (fun x : ℝ => x ^ (1 / 4 : ℝ)) h1
  change (‖dirSum (h34 g) s‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = (‖dirSum g s‖ ^ (3 : ℝ)) ^ (1 / 4 : ℝ) at h2
  rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h2
  norm_num at h2
  exact h2

private lemma norm_dirSum_d34 {s : ℂ} (hs : 1 < s.re) :
    ‖dirSum (fun n => (d34 n : ℂ)) s‖ = ‖zetaSum s‖ ^ (3 / 4 : ℝ) := by
  have heq : (fun n => (d34 n : ℂ)) = h34 (fun _ => 1) := by ext n; exact d34_coe_eq_h34_one n
  rw [heq]
  exact norm_dirSum_h34 rfl (fun _ _ _ _ => by simp) (fun _ _ => by simp) hs

/- ### Section 4: Gaussian L2 Parseval and Dyadic Bounds -/

private lemma dirSum_continuous_t {a : ℕ → ℂ} {σ : ℝ} (hsum : Summable (fun n => ‖dirTerm a (σ : ℂ) n‖)) :
    Continuous (fun t : ℝ => dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  refine continuous_tsum (fun n => ?_) hsum fun n t => ?_
  · unfold dirTerm
    split_ifs with hn
    · exact continuous_const
    · refine Continuous.mul continuous_const ?_
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hrew : (fun t : ℝ => (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
          (fun t : ℝ => Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.log (n : ℂ))) := by
        ext t
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), mul_comm]
      rw [hrew]
      fun_prop
  · rw [norm_dirTerm, norm_dirTerm]
    simp

private lemma norm_dirSum_le_tsum {a : ℕ → ℂ} {σ : ℝ}
    (hsum : Summable (fun n => ‖dirTerm a (σ : ℂ) n‖)) (t : ℝ) :
    ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ∑' n : ℕ, ‖dirTerm a (σ : ℂ) n‖ := by
  have hs_t : Summable (fun n => ‖dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) n‖) := by
    refine hsum.congr fun n => ?_
    rw [norm_dirTerm, norm_dirTerm]; simp
  refine (norm_tsum_le_tsum_norm hs_t).trans_eq ?_
  congr 1; ext n; rw [norm_dirTerm, norm_dirTerm]; simp

private lemma gaussian_L2_parseval {a : ℕ → ℂ} {σ A : ℝ} (hA : 0 < A) (k : ℝ)
    (hsum : Summable (fun n => ‖dirTerm a (σ : ℂ) n‖)) :
    ((∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * (t - k) ^ 2) : ℝ) : ℂ) =
      ((Real.pi / A).sqrt : ℂ) *
        ∑' mn : ℕ × ℕ,
          if mn.1 = 0 ∨ mn.2 = 0 then 0 else
            a mn.1 * starRingEnd ℂ (a mn.2) *
              ((((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) : ℝ) : ℂ) * (k : ℂ)) *
              Complex.exp (-((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * A) : ℝ) : ℂ)) := by
  set M : ℝ := ∑' n : ℕ, ‖dirTerm a (σ : ℂ) n‖
  have hcast_lhs :
      ((∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * (t - k) ^ 2) : ℝ) : ℂ) =
        ∫ t : ℝ, dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I) *
          starRingEnd ℂ (dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2) := by
    have hcast : ((∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * (t - k) ^ 2) : ℝ) : ℂ) =
        ∫ t : ℝ, ((‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * (t - k) ^ 2) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hcast]
    congr 1; ext t
    rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    congr 1; congr 1
    push_cast; ring
  rw [hcast_lhs]
  have hprod_sum : ∀ t : ℝ,
      dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I) *
        starRingEnd ℂ (dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2) =
      ∑' mn : ℕ × ℕ,
        dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.1 *
          starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.2) *
          Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2) := by
    intro t
    have hs_t : Summable (fun n => ‖dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) n‖) :=
      hsum.congr fun n => by rw [norm_dirTerm, norm_dirTerm]; simp
    have hs_conj : Summable (fun n => ‖starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) n)‖) :=
      hs_t.congr fun n => by simp
    have hconj_tsum : starRingEnd ℂ (dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        ∑' n : ℕ, starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) n) := by
      unfold dirSum
      exact Complex.conjCLE.map_tsum
    rw [hconj_tsum, dirSum, tsum_mul_tsum_of_summable_norm hs_t hs_conj, ← tsum_mul_right]
  simp_rw [hprod_sum]
  have hsum_prod : Summable (fun mn : ℕ × ℕ =>
      ‖dirTerm a (σ : ℂ) mn.1‖ * ‖dirTerm a (σ : ℂ) mn.2‖) :=
    hsum.mul_of_nonneg hsum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hint_gauss : Integrable (fun t : ℝ => Real.exp (-A * (t - k) ^ 2)) :=
    (integrable_exp_neg_mul_sq hA).comp_sub_right k
  have hswap : ∫ t : ℝ, ∑' mn : ℕ × ℕ,
        dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.1 *
          starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.2) *
          Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2) =
      ∑' mn : ℕ × ℕ, ∫ t : ℝ,
        dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.1 *
          starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.2) *
          Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2) := by
    refine integral_tsum (fun mn => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun t : ℝ => dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.1) := by
        unfold dirTerm; split_ifs with h
        · exact continuous_const
        · refine Continuous.mul continuous_const ?_
          have hrew : (fun t : ℝ => (mn.1 : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
              (fun t : ℝ => Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.log (mn.1 : ℂ))) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h), mul_comm]
          rw [hrew]; fun_prop
      have hc2 : Continuous (fun t : ℝ => starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.2)) := by
        refine Complex.continuous_conj.comp ?_
        unfold dirTerm; split_ifs with h
        · exact continuous_const
        · refine Continuous.mul continuous_const ?_
          have hrew : (fun t : ℝ => (mn.2 : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
              (fun t : ℝ => Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.log (mn.2 : ℂ))) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h), mul_comm]
          rw [hrew]; fun_prop
      exact (hc1.mul hc2).mul (by fun_prop)
    · have hlt : (∑' mn : ℕ × ℕ, ∫⁻ t : ℝ,
            ‖dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.1 *
              starRingEnd ℂ (dirTerm a ((σ : ℂ) + (t : ℂ) * Complex.I) mn.2) *
              Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2)‖ₑ) =
          (∑' mn : ℕ × ℕ, ENNReal.ofReal (‖dirTerm a (σ : ℂ) mn.1‖ * ‖dirTerm a (σ : ℂ) mn.2‖)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-A * (t - k) ^ 2)) := by
        rw [← ENNReal.tsum_mul_right]
        congr 1; ext mn
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext t
        rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← ofReal_norm]
        congr 1
        rw [norm_mul, norm_mul, Complex.norm_conj, norm_dirTerm, norm_dirTerm,
          norm_dirTerm, norm_dirTerm, Complex.norm_exp]
        simp [sq]
      rw [hlt]
      refine ENNReal.mul_ne_top ?_ ?_
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsum_prod]
        exact ENNReal.ofReal_ne_top
      · have hfin : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-A * (t - k) ^ 2)) =
            ∫⁻ t : ℝ, ‖Real.exp (-A * (t - k) ^ 2)‖ₑ := by
          congr 1; ext t
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hfin]
        exact hint_gauss.hasFiniteIntegral.ne
  rw [hswap, ← tsum_mul_left]
  congr 1; ext ⟨m, n⟩
  by_cases hm : m = 0
  · subst hm; simp [dirTerm]
  by_cases hn : n = 0
  · subst hn; simp [dirTerm]
  simp only [hm, hn, or_self, ↓reduceIte, dirTerm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hterm_eq : ∀ t : ℝ,
      a m * (m : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        starRingEnd ℂ (a n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) *
        Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2) =
      (a m * starRingEnd ℂ (a n) * ((((m : ℝ) * (n : ℝ)) ^ (-σ) : ℝ) : ℂ)) *
        Complex.exp (-(A : ℂ) * ((t - k : ℝ) : ℂ) ^ 2 +
          Complex.I * ((-Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [map_mul]
    have hcm : (m : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne')]
      rw [← Complex.ofReal_log hm_pos.le, Real.rpow_def_of_pos hm_pos, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have hcn : starRingEnd ℂ ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
      rw [← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj, Real.rpow_def_of_pos hn_pos,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hcm, hcn, Real.mul_rpow hm_pos.le hn_pos.le, Complex.ofReal_mul]
    rw [show a m * ((((m : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑(Real.log ↑m) * ↑t)) *
          (starRingEnd ℂ (a n) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(Real.log ↑n) * ↑t))) *
          Complex.exp (-↑A * ↑(t - k) ^ 2) =
        a m * starRingEnd ℂ (a n) * ((((m : ℝ) ^ (-σ) : ℝ) : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) *
          (Complex.exp (-↑A * ↑(t - k) ^ 2) *
            Complex.exp (-Complex.I * ↑(Real.log ↑m) * ↑t) *
            Complex.exp (Complex.I * ↑(Real.log ↑n) * ↑t)) by ring]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [Real.log_div hm_pos.ne' hn_pos.ne']
    push_cast
    ring
  simp_rw [hterm_eq]
  rw [integral_const_mul, gaussian_fourier_shifted hA k (-Real.log ((m : ℝ) / (n : ℝ)))]
  simp only [neg_sq, Complex.ofReal_neg]
  ring

private lemma gaussian_L2_le_of_norm_le {a : ℕ → ℂ} {b : ℕ → ℝ} {σ A : ℝ} (hA : 0 < A)
    (hb : ∀ n, 0 ≤ b n) (hab : ∀ n, 0 < n → ‖a n‖ ≤ b n)
    (hsum_b : Summable (fun n => ‖dirTerm (fun m => (b m : ℂ)) (σ : ℂ) n‖)) :
    ∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2) ≤
      ∫ t : ℝ, ‖dirSum (fun m => (b m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        Real.exp (-A * t ^ 2) := by
  have hsum_a : Summable (fun n => ‖dirTerm a (σ : ℂ) n‖) := by
    refine hsum_b.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_dirTerm, norm_dirTerm]
    split_ifs with hn
    · exact le_rfl
    · rw [Complex.norm_real, Real.norm_of_nonneg (hb n)]
      exact mul_le_mul_of_nonneg_right (hab n (Nat.pos_of_ne_zero hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hPa := gaussian_L2_parseval hA 0 hsum_a
  have hPb := gaussian_L2_parseval hA 0 hsum_b
  simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hPa hPb
  have hnonneg_a : 0 ≤ ∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hnonneg_b : 0 ≤ ∫ t : ℝ, ‖dirSum (fun m => (b m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
      Real.exp (-A * t ^ 2) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsum_mn_b : Summable (fun mn : ℕ × ℕ =>
      if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℝ) else
        b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
          Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * A)))) := by
    have hprod : Summable (fun mn : ℕ × ℕ =>
        ‖dirTerm (fun m => (b m : ℂ)) (σ : ℂ) mn.1‖ *
          ‖dirTerm (fun m => (b m : ℂ)) (σ : ℂ) mn.2‖) :=
      hsum_b.mul_of_nonneg hsum_b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine hprod.of_nonneg_of_le (fun mn => ?_) fun ⟨m, n⟩ => ?_
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hb _) (hb _)) (Real.rpow_nonneg (by positivity) _))
          (Real.exp_pos _).le
    · by_cases hm : m = 0
      · subst hm; simp [dirTerm]
      by_cases hn : n = 0
      · subst hn; simp [dirTerm]
      simp only [hm, hn, or_self, ↓reduceIte, norm_dirTerm, Complex.norm_real,
        Real.norm_of_nonneg (hb m), Real.norm_of_nonneg (hb n)]
      rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      have hexp : Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / (4 * A))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
      calc b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
            Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / (4 * A)))
          ≤ b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * 1 := by
            gcongr; exact mul_nonneg (mul_nonneg (hb m) (hb n))
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        _ = (b m * (m : ℝ) ^ (-σ)) * (b n * (n : ℝ) ^ (-σ)) := by ring
  have hPb_re : ∫ t : ℝ, ‖dirSum (fun m => (b m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        Real.exp (-A * t ^ 2) =
      (Real.pi / A).sqrt * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℝ) else
          b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
            Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * A))) := by
    have hre := congrArg Complex.re hPb
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    have hcast_tsum : (∑' mn : ℕ × ℕ,
          if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ) else
            (b mn.1 : ℂ) * starRingEnd ℂ (b mn.2 : ℂ) *
              ((((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) : ℝ) : ℂ) *
              Complex.exp (-((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * A) : ℝ) : ℂ))) =
        Complex.ofReal (∑' mn : ℕ × ℕ,
          if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℝ) else
            b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
              Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * A)))) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext ⟨m, n⟩
      split_ifs
      · simp
      · simp [Complex.conj_ofReal, Complex.ofReal_exp]
    rw [hcast_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hPb_re]
  have hnorm_a := congrArg norm hPa
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg_a, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm_a
  rw [hnorm_a]
  gcongr
  have hsum_norm_a : Summable (fun mn : ℕ × ℕ =>
      ‖if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ) else
        a mn.1 * starRingEnd ℂ (a mn.2) *
          ((((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (-((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * A) : ℝ) : ℂ))‖) := by
    refine hsum_mn_b.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨m, n⟩ => ?_
    split_ifs with hmn
    · simp
    · push Not at hmn
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp]
      simp only [Complex.neg_re, Complex.ofReal_re]
      have hm1 := hab m (Nat.pos_of_ne_zero hmn.1)
      have hn1 := hab n (Nat.pos_of_ne_zero hmn.2)
      have hbm : 0 ≤ b m := hb m
      gcongr
  refine (norm_tsum_le_tsum_norm hsum_norm_a).trans ?_
  refine hsum_norm_a.tsum_le_tsum (fun ⟨m, n⟩ => ?_) hsum_mn_b
  split_ifs with hmn
  · simp
  · push Not at hmn
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    have hm1 := hab m (Nat.pos_of_ne_zero hmn.1)
    have hn1 := hab n (Nat.pos_of_ne_zero hmn.2)
    have hbm : 0 ≤ b m := hb m
    gcongr

private lemma shifted_gaussian_L2_dyadic_bound {a : ℕ → ℂ} {b : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, 0 ≤ b n) (hab : ∀ n, 0 < n → ‖a n‖ ≤ b n)
    (hdyad : ∀ j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n ≤ B * (2 : ℝ) ^ j)
    {σ : ℝ} (hσ1 : 1 < σ) (_hσ2 : σ ≤ 2) (k : ℝ) :
    ∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * (t - k) ^ 2) ≤
      Real.sqrt (2 * Real.pi) * (2 * ∑' d : ℕ, Real.exp (-(((d - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 2)) *
        B ^ 2 * (1 / (1 - (2 : ℝ) ^ (-2 * (σ - 1)))) := by
  -- First show `b n * n^{-σ}` is summable via dyadic blocks
  have hr_lt : (2 : ℝ) ^ (-(σ - 1)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hdyad_sum : ∀ j : ℕ,
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n * (n : ℝ) ^ (-σ) ≤
        B * ((2 : ℝ) ^ (-(σ - 1))) ^ j := by
    intro j
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n * (n : ℝ) ^ (-σ)
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n * ((2 ^ j : ℕ) : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_ge : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hn_ge (by linarith)) (hb n)
      _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n) * ((2 ^ j : ℕ) : ℝ) ^ (-σ) := by
          rw [Finset.sum_mul]
      _ ≤ (B * (2 : ℝ) ^ j) * ((2 ^ j : ℕ) : ℝ) ^ (-σ) := by
          gcongr; exact hdyad j
      _ = B * ((2 : ℝ) ^ (-(σ - 1))) ^ j := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(σ - 1))) j,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_assoc,
            ← Real.rpow_add zero_lt_two]
          congr 2; ring
  have hsum_b : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else b n * (n : ℝ) ^ (-σ)) := by
    refine summable_of_sum_le (c := B * (1 - (2 : ℝ) ^ (-(σ - 1)))⁻¹) (fun n => by
      split_ifs; · exact le_rfl
      exact mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) fun s => ?_
    set J : ℕ := s.sup id + 1
    have hsub : s \ {0} ⊆ Finset.biUnion (Finset.range J) (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro n hn
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hn
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 n, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ?_⟩
      · have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn.1
        have hlog : Nat.log 2 n < n := Nat.log_lt_self 2 hn.2
        omega
      · exact ⟨Nat.pow_log_le_self 2 hn.2, Nat.lt_pow_succ_log_self (by omega) n⟩
    have hdisj_Ico : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hi hj
      rw [Finset.mem_Ico] at hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hlt
        omega
      · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
        omega
    calc ∑ n ∈ s, (if n = 0 then (0 : ℝ) else b n * (n : ℝ) ^ (-σ))
        = ∑ n ∈ s \ {0}, (if n = 0 then (0 : ℝ) else b n * (n : ℝ) ^ (-σ)) := by
          refine (Finset.sum_subset Finset.sdiff_subset fun n hn_s hn => ?_).symm
          have h0 : n = 0 := by
            by_contra hne
            exact hn (Finset.mem_sdiff.mpr ⟨hn_s, Finset.notMem_singleton.mpr hne⟩)
          simp [h0]
      _ = ∑ n ∈ s \ {0}, b n * (n : ℝ) ^ (-σ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hne : n ≠ 0 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hn).2
          simp [hne]
      _ ≤ ∑ n ∈ Finset.biUnion (Finset.range J) (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))),
            b n * (n : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n * (n : ℝ) ^ (-σ) :=
          Finset.sum_biUnion hdisj_Ico
      _ ≤ ∑ j ∈ Finset.range J, B * ((2 : ℝ) ^ (-(σ - 1))) ^ j :=
          Finset.sum_le_sum fun j _ => hdyad_sum j
      _ ≤ ∑' j : ℕ, B * ((2 : ℝ) ^ (-(σ - 1))) ^ j :=
          Summable.sum_le_tsum (Finset.range J) (fun j _ => mul_nonneg hB (pow_nonneg (Real.rpow_nonneg zero_le_two _) j))
            ((summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt).mul_left B)
      _ = B * (1 - (2 : ℝ) ^ (-(σ - 1)))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt]
  have hsum_a : Summable (fun n : ℕ => ‖dirTerm a (σ : ℂ) n‖) := by
    refine hsum_b.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_dirTerm]
    split_ifs with hn
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (hab n (Nat.pos_of_ne_zero hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- Apply Gaussian L2 Parseval with A = 1/2
  have hP := gaussian_L2_parseval (a := a) (σ := σ) (A := 1 / 2) (by norm_num) k hsum_a
  have hnonneg_lhs : 0 ≤ ∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
      Real.exp (-(1 / 2 : ℝ) * (t - k) ^ 2) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hnormP := congrArg norm hP
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg_lhs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnormP
  have hpi2 : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by
    congr 1; ring
  rw [hpi2] at hnormP
  -- Bound the double sum via dyadic blocks
  set K : ℕ → ℝ := fun d => Real.exp (-(((d - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 2)
  have hK_nonneg : ∀ d, 0 ≤ K d := fun _ => (Real.exp_pos _).le
  have hK_summable : Summable K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc : 0 < (Real.log 2) ^ 2 / 2 := by positivity
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left (Real.exp ((Real.log 2) ^ 2 / 2))).of_nonneg_of_le
        hK_nonneg fun d => ?_
    by_cases hd : d = 0
    · subst hd
      simp only [K, zero_tsub, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, zero_div, Real.exp_zero, pow_zero, mul_one]
      exact Real.one_le_exp hc.le
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd), Nat.cast_one]
      have hsq : ((d : ℝ) - 1) ^ 2 ≥ (d : ℝ) - 1 := by
        cases d with
        | zero => exact absurd rfl hd
        | succ m =>
          cases m with
          | zero => norm_num
          | succ m' =>
            have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by norm_cast; omega
            push_cast; nlinarith
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [hcast]
      have : -((((d : ℝ) - 1) * Real.log 2) ^ 2) / 2 = -(((d : ℝ) - 1) ^ 2) * ((Real.log 2) ^ 2 / 2) := by ring
      rw [this]
      nlinarith
  have hsum_mn_b : Summable (fun mn : ℕ × ℕ =>
      if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℝ) else
        b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
          Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / 2))) := by
    have hb_nn : ∀ n : ℕ, 0 ≤ if n = 0 then (0 : ℝ) else b n * (n : ℝ) ^ (-σ) := fun n => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hprod := hsum_b.mul_of_nonneg hsum_b hb_nn hb_nn
    refine hprod.of_nonneg_of_le (fun mn => by
      split_ifs; · exact le_rfl
      exact mul_nonneg (mul_nonneg (mul_nonneg (hb _) (hb _)) (Real.rpow_nonneg (by positivity) _))
        (Real.exp_pos _).le) fun ⟨m, n⟩ => ?_
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    simp only [hm, hn, or_self, ↓reduceIte]
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    have hexp : Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_two))
    calc b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
          Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2))
        ≤ b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * 1 := by
          gcongr; exact mul_nonneg (mul_nonneg (hb m) (hb n))
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      _ = (b m * (m : ℝ) ^ (-σ)) * (b n * (n : ℝ) ^ (-σ)) := by ring
  have hsum_norm_a : Summable (fun mn : ℕ × ℕ =>
      ‖if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ) else
        a mn.1 * starRingEnd ℂ (a mn.2) *
          ((((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) : ℝ) : ℂ) * (k : ℂ)) *
          Complex.exp (-((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * (1 / 2)) : ℝ) : ℂ))‖) := by
    refine hsum_mn_b.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨m, n⟩ => ?_
    split_ifs with hmn
    · simp
    · push Not at hmn
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-Complex.I * ↑(Real.log (↑m / ↑n)) * ↑k).re = 0 := by simp
      rw [hre1, Real.exp_zero, mul_one]
      simp only [Complex.neg_re, Complex.ofReal_re]
      rw [show (4 : ℝ) * (1 / 2 : ℝ) = 2 by ring]
      have hm1 := hab m (Nat.pos_of_ne_zero hmn.1)
      have hn1 := hab n (Nat.pos_of_ne_zero hmn.2)
      have hbm : 0 ≤ b m := hb m
      gcongr
  have htsum_bound : ∑' mn : ℕ × ℕ,
        (if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℝ) else
          b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
            Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / 2))) ≤
      (2 * ∑' d : ℕ, K d) * B ^ 2 * (1 / (1 - (2 : ℝ) ^ (-2 * (σ - 1)))) := by
    set r2 : ℝ := (2 : ℝ) ^ (-2 * (σ - 1))
    have hr2_nn : 0 ≤ r2 := Real.rpow_nonneg zero_le_two _
    have hr2_lt : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine hsum_mn_b.tsum_le_of_sum_le fun s => ?_
    set J : ℕ := s.sup (fun mn => max mn.1 mn.2) + 1
    have hdisj_Ico : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hi hj
      rw [Finset.mem_Ico] at hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hlt; omega
      · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt; omega
    set U : Finset ℕ := Finset.biUnion (Finset.range J) (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    have hsub : s.filter (fun mn => mn.1 ≠ 0 ∧ mn.2 ≠ 0) ⊆ U ×ˢ U := by
      intro ⟨m, n⟩ hmn
      rw [Finset.mem_filter] at hmn
      rw [Finset.mem_product]
      have hle : max m n ≤ s.sup (fun p => max p.1 p.2) := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hmn.1
      constructor <;> rw [Finset.mem_biUnion]
      · have hm0 : m ≠ 0 := hmn.2.1
        refine ⟨Nat.log 2 m, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hm0,
          Nat.lt_pow_succ_log_self (by omega) m⟩⟩
        have hlt := Nat.log_lt_self 2 hm0; omega
      · have hn0 : n ≠ 0 := hmn.2.2
        refine ⟨Nat.log 2 n, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn0,
          Nat.lt_pow_succ_log_self (by omega) n⟩⟩
        have hlt := Nat.log_lt_self 2 hn0; omega
    have hblock : ∀ j l : ℕ,
        ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)),
          b m * b n * ((m : ℝ) * (n : ℝ)) ^ (-σ) *
            Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2)) ≤
        (1 / 2) * (B ^ 2 * (r2 ^ j + r2 ^ l)) * K (Nat.dist j l) := by
      intro j l
      have hexp_le : ∀ m : ℕ, m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
          ∀ n : ℕ, n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)) →
          Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2)) ≤ K (Nat.dist j l) := by
        intro m hm n hn
        rw [Finset.mem_Ico] at hm hn
        refine Real.exp_le_exp.mpr ?_
        have hsq_ge : (((Nat.dist j l - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (Real.log ((m : ℝ) / (n : ℝ))) ^ 2 := by
          by_cases hd : Nat.dist j l ≤ 1
          · have h0 : Nat.dist j l - 1 = 0 := by omega
            simp [h0, sq_nonneg]
          · push Not at hd
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hm.1)
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn.1)
            have hle_abs : ((Nat.dist j l - 1 : ℕ) : ℝ) * Real.log 2 ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
              rcases le_total j l with hjl | hlj
              · have hdist : Nat.dist j l = l - j := by rw [Nat.dist_eq_sub_of_le hjl]
                rw [hdist]
                have hquot : (2 : ℝ) ^ (l - j - 1) ≤ (n : ℝ) / (m : ℝ) := by
                  rw [le_div_iff₀ hm_pos]
                  have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hm.2.le
                  have h2 : (2 : ℝ) ^ l ≤ (n : ℝ) := by exact_mod_cast hn.1
                  calc (2 : ℝ) ^ (l - j - 1) * (m : ℝ)
                      ≤ (2 : ℝ) ^ (l - j - 1) * (2 : ℝ) ^ (j + 1) := by gcongr
                    _ = (2 : ℝ) ^ ((l - j - 1) + (j + 1)) := (pow_add _ _ _).symm
                    _ = (2 : ℝ) ^ l := by congr 1; omega
                    _ ≤ (n : ℝ) := h2
                have hlog := Real.log_le_log (by positivity) hquot
                rw [Real.log_pow, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog
                rw [Real.log_div hm_pos.ne' hn_pos.ne', abs_of_nonpos]
                · linarith
                · linarith [mul_nonneg (Nat.cast_nonneg (l - j - 1)) (Real.log_nonneg one_le_two)]
              · have hdist : Nat.dist j l = j - l := by rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hlj]
                rw [hdist]
                have hquot : (2 : ℝ) ^ (j - l - 1) ≤ (m : ℝ) / (n : ℝ) := by
                  rw [le_div_iff₀ hn_pos]
                  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (l + 1) := by exact_mod_cast hn.2.le
                  have h2 : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast hm.1
                  calc (2 : ℝ) ^ (j - l - 1) * (n : ℝ)
                      ≤ (2 : ℝ) ^ (j - l - 1) * (2 : ℝ) ^ (l + 1) := by gcongr
                    _ = (2 : ℝ) ^ ((j - l - 1) + (l + 1)) := (pow_add _ _ _).symm
                    _ = (2 : ℝ) ^ j := by congr 1; omega
                    _ ≤ (m : ℝ) := h2
                have hlog := Real.log_le_log (by positivity) hquot
                rw [Real.log_pow] at hlog
                exact hlog.trans (le_abs_self _)
            have hnn : 0 ≤ ((Nat.dist j l - 1 : ℕ) : ℝ) * Real.log 2 :=
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
            nlinarith [sq_abs (Real.log ((m : ℝ) / (n : ℝ)))]
        linarith
      calc ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)),
            b m * b n * ((m : ℝ) * (n : ℝ)) ^ (-σ) *
              Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2))
          ≤ ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)),
            (b m * (m : ℝ) ^ (-σ)) * (b n * (n : ℝ) ^ (-σ)) * K (Nat.dist j l) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
            rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
            have hnn : 0 ≤ b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) :=
              mul_nonneg (mul_nonneg (hb m) (hb n))
                (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
            calc b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
                  Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2))
                ≤ b m * b n * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * K (Nat.dist j l) :=
                  mul_le_mul_of_nonneg_left (hexp_le m hm n hn) hnn
              _ = (b m * (m : ℝ) ^ (-σ)) * (b n * (n : ℝ) ^ (-σ)) * K (Nat.dist j l) := by ring
        _ = (∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b m * (m : ℝ) ^ (-σ)) *
              (∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)), b n * (n : ℝ) ^ (-σ)) * K (Nat.dist j l) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
        _ ≤ (B * ((2 : ℝ) ^ (-(σ - 1))) ^ j) * (B * ((2 : ℝ) ^ (-(σ - 1))) ^ l) * K (Nat.dist j l) := by
            gcongr
            · exact Finset.sum_nonneg fun m _ => mul_nonneg (hb m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
            · exact hdyad_sum j
            · exact hdyad_sum l
        _ ≤ (1 / 2) * (B ^ 2 * (r2 ^ j + r2 ^ l)) * K (Nat.dist j l) := by
            have hsq : ∀ t : ℕ, (((2 : ℝ) ^ (-(σ - 1))) ^ t) ^ 2 = r2 ^ t := by
              intro t
              rw [← pow_mul, mul_comm, pow_mul, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul zero_le_two]
              congr 2; ring
            have ham : ((2 : ℝ) ^ (-(σ - 1))) ^ j * ((2 : ℝ) ^ (-(σ - 1))) ^ l ≤
                (1 / 2) * (r2 ^ j + r2 ^ l) := by
              have := sq_nonneg (((2 : ℝ) ^ (-(σ - 1))) ^ j - ((2 : ℝ) ^ (-(σ - 1))) ^ l)
              rw [← hsq j, ← hsq l]
              nlinarith
            have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
            have hK : 0 ≤ K (Nat.dist j l) := hK_nonneg _
            have hstep : B * ((2 : ℝ) ^ (-(σ - 1))) ^ j * (B * ((2 : ℝ) ^ (-(σ - 1))) ^ l) =
                B ^ 2 * (((2 : ℝ) ^ (-(σ - 1))) ^ j * ((2 : ℝ) ^ (-(σ - 1))) ^ l) := by ring
            rw [hstep]
            calc B ^ 2 * (((2 : ℝ) ^ (-(σ - 1))) ^ j * ((2 : ℝ) ^ (-(σ - 1))) ^ l) * K (Nat.dist j l)
                ≤ B ^ 2 * ((1 / 2) * (r2 ^ j + r2 ^ l)) * K (Nat.dist j l) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ham hB2) hK
              _ = (1 / 2) * (B ^ 2 * (r2 ^ j + r2 ^ l)) * K (Nat.dist j l) := by ring
    calc ∑ mn ∈ s, (if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℝ) else
            b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
              Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / 2)))
        = ∑ mn ∈ s.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
            b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
              Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / 2)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ⟨m, n⟩ _ => ?_
          by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
      _ ≤ ∑ mn ∈ U ×ˢ U,
            b mn.1 * b mn.2 * ((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) *
              Real.exp (-(Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ⟨m, n⟩ _ _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (hb m) (hb n)) (Real.rpow_nonneg (by positivity) _))
              (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
            ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)),
              b m * b n * ((m : ℝ) * (n : ℝ)) ^ (-σ) *
                Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2)) := by
          rw [Finset.sum_product, Finset.sum_biUnion hdisj_Ico]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∀ m, ∑ n ∈ U, b m * b n * ((m : ℝ) * (n : ℝ)) ^ (-σ) *
                Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2)) =
              ∑ l ∈ Finset.range J, ∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)),
                b m * b n * ((m : ℝ) * (n : ℝ)) ^ (-σ) *
                  Real.exp (-(Real.log ((m : ℝ) / (n : ℝ)) ^ 2 / 2)) :=
            fun m => Finset.sum_biUnion hdisj_Ico
          simp_rw [h1]
          exact Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
            (1 / 2) * (B ^ 2 * (r2 ^ j + r2 ^ l)) * K (Nat.dist j l) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hblock j l
      _ = (1 / 2) * B ^ 2 * (∑ j ∈ Finset.range J, r2 ^ j * ∑ l ∈ Finset.range J, K (Nat.dist j l) +
            ∑ l ∈ Finset.range J, r2 ^ l * ∑ j ∈ Finset.range J, K (Nat.dist j l)) := by
          have hsplit : ∀ j l, (1 / 2) * (B ^ 2 * (r2 ^ j + r2 ^ l)) * K (Nat.dist j l) =
              (1 / 2) * B ^ 2 * (r2 ^ j * K (Nat.dist j l)) +
              (1 / 2) * B ^ 2 * (r2 ^ l * K (Nat.dist j l)) := fun j l => by ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [mul_add]
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2) * B ^ 2 * ((∑ j ∈ Finset.range J, r2 ^ j * (2 * ∑' d : ℕ, K d)) +
            (∑ l ∈ Finset.range J, r2 ^ l * (2 * ∑' d : ℕ, K d))) := by
          have hdist_sum : ∀ j : ℕ, ∑ l ∈ Finset.range J, K (Nat.dist j l) ≤ 2 * ∑' d : ℕ, K d := by
            intro j
            have hsplit : Finset.range J = (Finset.range J).filter (· ≤ j) ∪ (Finset.range J).filter (j < ·) := by
              ext l; simp only [Finset.mem_union, Finset.mem_filter]
              by_cases h : l ≤ j
              · simp [h, not_lt.mpr h]
              · simp [h, lt_of_not_ge h]
            have hdisj_f : Disjoint ((Finset.range J).filter (· ≤ j)) ((Finset.range J).filter (j < ·)) := by
              rw [Finset.disjoint_left]; intro l h1 h2
              rw [Finset.mem_filter] at h1 h2; omega
            rw [hsplit, Finset.sum_union hdisj_f]
            have hleft : ∑ l ∈ (Finset.range J).filter (· ≤ j), K (Nat.dist j l) ≤ ∑' d : ℕ, K d := by
              have hinj : Set.InjOn (fun l => j - l) (↑((Finset.range J).filter (· ≤ j)) : Set ℕ) := by
                intro l1 hl1 l2 hl2 heq
                rw [Finset.mem_coe, Finset.mem_filter] at hl1 hl2
                dsimp only at heq; omega
              have hrew : ∑ l ∈ (Finset.range J).filter (· ≤ j), K (Nat.dist j l) =
                  ∑ d ∈ ((Finset.range J).filter (· ≤ j)).image (fun l => j - l), K d := by
                rw [Finset.sum_image hinj]
                refine Finset.sum_congr rfl fun l hl => ?_
                rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Finset.mem_filter.mp hl).2]
              rw [hrew]
              exact hK_summable.sum_le_tsum _ (fun _ _ => hK_nonneg _)
            have hright : ∑ l ∈ (Finset.range J).filter (j < ·), K (Nat.dist j l) ≤ ∑' d : ℕ, K d := by
              have hinj : Set.InjOn (fun l => l - j) (↑((Finset.range J).filter (j < ·)) : Set ℕ) := by
                intro l1 hl1 l2 hl2 heq
                rw [Finset.mem_coe, Finset.mem_filter] at hl1 hl2
                dsimp only at heq; omega
              have hrew : ∑ l ∈ (Finset.range J).filter (j < ·), K (Nat.dist j l) =
                  ∑ d ∈ ((Finset.range J).filter (j < ·)).image (fun l => l - j), K d := by
                rw [Finset.sum_image hinj]
                refine Finset.sum_congr rfl fun l hl => ?_
                rw [Nat.dist_eq_sub_of_le (Finset.mem_filter.mp hl).2.le]
              rw [hrew]
              exact hK_summable.sum_le_tsum _ (fun _ _ => hK_nonneg _)
            linarith
          have hdist_sum' : ∀ l : ℕ, ∑ j ∈ Finset.range J, K (Nat.dist j l) ≤ 2 * ∑' d : ℕ, K d := by
            intro l
            simpa only [Nat.dist_comm] using hdist_sum l
          gcongr
          · exact hdist_sum _
          · exact hdist_sum' _
      _ = (2 * ∑' d : ℕ, K d) * B ^ 2 * ∑ j ∈ Finset.range J, r2 ^ j := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (2 * ∑' d : ℕ, K d) * B ^ 2 * (1 / (1 - r2)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg zero_le_two (tsum_nonneg hK_nonneg)) (sq_nonneg B))
          rw [one_div, ← tsum_geometric_of_lt_one hr2_nn hr2_lt]
          exact (summable_geometric_of_lt_one hr2_nn hr2_lt).sum_le_tsum _ (fun _ _ => pow_nonneg hr2_nn _)
  rw [hnormP]
  have htsum_norm : ‖∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ) else
          a mn.1 * starRingEnd ℂ (a mn.2) *
            ((((mn.1 : ℝ) * (mn.2 : ℝ)) ^ (-σ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) : ℝ) : ℂ) * (k : ℂ)) *
            Complex.exp (-((Real.log ((mn.1 : ℝ) / (mn.2 : ℝ)) ^ 2 / (4 * (1 / 2)) : ℝ) : ℂ))‖ ≤
      (2 * ∑' d : ℕ, K d) * B ^ 2 * (1 / (1 - (2 : ℝ) ^ (-2 * (σ - 1)))) := by
    refine (norm_tsum_le_tsum_norm hsum_norm_a).trans ?_
    refine (hsum_norm_a.tsum_le_tsum (fun ⟨m, n⟩ => ?_) hsum_mn_b).trans htsum_bound
    split_ifs with hmn
    · simp
    · push Not at hmn
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-Complex.I * ↑(Real.log (↑m / ↑n)) * ↑k).re = 0 := by simp
      rw [hre1, Real.exp_zero, mul_one]
      simp only [Complex.neg_re, Complex.ofReal_re]
      rw [show (4 : ℝ) * (1 / 2 : ℝ) = 2 by ring]
      have hm1 := hab m (Nat.pos_of_ne_zero hmn.1)
      have hn1 := hab n (Nat.pos_of_ne_zero hmn.2)
      have hbm : 0 ≤ b m := hb m
      gcongr
  calc Real.sqrt (2 * Real.pi) * _
      ≤ Real.sqrt (2 * Real.pi) * ((2 * ∑' d : ℕ, K d) * B ^ 2 * (1 / (1 - (2 : ℝ) ^ (-2 * (σ - 1))))) :=
        mul_le_mul_of_nonneg_left htsum_norm (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Real.pi) * (2 * ∑' d : ℕ, K d) * B ^ 2 * (1 / (1 - (2 : ℝ) ^ (-2 * (σ - 1)))) := by
        ring

/- ### Section 5: Dirichlet Convolution and Mellin-Gaussian Smoothing -/

private noncomputable def dirG (g : ℕ → ℂ) (s : ℂ) : ℂ :=
  dirSum (fun n => g n * (ArithmeticFunction.vonMangoldt n : ℂ)) s

private noncomputable def dirD (g : ℕ → ℂ) (s : ℂ) : ℂ :=
  dirSum (fun n => g n * (Real.log (n : ℝ) : ℂ)) s

private lemma summable_dirG_norm {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖dirTerm (fun m => g m * (ArithmeticFunction.vonMangoldt m : ℂ)) s n‖) := by
  refine (summable_log_mul_nat_rpow_neg hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_dirTerm]; split_ifs with hn
  · exact le_rfl
  · have hpos := Nat.pos_of_ne_zero hn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖g n‖ * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re)
        ≤ 1 * Real.log (n : ℝ) * (n : ℝ) ^ (-s.re) := by
          gcongr
          · exact hnorm n hpos
          · exact ArithmeticFunction.vonMangoldt_le_log
      _ = Real.log (n : ℝ) * (n : ℝ) ^ (-s.re) := by ring

private lemma summable_dirD_norm {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) s n‖) := by
  refine (summable_log_mul_nat_rpow_neg hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_dirTerm]; split_ifs with hn
  · exact le_rfl
  · have hpos := Nat.pos_of_ne_zero hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hlog_nn (hnorm n hpos))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma dirSum_mul_vonMangoldt {g : ℕ → ℂ}
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    dirSum g s * dirG g s = dirD g s := by
  have hs_g := summable_dirTerm_of_le (C := 1) hnorm hs
  have hs_G := summable_dirG_norm hnorm hs
  have hs_D := summable_dirD_norm hnorm hs
  have hfg : Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.range N, dirTerm g s m) *
          (∑ d ∈ Finset.range N, dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s d))
      atTop (nhds (dirSum g s * dirG g s)) :=
    (hs_g.of_norm.hasSum.tendsto_sum_nat).mul (hs_G.of_norm.hasSum.tendsto_sum_nat)
  have hD : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N, dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) s n)
      atTop (nhds (dirD g s)) :=
    hs_D.of_norm.hasSum.tendsto_sum_nat
  -- Show difference of partial sums tends to 0
  have hdiff_zero : Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.range N, dirTerm g s m) *
          (∑ d ∈ Finset.range N, dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s d) -
        ∑ n ∈ Finset.range N, dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) s n)
      atTop (nhds 0) := by
    -- Express ∑_{n < N} dirTerm D s n as sum over pairs (m, d) with m * d < N
    have hD_eq : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) s n =
        ∑ md ∈ (Finset.range N ×ˢ Finset.range N).filter (fun md => md.1 * md.2 < N),
          dirTerm g s md.1 * dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s md.2 := by
      intro N
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun md : ℕ × ℕ => md.1 * md.2)
        (t := Finset.range N) (fun md hmd => Finset.mem_range.mpr (Finset.mem_filter.mp hmd).2)]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hn0 : n = 0
      · subst hn0
        simp only [dirTerm, ↓reduceIte]
        refine (Finset.sum_eq_zero fun ⟨m, d⟩ hmd => ?_).symm
        have hmul0 : m * d = 0 := (Finset.mem_filter.mp hmd).2
        rcases mul_eq_zero.mp hmul0 with rfl | rfl <;> simp
      · have hpos := Nat.pos_of_ne_zero hn0
        have hnN : n < N := Finset.mem_range.mp hn
        have hbij : ∑ md ∈ ((Finset.range N ×ˢ Finset.range N).filter (fun md => md.1 * md.2 < N)).filter
              (fun md => md.1 * md.2 = n),
              dirTerm g s md.1 * dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s md.2 =
            ∑ d ∈ n.divisors, g n * (ArithmeticFunction.vonMangoldt d : ℂ) * (n : ℂ) ^ (-s) := by
          refine Finset.sum_bij (fun md _ => md.2) ?_ ?_ ?_ ?_
          · intro ⟨m, d⟩ hmd
            have heq : m * d = n := (Finset.mem_filter.mp hmd).2
            exact Nat.mem_divisors.mpr ⟨⟨m, by rw [mul_comm, heq]⟩, hn0⟩
          · intro ⟨m1, d1⟩ h1 ⟨m2, d2⟩ h2 hd
            dsimp only at hd; subst hd
            have he1 : m1 * d1 = n := (Finset.mem_filter.mp h1).2
            have he2 : m2 * d1 = n := (Finset.mem_filter.mp h2).2
            have hd0 : d1 ≠ 0 := fun h => by rw [h, mul_zero] at he1; exact hn0 he1.symm
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0) (he1.trans he2.symm)) rfl
          · intro d hd
            have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            refine ⟨(n / d, d), ?_, rfl⟩
            have hmul_eq : (n / d) * d = n := Nat.div_mul_cancel hd_dvd
            have hq_le : n / d ≤ n := Nat.div_le_self n d
            have hd_le : d ≤ n := Nat.le_of_dvd hpos hd_dvd
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hmul_eq⟩
          · intro ⟨m, d⟩ hmd
            have heq : m * d = n := (Finset.mem_filter.mp hmd).2
            have hm0 : m ≠ 0 := fun h => by rw [h, zero_mul] at heq; exact hn0 heq.symm
            have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at heq; exact hn0 heq.symm
            simp only [dirTerm, hm0, hd0, ↓reduceIte]
            have hg_eq : g m * g d = g n := by
              rw [← hmul m d (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hd0), heq]
            have hcp : (m : ℂ) ^ (-s) * (d : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
              rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast d,
                ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg d),
                ← Complex.ofReal_mul, ← Nat.cast_mul, heq, Complex.ofReal_natCast]
            calc g m * (m : ℂ) ^ (-s) * (g d * (ArithmeticFunction.vonMangoldt d : ℂ) * (d : ℂ) ^ (-s))
                = (g m * g d) * (ArithmeticFunction.vonMangoldt d : ℂ) * ((m : ℂ) ^ (-s) * (d : ℂ) ^ (-s)) := by ring
              _ = g n * (ArithmeticFunction.vonMangoldt d : ℂ) * (n : ℂ) ^ (-s) := by rw [hg_eq, hcp]
        rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum]
        have hvm : ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
        rw [hvm]; simp [dirTerm, hn0]
    -- Bound norm of difference by tail of norm product sum
    have hnorm_prod : Summable (fun md : ℕ × ℕ =>
        ‖dirTerm g s md.1‖ * ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s md.2‖) :=
      hs_g.mul_of_nonneg hs_G (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- Compare against (∑_{m<N} ‖a_m‖)(∑_{d<N} ‖b_d‖) - (∑_{m<√N} ‖a_m‖)(∑_{d<√N} ‖b_d‖) → 0
    have htail_lim : Tendsto (fun N : ℕ =>
          (∑ m ∈ Finset.range N, ‖dirTerm g s m‖) *
            (∑ d ∈ Finset.range N, ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s d‖) -
          (∑ m ∈ Finset.range (Nat.sqrt N), ‖dirTerm g s m‖) *
            (∑ d ∈ Finset.range (Nat.sqrt N), ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s d‖))
        atTop (nhds 0) := by
      have h1 := (hs_g.hasSum.tendsto_sum_nat).mul (hs_G.hasSum.tendsto_sum_nat)
      have hsqrt : Tendsto Nat.sqrt atTop atTop :=
        tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
      have h2 := h1.comp hsqrt
      simpa using h1.sub h2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail_lim
    rw [hD_eq N, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsub_compl : (Finset.range N ×ˢ Finset.range N) \
        ((Finset.range N ×ˢ Finset.range N).filter (fun md => md.1 * md.2 < N)) ⊆
        (Finset.range N ×ˢ Finset.range N) \ (Finset.range (Nat.sqrt N) ×ˢ Finset.range (Nat.sqrt N)) := by
      intro ⟨m, d⟩ hmd
      rw [Finset.mem_sdiff, Finset.mem_filter] at hmd
      rw [Finset.mem_sdiff]
      refine ⟨hmd.1, fun hsq => hmd.2 ⟨hmd.1, ?_⟩⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsq
      have h1 : m * d < Nat.sqrt N * Nat.sqrt N := Nat.mul_lt_mul'' hsq.1 hsq.2
      exact lt_of_lt_of_le h1 (Nat.sqrt_le N)
    rw [← Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)]
    calc ‖∑ md ∈ (Finset.range N ×ˢ Finset.range N) \
            ((Finset.range N ×ˢ Finset.range N).filter (fun md => md.1 * md.2 < N)),
            dirTerm g s md.1 * dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s md.2‖
        ≤ ∑ md ∈ (Finset.range N ×ˢ Finset.range N) \
            ((Finset.range N ×ˢ Finset.range N).filter (fun md => md.1 * md.2 < N)),
            ‖dirTerm g s md.1‖ * ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s md.2‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun md _ => by rw [norm_mul])
      _ ≤ ∑ md ∈ (Finset.range N ×ˢ Finset.range N) \
            (Finset.range (Nat.sqrt N) ×ˢ Finset.range (Nat.sqrt N)),
            ‖dirTerm g s md.1‖ * ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s md.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_compl fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ = (∑ m ∈ Finset.range N, ‖dirTerm g s m‖) *
            (∑ d ∈ Finset.range N, ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s d‖) -
          (∑ m ∈ Finset.range (Nat.sqrt N), ‖dirTerm g s m‖) *
            (∑ d ∈ Finset.range (Nat.sqrt N), ‖dirTerm (fun k => g k * (ArithmeticFunction.vonMangoldt k : ℂ)) s d‖) := by
          have hsub_sq : Finset.range (Nat.sqrt N) ×ˢ Finset.range (Nat.sqrt N) ⊆ Finset.range N ×ˢ Finset.range N :=
            Finset.product_subset_product (Finset.range_mono (Nat.sqrt_le_self N))
              (Finset.range_mono (Nat.sqrt_le_self N))
          rw [Finset.sum_sdiff_eq_sub hsub_sq, Finset.sum_product, Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsub := hfg.sub hD
  have heq0 := tendsto_nhds_unique hsub hdiff_zero
  exact sub_eq_zero.mp heq0

private noncomputable def wGauss (δ v : ℝ) : ℝ :=
  Real.exp (-v ^ 2 / (2 * δ ^ 2)) / (Real.sqrt (2 * Real.pi) * δ)

private lemma wGauss_pos {δ : ℝ} (hδ : 0 < δ) (v : ℝ) : 0 < wGauss δ v := by
  unfold wGauss; positivity

private noncomputable def S_sum (g : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log (n : ℝ) : ℂ)

private lemma mellin_gaussian_single {n : ℕ} (hn : 0 < n) {X σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ,
          ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
            Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
      ∫ v : ℝ, if (n : ℝ) ≤ Real.exp (X - v) then ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) else 0 := by
  set y : ℝ := X - Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ t : ℝ,
      ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * ((y - u : ℝ) : ℂ) -
            ((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    intro t
    have hpow : (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) =
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, ← Complex.exp_add]
      congr 1; simp only [y]; push_cast; ring
    have h1 : ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
        (Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) *
        ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
      rw [← hpow]; ring
    rw [h1, ← integral_exp_neg_mul_Ioi hσ t, ← integral_const_mul]
    congr 1; ext u
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hint_prod : Integrable (Function.uncurry fun (t u : ℝ) =>
      Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * ((y - u : ℝ) : ℂ) -
        ((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hf1 : Integrable (fun t : ℝ => Real.exp (-(δ ^ 2 / 2) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hf2 : Integrable (fun u : ℝ => Real.exp (σ * y) * Real.exp (-σ * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul _
    refine (hf1.mul_prod hf2).mono' ?_ (Filter.Eventually.of_forall fun ⟨t, u⟩ => ?_)
    · exact (show Continuous (fun p : ℝ × ℝ =>
        Complex.exp (((σ : ℂ) + (p.1 : ℂ) * Complex.I) * ((y - p.2 : ℝ) : ℂ) -
          ((δ ^ 2 / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2)) by fun_prop).aestronglyMeasurable
    · simp only [Function.uncurry, Complex.norm_exp]
      rw [← Real.exp_add, ← Real.exp_add]
      refine le_of_eq (congrArg Real.exp ?_)
      simp [sq]; ring
  rw [integral_integral_swap hint_prod, ← integral_const_mul]
  have hinner : ∀ u : ℝ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * ((y - u : ℝ) : ℂ) -
          ((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
      ((Real.exp (σ * (y - u)) * wGauss δ (y - u) : ℝ) : ℂ) := by
    intro u
    have hsplit : (fun t : ℝ => Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * ((y - u : ℝ) : ℂ) -
          ((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) =
        (fun t : ℝ => ((Real.exp (σ * (y - u)) : ℝ) : ℂ) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 + Complex.I * ((y - u : ℝ) : ℂ) * (t : ℂ))) := by
      ext t; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, integral_const_mul, gaussian_fourier (a := δ ^ 2 / 2) (by positivity) (y - u)]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1; unfold wGauss
    have hsq : Real.sqrt (Real.pi / (δ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / δ := by
      have hdiv : Real.pi / (δ ^ 2 / 2) = 2 * Real.pi / δ ^ 2 := by field_simp [hδ.ne']
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]
    rw [hsq, show -((y - u) ^ 2 / (4 * (δ ^ 2 / 2))) = -(y - u) ^ 2 / (2 * δ ^ 2) by ring]
    have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpi_pos.ne', hδ.ne']
    nlinarith [hpi]
  simp_rw [hinner]
  have hchg : ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (σ * (y - u)) * wGauss δ (y - u) : ℝ) : ℂ) =
      ∫ v in Set.Iio y, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
    have hsub := integral_sub_left_eq_self (μ := volume)
      (Set.indicator (Set.Iio y) fun v : ℝ => ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ)) y
    rw [← hsub]; congr 1; ext u
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
    by_cases hu : 0 < u <;> simp [hu, sub_lt_self_iff]
  rw [hchg, setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iic]
  congr 1; ext v
  rw [Set.indicator]
  have hiff : v ∈ Set.Iic y ↔ (n : ℝ) ≤ Real.exp (X - v) := by
    simp only [Set.mem_Iic, y]; rw [← Real.log_le_iff_le_exp hn_pos]; constructor <;> intro h <;> linarith
  by_cases hv : v ∈ Set.Iic y
  · rw [if_pos hv, if_pos (hiff.mp hv)]
  · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))]

private lemma mellin_gaussian_identity {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {X σ δ : ℝ} (hσ : 1 < σ) (hδ : 0 < δ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ,
          (dirD g ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
            Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
      ∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp (X - v)) := by
  have hσ0 : 0 < σ := by linarith
  have hsum_log := summable_log_mul_nat_rpow_neg hσ
  have hlhs_swap :
      ∫ t : ℝ, (dirD g ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
      ∑' n : ℕ, ∫ t : ℝ,
        (dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n /
          ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    have hpt : ∀ t : ℝ,
        (dirD g ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
          Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
        ∑' n : ℕ,
          (dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n /
            ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
            Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := fun t => by
      unfold dirD dirSum; simp_rw [div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
    simp_rw [hpt]
    refine integral_tsum (fun n => ?_) ?_
    · have hs_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hc_dir : Continuous (fun t : ℝ =>
          dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n) := by
        unfold dirTerm; split_ifs with hn
        · exact continuous_const
        · refine Continuous.mul continuous_const ?_
          have hrew : (fun t : ℝ => (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
              (fun t : ℝ => Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.log (n : ℂ))) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), mul_comm]
          rw [hrew]; fun_prop
      exact (((hc_dir.div (by fun_prop) hs_ne).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · have hle : ∀ n : ℕ,
          ∫⁻ t : ℝ, ‖(dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n /
              ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
              Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)‖ₑ ≤
          ENNReal.ofReal ((if n = 0 then (0 : ℝ) else Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) * Real.exp (σ * X)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(δ ^ 2 / 2) * t ^ 2)) := by
        intro n
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun t => ?_
        have hnn_n : 0 ≤ (if n = 0 then (0 : ℝ) else Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) * Real.exp (σ * X) := by
          split_ifs with hn
          · simp
          · exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le
        rw [← ENNReal.ofReal_mul hnn_n, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, norm_div, norm_dirTerm, Complex.norm_exp, Complex.norm_exp]
        split_ifs with hn
        · simp
        · have hpos := Nat.pos_of_ne_zero hn
          have hs_ge1 : (1 : ℝ) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ :=
            le_trans hσ.le (by simpa using Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I))
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
          have hdiv_le : ‖g n * (Real.log (n : ℝ) : ℂ)‖ * (n : ℝ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I).re) /
              ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-σ) := by
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
            refine (div_le_self (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hs_ge1).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
            exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hlog_nn (hnorm n hpos))
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)).re = σ * X := by simp
          have hre2 : (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2).re = -(δ ^ 2 / 2) * t ^ 2 := by simp [sq]
          rw [hre1, hre2]; gcongr
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ ?_
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
          split_ifs with hn
          · simp
          · exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le) (hsum_log.mul_right _)]
        exact ENNReal.ofReal_lt_top
      · have hfin : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(δ ^ 2 / 2) * t ^ 2)) =
            ∫⁻ t : ℝ, ‖Real.exp (-(δ ^ 2 / 2) * t ^ 2)‖ₑ := by
          congr 1; ext t; rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hfin]
        exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < δ ^ 2 / 2)).hasFiniteIntegral
  rw [hlhs_swap, ← tsum_mul_left]
  have hterm_eq : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, (dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n /
              ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
              Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
        ∫ v : ℝ,
          if n = 0 then 0 else
            if (n : ℝ) ≤ Real.exp (X - v) then
              ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))
            else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [dirTerm]
    · have hpos := Nat.pos_of_ne_zero hn
      simp only [dirTerm, hn, ↓reduceIte]
      have hfactor : ∀ t : ℝ,
          (g n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
            Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
          (g n * (Real.log (n : ℝ) : ℂ)) *
            (((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
              Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := fun t => by ring
      simp_rw [hfactor]
      rw [integral_const_mul, mul_left_comm, mellin_gaussian_single hpos hσ0 hδ, ← integral_const_mul]
      congr 1; ext v; split_ifs <;> ring
  simp_rw [hterm_eq]
  have hmeas_n : ∀ n : ℕ, AEMeasurable (fun v : ℝ => ‖if n = 0 then (0 : ℂ) else
      if (n : ℝ) ≤ Real.exp (X - v) then
        ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))
      else 0‖ₑ) volume := by
    intro n; by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte, enorm_zero]; exact measurable_const.aemeasurable
    · simp only [hn, ↓reduceIte]
      have hmeas : MeasurableSet {v : ℝ | (n : ℝ) ≤ Real.exp (X - v)} :=
        measurableSet_le measurable_const (by fun_prop)
      have hcont : Continuous (fun v : ℝ =>
          ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))) := by
        unfold wGauss; fun_prop
      have heq : (fun v : ℝ => ‖if (n : ℝ) ≤ Real.exp (X - v) then
            ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ)) else 0‖ₑ) =
          Set.indicator {v : ℝ | (n : ℝ) ≤ Real.exp (X - v)}
            (fun v : ℝ => ‖((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))‖ₑ) := by
        ext v; simp only [Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp
      rw [heq]; exact (hcont.enorm.measurable.indicator hmeas).aemeasurable
  rw [← integral_tsum]
  · congr 1; ext v
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp (X - v)⌋₊)]
    · rw [S_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hle : (n : ℝ) ≤ Real.exp (X - v) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hn.2
      simp [hn0, hle]
    · intro n hn
      rw [Finset.mem_Icc] at hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hgt : ¬ (n : ℝ) ≤ Real.exp (X - v) := fun hle =>
          hn ⟨Nat.one_le_iff_ne_zero.mpr hn0, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hle⟩
        simp [hn0, hgt]
  · intro n; by_cases hn : n = 0
    · subst hn; simp; exact aestronglyMeasurable_const
    · simp only [hn, ↓reduceIte]
      have hmeas : MeasurableSet {v : ℝ | (n : ℝ) ≤ Real.exp (X - v)} :=
        measurableSet_le measurable_const (by fun_prop)
      have hcont : Continuous (fun v : ℝ =>
          ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))) := by
        unfold wGauss; fun_prop
      have heq : (fun v : ℝ => if (n : ℝ) ≤ Real.exp (X - v) then
            ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ)) else 0) =
          Set.indicator {v : ℝ | (n : ℝ) ≤ Real.exp (X - v)}
            (fun v : ℝ => ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))) := by
        ext v; simp [Set.indicator]
      rw [heq]; exact hcont.aestronglyMeasurable.indicator hmeas
  · rw [← lintegral_tsum hmeas_n]
    have hdom : ∀ v : ℝ,
        (∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
            if (n : ℝ) ≤ Real.exp (X - v) then
              ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))
            else 0‖ₑ) ≤
          ENNReal.ofReal ((Real.exp X * (|X| + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
            (Real.sqrt (2 * Real.pi) * δ)) := by
      intro v
      have hfin_sum : (∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
            if (n : ℝ) ≤ Real.exp (X - v) then
              ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (g n * (Real.log (n : ℝ) : ℂ))
            else 0‖ₑ) =
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp (X - v)⌋₊,
            ENNReal.ofReal (Real.exp (σ * v) * wGauss δ v * (‖g n‖ * Real.log (n : ℝ))) := by
        rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp (X - v)⌋₊)]
        · refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn0 : n ≠ 0 := by omega
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hle : (n : ℝ) ≤ Real.exp (X - v) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hn.2
          simp only [hn0, hle, ↓reduceIte, ← ofReal_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wGauss_pos hδ v).le),
            Real.norm_of_nonneg (Real.log_nonneg hn1)]
        · intro n hn
          rw [Finset.mem_Icc] at hn
          by_cases hn0 : n = 0
          · simp [hn0]
          · have hgt : ¬ (n : ℝ) ≤ Real.exp (X - v) := fun hle =>
              hn ⟨Nat.one_le_iff_ne_zero.mpr hn0, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hle⟩
            simp [hn0, hgt]
      rw [hfin_sum, ← ENNReal.ofReal_sum_of_nonneg (fun n hn =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (wGauss_pos hδ v).le)
          (mul_nonneg (norm_nonneg _) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1))))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_le : ∑ n ∈ Finset.Icc 1 ⌊Real.exp (X - v)⌋₊,
            Real.exp (σ * v) * wGauss δ v * (‖g n‖ * Real.log (n : ℝ)) ≤
          Real.exp (σ * v) * wGauss δ v * (Real.exp (X - v) * (|X| + |v| + 1)) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (wGauss_pos hδ v).le)
        calc ∑ n ∈ Finset.Icc 1 ⌊Real.exp (X - v)⌋₊, ‖g n‖ * Real.log (n : ℝ)
            ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp (X - v)⌋₊, (|X| + |v| + 1) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [Finset.mem_Icc] at hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
              have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
              have hlog_le : Real.log (n : ℝ) ≤ X - v :=
                (Real.log_le_iff_le_exp hn_pos).mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp hn.2)
              have hXv : X - v ≤ |X| + |v| + 1 := by linarith [le_abs_self X, neg_le_abs v]
              exact (mul_le_of_le_one_left hlog_nn (hnorm n (by omega))).trans (hlog_le.trans hXv)
          _ = (⌊Real.exp (X - v)⌋₊ : ℝ) * (|X| + |v| + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          _ ≤ Real.exp (X - v) * (|X| + |v| + 1) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (by positivity)
      refine hsum_le.trans_eq ?_
      unfold wGauss
      have hexp : Real.exp (σ * v) * Real.exp (-v ^ 2 / (2 * δ ^ 2)) * Real.exp (X - v) =
          Real.exp X * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hd_ne : Real.sqrt (2 * Real.pi) * δ ≠ 0 := by positivity
      calc Real.exp (σ * v) * (Real.exp (-v ^ 2 / (2 * δ ^ 2)) / (Real.sqrt (2 * Real.pi) * δ)) *
            (Real.exp (X - v) * (|X| + |v| + 1))
          = (Real.exp (σ * v) * Real.exp (-v ^ 2 / (2 * δ ^ 2)) * Real.exp (X - v)) *
              (|X| + |v| + 1) / (Real.sqrt (2 * Real.pi) * δ) := by ring
        _ = (Real.exp X * (|X| + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
              (Real.sqrt (2 * Real.pi) * δ) := by rw [hexp]; ring
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono hdom) ?_)
    have hint_dom : Integrable (fun v : ℝ =>
        (Real.exp X * (|X| + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
          (Real.sqrt (2 * Real.pi) * δ)) := by
      have h1 : Integrable (fun v : ℝ =>
          (Real.exp X * (|X| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) +
          Real.exp X * (|v| * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v))) :=
        ((integrable_gaussian_real (by positivity) (σ - 1)).const_mul _).add
          ((integrable_abs_mul_gaussian (by positivity) (σ - 1)).const_mul _)
      exact (h1.div_const (Real.sqrt (2 * Real.pi) * δ)).congr (Filter.Eventually.of_forall fun v => by ring)
    have heq_fin : ∫⁻ v : ℝ,
          ENNReal.ofReal ((Real.exp X * (|X| + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
            (Real.sqrt (2 * Real.pi) * δ)) =
        ∫⁻ v : ℝ, ‖(Real.exp X * (|X| + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
            (Real.sqrt (2 * Real.pi) * δ)‖ₑ := by
      congr 1; ext v; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [heq_fin]
    exact hint_dom.hasFiniteIntegral

private lemma norm_S_sum_le {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {y : ℝ} (hy : 0 < y) :
    ‖S_sum g y‖ ≤ y * max (Real.log y) 0 := by
  unfold S_sum
  calc ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n * (Real.log (n : ℝ) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖g n * (Real.log (n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, max (Real.log y) 0 := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        have hle : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp hn.2
        exact (mul_le_of_le_one_left hlog_nn (hnorm n (by omega))).trans
          ((Real.log_le_log hn_pos hle).trans (le_max_left _ _))
    _ = (⌊y⌋₊ : ℝ) * max (Real.log y) 0 := by simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ y * max (Real.log y) 0 := mul_le_mul_of_nonneg_right (Nat.floor_le hy.le) (le_max_right _ _)

private lemma norm_S_sum_sub_le {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ‖S_sum g y - S_sum g x‖ ≤ (|y - x| + 1) * Real.log (max x y) := by
  have hcase : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      ‖S_sum g b - S_sum g a‖ ≤ (b - a + 1) * Real.log b := by
    intro a b ha hab
    have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
    have ha1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha)
    have hsub : Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊ = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdiff : S_sum g b - S_sum g a =
        ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n * (Real.log (n : ℝ) : ℂ) := by
      unfold S_sum; rw [← hsub, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hfl)]
    rw [hdiff]
    calc ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n * (Real.log (n : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ‖g n * (Real.log (n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Real.log b := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ioc] at hn
          have hn1 : 1 ≤ n := by omega
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
          exact (mul_le_of_le_one_left hlog_nn (hnorm n (by omega))).trans
            (Real.log_le_log (by positivity) ((Nat.le_floor_iff (by linarith)).mp hn.2))
      _ = ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * Real.log b := by simp [Finset.sum_const, Nat.card_Ioc]
      _ ≤ (b - a + 1) * Real.log b := by
          gcongr
          · exact Real.log_nonneg (by linarith)
          · rw [Nat.cast_sub hfl]; linarith [Nat.floor_le (by linarith : 0 ≤ b), Nat.lt_floor_add_one a]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy]; exact hcase x y hx hxy
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, max_eq_left hyx]; exact hcase y x hy hyx

private lemma integrable_Ctail :
    Integrable (fun u : ℝ => u ^ 2 * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
      (1 + |u|) * Real.exp |u|) := by
  have hdom : Integrable (fun u : ℝ =>
      Real.exp (-(1 / 4 : ℝ) * u ^ 2 + 2 * u) + Real.exp (-(1 / 4 : ℝ) * u ^ 2 + (-2) * u)) :=
    (integrable_gaussian_real (by norm_num) 2).add (integrable_gaussian_real (by norm_num) (-2))
  refine (hdom.const_mul (4 / Real.sqrt (2 * Real.pi))).mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : u ^ 2 * (1 + |u|) * Real.exp (-u ^ 2 / 4) ≤ 4 * Real.exp |u| := by
    have hu2 : u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) := by linarith [Real.add_one_le_exp (u ^ 2 / 4)]
    have hsq : u ^ 2 * Real.exp (-u ^ 2 / 4) ≤ 4 := by
      rw [show -u ^ 2 / 4 = -(u ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hlin : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
    calc u ^ 2 * (1 + |u|) * Real.exp (-u ^ 2 / 4)
        = (u ^ 2 * Real.exp (-u ^ 2 / 4)) * (1 + |u|) := by ring
      _ ≤ 4 * Real.exp |u| := mul_le_mul hsq hlin (by positivity) (by norm_num)
  have hexp2 : Real.exp (2 * |u|) ≤ Real.exp (2 * u) + Real.exp (-2 * u) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-2 * u)]
    · rw [abs_of_nonpos hu, show 2 * -u = -2 * u by ring]; linarith [Real.exp_pos (2 * u)]
  have hrew : Real.exp (-u ^ 2 / 2) = Real.exp (-u ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrew2 : Real.exp (2 * |u|) = Real.exp |u| * Real.exp |u| := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep : u ^ 2 * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 + |u|) * Real.exp |u| =
      (u ^ 2 * (1 + |u|) * Real.exp (-u ^ 2 / 4)) * Real.exp |u| *
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) / Real.sqrt (2 * Real.pi) := by rw [hrew]; ring
  rw [hstep]
  calc (u ^ 2 * (1 + |u|) * Real.exp (-u ^ 2 / 4)) * Real.exp |u| *
          Real.exp (-(1 / 4 : ℝ) * u ^ 2) / Real.sqrt (2 * Real.pi)
      ≤ (4 * Real.exp |u|) * Real.exp |u| *
          Real.exp (-(1 / 4 : ℝ) * u ^ 2) / Real.sqrt (2 * Real.pi) := by gcongr
    _ = (4 / Real.sqrt (2 * Real.pi)) * (Real.exp (2 * |u|) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by
          rw [hrew2]; ring
    _ ≤ (4 / Real.sqrt (2 * Real.pi)) *
          ((Real.exp (2 * u) + Real.exp (-2 * u)) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by gcongr
    _ = (4 / Real.sqrt (2 * Real.pi)) *
          (Real.exp (-(1 / 4 : ℝ) * u ^ 2 + 2 * u) + Real.exp (-(1 / 4 : ℝ) * u ^ 2 + (-2) * u)) := by
          rw [add_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; congr 1 <;> congr 1 <;> ring

private lemma smoothing_pointwise_err {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {X δ : ℝ} (hX : 2 ≤ X) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (v : ℝ) :
    let σ := 1 + 1 / X
    ‖((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) *
      (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))‖ ≤
    Real.exp (σ * v) * wGauss δ v * ((8 * Real.sqrt δ * Real.exp X + 4) * X) +
    (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ) := by
  dsimp only
  set σ : ℝ := 1 + 1 / X
  have hσ1 : 1 < σ := by simp only [σ]; linarith [one_div_pos.mpr (show 0 < X by linarith)]
  have hσ32 : σ ≤ 3 / 2 := by
    have : 1 / X ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hX
    linarith
  have hη : Real.sqrt δ ≤ 1 / 2 := by
    have := Real.sqrt_le_sqrt hδ4
    rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wGauss_pos hδ v).le)]
  by_cases hv : |v| ≤ Real.sqrt δ
  · have hXv_ge : 1 ≤ Real.exp (X - v) := Real.one_le_exp (by linarith [le_abs_self v, hη])
    have hX_ge : 1 ≤ Real.exp X := Real.one_le_exp (by linarith)
    have hdiff := norm_S_sum_sub_le hnorm hX_ge hXv_ge
    have hlog_max : Real.log (max (Real.exp X) (Real.exp (X - v))) ≤ 2 * X := by
      have hle_exp : max (Real.exp X) (Real.exp (X - v)) ≤ Real.exp (2 * X) :=
        max_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith [neg_le_abs v, hη]))
      exact (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos X) (le_max_left _ _)) hle_exp).trans_eq (Real.log_exp _)
    have hexp_diff : |Real.exp (X - v) - Real.exp X| ≤ 2 * Real.sqrt δ * Real.exp X := by
      have h1 : Real.exp (X - v) - Real.exp X = Real.exp X * (Real.exp (-v) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, ← sub_eq_add_neg]
      rw [h1, abs_mul, abs_of_pos (Real.exp_pos X)]
      have habs : |Real.exp (-v) - 1| ≤ 2 * Real.sqrt δ := by
        rw [abs_le]; constructor
        · linarith [Real.add_one_le_exp (-v), le_abs_self v, Real.sqrt_nonneg δ]
        · have hle2 : Real.exp (-v) ≤ Real.exp (Real.sqrt δ) := Real.exp_le_exp.mpr (by linarith [neg_le_abs v])
          have hbound : Real.exp (Real.sqrt δ) ≤ 1 + 2 * Real.sqrt δ := by
            have h2 := Real.exp_bound (x := Real.sqrt δ) (n := 1)
              (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith) (by norm_num)
            simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
              Nat.factorial_one, abs_le] at h2
            have hnn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
            have h_rhs : |Real.sqrt δ| * ((1 + 1 : ℕ) / (1 * 1 : ℕ)) ≤ 2 * Real.sqrt δ := by
              rw [abs_of_nonneg hnn]; norm_num; linarith
            linarith [h2.2]
          linarith
      nlinarith [Real.exp_pos X]
    have hS_bd : ‖S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X)‖ ≤
        (8 * Real.sqrt δ * Real.exp X + 4) * X := by
      calc ‖S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X)‖
          ≤ (|Real.exp (X - v) - Real.exp X| + 1) * Real.log (max (Real.exp X) (Real.exp (X - v))) := hdiff
        _ ≤ (2 * Real.sqrt δ * Real.exp X + 1) * (2 * X) := by
            gcongr; exact Real.log_nonneg (le_trans hX_ge (le_max_left _ _))
        _ ≤ (8 * Real.sqrt δ * Real.exp X + 4) * X := by
            have hnn : 0 ≤ Real.sqrt δ * Real.exp X := mul_nonneg (Real.sqrt_nonneg δ) (Real.exp_pos X).le
            nlinarith
    have htail_nn : 0 ≤ (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ) := by
      have := (wGauss_pos hδ v).le; positivity
    linarith [mul_le_mul_of_nonneg_left hS_bd (mul_nonneg (Real.exp_pos (σ * v)).le (wGauss_pos hδ v).le)]
  · push Not at hv
    have h1_le : 1 ≤ v ^ 2 / δ := by
      rw [one_le_div hδ, ← sq_abs]
      have := Real.sq_sqrt hδ.le
      nlinarith [Real.sqrt_nonneg δ]
    have hS_tri : ‖S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X)‖ ≤
        Real.exp (X - v) * (X + |v|) + Real.exp X * X := by
      have h1 := norm_S_sum_le hnorm (Real.exp_pos (X - v))
      have h2 := norm_S_sum_le hnorm (Real.exp_pos X)
      rw [Real.log_exp] at h1 h2
      have hmax1 : max (X - v) 0 ≤ X + |v| := max_le (by linarith [neg_le_abs v]) (by linarith [abs_nonneg v])
      have hmax2 : max X 0 = X := max_eq_left (by linarith)
      rw [hmax2] at h2
      have h1' : ‖S_sum g (Real.exp (X - v))‖ ≤ Real.exp (X - v) * (X + |v|) :=
        h1.trans (mul_le_mul_of_nonneg_left hmax1 (Real.exp_pos _).le)
      exact (norm_sub_le _ _).trans (add_le_add h1' h2)
    have hexp_σ : Real.exp (σ * v) * (Real.exp (X - v) * (X + |v|) + Real.exp X * X) ≤
        2 * Real.exp X * X * (1 + |v| / δ) * Real.exp (|v| / δ) := by
      have h1 : Real.exp (σ * v) * Real.exp (X - v) = Real.exp X * Real.exp ((σ - 1) * v) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he1 : Real.exp ((σ - 1) * v) ≤ Real.exp (|v| / δ) := by
        refine Real.exp_le_exp.mpr ?_
        have hle : (σ - 1) * v ≤ (1 / 2) * |v| :=
          (mul_le_mul_of_nonneg_left (le_abs_self v) (by linarith)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg v))
        have hle2 : (1 / 2) * |v| ≤ |v| / δ := by rw [le_div_iff₀ hδ]; nlinarith [abs_nonneg v]
        linarith
      have he2 : Real.exp (σ * v) ≤ Real.exp (|v| / δ) := by
        refine Real.exp_le_exp.mpr ?_
        have hle : σ * v ≤ (3 / 2) * |v| :=
          (mul_le_mul_of_nonneg_left (le_abs_self v) (by linarith)).trans
            (mul_le_mul_of_nonneg_right hσ32 (abs_nonneg v))
        have hle2 : (3 / 2) * |v| ≤ |v| / δ := by rw [le_div_iff₀ hδ]; nlinarith [abs_nonneg v]
        linarith
      have hXv : X + |v| ≤ X * (1 + |v| / δ) := by
        have : |v| ≤ X * (|v| / δ) := by rw [← mul_div_assoc, le_div_iff₀ hδ]; nlinarith [abs_nonneg v]
        linarith
      have h1_le_1 : (1 : ℝ) ≤ 1 + |v| / δ := by linarith [div_nonneg (abs_nonneg v) hδ.le]
      have hpart1 : Real.exp X * Real.exp ((σ - 1) * v) * (X + |v|) ≤
          Real.exp X * Real.exp (|v| / δ) * (X * (1 + |v| / δ)) := by
        gcongr
      have hpart2 : Real.exp X * X * Real.exp (σ * v) ≤
          Real.exp X * X * Real.exp (|v| / δ) * (1 + |v| / δ) :=
        (mul_le_mul_of_nonneg_left he2 (by positivity)).trans (le_mul_of_one_le_right (by positivity) h1_le_1)
      calc Real.exp (σ * v) * (Real.exp (X - v) * (X + |v|) + Real.exp X * X)
          = Real.exp X * Real.exp ((σ - 1) * v) * (X + |v|) + Real.exp X * X * Real.exp (σ * v) := by
            rw [mul_add, ← mul_assoc, h1]; ring
        _ ≤ Real.exp X * Real.exp (|v| / δ) * (X * (1 + |v| / δ)) +
            Real.exp X * X * Real.exp (|v| / δ) * (1 + |v| / δ) := add_le_add hpart1 hpart2
        _ = 2 * Real.exp X * X * (1 + |v| / δ) * Real.exp (|v| / δ) := by ring
    have hmain_nn : 0 ≤ Real.exp (σ * v) * wGauss δ v * ((8 * Real.sqrt δ * Real.exp X + 4) * X) := by
      have := (wGauss_pos hδ v).le; positivity
    have hbd : Real.exp (σ * v) * wGauss δ v * ‖S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X)‖ ≤
        (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ) := by
      calc Real.exp (σ * v) * wGauss δ v * ‖S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X)‖
          ≤ wGauss δ v * (Real.exp (σ * v) * (Real.exp (X - v) * (X + |v|) + Real.exp X * X)) := by
            rw [mul_comm (Real.exp (σ * v)), mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_tri (Real.exp_pos _).le) (wGauss_pos hδ v).le
        _ ≤ wGauss δ v * (2 * Real.exp X * X * (1 + |v| / δ) * Real.exp (|v| / δ)) :=
            mul_le_mul_of_nonneg_left hexp_σ (wGauss_pos hδ v).le
        _ = 1 * ((2 * Real.exp X * X) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ)) := by ring
        _ ≤ (v ^ 2 / δ) * ((2 * Real.exp X * X) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ)) :=
            mul_le_mul_of_nonneg_right h1_le (by have := (wGauss_pos hδ v).le; positivity)
        _ = (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ) := by ring
    linarith

private lemma smoothing_error_bound {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {X δ : ℝ}, 2 ≤ X → 0 < δ → δ ≤ 1 / 4 →
        let σ := 1 + 1 / X
        ‖S_sum g (Real.exp X)‖ / (Real.exp X * X) ≤
          (Real.exp 1 / (2 * Real.pi)) * (σ - 1) *
            (∫ t : ℝ, ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
              Real.exp (-(δ ^ 2 / 2) * t ^ 2)) +
          C1 * Real.sqrt δ + C2 / Real.exp X := by
  set Ctail : ℝ := ∫ u : ℝ, u ^ 2 * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
    (1 + |u|) * Real.exp |u|
  have hCtail_nn : 0 ≤ Ctail := integral_nonneg fun u => by positivity
  refine ⟨16 + 2 * Ctail, 8, by positivity, by norm_num, ?_⟩
  intro X δ hX hδ hδ4
  dsimp only
  set σ : ℝ := 1 + 1 / X
  have hσ1 : 1 < σ := by simp only [σ]; linarith [one_div_pos.mpr (show 0 < X by linarith)]
  have hσ32 : σ ≤ 3 / 2 := by linarith [one_div_le_one_div_of_le zero_lt_two hX]
  have hσ_sub : σ - 1 = 1 / X := by simp [σ]
  have hmgf := gaussian_density_integral hδ σ
  have hmgf_ge1 : 1 ≤ Real.exp (σ ^ 2 * δ ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hmgf_le2 : Real.exp (σ ^ 2 * δ ^ 2 / 2) ≤ 2 := by
    have hσ2 : σ ^ 2 ≤ 9 / 4 := by nlinarith
    have hδ2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
    have harg : σ ^ 2 * δ ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr harg).trans he12
  have hmeas_S : Measurable (fun v : ℝ => S_sum g (Real.exp (X - v))) := by
    have hfl : Measurable (fun v : ℝ => ⌊Real.exp (X - v)⌋₊) := Nat.measurable_floor.comp (by fun_prop)
    have hfun : (fun v : ℝ => S_sum g (Real.exp (X - v))) =
        (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, g n * (Real.log (n : ℝ) : ℂ)) ∘
          (fun v : ℝ => ⌊Real.exp (X - v)⌋₊) := rfl
    rw [hfun]; exact measurable_from_top.comp hfl
  have hc_w : Continuous (fun v : ℝ => ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ)) := by
    unfold wGauss; fun_prop
  have hr_w : Integrable (fun v : ℝ => Real.exp (σ * v) * wGauss δ v) := by
    have h1 := (integrable_gaussian_real (a := 1 / (2 * δ ^ 2)) (by positivity) σ).div_const
      (Real.sqrt (2 * Real.pi) * δ)
    refine h1.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; unfold wGauss
    rw [mul_div_assoc', ← Real.exp_add]; congr 1; congr 1; ring
  have hint_S1 : Integrable (fun v : ℝ => ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp (X - v))) := by
    have hdom : Integrable (fun v : ℝ =>
        (Real.exp X * (X + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
          (Real.sqrt (2 * Real.pi) * δ)) := by
      have h1 : Integrable (fun v : ℝ =>
          (Real.exp X * (X + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) +
          Real.exp X * (|v| * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v))) :=
        ((integrable_gaussian_real (by positivity) (σ - 1)).const_mul _).add
          ((integrable_abs_mul_gaussian (by positivity) (σ - 1)).const_mul _)
      exact (h1.div_const (Real.sqrt (2 * Real.pi) * δ)).congr (Filter.Eventually.of_forall fun v => by ring)
    refine hdom.mono' (hc_w.measurable.mul hmeas_S).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wGauss_pos hδ v).le)]
    have h1 := norm_S_sum_le hnorm (Real.exp_pos (X - v))
    rw [Real.log_exp] at h1
    have hmax : max (X - v) 0 ≤ X + |v| + 1 := max_le (by linarith [neg_le_abs v]) (by linarith [abs_nonneg v])
    have hle : Real.exp (σ * v) * wGauss δ v * ‖S_sum g (Real.exp (X - v))‖ ≤
        Real.exp (σ * v) * wGauss δ v * (Real.exp (X - v) * (X + |v| + 1)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le))
        (mul_nonneg (Real.exp_pos _).le (wGauss_pos hδ v).le)
    refine hle.trans_eq ?_
    unfold wGauss
    have hexp : Real.exp (σ * v) * Real.exp (-v ^ 2 / (2 * δ ^ 2)) * Real.exp (X - v) =
        Real.exp X * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (σ * v) * (Real.exp (-v ^ 2 / (2 * δ ^ 2)) / (Real.sqrt (2 * Real.pi) * δ)) *
          (Real.exp (X - v) * (X + |v| + 1))
        = (Real.exp (σ * v) * Real.exp (-v ^ 2 / (2 * δ ^ 2)) * Real.exp (X - v)) *
            (X + |v| + 1) / (Real.sqrt (2 * Real.pi) * δ) := by ring
      _ = (Real.exp X * (X + |v| + 1)) * Real.exp (-(1 / (2 * δ ^ 2)) * v ^ 2 + (σ - 1) * v) /
            (Real.sqrt (2 * Real.pi) * δ) := by rw [hexp]; ring
  have hint_S2 : Integrable (fun v : ℝ => ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp X)) :=
    hr_w.ofReal.mul_const _
  have hS_split :
      Real.exp (σ ^ 2 * δ ^ 2 / 2) * ‖S_sum g (Real.exp X)‖ ≤
        ‖∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp (X - v))‖ +
        ‖∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))‖ := by
    have hconst : ((Real.exp (σ ^ 2 * δ ^ 2 / 2) : ℝ) : ℂ) * S_sum g (Real.exp X) =
        ∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp X) := by
      have hre_int : ∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) =
          ((∫ v : ℝ, Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
      rw [integral_mul_const, hre_int]
      congr 1; exact congrArg Complex.ofReal hmgf.symm
    have hint_diff : Integrable (fun v : ℝ =>
        ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))) :=
      (hint_S1.sub hint_S2).congr (Filter.Eventually.of_forall fun v => by dsimp only [Pi.sub_apply]; ring)
    have heq : ((Real.exp (σ ^ 2 * δ ^ 2 / 2) : ℝ) : ℂ) * S_sum g (Real.exp X) =
        (∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp (X - v))) -
        (∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))) := by
      rw [hconst, ← integral_sub hint_S1 hint_diff]
      congr 1; ext v; ring
    calc Real.exp (σ ^ 2 * δ ^ 2 / 2) * ‖S_sum g (Real.exp X)‖
        = ‖((Real.exp (σ ^ 2 * δ ^ 2 / 2) : ℝ) : ℂ) * S_sum g (Real.exp X)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ _ := by rw [heq]; exact norm_sub_le _ _
  -- Main term bound via mellin_gaussian_identity
  have hmain : ‖∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) * S_sum g (Real.exp (X - v))‖ ≤
      (Real.exp 1 * Real.exp X / (2 * Real.pi)) *
        ∫ t : ℝ, ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2) := by
    rw [← mellin_gaussian_identity hnorm hσ1 hδ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsum_D := summable_dirD_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
    have hσX : Real.exp (σ * X) = Real.exp 1 * Real.exp X := by
      rw [← Real.exp_add]; congr 1; simp only [σ]; field_simp [(by linarith : X ≠ 0)]; ring
    have hint_rhs : Integrable (fun t : ℝ =>
        (Real.exp 1 * Real.exp X) * (‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2))) := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul
        ((Real.exp 1 * Real.exp X) * ∑' n, ‖dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) (σ : ℂ) n‖)).mono'
        (((dirSum_continuous_t hsum_D).norm.mul (by fun_prop)).const_mul _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hM : ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∑' n, ‖dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) (σ : ℂ) n‖ :=
        norm_dirSum_le_tsum hsum_D t
      calc Real.exp 1 * Real.exp X * (‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2))
          ≤ Real.exp 1 * Real.exp X * ((∑' n, ‖dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) (σ : ℂ) n‖) *
            Real.exp (-(δ ^ 2 / 2) * t ^ 2)) := by gcongr
        _ = _ := by ring
    have hpt_D : ∀ t : ℝ,
        ‖(dirD g ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
            Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)‖ ≤
        (Real.exp 1 * Real.exp X) * (‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) := by
      intro t
      rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)).re = σ * X := by simp
      have hre2 : (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2).re = -(δ ^ 2 / 2) * t ^ 2 := by simp [sq]
      rw [hre1, hre2, hσX]
      have hs1 : (1 : ℝ) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ :=
        le_trans hσ1.le (by simpa using Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I))
      have hdiv := div_le_self (norm_nonneg (dirD g ((σ : ℂ) + (t : ℂ) * Complex.I))) hs1
      calc _ ≤ ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (Real.exp 1 * Real.exp X) *
            Real.exp (-(δ ^ 2 / 2) * t ^ 2) := by gcongr
        _ = _ := by ring
    have hs_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hint_lhs : Integrable (fun t : ℝ =>
        ‖(dirD g ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (X : ℂ)) *
            Complex.exp (-((δ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)‖) :=
      hint_rhs.mono' ((((dirSum_continuous_t hsum_D).div (by fun_prop) hs_ne).mul (by fun_prop)).mul (by fun_prop)).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_D t)
    have hle := (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs hint_rhs hpt_D)
    rw [integral_const_mul] at hle
    calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) * _ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  -- Error term bound via smoothing_pointwise_err
  have herr : ‖∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) *
        (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))‖ ≤
      (16 + 2 * Ctail) * Real.sqrt δ * (Real.exp X * X) + 8 * X := by
    have hint_B_eq : ∀ v : ℝ,
        (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ) =
          ((v / δ) ^ 2 * (Real.exp (-(v / δ) ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
            (1 + |v / δ|) * Real.exp |v / δ|) := by
      intro v; unfold wGauss; rw [abs_div, abs_of_pos hδ]
      rw [show -v ^ 2 / (2 * δ ^ 2) = -(v / δ) ^ 2 / 2 by ring]; field_simp [hδ.ne']
    have hint_A := hr_w.mul_const ((8 * Real.sqrt δ * Real.exp X + 4) * X)
    have hint_B : Integrable (fun v : ℝ =>
        (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ)) := by
      refine ((integrable_Ctail.comp_div hδ.ne').const_mul (2 * Real.exp X * X)).congr
        (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [← hint_B_eq v]; ring
    have hval_B : ∫ v : ℝ, (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ) =
        2 * Real.exp X * X * (δ * Ctail) := by
      have hrew : (fun v : ℝ => (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ)) =
          (fun v : ℝ => (2 * Real.exp X * X) *
            ((v / δ) ^ 2 * (Real.exp (-(v / δ) ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
              (1 + |v / δ|) * Real.exp |v / δ|)) := by ext v; rw [← hint_B_eq v]; ring
      rw [hrew, integral_const_mul, Measure.integral_comp_div
        (fun u : ℝ => u ^ 2 * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 + |u|) * Real.exp |u|) δ,
        abs_of_pos hδ, smul_eq_mul]
    have hint_lhs : Integrable (fun v : ℝ => ‖((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) *
          (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))‖) :=
      (hint_A.add hint_B).mono' ((hc_w.measurable.mul (hmeas_S.sub measurable_const)).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact smoothing_pointwise_err hnorm hX hδ hδ4 v)
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      have hsq := Real.mul_self_sqrt hδ.le
      have hle1 : Real.sqrt δ ≤ 1 := by
        calc Real.sqrt δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      nlinarith [Real.sqrt_nonneg δ]
    calc ‖∫ v : ℝ, ((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) *
            (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))‖
        ≤ ∫ v : ℝ, ‖((Real.exp (σ * v) * wGauss δ v : ℝ) : ℂ) *
            (S_sum g (Real.exp (X - v)) - S_sum g (Real.exp X))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, (Real.exp (σ * v) * wGauss δ v * ((8 * Real.sqrt δ * Real.exp X + 4) * X) +
            (2 * Real.exp X * X) * (v ^ 2 / δ) * wGauss δ v * (1 + |v| / δ) * Real.exp (|v| / δ)) :=
          integral_mono hint_lhs (hint_A.add hint_B) (smoothing_pointwise_err hnorm hX hδ hδ4)
      _ = Real.exp (σ ^ 2 * δ ^ 2 / 2) * ((8 * Real.sqrt δ * Real.exp X + 4) * X) +
            2 * Real.exp X * X * (δ * Ctail) := by
          rw [integral_add hint_A hint_B, integral_mul_const, hval_B]
          exact congrArg (fun z => z * ((8 * Real.sqrt δ * Real.exp X + 4) * X) + 2 * Real.exp X * X * (δ * Ctail)) hmgf
      _ ≤ 2 * ((8 * Real.sqrt δ * Real.exp X + 4) * X) + 2 * Real.exp X * X * (Real.sqrt δ * Ctail) := by
          have hnn1 : 0 ≤ (8 * Real.sqrt δ * Real.exp X + 4) * X := by positivity
          gcongr
      _ = (16 + 2 * Ctail) * Real.sqrt δ * (Real.exp X * X) + 8 * X := by ring
  have hS_le : ‖S_sum g (Real.exp X)‖ ≤
      (Real.exp 1 * Real.exp X / (2 * Real.pi)) *
        (∫ t : ℝ, ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) +
      (16 + 2 * Ctail) * Real.sqrt δ * (Real.exp X * X) + 8 * X := by
    linarith [le_mul_of_one_le_left (norm_nonneg (S_sum g (Real.exp X))) hmgf_ge1]
  have hden : 0 < Real.exp X * X := by positivity
  rw [div_le_iff₀ hden]
  have hX0 : X ≠ 0 := by linarith
  have he0 : Real.exp X ≠ 0 := (Real.exp_pos X).ne'
  have hcoeff1 : Real.exp 1 * Real.exp X / (2 * Real.pi) =
      (Real.exp 1 / (2 * Real.pi)) * (σ - 1) * (Real.exp X * X) := by
    rw [hσ_sub]; field_simp [he0, hX0]
  have hcoeff2 : 8 * X = (8 / Real.exp X) * (Real.exp X * X) := by
    field_simp [he0]
  calc ‖S_sum g (Real.exp X)‖ ≤ _ := hS_le
    _ = ((Real.exp 1 / (2 * Real.pi)) * (σ - 1) *
          (∫ t : ℝ, ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) +
        (16 + 2 * Ctail) * Real.sqrt δ + 8 / Real.exp X) * (Real.exp X * X) := by
        rw [hcoeff1, hcoeff2]; ring

/- ### Section 6: Compactness, L2 Bounds, and Halasz's Theorem -/

private lemma euler_product_factor_le {g : ℕ → ℂ} (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖(1 - g p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
      ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ *
        Real.exp (-(2 / 3 : ℝ) * ((1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set r : ℝ := (p : ℝ) ^ (-σ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_le : r ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  set u : ℝ := (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re
  have hu_norm : ‖g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    have hre : (-(Complex.I * (t : ℂ))).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]; exact hnorm p hp.pos
  have hu_le : u ≤ 1 := (Complex.re_le_norm _).trans hu_norm
  have hu_ge : -1 ≤ u := (abs_le.mp ((Complex.abs_re_le_norm _).trans hu_norm)).1
  have hfp_re : (g p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).re = r * u := by
    have hfp : g p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (r : ℂ) * (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
      simp only [r]
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
        ← Complex.ofReal_log hp_pos.le, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp,
        mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hzp_val : ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ = (1 - r)⁻¹ := by
    have hzp : (p : ℂ) ^ (-(σ : ℂ)) = (r : ℂ) := by
      simp only [r]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp_pos.le]
    rw [hzp, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h1ru_pos : 0 < 1 - r * u := by nlinarith
  have h1ru_le : 1 - r * u ≤ 3 / 2 := by nlinarith
  have hnorm_ge : 1 - r * u ≤ ‖1 - g p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ := by
    have := Complex.re_le_norm (1 - g p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)))
    rwa [Complex.sub_re, Complex.one_re, hfp_re] at this
  rw [norm_inv, hzp_val]
  have hrat : (1 - r) / (1 - r * u) ≤ Real.exp (-(2 / 3 : ℝ) * (r * (1 - u))) := by
    have hstep : (1 - r) / (1 - r * u) = 1 - r * (1 - u) / (1 - r * u) := by field_simp [h1ru_pos.ne']; ring
    rw [hstep]
    have hnn_ru : 0 ≤ r * (1 - u) := mul_nonneg hr_pos.le (by linarith)
    have hge : (2 / 3 : ℝ) * (r * (1 - u)) ≤ r * (1 - u) / (1 - r * u) := by
      rw [le_div_iff₀ h1ru_pos]; nlinarith
    linarith [Real.add_one_le_exp (-(2 / 3 : ℝ) * (r * (1 - u)))]
  have hr_div : r * (1 - u) = (1 - u) / (p : ℝ) ^ σ := by
    simp only [r, Real.rpow_neg hp_pos.le, div_eq_mul_inv, mul_comm]
  rw [← hr_div]
  have h1r_pos : 0 < 1 - r := by linarith
  calc ‖1 - g p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖⁻¹ ≤ (1 - r * u)⁻¹ := inv_anti₀ h1ru_pos hnorm_ge
    _ = (1 - r)⁻¹ * ((1 - r) / (1 - r * u)) := by field_simp [h1r_pos.ne', h1ru_pos.ne']
    _ ≤ (1 - r)⁻¹ * Real.exp (-(2 / 3 : ℝ) * (r * (1 - u))) :=
        mul_le_mul_of_nonneg_left hrat (inv_nonneg.mpr h1r_pos.le)

private noncomputable def dirHom {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s) (s : ℂ) : ℕ →*₀ ℂ where
  toFun := dirTerm g s
  map_zero' := by simp [dirTerm]
  map_one' := by simp [dirTerm, hg1]
  map_mul' := fun m n => by
    by_cases hm : m = 0; · subst hm; simp [dirTerm]
    by_cases hn : n = 0; · subst hn; simp [dirTerm]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [dirTerm, hm, hn, hmn0, ↓reduceIte, hmul m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
    rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; ring

private lemma euler_product_norm_le {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (P : ℕ) :
    ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖zetaSum (σ : ℂ)‖ *
        Real.exp (-(2 / 3 : ℝ) * ∑ p ∈ P.primesBelow,
          (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s, hσ]
  have he_g := (EulerProduct.eulerProduct_completely_multiplicative (f := dirHom hg1 hmul s)
    (summable_dirTerm_of_le (C := 1) hnorm hs_re)).norm
  have he_z := (EulerProduct.eulerProduct_completely_multiplicative
    (f := dirHom (g := fun _ => 1) rfl (fun _ _ _ _ => (mul_one 1).symm) (σ : ℂ))
    (summable_dirTerm_of_le (C := 1) (fun _ _ => by simp) (by simp [hσ]))).norm
  have hprod_le : ∀ᶠ Q : ℕ in atTop,
      ‖∏ p ∈ Q.primesBelow, (1 - dirHom hg1 hmul s p)⁻¹‖ ≤
        ‖∏ p ∈ Q.primesBelow, (1 - dirHom (g := fun _ => 1) rfl (fun _ _ _ _ => (mul_one 1).symm) (σ : ℂ) p)⁻¹‖ *
          Real.exp (-(2 / 3 : ℝ) * ∑ p ∈ P.primesBelow,
            (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ) := by
    filter_upwards [eventually_ge_atTop P] with Q hQP
    rw [norm_prod, norm_prod]
    calc ∏ p ∈ Q.primesBelow, ‖(1 - dirHom hg1 hmul s p)⁻¹‖
        ≤ ∏ p ∈ Q.primesBelow, (‖(1 - dirHom (g := fun _ => 1) rfl (fun _ _ _ _ => (mul_one 1).symm) (σ : ℂ) p)⁻¹‖ *
            Real.exp (-(2 / 3 : ℝ) * ((1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ))) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
          have hpr := Nat.prime_of_mem_primesBelow hp
          simpa [dirHom, dirTerm, hpr.ne_zero, s] using euler_product_factor_le hnorm hσ t hpr
      _ = (∏ p ∈ Q.primesBelow, ‖(1 - dirHom (g := fun _ => 1) rfl (fun _ _ _ _ => (mul_one 1).symm) (σ : ℂ) p)⁻¹‖) *
            Real.exp (-(2 / 3 : ℝ) * ∑ p ∈ Q.primesBelow,
              (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      _ ≤ (∏ p ∈ Q.primesBelow, ‖(1 - dirHom (g := fun _ => 1) rfl (fun _ _ _ _ => (mul_one 1).symm) (σ : ℂ) p)⁻¹‖) *
            Real.exp (-(2 / 3 : ℝ) * ∑ p ∈ P.primesBelow,
              (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by norm_num)))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesBelow_mono hQP) fun p hp _ => ?_
          have hpr := Nat.prime_of_mem_primesBelow hp
          have hnorm_p : ‖g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
            rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hpr.pos)]
            have hre : (-(Complex.I * (t : ℂ))).re = 0 := by simp
            rw [hre, Real.rpow_zero, mul_one]; exact hnorm p hpr.pos
          exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm_p]) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  exact le_of_tendsto_of_tendsto he_g (he_z.mul_const _) hprod_le

private lemma open_gt_at_point {F : ℝ × ℝ → ℝ} (hcont : Continuous F) {K t₀ : ℝ}
    (hF1 : K < F (1, t₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Set.Ioo 1 (1 + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), K ≤ F (σ, t) := by
  have hopen : IsOpen {q : ℝ × ℝ | K < F q} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (1, t₀) hF1
  refine ⟨δ, hδ_pos, fun σ hσ t ht => le_of_lt (hball ?_)⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2],
    by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩

private lemma uniform_small_on_Icc {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hdiv : ∀ t : ℝ, ¬ Summable (fun p : ℕ =>
      if p.Prime then (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) else 0))
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ σ₀ : ℝ, 1 < σ₀ ∧ ∀ σ ∈ Set.Ioo 1 σ₀, ∀ t ∈ Set.Icc (-T) T,
      (σ - 1) * ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η := by
  set K : ℝ := (3 / 2) * max (Real.log (2 / η)) 0 + 1
  have hexpK : 2 * Real.exp (-(2 / 3 : ℝ) * K) ≤ η := by
    have hge : -(2 / 3 : ℝ) * K ≤ -Real.log (2 / η) := by
      simp only [K]; linarith [le_max_left (Real.log (2 / η)) 0]
    calc 2 * Real.exp (-(2 / 3 : ℝ) * K)
        ≤ 2 * Real.exp (-Real.log (2 / η)) := by gcongr
      _ = 2 * (2 / η)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = η := by field_simp [hη.ne']
  have hlocal : ∀ t₀ : ℝ, ∃ P : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ σ ∈ Set.Ioo 1 (1 + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        K ≤ ∑ p ∈ P.primesBelow,
          (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ := by
    intro t₀
    have hnn : ∀ p : ℕ, 0 ≤ if p.Prime then
        (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))).re) / (p : ℝ) else 0 := by
      intro p; split_ifs with hp
      · have hnorm_p : ‖g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))‖ ≤ 1 := by
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos)]
          have hre : (-(Complex.I * (t₀ : ℂ))).re = 0 := by simp
          rw [hre, Real.rpow_zero, mul_one]; exact hnorm p hp.pos
        exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm_p]) (Nat.cast_nonneg p)
      · exact le_rfl
    have hunb : ∃ P : ℕ, 2 * K < ∑ p ∈ P.primesBelow,
        (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))).re) / (p : ℝ) := by
      by_contra h; push Not at h; apply hdiv t₀
      refine summable_of_sum_le (c := 2 * K) hnn fun s => ?_
      set P : ℕ := s.sup id + 1
      calc ∑ p ∈ s, (if p.Prime then (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))).re) / (p : ℝ) else 0)
          = ∑ p ∈ s.filter Nat.Prime, (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))).re) / (p : ℝ) := by
            rw [Finset.sum_filter]
        _ ≤ ∑ p ∈ P.primesBelow, (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))).re) / (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
            · rw [Finset.mem_filter] at hp; rw [Nat.mem_primesBelow]
              exact ⟨lt_of_le_of_lt (Finset.le_sup (f := id) hp.1) (Nat.lt_succ_self _), hp.2⟩
            · have hpr := Nat.prime_of_mem_primesBelow hp; have := hnn p; simpa [hpr] using this
        _ ≤ 2 * K := h P
    obtain ⟨P, hP⟩ := hunb
    set F : ℝ × ℝ → ℝ := fun q =>
      ∑ p ∈ P.primesBelow, (1 - (g p * (p : ℂ) ^ (-(Complex.I * (q.2 : ℂ)))).re) / (p : ℝ) ^ q.1
    have hcont : Continuous F := by
      refine continuous_finsetSum _ fun p hp => ?_
      have hpr := Nat.prime_of_mem_primesBelow hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hc_pow : Continuous (fun q : ℝ × ℝ => (p : ℂ) ^ (-(Complex.I * (q.2 : ℂ)))) := by
        have hrew : (fun q : ℝ × ℝ => (p : ℂ) ^ (-(Complex.I * (q.2 : ℂ)))) =
            (fun q : ℝ × ℝ => Complex.exp (-(Complex.I * (q.2 : ℂ)) * Complex.log (p : ℂ))) := by
          ext q; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpr.ne_zero), mul_comm]
        rw [hrew]; fun_prop
      have hnum : Continuous (fun q : ℝ × ℝ => 1 - (g p * (p : ℂ) ^ (-(Complex.I * (q.2 : ℂ)))).re) :=
        continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul hc_pow))
      exact hnum.div (continuous_const.rpow continuous_fst (fun _ => Or.inl hp_pos.ne'))
        (fun q => (Real.rpow_pos_of_pos hp_pos q.1).ne')
    have hF1 : K < F (1, t₀) := by
      have heq : F (1, t₀) = ∑ p ∈ P.primesBelow,
          (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))).re) / (p : ℝ) :=
        Finset.sum_congr rfl fun p _ => by simp only [Real.rpow_one]
      have hK_pos : 0 < K := by positivity
      linarith
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := open_gt_at_point hcont hF1
    exact ⟨P, δ, hδ_pos, hδ_spec⟩
  choose P δ hδ_pos hδ_spec using hlocal
  have hcov : Set.Icc (-T) T ⊆ ⋃ t₀ ∈ Set.Icc (-T) T, Set.Ioo (t₀ - δ t₀) (t₀ + δ t₀) :=
    fun t ht => Set.mem_biUnion ht ⟨by linarith [hδ_pos t], by linarith [hδ_pos t]⟩
  obtain ⟨S, _, hS_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover_image (fun _ _ => isOpen_Ioo) hcov
  let Sf : Finset ℝ := hS_fin.toFinset
  have hSf_ne : Sf.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hS_cov (show (0 : ℝ) ∈ Set.Icc (-T) T from ⟨by linarith, hT.le⟩)
    obtain ⟨t₀, ht₀S, _⟩ := Set.mem_iUnion₂.mp this
    have : t₀ ∈ Sf := hS_fin.mem_toFinset.mpr ht₀S
    simp [h] at this
  set δmin : ℝ := min 1 (Sf.inf' hSf_ne δ)
  have hδmin_pos : 0 < δmin := lt_min zero_lt_one ((Finset.lt_inf'_iff hSf_ne).mpr fun t₀ _ => hδ_pos t₀)
  refine ⟨1 + δmin, by linarith, fun σ hσ t ht => ?_⟩
  obtain ⟨t₀, ht₀S, ht_Ioo⟩ := Set.mem_iUnion₂.mp (hS_cov ht)
  have ht₀Sf : t₀ ∈ Sf := hS_fin.mem_toFinset.mpr ht₀S
  have hK_le := hδ_spec t₀ σ ⟨hσ.1, lt_of_lt_of_le hσ.2 (by linarith [(min_le_right (1 : ℝ) (Sf.inf' hSf_ne δ)).trans (Finset.inf'_le δ ht₀Sf)])⟩ t ht_Ioo
  have hσ_le2 : σ ≤ 2 := le_trans hσ.2.le (by linarith [min_le_left (1 : ℝ) (Sf.inf' hSf_ne δ)])
  have hzeta : (σ - 1) * ‖zetaSum (σ : ℂ)‖ ≤ 2 := by
    have hpos : 0 < σ - 1 := by linarith [hσ.1]
    have hmul_z := mul_le_mul_of_nonneg_left (zetaSum_real_norm_le hσ.1) hpos.le
    rw [mul_add, mul_one, mul_one_div_cancel hpos.ne'] at hmul_z; linarith
  calc (σ - 1) * ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ((σ - 1) * ‖zetaSum (σ : ℂ)‖) *
          Real.exp (-(2 / 3 : ℝ) * ∑ p ∈ (P t₀).primesBelow,
            (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) ^ σ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (euler_product_norm_le hg1 hmul hnorm hσ.1 t (P t₀)) (by linarith [hσ.1])
    _ ≤ 2 * Real.exp (-(2 / 3 : ℝ) * K) :=
        mul_le_mul hzeta (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le zero_le_two
    _ ≤ η := hexpK

private lemma inv_one_sub_two_rpow_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    1 / (1 - (2 : ℝ) ^ (-2 * (σ - 1))) ≤ 2 / (σ - 1) := by
  have hpos : 0 < σ - 1 := by linarith
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-2 * (σ - 1)) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (show -2 * (σ - 1) < 0 by linarith)]
  rw [div_le_div_iff₀ hsub_pos hpos]
  have hconv : (2 : ℝ) ^ (-2 * (σ - 1)) ≤ 1 - (3 / 4 : ℝ) * (σ - 1) := by
    have hexp : (2 : ℝ) ^ (-2 * (σ - 1)) = Real.exp ((1 - (σ - 1)) * 0 + (σ - 1) * (-2 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
    rw [hexp]
    have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 * Real.log 2))
      (by linarith : 0 ≤ 1 - (σ - 1)) hpos.le (by ring)
    simp only [smul_eq_mul, Real.exp_zero, mul_one] at hcv
    have h14 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
      rw [show -2 * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℤ)) by rw [Real.log_zpow]; push_cast; ring,
        Real.exp_log (by positivity)]; norm_num
    rw [h14] at hcv; linarith
  linarith

private lemma H34_L2_Icc_bound {g : ℕ → ℂ}
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {T : ℝ} (hT : 1 ≤ T) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
        ∫ t in Set.Icc (-T) T, ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          C1 * (σ - 1) ^ (-(1 / 2 : ℝ)) + C2 := by
  set I0 : ℝ := ∫ u : ℝ, ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun u => inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  set A : ℝ := 1 / (2 * T ^ 2)
  have hA : 0 < A := by positivity
  set J0 : ℝ := ∫ t : ℝ, (2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)
  have hJ0_int : Integrable (fun t : ℝ => (2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => (2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)) := by
      have hc1 : Continuous (fun t : ℝ => 2 + |t|) := by fun_prop
      exact (hc1.rpow_const fun t => Or.inl (by positivity : 2 + |t| ≠ 0)).mul (by fun_prop)
    have hdom2 : Integrable (fun t : ℝ =>
        (4 + 4 * T ^ 2) * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) +
        4 * (|t| * Real.exp (-A * t ^ 2))) :=
      ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).add
        (((integrable_abs_mul_gaussian hA 0).congr (Filter.Eventually.of_forall fun t => by simp)).const_mul 4)
    refine hdom2.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (2 + |t|) ^ (3 / 2 : ℝ) ≤ (2 + |t|) ^ 2 := by
      rw [← Real.rpow_natCast (2 + |t|) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
    have hsq_exp : t ^ 2 * Real.exp (-A * t ^ 2) ≤ (4 * T ^ 2) * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) := by
      have h1 : t ^ 2 / (4 * T ^ 2) ≤ Real.exp (t ^ 2 / (4 * T ^ 2)) := by
        linarith [Real.add_one_le_exp (t ^ 2 / (4 * T ^ 2))]
      have h2 : t ^ 2 * Real.exp (-(t ^ 2 / (4 * T ^ 2))) ≤ 4 * T ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hT2 : 0 < 4 * T ^ 2 := by positivity
        rw [div_le_iff₀ hT2] at h1; linarith
      have hrew : Real.exp (-A * t ^ 2) = Real.exp (-(t ^ 2 / (4 * T ^ 2))) * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; simp only [A]; ring
      rw [hrew, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hmono_exp : Real.exp (-A * t ^ 2) ≤ Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 / (4 * T ^ 2) ≤ A := by simp only [A]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      nlinarith [sq_nonneg t]
    calc (2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)
        ≤ (2 + |t|) ^ 2 * Real.exp (-A * t ^ 2) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 4 * Real.exp (-A * t ^ 2) + 4 * (|t| * Real.exp (-A * t ^ 2)) + t ^ 2 * Real.exp (-A * t ^ 2) := by
            have hsq : |t| ^ 2 = t ^ 2 := sq_abs t; linear_combination Real.exp (-A * t ^ 2) * hsq
      _ ≤ 4 * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) + 4 * (|t| * Real.exp (-A * t ^ 2)) +
          (4 * T ^ 2) * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) := by linarith
      _ = _ := by ring
  have hJ0_nn : 0 ≤ J0 := integral_nonneg fun t => by positivity
  refine ⟨Real.exp (1 / 2) * 3 * I0, Real.exp (1 / 2) * 3 * J0, by positivity, by positivity, ?_⟩
  intro σ hσ1 hσ2
  have hsum_h : Summable (fun n => ‖dirTerm (h34 g) (σ : ℂ) n‖) :=
    summable_dirTerm_of_le (C := 1) (fun n _ => (norm_h34_le_d34 hnorm n).trans (d34_nonneg_and_le_one n).2)
      (by simp [hσ1])
  have hsum_d : Summable (fun n => ‖dirTerm (fun m => (d34 m : ℂ)) (σ : ℂ) n‖) :=
    summable_dirTerm_of_le (C := 1) (fun n _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (d34_nonneg_and_le_one n).1]; exact (d34_nonneg_and_le_one n).2)
      (by simp [hσ1])
  have hIcc_le : ∫ t in Set.Icc (-T) T, ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp (1 / 2) * ∫ t : ℝ, ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2) := by
    have hint_g : Integrable (fun t : ℝ => ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2)) := by
      refine ((integrable_exp_neg_mul_sq hA).const_mul ((∑' n, ‖dirTerm (h34 g) (σ : ℂ) n‖) ^ 2)).mono'
        (((dirSum_continuous_t hsum_h).norm.pow 2).mul (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hM := norm_dirSum_le_tsum hsum_h t; gcongr
    rw [← integral_const_mul]
    calc ∫ t in Set.Icc (-T) T, ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∫ t in Set.Icc (-T) T, Real.exp (1 / 2) *
            (‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2)) := by
          refine setIntegral_mono_on (((dirSum_continuous_t hsum_h).norm.pow 2).integrableOn_Icc)
            ((hint_g.const_mul _).integrableOn) measurableSet_Icc fun t ht => ?_
          have ht2 : t ^ 2 ≤ T ^ 2 := by
            have habs : |t| ≤ T := abs_le.mpr ht
            have hsq : |t| ^ 2 ≤ T ^ 2 := by nlinarith [abs_nonneg t]
            rwa [sq_abs] at hsq
          have harg : -(1 / 2 : ℝ) ≤ -A * t ^ 2 := by
            have hT2 : 0 < 2 * T ^ 2 := by positivity
            have hle : A * t ^ 2 ≤ 1 / 2 := by
              simp only [A]; rw [one_div_mul_eq_div, div_le_div_iff₀ hT2 zero_lt_two]; linarith
            linarith
          have he1 : 1 ≤ Real.exp (1 / 2) * Real.exp (-A * t ^ 2) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          calc ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
              = ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * (Real.exp (1 / 2) * Real.exp (-A * t ^ 2)) :=
                mul_le_mul_of_nonneg_left he1 (sq_nonneg _)
            _ = _ := by ring
      _ ≤ ∫ t : ℝ, Real.exp (1 / 2) *
            (‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2)) :=
          setIntegral_le_integral (hint_g.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
  have hcomp := gaussian_L2_le_of_norm_le hA (fun n => (d34_nonneg_and_le_one n).1)
    (fun n _ => norm_h34_le_d34 hnorm n) hsum_d
  have hσ_pos : 0 < σ - 1 := by linarith
  have hrew1 : ∀ t : ℝ, (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ =
      (σ - 1) ^ (-(3 / 2 : ℝ)) * ((1 + (t / (σ - 1)) ^ 2) ^ (3 / 4 : ℝ))⁻¹ := by
    intro t
    have hfac : (σ - 1) ^ 2 + t ^ 2 = (σ - 1) ^ 2 * (1 + (t / (σ - 1)) ^ 2) := by field_simp [hσ_pos.ne']
    rw [hfac, Real.mul_rpow (sq_nonneg _) (by positivity), mul_inv,
      ← Real.rpow_natCast (σ - 1) 2, ← Real.rpow_mul hσ_pos.le, ← Real.rpow_neg hσ_pos.le]
    norm_num
  have hint_1 : Integrable (fun t : ℝ => (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹) := by
    refine ((integrable_one_add_sq_rpow_neg_three_fourths.comp_div hσ_pos.ne').const_mul
      ((σ - 1) ^ (-(3 / 2 : ℝ)))).congr (Filter.Eventually.of_forall fun t => (hrew1 t).symm)
  have hval_1 : ∫ t : ℝ, (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ = I0 * (σ - 1) ^ (-(1 / 2 : ℝ)) := by
    have hfn : (fun t : ℝ => (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹) =
        (fun t : ℝ => (σ - 1) ^ (-(3 / 2 : ℝ)) * ((1 + (t / (σ - 1)) ^ 2) ^ (3 / 4 : ℝ))⁻¹) := funext hrew1
    rw [hfn, integral_const_mul,
      Measure.integral_comp_div (fun u : ℝ => ((1 + u ^ 2) ^ (3 / 4 : ℝ))⁻¹) (σ - 1),
      abs_of_pos hσ_pos, smul_eq_mul]
    have hrp : (σ - 1) ^ (-(3 / 2 : ℝ)) * (σ - 1) = (σ - 1) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (σ - 1)]
      rw [← Real.rpow_add hσ_pos]; norm_num
    calc (σ - 1) ^ (-(3 / 2 : ℝ)) * ((σ - 1) * I0) = ((σ - 1) ^ (-(3 / 2 : ℝ)) * (σ - 1)) * I0 := by ring
      _ = I0 * (σ - 1) ^ (-(1 / 2 : ℝ)) := by rw [hrp, mul_comm]
  have hzeta_int : ∫ t : ℝ, ‖dirSum (fun m => (d34 m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        Real.exp (-A * t ^ 2) ≤ 3 * I0 * (σ - 1) ^ (-(1 / 2 : ℝ)) + 3 * J0 := by
    have hpt : ∀ t : ℝ,
        ‖dirSum (fun m => (d34 m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2) ≤
        3 * (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ + 3 * ((2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)) := by
      intro t
      have hsq : ‖dirSum (fun m => (d34 m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
          ‖zetaSum ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ (3 / 2 : ℝ) := by
        rw [norm_dirSum_d34 (by simp [hσ1]), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      rw [hsq]
      have hz2 : ‖zetaSum ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / Real.sqrt ((σ - 1) ^ 2 + t ^ 2) + (2 + |t|) := by
        linarith [zetaSum_bound hσ1 t]
      have h32 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (3 / 2 : ℝ) ≤ 3 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
        intro a b ha hb
        have hmax : a + b ≤ 2 * max a b := by
          rcases le_total a b with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
          have hsq2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num
          nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
        calc (a + b) ^ (3 / 2 : ℝ) ≤ (2 * max a b) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hmax (by norm_num)
          _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (max a b) ^ (3 / 2 : ℝ) := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
          _ ≤ 3 * (max a b) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_max_of_le_left ha) _)
          _ ≤ 3 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
              rcases le_total a b with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha (3 / 2 : ℝ)]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb (3 / 2 : ℝ)]
      have hpow_z := (Real.rpow_le_rpow (norm_nonneg _) hz2 (by norm_num)).trans (h32 _ _ (by positivity) (by positivity))
      have hterm1 : (1 / Real.sqrt ((σ - 1) ^ 2 + t ^ 2)) ^ (3 / 2 : ℝ) = (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ := by
        rw [one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hterm1] at hpow_z
      have hexp1 : Real.exp (-A * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      calc ‖zetaSum ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)
          ≤ 3 * ((((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ + (2 + |t|) ^ (3 / 2 : ℝ)) * Real.exp (-A * t ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_z (Real.exp_pos _).le
        _ = 3 * (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ * Real.exp (-A * t ^ 2) +
            3 * ((2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)) := by ring
        _ ≤ 3 * (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ * 1 +
            3 * ((2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2)) := by gcongr
        _ = _ := by ring
    have hint_lhs : Integrable (fun t : ℝ => ‖dirSum (fun m => (d34 m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        Real.exp (-A * t ^ 2)) := by
      refine ((integrable_exp_neg_mul_sq hA).const_mul ((∑' n, ‖dirTerm (fun m => (d34 m : ℂ)) (σ : ℂ) n‖) ^ 2)).mono'
        (((dirSum_continuous_t hsum_d).norm.pow 2).mul (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hM := norm_dirSum_le_tsum hsum_d t; gcongr
    calc ∫ t : ℝ, ‖dirSum (fun m => (d34 m : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-A * t ^ 2)
        ≤ ∫ t : ℝ, (3 * (((σ - 1) ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ + 3 * ((2 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-A * t ^ 2))) :=
          integral_mono hint_lhs ((hint_1.const_mul 3).add (hJ0_int.const_mul 3)) hpt
      _ = 3 * I0 * (σ - 1) ^ (-(1 / 2 : ℝ)) + 3 * J0 := by
          rw [integral_add (hint_1.const_mul 3) (hJ0_int.const_mul 3), integral_const_mul, integral_const_mul, hval_1]
          simp only [J0]; ring
  calc ∫ t in Set.Icc (-T) T, ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ Real.exp (1 / 2) * (3 * I0 * (σ - 1) ^ (-(1 / 2 : ℝ)) + 3 * J0) :=
        hIcc_le.trans (mul_le_mul_of_nonneg_left (hcomp.trans hzeta_int) (Real.exp_pos _).le)
    _ = Real.exp (1 / 2) * 3 * I0 * (σ - 1) ^ (-(1 / 2 : ℝ)) + Real.exp (1 / 2) * 3 * J0 := by ring

private lemma cs_setIntegral {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hf2 : IntegrableOn (fun x => f x ^ 2) s) (hg2 : IntegrableOn (fun x => g x ^ 2) s)
    (hfg : IntegrableOn (fun x => f x * g x) s) :
    ∫ x in s, f x * g x ≤ Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x in s, g x ^ 2) := by
  set A1 := ∫ x in s, f x ^ 2
  set A2 := ∫ x in s, g x ^ 2
  set B1 := ∫ x in s, f x * g x
  have hA1_nn : 0 ≤ A1 := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  have hB1_nn : 0 ≤ B1 := setIntegral_nonneg hs fun x hx => mul_nonneg (hf x hx) (hg x hx)
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A1 - 2 * lam * B1 + A2 := by
    intro lam
    have h0 : 0 ≤ ∫ x in s, (lam * f x - g x) ^ 2 := setIntegral_nonneg hs fun _ _ => sq_nonneg _
    have hexp : ∀ x : ℝ, (lam * f x - g x) ^ 2 = lam ^ 2 * f x ^ 2 - 2 * lam * (f x * g x) + g x ^ 2 :=
      fun _ => by ring
    simp_rw [hexp] at h0
    have h1 : ∫ x in s, (lam ^ 2 * f x ^ 2 - 2 * lam * (f x * g x) + g x ^ 2) =
        lam ^ 2 * A1 - 2 * lam * B1 + A2 := by
      have ha := integral_add ((hf2.const_mul (lam ^ 2)).sub (hfg.const_mul (2 * lam))) hg2
      have hb := integral_sub (hf2.const_mul (lam ^ 2)) (hfg.const_mul (2 * lam))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
      rw [ha, hb, integral_const_mul, integral_const_mul]
    linarith
  have hsq_le : B1 ^ 2 ≤ A1 * A2 := by
    by_cases hA1 : A1 = 0
    · by_cases hB0 : B1 = 0
      · simp [hB0, hA1]
      · have hBpos : 0 < B1 := lt_of_le_of_ne hB1_nn (Ne.symm hB0)
        have h3 := hquad ((A2 + 1) / (2 * B1))
        rw [hA1, mul_zero, zero_sub] at h3
        have hsimp : 2 * ((A2 + 1) / (2 * B1)) * B1 = A2 + 1 := by field_simp [hBpos.ne']
        linarith
    · have hA1_pos : 0 < A1 := lt_of_le_of_ne hA1_nn (Ne.symm hA1)
      have h1 := hquad (B1 / A1)
      have h2 : (B1 / A1) ^ 2 * A1 - 2 * (B1 / A1) * B1 + A2 = (A1 * A2 - B1 ^ 2) / A1 := by
        field_simp [hA1_pos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  rw [← Real.sqrt_mul hA1_nn]
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma unit_L2_of_dyadic {a : ℕ → ℂ} {b : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, 0 ≤ b n) (hab : ∀ n, 0 < n → ‖a n‖ ≤ b n)
    (hdyad : ∀ j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n ≤ B * (2 : ℝ) ^ j)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hsum_a : Summable (fun n => ‖dirTerm a (σ : ℂ) n‖)) (k : ℤ) :
    ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi) *
        (2 * ∑' d : ℕ, Real.exp (-(((d - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 2)) * B ^ 2 * 2) / (σ - 1) := by
  have hint_g : Integrable (fun t : ℝ => ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
      Real.exp (-(1 / 2 : ℝ) * (t - (k : ℝ)) ^ 2)) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (k : ℝ)).const_mul
      ((∑' n, ‖dirTerm a (σ : ℂ) n‖) ^ 2)).mono'
      (((dirSum_continuous_t hsum_a).norm.pow 2).mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hM := norm_dirSum_le_tsum hsum_a t; gcongr
  have hgauss := shifted_gaussian_L2_dyadic_bound hB hb hab hdyad hσ1 hσ2 (k : ℝ)
  have hinv := inv_one_sub_two_rpow_le hσ1 hσ2
  have hK0_nn : 0 ≤ Real.sqrt (2 * Real.pi) *
      (2 * ∑' d : ℕ, Real.exp (-(((d - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (tsum_nonneg fun _ => (Real.exp_pos _).le))
  calc ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), Real.exp (1 / 2) *
          (‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * (t - (k : ℝ)) ^ 2)) := by
        refine setIntegral_mono_on (((dirSum_continuous_t hsum_a).norm.pow 2).integrableOn_Icc)
          ((hint_g.const_mul _).integrableOn) measurableSet_Icc fun t ht => ?_
        have htk : (t - (k : ℝ)) ^ 2 ≤ 1 := by
          have h1 : 0 ≤ t - (k : ℝ) := by linarith [ht.1]
          have h2 : t - (k : ℝ) ≤ 1 := by linarith [ht.2]
          nlinarith
        have he1 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * (t - (k : ℝ)) ^ 2) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        calc ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
            = ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
                (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * (t - (k : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left he1 (sq_nonneg _)
          _ = _ := by ring
    _ ≤ ∫ t : ℝ, Real.exp (1 / 2) *
          (‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * (t - (k : ℝ)) ^ 2)) :=
        setIntegral_le_integral (hint_g.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
    _ = Real.exp (1 / 2) * ∫ t : ℝ, ‖dirSum a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * (t - (k : ℝ)) ^ 2) := integral_const_mul _ _
    _ ≤ Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi) *
          (2 * ∑' d : ℕ, Real.exp (-(((d - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 2)) * B ^ 2 * (2 / (σ - 1))) :=
        mul_le_mul_of_nonneg_left (hgauss.trans (mul_le_mul_of_nonneg_left hinv (mul_nonneg hK0_nn (sq_nonneg B))))
          (Real.exp_pos _).le
    _ = _ := by ring

private lemma tail_region_bound {g : ℕ → ℂ}
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {CF CG δ σ : ℝ} (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hδ : 0 < δ) (hσ1 : 1 < σ) {T : ℕ} (hT : 1 ≤ T)
    (hunit_F : ∀ k : ℤ, ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ CF / (σ - 1))
    (hunit_G : ∀ k : ℤ, ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ CG / (σ - 1))
    (htail_sum : Summable (fun k : ℕ => Real.exp (-(δ ^ 2 / 2) * (k : ℝ) ^ 2))) :
    ∫ t in (Set.Icc (-(T : ℝ)) (T : ℝ))ᶜ,
        ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2) ≤
      2 * (Real.sqrt (CF * CG) / (σ - 1)) * ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2) := by
  have hσ_pos : 0 < σ - 1 := by linarith
  have hsum_F := summable_dirTerm_of_le (C := 1) hnorm (s := (σ : ℂ)) (by simp [hσ1])
  have hsum_G := summable_dirG_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
  have hsum_D := summable_dirD_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
  set φ : ℝ → ℝ := fun t => ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)
  have hφ_int : Integrable φ := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul
      (∑' n, ‖dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) (σ : ℂ) n‖)).mono'
      ((dirSum_continuous_t hsum_D).norm.mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (norm_dirSum_le_tsum hsum_D t) (Real.exp_pos _).le
  have hunit_φ : ∀ k : ℤ,
      ∫ t in Set.Ioc (k : ℝ) ((k : ℝ) + 1), φ t ≤
        Real.exp (-(δ ^ 2 / 2) * (min |(k : ℝ)| |(k : ℝ) + 1|) ^ 2) * (Real.sqrt (CF * CG) / (σ - 1)) := by
    intro k
    rw [setIntegral_congr_set Ioc_ae_eq_Icc]
    have hCS := cs_setIntegral (s := Set.Icc (k : ℝ) ((k : ℝ) + 1)) measurableSet_Icc
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      ((dirSum_continuous_t hsum_F).norm.pow 2).integrableOn_Icc
      ((dirSum_continuous_t hsum_G).norm.pow 2).integrableOn_Icc
      ((dirSum_continuous_t hsum_F).norm.mul (dirSum_continuous_t hsum_G).norm).integrableOn_Icc
    have hfg_int : IntegrableOn (fun t : ℝ =>
        ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      ((dirSum_continuous_t hsum_F).norm.mul (dirSum_continuous_t hsum_G).norm).integrableOn_Icc
    calc ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), φ t
        ≤ ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1),
            Real.exp (-(δ ^ 2 / 2) * (min |(k : ℝ)| |(k : ℝ) + 1|) ^ 2) *
              (‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
          refine setIntegral_mono_on hφ_int.integrableOn (hfg_int.const_mul _) measurableSet_Icc fun t ht => ?_
          simp only [φ]
          rw [← dirSum_mul_vonMangoldt hmul hnorm (by simp [hσ1]), norm_mul, mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          have hnn : 0 ≤ min |(k : ℝ)| |(k : ℝ) + 1| := le_min (abs_nonneg _) (abs_nonneg _)
          have habs : min |(k : ℝ)| |(k : ℝ) + 1| ≤ |t| := by
            rcases le_total 0 t with h0 | h0
            · rw [abs_of_nonneg h0]
              have hk_cases : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k := by omega
              rcases hk_cases with hkn | rfl | hkp
              · have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
                exact (min_le_right _ _).trans (by rw [abs_of_nonpos this]; linarith [ht.2])
              · simp; exact h0
              · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
                exact (min_le_left _ _).trans (by rw [abs_of_nonneg this]; exact ht.1)
            · rw [abs_of_nonpos h0]
              have hk_cases : k ≤ -1 ∨ 0 ≤ k := by omega
              rcases hk_cases with hkn | hkp
              · have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
                exact (min_le_right _ _).trans (by rw [abs_of_nonpos this]; linarith [ht.2])
              · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
                exact (min_le_left _ _).trans (by rw [abs_of_nonneg this]; linarith [ht.1])
          have hsq_le : (min |(k : ℝ)| |(k : ℝ) + 1|) ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
          nlinarith [sq_nonneg δ]
      _ = Real.exp (-(δ ^ 2 / 2) * (min |(k : ℝ)| |(k : ℝ) + 1|) ^ 2) *
            ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1),
              ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(δ ^ 2 / 2) * (min |(k : ℝ)| |(k : ℝ) + 1|) ^ 2) *
            (Real.sqrt (CF / (σ - 1)) * Real.sqrt (CG / (σ - 1))) :=
          mul_le_mul_of_nonneg_left (hCS.trans (by gcongr; exact hunit_F k; exact hunit_G k)) (Real.exp_pos _).le
      _ = Real.exp (-(δ ^ 2 / 2) * (min |(k : ℝ)| |(k : ℝ) + 1|) ^ 2) * (Real.sqrt (CF * CG) / (σ - 1)) := by
          congr 1; rw [Real.sqrt_div hCF, Real.sqrt_div hCG, div_mul_div_comm,
            ← Real.sqrt_mul hCF, Real.mul_self_sqrt hσ_pos.le]
  have hcompl_eq : (Set.Icc (-(T : ℝ)) (T : ℝ))ᶜ = Set.Iio (-(T : ℝ)) ∪ Set.Ioi (T : ℝ) := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
  have hdisj_LR : Disjoint (Set.Iio (-(T : ℝ))) (Set.Ioi (T : ℝ)) := by
    rw [Set.disjoint_left]; intro t h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2
    have : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    linarith
  rw [hcompl_eq, setIntegral_union hdisj_LR measurableSet_Ioi hφ_int.integrableOn hφ_int.integrableOn]
  have hs_shift : Summable (fun k : ℕ =>
      (Real.sqrt (CF * CG) / (σ - 1)) * Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2)) :=
    (htail_sum.comp_injective (add_left_injective T)).mul_left _
  have hR_union : Set.Ioi (T : ℝ) = ⋃ k : ℕ, Set.Ioc (((k + T : ℕ) : ℝ)) (((k + T : ℕ) : ℝ) + 1) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      have hT_lt : T < ⌈t⌉₊ := Nat.lt_ceil.mpr ht
      refine ⟨⌈t⌉₊ - 1 - T, ?_, ?_⟩
      · have h1 : ((⌈t⌉₊ - 1 - T + T : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
          rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [h1]; linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t)]
      · have h1 : ((⌈t⌉₊ - 1 - T + T : ℕ) : ℝ) + 1 = (⌈t⌉₊ : ℝ) := by
          rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [h1]; exact Nat.le_ceil t
    · rintro ⟨k, hk1, _⟩; exact lt_of_le_of_lt (by norm_cast; omega) hk1
  have hR_disj : Pairwise (fun i j : ℕ =>
      Disjoint (Set.Ioc (((i + T : ℕ) : ℝ)) (((i + T : ℕ) : ℝ) + 1))
        (Set.Ioc (((j + T : ℕ) : ℝ)) (((j + T : ℕ) : ℝ) + 1))) := by
    intro i j hij; rw [Set.disjoint_left]; intro t hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i + T : ℕ) : ℝ) + 1 ≤ ((j + T : ℕ) : ℝ) := by norm_cast; omega
      linarith [hi.2, hj.1]
    · have : ((j + T : ℕ) : ℝ) + 1 ≤ ((i + T : ℕ) : ℝ) := by norm_cast; omega
      linarith [hj.2, hi.1]
  have hR_bd : ∫ t in Set.Ioi (T : ℝ), φ t ≤
      (Real.sqrt (CF * CG) / (σ - 1)) * ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2) := by
    have hint_R : IntegrableOn φ (⋃ k : ℕ, Set.Ioc (((k + T : ℕ) : ℝ)) (((k + T : ℕ) : ℝ) + 1)) := by
      rw [← hR_union]; exact hφ_int.integrableOn
    have h1 := integral_iUnion (fun _ => measurableSet_Ioc) hR_disj hint_R
    rw [← hR_union] at h1; rw [h1, ← tsum_mul_left]
    refine (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hR_disj hint_R).summable.tsum_le_tsum (fun k => ?_) hs_shift
    have hk := hunit_φ ((k + T : ℕ) : ℤ)
    have hmin : min |(((k + T : ℕ) : ℤ) : ℝ)| |(((k + T : ℕ) : ℤ) : ℝ) + 1| = ((k + T : ℕ) : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + T : ℕ) : ℝ) + 1)]
      exact min_eq_left (by linarith)
    rw [hmin] at hk; simpa [mul_comm] using hk
  have hL_union : Set.Iic (-(T : ℝ)) =
      ⋃ k : ℕ, Set.Ioc (((-(k + T + 1 : ℤ) : ℤ) : ℝ)) (((-(k + T + 1 : ℤ) : ℤ) : ℝ) + 1) := by
    ext t; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      have hT_le : T ≤ ⌊-t⌋₊ := Nat.le_floor (by linarith)
      refine ⟨⌊-t⌋₊ - T, ?_, ?_⟩
      · have hcast : ((-( (⌊-t⌋₊ - T : ℕ) + T + 1 : ℤ) : ℤ) : ℝ) = -((⌊-t⌋₊ : ℝ) + 1) := by
          push_cast; rw [Nat.cast_sub hT_le]; ring
        rw [hcast]; linarith [Nat.lt_floor_add_one (-t)]
      · have hcast : ((-( (⌊-t⌋₊ - T : ℕ) + T + 1 : ℤ) : ℤ) : ℝ) + 1 = -(⌊-t⌋₊ : ℝ) := by
          push_cast; rw [Nat.cast_sub hT_le]; ring
        rw [hcast]; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ -t)]
    · rintro ⟨k, _, hk2⟩
      have hle : ((-(k + T + 1 : ℤ) : ℤ) : ℝ) + 1 ≤ -(T : ℝ) := by push_cast; linarith
      linarith
  have hL_disj : Pairwise (fun i j : ℕ =>
      Disjoint (Set.Ioc (((-(i + T + 1 : ℤ) : ℤ) : ℝ)) (((-(i + T + 1 : ℤ) : ℤ) : ℝ) + 1))
        (Set.Ioc (((-(j + T + 1 : ℤ) : ℤ) : ℝ)) (((-(j + T + 1 : ℤ) : ℤ) : ℝ) + 1))) := by
    intro i j hij; rw [Set.disjoint_left]; intro t hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have : ((-(j + T + 1 : ℤ) : ℤ) : ℝ) + 1 ≤ ((-(i + T + 1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      linarith [hj.2, hi.1]
    · have hji_r : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      have : ((-(i + T + 1 : ℤ) : ℤ) : ℝ) + 1 ≤ ((-(j + T + 1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      linarith [hi.2, hj.1]
  have hL_bd : ∫ t in Set.Iio (-(T : ℝ)), φ t ≤
      (Real.sqrt (CF * CG) / (σ - 1)) * ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    have hint_L : IntegrableOn φ (⋃ k : ℕ, Set.Ioc (((-(k + T + 1 : ℤ) : ℤ) : ℝ)) (((-(k + T + 1 : ℤ) : ℤ) : ℝ) + 1)) := by
      rw [← hL_union]; exact hφ_int.integrableOn
    have h1 := integral_iUnion (fun _ => measurableSet_Ioc) hL_disj hint_L
    rw [← hL_union] at h1; rw [h1, ← tsum_mul_left]
    refine (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hL_disj hint_L).summable.tsum_le_tsum (fun k => ?_) hs_shift
    have hk := hunit_φ (-(k + T + 1 : ℤ))
    have hmin : min |((-(k + T + 1 : ℤ) : ℤ) : ℝ)| |((-(k + T + 1 : ℤ) : ℤ) : ℝ) + 1| = ((k + T : ℕ) : ℝ) := by
      have h1' : |((-(k + T + 1 : ℤ) : ℤ) : ℝ)| = ((k + T : ℕ) : ℝ) + 1 := by
        push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) T])]; ring
      have h2' : |((-(k + T + 1 : ℤ) : ℤ) : ℝ) + 1| = ((k + T : ℕ) : ℝ) := by
        have : ((-(k + T + 1 : ℤ) : ℤ) : ℝ) + 1 = -((k + T : ℕ) : ℝ) := by push_cast; ring
        rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [h1', h2']; exact min_eq_right (by linarith)
    rw [hmin] at hk; simpa [mul_comm] using hk
  linarith

private lemma main_region_bound {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1) {CH1 CH2 CG δ η σ : ℝ}
    (hCH1 : 0 ≤ CH1) (hCH2 : 0 ≤ CH2) (hCG : 0 ≤ CG) (hη : 0 < η)
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) {T : ℕ} (hT : 1 ≤ T)
    (hunif : ∀ t ∈ Set.Icc (-(T : ℝ)) (T : ℝ), (σ - 1) * ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η)
    (hH_Icc : ∫ t in Set.Icc (-(T : ℝ)) (T : ℝ), ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      CH1 * (σ - 1) ^ (-(1 / 2 : ℝ)) + CH2)
    (hunit_G : ∀ k : ℤ, ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ CG / (σ - 1)) :
    (σ - 1) * (∫ t in Set.Icc (-(T : ℝ)) (T : ℝ),
        ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) ≤
      η ^ (1 / 4 : ℝ) * Real.sqrt (CH1 + CH2 + 1) * Real.sqrt (2 * (T : ℝ) * CG + 1) := by
  have hσ_pos : 0 < σ - 1 := by linarith
  have hsum_H : Summable (fun n => ‖dirTerm (h34 g) (σ : ℂ) n‖) :=
    summable_dirTerm_of_le (C := 1) (fun n _ => (norm_h34_le_d34 hnorm n).trans (d34_nonneg_and_le_one n).2)
      (by simp [hσ1])
  have hsum_G := summable_dirG_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
  have hsum_D := summable_dirD_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
  -- Sum hunit_G over k ∈ [-T, T)
  have hG_Icc : ∫ t in Set.Icc (-(T : ℝ)) (T : ℝ), ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      (2 * (T : ℝ) * CG) / (σ - 1) := by
    have hIcc_union : (Set.Ioc (-(T : ℝ)) (T : ℝ)) =
        ⋃ k ∈ Finset.Ico (-(T : ℤ)) (T : ℤ), Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
      ext t; simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⌈t⌉ - 1, ⟨?_, ?_⟩, ?_, ?_⟩
        · have : -(T : ℤ) < ⌈t⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1); omega
        · have : ⌈t⌉ ≤ (T : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h2); omega
        · push_cast; linarith [Int.ceil_lt_add_one t]
        · push_cast; linarith [Int.le_ceil t]
      · rintro ⟨k, ⟨hk1, hk2⟩, ht1, ht2⟩
        have h1 : (-(T : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h2 : (k : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast (show k + 1 ≤ (T : ℤ) by omega)
        push_cast at h1; exact ⟨lt_of_le_of_lt h1 ht1, le_trans ht2 h2⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (-(T : ℤ)) (T : ℤ)) : Set ℤ)
        (fun k : ℤ => Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro t hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
        linarith [hi.2, hj.1]
      · have hji_r : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
        linarith [hj.2, hi.1]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, hIcc_union]
    have hbi := integral_biUnion_finset (Finset.Ico (-(T : ℤ)) (T : ℤ))
      (fun _ _ => measurableSet_Ioc) hdisj
      (fun k _ => (((dirSum_continuous_t hsum_G).norm.pow 2).integrableOn_Ioc :
        IntegrableOn (fun t : ℝ => ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) (Set.Ioc (k : ℝ) ((k : ℝ) + 1))))
    change ∫ x in ⋃ i ∈ Finset.Ico (-(T : ℤ)) (T : ℤ), Set.Ioc (i : ℝ) ((i : ℝ) + 1),
        ‖dirG g ((σ : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 =
      ∑ i ∈ Finset.Ico (-(T : ℤ)) (T : ℤ), ∫ x in Set.Ioc (i : ℝ) ((i : ℝ) + 1),
        ‖dirG g ((σ : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 at hbi
    rw [hbi]
    calc ∑ k ∈ Finset.Ico (-(T : ℤ)) (T : ℤ), ∫ t in Set.Ioc (k : ℝ) ((k : ℝ) + 1), ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico (-(T : ℤ)) (T : ℤ), CG / (σ - 1) :=
          Finset.sum_le_sum fun k _ => by rw [setIntegral_congr_set Ioc_ae_eq_Icc]; exact hunit_G k
      _ = (2 * (T : ℝ) * CG) / (σ - 1) := by
          simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          have hcard : (((T : ℤ) - -(T : ℤ)).toNat : ℝ) = 2 * (T : ℝ) := by
            have : (T : ℤ) - -(T : ℤ) = (2 * T : ℕ) := by push_cast; ring
            rw [this, Int.toNat_natCast]; push_cast; ring
          rw [hcard]; ring
  have hpt : ∀ t ∈ Set.Icc (-(T : ℝ)) (T : ℝ),
      ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2) ≤
        (η / (σ - 1)) ^ (1 / 4 : ℝ) * (‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    intro t ht
    have hexp1 : Real.exp (-(δ ^ 2 / 2) * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hF_bd : ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η / (σ - 1) := by
      rw [le_div_iff₀ hσ_pos, mul_comm]; exact hunif t ht
    have hF_split : ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
        ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ (1 / 4 : ℝ) * ‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_dirSum_h34 hg1 hmul hnorm (by simp [hσ1])]
      by_cases h0 : ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = 0
      · simp [h0]
      · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]; norm_num
    calc ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)
        ≤ ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * 1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
      _ = ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ (1 / 4 : ℝ) *
            (‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
          rw [mul_one, ← dirSum_mul_vonMangoldt hmul hnorm (by simp [hσ1]), norm_mul]
          conv_lhs => rw [hF_split]
          ring
      _ ≤ (η / (σ - 1)) ^ (1 / 4 : ℝ) *
            (‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
          gcongr
  have hCS := cs_setIntegral (s := Set.Icc (-(T : ℝ)) (T : ℝ)) measurableSet_Icc
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    ((dirSum_continuous_t hsum_H).norm.pow 2).integrableOn_Icc
    ((dirSum_continuous_t hsum_G).norm.pow 2).integrableOn_Icc
    ((dirSum_continuous_t hsum_H).norm.mul (dirSum_continuous_t hsum_G).norm).integrableOn_Icc
  have hIcc_int : ∫ t in Set.Icc (-(T : ℝ)) (T : ℝ),
        ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2) ≤
      (η / (σ - 1)) ^ (1 / 4 : ℝ) *
        (Real.sqrt (CH1 * (σ - 1) ^ (-(1 / 2 : ℝ)) + CH2) * Real.sqrt ((2 * (T : ℝ) * CG) / (σ - 1))) := by
    have h1 := setIntegral_mono_on
      ((((dirSum_continuous_t hsum_D).norm.mul (by fun_prop)).integrableOn_Icc :
        IntegrableOn (fun t : ℝ => ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2))
          (Set.Icc (-(T : ℝ)) (T : ℝ)) volume))
      (((((dirSum_continuous_t hsum_H).norm.mul (dirSum_continuous_t hsum_G).norm).const_mul
          ((η / (σ - 1)) ^ (1 / 4 : ℝ))).integrableOn_Icc :
        IntegrableOn (fun t : ℝ => (η / (σ - 1)) ^ (1 / 4 : ℝ) *
          (‖dirSum (h34 g) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖))
          (Set.Icc (-(T : ℝ)) (T : ℝ)) volume))
      measurableSet_Icc hpt
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (hCS.trans ?_) (Real.rpow_nonneg (by positivity) _))
    gcongr
    exact hG_Icc
  have hpow_σ : (σ - 1) * ((σ - 1) ^ (1 / 4 : ℝ))⁻¹ *
      Real.sqrt ((σ - 1) ^ (-(1 / 2 : ℝ))) * Real.sqrt ((σ - 1)⁻¹) = 1 := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hσ_pos.le,
      ← Real.rpow_mul hσ_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hσ_pos.le]
    conv_lhs => left; left; left; rw [← Real.rpow_one (σ - 1)]
    rw [← Real.rpow_add hσ_pos, ← Real.rpow_add hσ_pos, ← Real.rpow_add hσ_pos]; norm_num
  have hCH_bd : Real.sqrt (CH1 * (σ - 1) ^ (-(1 / 2 : ℝ)) + CH2) ≤
      Real.sqrt (CH1 + CH2 + 1) * Real.sqrt ((σ - 1) ^ (-(1 / 2 : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hge1 : 1 ≤ (σ - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hσ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hσ_pos _)]
      exact Real.rpow_le_one hσ_pos.le (by linarith) (by norm_num)
    nlinarith [Real.rpow_pos_of_pos hσ_pos (-(1 / 2 : ℝ))]
  have hG_bd : Real.sqrt ((2 * (T : ℝ) * CG) / (σ - 1)) ≤
      Real.sqrt (2 * (T : ℝ) * CG + 1) * Real.sqrt ((σ - 1)⁻¹) := by
    rw [div_eq_mul_inv, Real.sqrt_mul (by positivity)]; gcongr; linarith
  calc (σ - 1) * ∫ t in Set.Icc (-(T : ℝ)) (T : ℝ),
        ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)
      ≤ (σ - 1) * ((η / (σ - 1)) ^ (1 / 4 : ℝ) *
          (Real.sqrt (CH1 * (σ - 1) ^ (-(1 / 2 : ℝ)) + CH2) * Real.sqrt ((2 * (T : ℝ) * CG) / (σ - 1)))) :=
        mul_le_mul_of_nonneg_left hIcc_int hσ_pos.le
    _ ≤ (σ - 1) * ((η ^ (1 / 4 : ℝ) * ((σ - 1) ^ (1 / 4 : ℝ))⁻¹) *
          ((Real.sqrt (CH1 + CH2 + 1) * Real.sqrt ((σ - 1) ^ (-(1 / 2 : ℝ)))) *
            (Real.sqrt (2 * (T : ℝ) * CG + 1) * Real.sqrt ((σ - 1)⁻¹)))) := by
        rw [Real.div_rpow hη.le hσ_pos.le, div_eq_mul_inv]; gcongr
    _ = η ^ (1 / 4 : ℝ) * Real.sqrt (CH1 + CH2 + 1) * Real.sqrt (2 * (T : ℝ) * CG + 1) *
          ((σ - 1) * ((σ - 1) ^ (1 / 4 : ℝ))⁻¹ * Real.sqrt ((σ - 1) ^ (-(1 / 2 : ℝ))) * Real.sqrt ((σ - 1)⁻¹)) := by ring
    _ = η ^ (1 / 4 : ℝ) * Real.sqrt (CH1 + CH2 + 1) * Real.sqrt (2 * (T : ℝ) * CG + 1) := by rw [hpow_σ, mul_one]

private lemma halasz_mean_zero {g : ℕ → ℂ}
    (hmul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hnorm : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hdiv : ∀ t : ℝ, ¬ Summable (fun p : ℕ =>
      if p.Prime then (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) else 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, g n) / (N : ℂ)) atTop (nhds 0) := by
  have hg1_dich : g 1 = 0 ∨ g 1 = 1 := by
    have h1 := hmul 1 1 zero_lt_one zero_lt_one
    rw [one_mul] at h1
    rcases mul_eq_zero.mp (show g 1 * (g 1 - 1) = 0 by linear_combination -h1) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  rcases hg1_dich with hg10 | hg1
  · have hzero : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, g n) / (N : ℂ) = 0 := fun N => by
      have hsum0 : ∑ n ∈ Finset.Icc 1 N, g n = 0 := Finset.sum_eq_zero fun n hn => by
        have := hmul n 1 (Finset.mem_Icc.mp hn).1 zero_lt_one; rw [mul_one, hg10, mul_zero] at this; exact this
      simp [hsum0]
    simp_rw [hzero]; exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  set ε : ℝ := ε₀ / 2 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨C1, C2, hC1_nn, hC2_nn, hsmooth⟩ := smoothing_error_bound hnorm
  set δ : ℝ := min (1 / 4) ((ε / (4 * (C1 + 1))) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le4 : δ ≤ 1 / 4 := min_le_left _ _
  have hC1_δ : C1 * Real.sqrt δ ≤ ε / 4 := by
    have hsq : Real.sqrt δ ≤ ε / (4 * (C1 + 1)) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc C1 * Real.sqrt δ ≤ C1 * (ε / (4 * (C1 + 1))) := mul_le_mul_of_nonneg_left hsq hC1_nn
      _ = (C1 / (C1 + 1)) * (ε / 4) := by field_simp [(by linarith : C1 + 1 ≠ 0)]
      _ ≤ 1 * (ε / 4) := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = ε / 4 := one_mul _
  set K0 : ℝ := Real.sqrt (2 * Real.pi) * (2 * ∑' d : ℕ, Real.exp (-(((d - 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 2))
  set BG : ℝ := 2 * (Real.log 4 + 4)
  have hBG_nn : 0 ≤ BG := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  set CF : ℝ := Real.exp (1 / 2) * (K0 * 1 ^ 2 * 2)
  set CG : ℝ := Real.exp (1 / 2) * (K0 * BG ^ 2 * 2)
  have hK0_nn : 0 ≤ K0 := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg zero_le_two (tsum_nonneg fun _ => (Real.exp_pos _).le))
  have hCF_nn : 0 ≤ CF := by positivity
  have hCG_nn : 0 ≤ CG := by positivity
  have hdyad_1 : ∀ j : ℕ, ∑ _n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (1 : ℝ) ≤ 1 * (2 : ℝ) ^ j := fun j => by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, one_mul]
    have : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
    rw [this]; norm_cast
  have hdyad_G : ∀ j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ArithmeticFunction.vonMangoldt n ≤ BG * (2 : ℝ) ^ j := by
    intro j
    have hsub : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := fun n hn => by
      rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; exact ⟨le_trans Nat.one_le_two_pow hn.1, hn.2.le⟩
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = Chebyshev.psi ((2 ^ (j + 1) : ℕ) : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn hnot => ?_)
          rw [Finset.mem_Icc] at hn hnot
          have h0 : n = 0 := by omega
          simp [h0]
      _ ≤ (Real.log 4 + 4) * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
      _ = BG * (2 : ℝ) ^ j := by simp only [BG]; push_cast; rw [pow_succ]; ring
  have htail_sum : Summable (fun k : ℕ => Real.exp (-(δ ^ 2 / 2) * (k : ℝ) ^ 2)) := by
    have hneg : -(δ ^ 2 / 2) < 0 := neg_lt_zero.mpr (by positivity)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr hneg)).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) fun k => ?_
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      cases k with
      | zero => simp
      | succ m => have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
                  nlinarith
    nlinarith
  have htail_tendsto : Tendsto (fun T : ℕ => ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2))
      atTop (nhds 0) := by
    have heq : (fun T : ℕ => ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2)) =
        (fun T : ℕ => (∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * (k : ℝ) ^ 2)) -
          ∑ k ∈ Finset.range T, Real.exp (-(δ ^ 2 / 2) * (k : ℝ) ^ 2)) := by
      ext T
      have hsplit := htail_sum.sum_add_tsum_nat_add T
      linarith
    rw [heq]
    have h0 := (tendsto_const_nhds (x := ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * (k : ℝ) ^ 2))).sub
      htail_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using h0
  set c_fac : ℝ := Real.exp 1 / (2 * Real.pi)
  have hT_ex : ∃ T : ℕ, 1 ≤ T ∧
      c_fac * (2 * Real.sqrt (CF * CG) * ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2)) ≤ ε / 8 := by
    have hlim : Tendsto (fun T : ℕ =>
        c_fac * (2 * Real.sqrt (CF * CG) * ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2)))
        atTop (nhds 0) := by
      simpa using (htail_tendsto.const_mul (2 * Real.sqrt (CF * CG))).const_mul c_fac
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hlim (ε / 8) (by positivity)
    refine ⟨max T0 1, le_max_right _ _, ?_⟩
    have hdist := hT0 (max T0 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  obtain ⟨T, hT1, hT_tail⟩ := hT_ex
  obtain ⟨CH1, CH2, hCH1_nn, hCH2_nn, hH34_bd⟩ := H34_L2_Icc_bound hnorm (by exact_mod_cast hT1 : (1 : ℝ) ≤ T)
  set B_main : ℝ := c_fac * Real.sqrt (CH1 + CH2 + 1) * Real.sqrt (2 * (T : ℝ) * CG + 1)
  have hB_main_pos : 0 < B_main := by positivity
  set η : ℝ := (ε / (8 * B_main)) ^ 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨σ₀, hσ₀, hunif⟩ := uniform_small_on_Icc hg1 hmul hnorm hdiv (by positivity : (0 : ℝ) < T) hη_pos
  have hD_int_bound : ∀ σ : ℝ, 1 < σ → σ < min σ₀ 2 →
      c_fac * (σ - 1) * (∫ t : ℝ, ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) ≤ ε / 4 := by
    intro σ hσ1 hσ_lt
    have hσ2 : σ ≤ 2 := (lt_min_iff.mp hσ_lt).2.le
    have hσ0 : σ < σ₀ := (lt_min_iff.mp hσ_lt).1
    have hσ_pos : 0 < σ - 1 := by linarith
    have hsum_F := summable_dirTerm_of_le (C := 1) hnorm (s := (σ : ℂ)) (by simp [hσ1])
    have hsum_G := summable_dirG_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
    have hsum_D := summable_dirD_norm hnorm (s := (σ : ℂ)) (by simp [hσ1])
    have hφ_int : Integrable (fun t : ℝ => ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul
        (∑' n, ‖dirTerm (fun m => g m * (Real.log (m : ℝ) : ℂ)) (σ : ℂ) n‖)).mono'
        ((dirSum_continuous_t hsum_D).norm.mul (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (norm_dirSum_le_tsum hsum_D t) (Real.exp_pos _).le
    have hunit_F : ∀ k : ℤ, ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirSum g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ CF / (σ - 1) :=
      fun k => unit_L2_of_dyadic zero_le_one (fun _ => zero_le_one) hnorm hdyad_1 hσ1 hσ2 hsum_F k
    have hunit_G : ∀ k : ℤ, ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖dirG g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ CG / (σ - 1) :=
      fun k => unit_L2_of_dyadic hBG_nn (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
        (fun n hn => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg];
                        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hnorm n hn))
        hdyad_G hσ1 hσ2 hsum_G k
    have hM := main_region_bound (δ := δ) hg1 hmul hnorm hCH1_nn hCH2_nn hCG_nn hη_pos hσ1 hσ2 hT1
      (hunif σ ⟨hσ1, hσ0⟩) (hH34_bd σ hσ1 hσ2) hunit_G
    have hT_bd := tail_region_bound hmul hnorm hCF_nn hCG_nn hδ_pos hσ1 hT1 hunit_F hunit_G htail_sum
    have hη_4 : η ^ (1 / 4 : ℝ) = ε / (8 * B_main) := by
      simp only [η]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    have hM' : c_fac * ((σ - 1) * ∫ t in Set.Icc (-(T : ℝ)) (T : ℝ),
        ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) ≤ ε / 8 := by
      calc _ ≤ c_fac * (η ^ (1 / 4 : ℝ) * Real.sqrt (CH1 + CH2 + 1) * Real.sqrt (2 * (T : ℝ) * CG + 1)) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = B_main * η ^ (1 / 4 : ℝ) := by simp only [B_main]; ring
        _ = ε / 8 := by rw [hη_4]; field_simp [hB_main_pos.ne']
    have hT' : c_fac * (σ - 1) * ∫ t in (Set.Icc (-(T : ℝ)) (T : ℝ))ᶜ,
        ‖dirD g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (-(δ ^ 2 / 2) * t ^ 2) ≤ ε / 8 := by
      calc _ ≤ c_fac * (σ - 1) * (2 * (Real.sqrt (CF * CG) / (σ - 1)) *
            ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hT_bd (by positivity)
        _ = c_fac * (2 * Real.sqrt (CF * CG) * ∑' k : ℕ, Real.exp (-(δ ^ 2 / 2) * ((k + T : ℕ) : ℝ) ^ 2)) := by
            field_simp [hσ_pos.ne']
        _ ≤ ε / 8 := hT_tail
    rw [← integral_add_compl measurableSet_Icc hφ_int, mul_add]
    rw [mul_assoc c_fac (σ - 1) (∫ t in Set.Icc (-(T : ℝ)) (T : ℝ), _)]
    linarith
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) := hlog_top.eventually_ge_atTop 2
  have hev2 : ∀ᶠ N : ℕ in atTop, 1 + 1 / Real.log (N : ℝ) < min σ₀ 2 := by
    have hgap : 0 < min σ₀ 2 - 1 := by
      rw [sub_pos, lt_min_iff]; exact ⟨hσ₀, by norm_num⟩
    filter_upwards [hlog_top.eventually_gt_atTop (1 / (min σ₀ 2 - 1))] with N hN
    have h1 : 1 / Real.log (N : ℝ) < min σ₀ 2 - 1 := by
      rw [div_lt_iff₀ (lt_trans (by positivity) hN), mul_comm]
      rwa [div_lt_iff₀ hgap] at hN
    linarith
  have hev3 : ∀ᶠ N : ℕ in atTop, C2 / (N : ℝ) ≤ ε / 4 := by
    filter_upwards [eventually_ge_atTop (⌈4 * C2 / ε⌉₊ + 1)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * C2 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 * C2 / ε⌉₊ ≤ N by omega))
    rw [div_le_iff₀ hε] at h1
    linarith
  have hev4 : ∀ᶠ N : ℕ in atTop, 1 / Real.log (N : ℝ) ≤ ε / 4 := by
    filter_upwards [hlog_top.eventually_ge_atTop (4 / ε)] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hN
    rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 4), one_mul]
    rwa [div_le_iff₀ hε, mul_comm] at hN
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev1.and (hev2.and (hev3.and (hev4.and (eventually_ge_atTop 2)))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hlog2, hσ_lt, hC2_bd, hlog_bd, hN2⟩ := hN0 N hN
  rw [dist_zero_right]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hMS : ‖(∑ n ∈ Finset.Icc 1 N, g n) / (N : ℂ)‖ ≤
      ‖S_sum g (N : ℝ)‖ / ((N : ℝ) * Real.log (N : ℝ)) + 1 / Real.log (N : ℝ) := by
    have hS_eq : S_sum g (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, g n * (Real.log (n : ℝ) : ℂ) := by
      unfold S_sum; rw [Nat.floor_natCast]
    have hdiff : (∑ n ∈ Finset.Icc 1 N, g n) * (Real.log (N : ℝ) : ℂ) - S_sum g (N : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, g n * ((Real.log (N : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [hS_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    have hdiff_le : ‖(∑ n ∈ Finset.Icc 1 N, g n) * (Real.log (N : ℝ) : ℂ) - S_sum g (N : ℝ)‖ ≤ (N : ℝ) := by
      rw [hdiff]
      calc ‖∑ n ∈ Finset.Icc 1 N, g n * ((Real.log (N : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖g n * ((Real.log (N : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Icc] at hn
            have hle : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn.2)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
            exact mul_le_of_le_one_left (sub_nonneg.mpr hle) (hnorm n (by omega))
        _ ≤ (N : ℝ) := sum_log_sub_le N (by omega)
    have htri : ‖∑ n ∈ Finset.Icc 1 N, g n‖ * Real.log (N : ℝ) ≤ ‖S_sum g (N : ℝ)‖ + (N : ℝ) := by
      have h1 := norm_add_le (S_sum g (N : ℝ))
        ((∑ n ∈ Finset.Icc 1 N, g n) * (Real.log (N : ℝ) : ℂ) - S_sum g (N : ℝ))
      rw [add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le] at h1; linarith
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNpos]
    calc ‖∑ n ∈ Finset.Icc 1 N, g n‖ = (‖∑ n ∈ Finset.Icc 1 N, g n‖ * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
          field_simp [hlog_pos.ne']
      _ ≤ (‖S_sum g (N : ℝ)‖ + (N : ℝ)) / Real.log (N : ℝ) := by gcongr
      _ = (‖S_sum g (N : ℝ)‖ / ((N : ℝ) * Real.log (N : ℝ)) + 1 / Real.log (N : ℝ)) * (N : ℝ) := by
          field_simp [hNpos.ne', hlog_pos.ne']
  have hsm := hsmooth hlog2 hδ_pos hδ_le4
  dsimp only at hsm
  rw [Real.exp_log hNpos] at hsm
  have hD_bd := hD_int_bound (1 + 1 / Real.log (N : ℝ)) (by linarith [one_div_pos.mpr hlog_pos]) hσ_lt
  have hsm' : ‖S_sum g (N : ℝ)‖ / ((N : ℝ) * Real.log (N : ℝ)) ≤ ε / 4 + ε / 4 + ε / 4 := by
    linarith
  have htot : ‖(∑ n ∈ Finset.Icc 1 N, g n) / (N : ℂ)‖ ≤ ε := by linarith
  linarith [hε_def]

/- ### Section 7: AP-to-Pretentious Corollary -/

private lemma tendsto_const_div_natCast_complex (c : ℂ) :
    Tendsto (fun N : ℕ => c / (N : ℂ)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_div, Complex.norm_natCast]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- If `f : ℕ → ℂ` is completely multiplicative with `‖f r‖ = 1` for `r > 0` and is NOT aperiodic
in arithmetic progressions, then `f` is pretentious to `χ(n) * n^{it}` for some modulus `q > 0`,
completely multiplicative periodic character `χ : ℕ → ℂ` of period `q`, and real `t : ℝ`. -/
theorem not_aperiodic_implies_pretentious (f : ℕ → ℂ)
    (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1)
    (hmul : ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    (hnaper : ¬ (∀ q : ℕ, 0 < q → ∀ a : ℕ,
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0))) :
    ∃ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
      0 < q ∧
      (∀ n : ℕ, χ (n + q) = χ n) ∧
      (∀ n : ℕ, 0 < n → Nat.Coprime n q → ‖χ n‖ = 1) ∧
      (∀ n : ℕ, ¬ Nat.Coprime n q → χ n = 0) ∧
      (∀ r s : ℕ, χ (r * s) = χ r * χ s) ∧
      χ 1 = 1 ∧
      Summable (fun p : ℕ =>
        if p.Prime ∧ ¬ p ∣ q then
          (1 - (f p * star (χ p) * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)
        else 0) := by
  push Not at hnaper
  obtain ⟨q₀, hq₀, a₀, hntend⟩ := hnaper
  by_cases ha₀ : a₀ = 0
  · subst ha₀
    have hntend_f : ¬ Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f k) / (N : ℂ)) atTop (nhds 0) := by
      intro ht; apply hntend
      have heq : (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q₀ * k + 0)) / (N : ℂ)) =
          (fun N : ℕ => f q₀ * ((∑ k ∈ Finset.Icc 1 N, f k) / (N : ℂ))) := by
        ext N; rw [mul_div_assoc', Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k hk => by rw [add_zero]; exact hmul q₀ k hq₀ (Finset.mem_Icc.mp hk).1
      rw [heq]; simpa using ht.const_mul (f q₀)
    have hex_t : ∃ t : ℝ, Summable (fun p : ℕ =>
        if p.Prime then (1 - (f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) else 0) := by
      by_contra h; push Not at h
      exact hntend_f (halasz_mean_zero hmul (fun n hn => (hnorm n hn).le) h)
    obtain ⟨t, ht⟩ := hex_t
    refine ⟨1, fun _ => 1, t, zero_lt_one, fun _ => rfl, fun _ _ _ => norm_one,
      fun n hn => absurd (Nat.coprime_one_right n) hn, fun _ _ => (mul_one 1).symm, rfl, ?_⟩
    refine ht.congr fun p => ?_
    by_cases hp : p.Prime
    · have hndvd : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h); simp [hp, hndvd]
    · simp [hp]
  · set d : ℕ := Nat.gcd q₀ a₀
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a₀ hq₀
    set q : ℕ := q₀ / d
    set a : ℕ := a₀ / d
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hq₀ (Nat.gcd_dvd_left q₀ a₀)) hd_pos
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) (Nat.gcd_dvd_right q₀ a₀)) hd_pos
    have hcop : Nat.Coprime a q := by rw [Nat.coprime_comm]; exact Nat.coprime_div_gcd_div_gcd hd_pos
    have hntend_qa : ¬ Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0) := by
      intro ht; apply hntend
      have heq : (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q₀ * k + a₀)) / (N : ℂ)) =
          (fun N : ℕ => f d * ((∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ))) := by
        ext N; rw [mul_div_assoc', Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hq0 : q₀ = d * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₀ a₀)).symm
        have ha0 : a₀ = d * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₀ a₀)).symm
        rw [hq0, ha0, mul_assoc, ← mul_add]; exact hmul d (q * k + a) hd_pos (by positivity)
      rw [heq]; simpa using ht.const_mul (f d)
    have hntend_cong : ¬ Tendsto (fun M : ℕ =>
        (∑ n ∈ Finset.Icc 1 M, if (n : ZMod q) = (a : ZMod q) then f n else 0) / (M : ℂ)) atTop (nhds 0) := by
      intro ht; apply hntend_qa
      have hsub : Tendsto (fun N : ℕ => q * N + a) atTop atTop :=
        tendsto_atTop_mono (fun N => by nlinarith : ∀ N, N ≤ q * N + a) tendsto_id
      have ht_sub := ht.comp hsub
      have hratio : Tendsto (fun N : ℕ => ((q * N + a : ℕ) : ℂ) / (N : ℂ)) atTop (nhds (q : ℂ)) := by
        have h1 : ∀ᶠ N : ℕ in atTop, ((q * N + a : ℕ) : ℂ) / (N : ℂ) = (q : ℂ) + (a : ℂ) / (N : ℂ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hN0]
        rw [tendsto_congr' h1]
        simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_complex (a : ℂ))
      have hprod : Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 (q * N + a), if (n : ZMod q) = (a : ZMod q) then f n else 0) / (N : ℂ))
          atTop (nhds 0) := by
        have hm := ht_sub.mul hratio; simp only [zero_mul] at hm
        refine hm.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hM0 : ((q * N + a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        simp only [Function.comp_apply]; field_simp [hM0]
      set C0 : ℂ := ∑ n ∈ Finset.Icc 1 (q + a - 1), if (n : ZMod q) = (a : ZMod q) then f n else 0
      have hdiff_eq : ∀ N : ℕ, 1 ≤ N →
          (∑ n ∈ Finset.Icc 1 (q * N + a), if (n : ZMod q) = (a : ZMod q) then f n else 0) - C0 =
            ∑ k ∈ Finset.Icc 1 N, f (q * k + a) := by
        intro N hN
        have hpart : Finset.Icc 1 (q * N + a) = Finset.Icc 1 (q + a - 1) ∪ Finset.Icc (q + a) (q * N + a) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]
          have : q + a ≤ q * N + a := by nlinarith
          omega
        have hdisj_p : Disjoint (Finset.Icc 1 (q + a - 1)) (Finset.Icc (q + a) (q * N + a)) := by
          rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj_p]
        have hbij : ∑ n ∈ Finset.Icc (q + a) (q * N + a), (if (n : ZMod q) = (a : ZMod q) then f n else 0) =
            ∑ k ∈ Finset.Icc 1 N, f (q * k + a) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun n _ => (n - a) / q) ?_ ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]
            have hmod : q ∣ (n - a) := (ZMod.natCast_eq_zero_iff (n - a) q).mp
              (by rw [Nat.cast_sub (by omega), hn.2, sub_self])
            have hmul_eq := Nat.mul_div_cancel' hmod
            exact ⟨(Nat.le_div_iff_mul_le hq_pos).mpr (by omega), Nat.div_le_of_le_mul (by omega)⟩
          · intro n1 hn1 n2 hn2 heq
            rw [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
            have hd1 : q ∣ (n1 - a) := (ZMod.natCast_eq_zero_iff (n1 - a) q).mp
              (by rw [Nat.cast_sub (by omega), hn1.2, sub_self])
            have hd2 : q ∣ (n2 - a) := (ZMod.natCast_eq_zero_iff (n2 - a) q).mp
              (by rw [Nat.cast_sub (by omega), hn2.2, sub_self])
            have h1 := Nat.mul_div_cancel' hd1
            have h2 := Nat.mul_div_cancel' hd2
            have hmul12 : q * ((n1 - a) / q) = q * ((n2 - a) / q) := congrArg (q * ·) heq
            omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            refine ⟨q * k + a, ?_, by rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hq_pos]⟩
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by nlinarith, by nlinarith⟩, by simp⟩
          · intro n hn
            rw [Finset.mem_filter, Finset.mem_Icc] at hn
            have hd : q ∣ (n - a) := (ZMod.natCast_eq_zero_iff (n - a) q).mp
              (by rw [Nat.cast_sub (by omega), hn.2, sub_self])
            rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel (by omega)]
        rw [hbij]; simp only [C0, add_sub_cancel_left]
      have hsub_t := hprod.sub (tendsto_const_div_natCast_complex C0)
      rw [sub_zero] at hsub_t
      refine hsub_t.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [← sub_div, hdiff_eq N hN]
    have : NeZero q := ⟨hq_pos.ne'⟩
    have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
    have hphi_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
    have hex_chi : ∃ χ : DirichletCharacter ℂ q,
        ¬ Tendsto (fun M : ℕ => (∑ n ∈ Finset.Icc 1 M, f n * star (χ n)) / (M : ℂ)) atTop (nhds 0) := by
      by_contra h; push Not at h; apply hntend_cong
      have hlin : (fun M : ℕ =>
            (∑ n ∈ Finset.Icc 1 M, if (n : ZMod q) = (a : ZMod q) then f n else 0) / (M : ℂ)) =
          (fun M : ℕ => (q.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q, χ a * ((∑ n ∈ Finset.Icc 1 M, f n * star (χ n)) / (M : ℂ))) := by
        ext M
        simp_rw [mul_div_assoc']
        rw [← Finset.sum_div, mul_div_assoc']
        congr 1
        have hswap : ∑ χ : DirichletCharacter ℂ q, χ a * ∑ n ∈ Finset.Icc 1 M, f n * star (χ n) =
            ∑ n ∈ Finset.Icc 1 M, f n * ∑ χ : DirichletCharacter ℂ q, χ a * star (χ n) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have horth : ∑ χ : DirichletCharacter ℂ q, χ a * star (χ n) =
            if (n : ZMod q) = (a : ZMod q) then (q.totient : ℂ) else 0 := by
          have h1 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha_unit (n : ZMod q)
          have h2 : ∑ χ : DirichletCharacter ℂ q, χ a * star (χ n) =
              ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
            have heq_inv : ∀ χ : DirichletCharacter ℂ q, χ a * star (χ n) = χ⁻¹ (a : ZMod q)⁻¹ * χ⁻¹ (n : ZMod q) := by
              intro χ
              have hinv_a : χ⁻¹ (a : ZMod q)⁻¹ = χ (a : ZMod q) := by
                have hmul1 : χ⁻¹ (a : ZMod q)⁻¹ * χ⁻¹ (a : ZMod q) = 1 := by
                  rw [← map_mul, ZMod.inv_mul_of_unit (a : ZMod q) ha_unit, map_one]
                have hmul2 : χ (a : ZMod q) * χ⁻¹ (a : ZMod q) = 1 := by
                  have hna : ‖χ (a : ZMod q)‖ = 1 := by
                    simpa [IsUnit.unit_spec] using χ.unit_norm_eq_one ha_unit.unit
                  rw [← MulChar.star_apply', Complex.star_def, Complex.mul_conj', hna]; norm_num
                exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hmul1) (hmul1.trans hmul2.symm)
              rw [MulChar.star_apply', hinv_a]
            simp_rw [heq_inv]
            exact Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ q)) _ _ fun _ => rfl
          rw [h2, h1]
          by_cases heq : (n : ZMod q) = (a : ZMod q)
          · simp [heq]
          · simp [heq, Ne.symm heq]
        rw [horth]; split_ifs
        · rw [mul_comm (f n), ← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul]
        · simp
      rw [hlin]
      have hsum_t : Tendsto (fun M : ℕ =>
          ∑ χ : DirichletCharacter ℂ q, χ a * ((∑ n ∈ Finset.Icc 1 M, f n * star (χ n)) / (M : ℂ)))
          atTop (nhds 0) := by
        simpa using tendsto_finsetSum Finset.univ fun χ _ => (h χ).const_mul (χ a)
      simpa using hsum_t.const_mul (q.totient : ℂ)⁻¹
    obtain ⟨χ, hχ_ntend⟩ := hex_chi
    set g : ℕ → ℂ := fun n => f n * star (χ n)
    have hg_mul : ∀ r s, 0 < r → 0 < s → g (r * s) = g r * g s := fun r s hr hs => by
      simp only [g, hmul r s hr hs, Nat.cast_mul, map_mul, star_mul']; ring
    have hg_norm : ∀ n, 0 < n → ‖g n‖ ≤ 1 := fun n hn => by
      simp only [g, norm_mul, hnorm n hn, one_mul, norm_star]; exact χ.norm_le_one (n : ZMod q)
    have hex_t : ∃ t : ℝ, Summable (fun p : ℕ =>
        if p.Prime then (1 - (g p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) / (p : ℝ) else 0) := by
      by_contra h; push Not at h
      exact hχ_ntend (halasz_mean_zero hg_mul hg_norm h)
    obtain ⟨t, ht⟩ := hex_t
    refine ⟨q, fun n => χ (n : ZMod q), t, hq_pos, fun n => by simp, ?_, ?_,
      fun r s => by simp [Nat.cast_mul, map_mul], by simp, ?_⟩
    · intro n _ hncop
      exact χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime n q).mpr hncop).unit
    · intro n hncop
      exact χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hncop)
    · refine ht.congr_atTop ?_
      filter_upwards [eventually_gt_atTop q] with p hp
      have hndvd : ¬ p ∣ q := fun hd => not_lt_of_ge (Nat.le_of_dvd hq_pos hd) hp
      by_cases hpr : p.Prime <;> simp [g, hpr, hndvd]

end OMA.G23H3.Halasz

namespace OMA.G23H3.TK

/- ### Part 1: Elementary Number Theory Bounds from Chebyshev -/

/-- Harmonic sum bound: `∑_{k ∈ Icc 1 (N - 1)} 1 / (k + 1 : ℝ) ≤ Real.log N` for `1 ≤ N`. -/
lemma sum_inv_succ_le_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hsub, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hp2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        rw [← Real.log_div hp2.ne' hp1.ne']
        have h1 : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
            Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          have := Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
          simpa [inv_div] using this
        have heq : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) := by
          push_cast; field_simp; ring
        linarith
      have hih := ih hm1
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 1 + 1 := by push_cast; ring
      rw [hcast1] at hih
      push_cast at hstep ⊢
      have hcast3 : (m : ℝ) + 2 = (m : ℝ) + 1 + 1 := by ring
      rw [hcast3] at hstep
      linarith

/-- Prime reciprocal sum on `(y, N]` via summation by parts and Chebyshev's `θ(x) ≤ (log 4) x`. -/
lemma sum_inv_prime_Ioc_le (y N : ℕ) (hy : 2 ≤ y) (hN : y ≤ N) :
    ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (Real.log 4 * (2 + Real.log (N : ℝ))) / Real.log (y : ℝ) := by
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have h1 : Real.log (y : ℝ) * ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, Real.log (y : ℝ) * ((1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_gt : y < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
          have hlog : Real.log (y : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log hy_pos (by exact_mod_cast hp_gt.le)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hlog hp_pos.le
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
            exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
          · have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)) (by positivity)
  -- Summation by parts for ∑_{k=1}^N a_k / k where a_k = if k.Prime then log k else 0
  let a : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) else 0
  let A : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, a j
  have hA_le : ∀ k : ℕ, A k ≤ Real.log 4 * (k : ℝ) := by
    intro k
    have htheta : A k = Chebyshev.theta (k : ℝ) := by
      unfold A Chebyshev.theta
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
      constructor
      · rintro ⟨⟨_, hpk⟩, hp⟩; exact ⟨⟨hp.pos, hpk⟩, hp⟩
      · rintro ⟨⟨hpos, hpk⟩, hp⟩; exact ⟨⟨hpos, hpk⟩, hp⟩
    rw [htheta]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, a k / (k : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [a]; split_ifs <;> simp
  have hsbp : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 1 M, a k / (k : ℝ) =
        A M / (M : ℝ) + ∑ k ∈ Finset.Icc 1 (M - 1), A k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [A, a]
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hIcc1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hA_succ : A (m + 2) = a (m + 2) + A (m + 1) := by
          dsimp only [A]
          rw [hIcc1, Finset.sum_insert (by simp)]
        rw [hIcc1, Finset.sum_insert (by simp), ih hm1]
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [hIcc2, Finset.sum_insert (by simp), hA_succ]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hm1_ne hm2_ne ⊢
        field_simp
        ring
  have hN1 : 1 ≤ N := by omega
  have h2 : ∑ k ∈ Finset.Icc 1 N, a k / (k : ℝ) ≤ Real.log 4 * (2 + Real.log (N : ℝ)) := by
    rw [hsbp N hN1]
    have hterm1 : A N / (N : ℝ) ≤ Real.log 4 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [div_le_iff₀ hNpos]
      exact hA_le N
    have hterm2 : ∑ k ∈ Finset.Icc 1 (N - 1), A k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
        Real.log 4 * Real.log (N : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 (N - 1), A k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))
          ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (Real.log 4 * (k : ℝ)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hdiff : 0 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
              rw [sub_nonneg]
              exact one_div_le_one_div_of_le (by linarith) (by linarith)
            exact mul_le_mul_of_nonneg_right (hA_le k) hdiff
        _ = Real.log 4 * ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hk_ne : (k : ℝ) ≠ 0 := by
              have : 1 ≤ k := (Finset.mem_Icc.mp hk).1; positivity
            have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring
        _ ≤ Real.log 4 * Real.log (N : ℝ) := by
            exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_log N hN1)
              (Real.log_nonneg (by norm_num))
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  rw [le_div_iff₀' hlogy_pos]
  linarith [h1, hsum_eq, h2]

/-- Count of primes in `(N, M]` bounded via Chebyshev's `θ(M) ≤ (log 4) * M`. -/
lemma card_prime_Ioc_le (N M : ℕ) (hN : 2 ≤ N) :
    (((Finset.Ioc N M).filter Nat.Prime).card : ℝ) ≤
      Real.log 4 * (M : ℝ) / Real.log (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [le_div_iff₀ hlogN]
  calc (((Finset.Ioc N M).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ)
      = ∑ _p ∈ (Finset.Ioc N M).filter Nat.Prime, Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Finset.Ioc N M).filter Nat.Prime, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hgt : N < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact Real.log_le_log (by positivity) (by exact_mod_cast hgt.le)
    _ ≤ Chebyshev.theta (M : ℝ) := by
        unfold Chebyshev.theta
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
          exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
        · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    _ ≤ Real.log 4 * (M : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)

/- ### Part 2: Elementary Complex Exponential & Product Bounds -/

lemma norm_sub_one_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have h1 : ‖z - 1‖ ^ 2 = Complex.normSq (z - 1) := Complex.sq_norm (z - 1)
  have h2 : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; ring
  rw [h1]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h2 ⊢
  nlinarith

lemma norm_exp_sub_one_le_one {z : ℂ} (hz : z.re ≤ 1) :
    ‖Complex.exp (z - 1)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr (by simp; linarith)

lemma norm_exp_sub_exp_le_of_re_nonpos {u v : ℂ} (hu : u.re ≤ 0) (hv : v.re ≤ 0) :
    ‖Complex.exp u - Complex.exp v‖ ≤ ‖u - v‖ := by
  let S : Set ℂ := {w : ℂ | w.re ≤ 0}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) (s := S) (C := 1)
    (fun w _ => (Complex.hasDerivAt_exp w).hasDerivWithinAt)
    (fun w hw => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hw)
    hconv hv hu
  simpa using h

lemma norm_exp_sub_one_sub_le {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp (z - 1) - z‖ ≤ 2 * (1 - z.re) := by
  have hre : (z - 1).re ≤ 0 := by simp; linarith [Complex.re_le_norm z]
  have hsq : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := norm_sub_one_sq_of_norm_eq_one hz
  let w : ℂ := z - 1
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w) - (1 + (t : ℂ) * w)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (w * (Complex.exp ((t : ℂ) * w) - 1)) (Set.Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w))
        (Complex.exp ((t : ℂ) * w) * w) t :=
      h1.cexp
    have h3 : HasDerivAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * w) w t :=
      h1.const_add 1
    have h4 : HasDerivAt γ (Complex.exp ((t : ℂ) * w) * w - w) t := h2.sub h3
    have heq : Complex.exp ((t : ℂ) * w) * w - w = w * (Complex.exp ((t : ℂ) * w) - 1) := by ring
    rw [heq] at h4
    exact h4.hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 := by
    intro t ht
    have htre : ((t : ℂ) * w).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hre
    have hexp : ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ ‖(t : ℂ) * w‖ := by
      have h0 := norm_exp_sub_exp_le_of_re_nonpos htre (show (0 : ℂ).re ≤ 0 by norm_num)
      simpa [Complex.exp_zero] using h0
    rw [norm_mul]
    calc ‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖
        ≤ ‖w‖ * ‖(t : ℂ) * w‖ := mul_le_mul_of_nonneg_left hexp (norm_nonneg w)
      _ = ‖w‖ * (|t| * ‖w‖) := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖w‖ * (1 * ‖w‖) := by
          gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
      _ = ‖w‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ1 : γ 1 = Complex.exp (z - 1) - z := by simp [γ, w]
  rw [hγ1, hγ0, sub_zero] at hmvt
  simpa [w, hsq] using hmvt

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha_i : ‖a i‖ ≤ 1 := ha i (Finset.mem_insert_self i t)
    have hb_t : ‖∏ j ∈ t, b j‖ ≤ 1 := by
      calc ‖∏ j ∈ t, b j‖ = ∏ j ∈ t, ‖b j‖ := norm_prod _ _
        _ ≤ ∏ _j ∈ t, (1 : ℝ) :=
          Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j hj => hb j (Finset.mem_insert_of_mem hj))
        _ = 1 := by simp
    have hsplit : a i * ∏ j ∈ t, a j - b i * ∏ j ∈ t, b j =
        (a i - b i) * ∏ j ∈ t, b j + a i * (∏ j ∈ t, a j - ∏ j ∈ t, b j) := by ring
    rw [hsplit]
    calc ‖(a i - b i) * ∏ j ∈ t, b j + a i * (∏ j ∈ t, a j - ∏ j ∈ t, b j)‖
        ≤ ‖(a i - b i) * ∏ j ∈ t, b j‖ + ‖a i * (∏ j ∈ t, a j - ∏ j ∈ t, b j)‖ := norm_add_le _ _
      _ = ‖a i - b i‖ * ‖∏ j ∈ t, b j‖ + ‖a i‖ * ‖∏ j ∈ t, a j - ∏ j ∈ t, b j‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a i - b i‖ * 1 + 1 * ‖∏ j ∈ t, a j - ∏ j ∈ t, b j‖ := by
          gcongr
      _ ≤ ‖a i - b i‖ + ∑ j ∈ t, ‖a j - b j‖ := by
          have := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
                     (fun j hj => hb j (Finset.mem_insert_of_mem hj))
          linarith

/- ### Part 3: Multiplicative Folner Box `Phi K` and Geometric Average Vanishing -/

def primesLE (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter Nat.Prime

noncomputable def evalBox (K : ℕ) (e : primesLE K → Fin K) : ℕ :=
  ∏ p : primesLE K, p.1 ^ (K + 1 + (e p).val)

noncomputable def Phi (K : ℕ) : Finset ℕ :=
  Finset.univ.image (evalBox K)

lemma evalBox_pos (K : ℕ) (e : primesLE K → Fin K) : 0 < evalBox K e := by
  unfold evalBox
  refine Finset.prod_pos (fun p _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _)

lemma Phi_pos (K : ℕ) {Q : ℕ} (hQ : Q ∈ Phi K) : 1 ≤ Q := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hQ
  exact evalBox_pos K e

lemma Phi_nonempty {K : ℕ} (hK : 1 ≤ K) : (Phi K).Nonempty := by
  refine ⟨evalBox K (fun _ => ⟨0, hK⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma factorization_evalBox (K : ℕ) (e : primesLE K → Fin K) (q : ℕ) :
    (evalBox K e).factorization q =
      if hq : q ∈ primesLE K then K + 1 + (e ⟨q, hq⟩).val else 0 := by
  unfold evalBox
  have hne : ∀ p ∈ (Finset.univ : Finset (primesLE K)), p.1 ^ (K + 1 + (e p).val) ≠ 0 := by
    intro p _
    exact (pow_pos (Finset.mem_filter.mp p.2).2.pos _).ne'
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ p : primesLE K,
      (p.1 ^ (K + 1 + (e p).val)).factorization q =
        if p.1 = q then K + 1 + (e p).val else 0 := by
    intro p
    have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization]
    by_cases hpq : p.1 = q
    · subst hpq; simp
    · simp [hpq]
  simp_rw [hterm]
  by_cases hq : q ∈ primesLE K
  · rw [dif_pos hq]
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro p _ hpne
      have : p.1 ≠ q := fun h => hpne (Subtype.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dif_neg hq]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    have : p.1 ≠ q := fun h => hq (h ▸ p.2)
    simp [this]

lemma evalBox_injective (K : ℕ) : Function.Injective (evalBox K) := by
  intro e₁ e₂ h
  funext p
  have hf := congrArg (fun n => n.factorization p.1) h
  rw [factorization_evalBox, factorization_evalBox, dif_pos p.2, dif_pos p.2] at hf
  simp only [Subtype.coe_eta] at hf
  have hval : (e₁ p).val = (e₂ p).val := by omega
  exact Fin.ext hval

lemma prime_dvd_of_mem_Phi {K p Q : ℕ} (hQ : Q ∈ Phi K) (hp : p.Prime) (hpK : p ≤ K) :
    p ∣ Q := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hQ
  have hmem : p ∈ primesLE K := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpK⟩, hp⟩
  have hfac : 0 < (evalBox K e).factorization p := by
    rw [factorization_evalBox, dif_pos hmem]; omega
  exact Nat.dvd_of_factorization_pos hfac.ne'

lemma dvd_of_mem_Phi {K q Q : ℕ} (hq : 0 < q) (hqK : q ≤ K) (hQ : Q ∈ Phi K) :
    q ∣ Q := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hQ
  rw [← Nat.factorization_le_iff_dvd hq.ne' (evalBox_pos K e).ne']
  intro p
  by_cases hpd : p ∣ q
  · by_cases hp : p.Prime
    · have hpq : p ≤ q := Nat.le_of_dvd hq hpd
      have hmem : p ∈ primesLE K :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpq.trans hqK⟩, hp⟩
      rw [factorization_evalBox, dif_pos hmem]
      have hpow : p ^ q.factorization p ≤ q :=
        Nat.le_of_dvd hq (Nat.ordProj_dvd q p)
      have hle : q.factorization p ≤ p ^ q.factorization p :=
        le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
          (Nat.pow_le_pow_left hp.two_le _)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime q hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

/-- Multiplicative average over `Phi K` of any completely multiplicative unit-modulus function `g`
with `g p₀ ≠ 1` at some prime `p₀ ≤ K` is bounded by `2 / (K * ‖g p₀ - 1‖)`. -/
lemma norm_avg_Phi_le {K p₀ : ℕ} (hK : 1 ≤ K) (hp₀ : p₀.Prime) (hp₀K : p₀ ≤ K)
    (g : ℕ → ℂ) (hgnorm : ∀ r : ℕ, 0 < r → ‖g r‖ = 1)
    (hgmul : ∀ r s : ℕ, 0 < r → 0 < s → g (r * s) = g r * g s)
    (hgne : g p₀ ≠ 1) :
    ‖((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, g Q‖ ≤ 2 / ((K : ℝ) * ‖g p₀ - 1‖) := by
  have hg1 : g 1 = 1 := by
    have h := hgmul 1 1 one_pos one_pos
    have hne : g 1 ≠ 0 := by intro h0; have := hgnorm 1 one_pos; simp [h0] at this
    simpa using mul_left_cancel₀ hne (by simpa using h.symm)
  have hgpow : ∀ r : ℕ, 0 < r → ∀ m : ℕ, g (r ^ m) = g r ^ m := by
    intro r hr m
    induction m with
    | zero => simpa using hg1
    | succ m ih => rw [pow_succ, pow_succ, hgmul (r ^ m) r (pow_pos hr m) hr, ih]
  have hgprod : ∀ (s : Finset (primesLE K)) (f : primesLE K → ℕ),
      (∀ i ∈ s, 0 < f i) → g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hg1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hpos_t : 0 < ∏ j ∈ t, f j := Finset.prod_pos (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      rw [hgmul (f i) (∏ j ∈ t, f j) (hf i (Finset.mem_insert_self i t)) hpos_t,
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
  have hcard : (Phi K).card = K ^ (primesLE K).card := by
    unfold Phi
    rw [Finset.card_image_of_injective _ (evalBox_injective K), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hsum : ∑ Q ∈ Phi K, g Q =
      ∏ p : primesLE K, ∑ j : Fin K, g p.1 ^ (K + 1 + j.val) := by
    unfold Phi
    rw [Finset.sum_image (fun a _ b _ h => evalBox_injective K h)]
    have hrew : ∀ e : primesLE K → Fin K,
        g (evalBox K e) = ∏ p : primesLE K, g p.1 ^ (K + 1 + (e p).val) := by
      intro e
      unfold evalBox
      rw [hgprod _ _ (fun p _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _)]
      refine Finset.prod_congr rfl (fun p _ => hgpow p.1 (Finset.mem_filter.mp p.2).2.pos _)
    simp_rw [hrew]
    exact (Fintype.prod_sum (fun (p : primesLE K) (j : Fin K) => g p.1 ^ (K + 1 + j.val))).symm
  rw [hcard, hsum]
  have havg_eq : (((K ^ (primesLE K).card : ℕ) : ℂ)⁻¹ *
      ∏ p : primesLE K, ∑ j : Fin K, g p.1 ^ (K + 1 + j.val)) =
      ∏ p : primesLE K, ((K : ℂ)⁻¹ * ∑ j : Fin K, g p.1 ^ (K + 1 + j.val)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Nat.cast_pow, inv_pow]
  rw [havg_eq, norm_prod]
  let p₀' : primesLE K := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₀.pos, hp₀K⟩, hp₀⟩⟩
  have hle1 : ∀ p : primesLE K, ‖(K : ℂ)⁻¹ * ∑ j : Fin K, g p.1 ^ (K + 1 + j.val)‖ ≤ 1 := by
    intro p
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hKpos : (0 : ℝ) < K := by positivity
    rw [inv_mul_le_iff₀ hKpos, mul_one]
    calc ‖∑ j : Fin K, g p.1 ^ (K + 1 + j.val)‖
        ≤ ∑ j : Fin K, ‖g p.1 ^ (K + 1 + j.val)‖ := norm_sum_le _ _
      _ = ∑ _j : Fin K, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_pow, hgnorm p.1 (Finset.mem_filter.mp p.2).2.pos, one_pow]
      _ = (K : ℝ) := by simp
  have hprod_le : ∏ p : primesLE K, ‖(K : ℂ)⁻¹ * ∑ j : Fin K, g p.1 ^ (K + 1 + j.val)‖ ≤
      ‖(K : ℂ)⁻¹ * ∑ j : Fin K, g p₀'.1 ^ (K + 1 + j.val)‖ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀')]
    have hrest : ∏ p ∈ Finset.univ.erase p₀',
        ‖(K : ℂ)⁻¹ * ∑ j : Fin K, g p.1 ^ (K + 1 + j.val)‖ ≤ 1 := by
      calc ∏ p ∈ Finset.univ.erase p₀', ‖(K : ℂ)⁻¹ * ∑ j : Fin K, g p.1 ^ (K + 1 + j.val)‖
          ≤ ∏ _p ∈ Finset.univ.erase p₀', (1 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => hle1 p)
        _ = 1 := by simp
    nlinarith [norm_nonneg ((K : ℂ)⁻¹ * ∑ j : Fin K, g p₀'.1 ^ (K + 1 + j.val))]
  have hgeom : ‖(K : ℂ)⁻¹ * ∑ j : Fin K, g p₀ ^ (K + 1 + j.val)‖ ≤ 2 / ((K : ℝ) * ‖g p₀ - 1‖) := by
    have hsub_ne : g p₀ - 1 ≠ 0 := sub_ne_zero.mpr hgne
    have hnorm_pos : 0 < ‖g p₀ - 1‖ := norm_pos_iff.mpr hsub_ne
    have hKpos : (0 : ℝ) < K := by positivity
    have hsum_range : ∑ j : Fin K, g p₀ ^ (K + 1 + j.val) =
        g p₀ ^ (K + 1) * ∑ j ∈ Finset.range K, g p₀ ^ j := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => by rw [pow_add])
    have hmul_geom : (∑ j ∈ Finset.range K, g p₀ ^ j) * (g p₀ - 1) = g p₀ ^ K - 1 :=
      geom_sum_mul (g p₀) K
    have hnorm_sum : ‖∑ j ∈ Finset.range K, g p₀ ^ j‖ * ‖g p₀ - 1‖ ≤ 2 := by
      rw [← norm_mul, hmul_geom]
      calc ‖g p₀ ^ K - 1‖ ≤ ‖g p₀ ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hgnorm p₀ hp₀.pos, one_pow, norm_one]
        _ = 2 := by norm_num
    rw [hsum_range, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
      hgnorm p₀ hp₀.pos, one_pow, one_mul]
    rw [inv_mul_le_iff₀ hKpos]
    have hmul_cancel : (K : ℝ) * (2 / ((K : ℝ) * ‖g p₀ - 1‖)) = 2 / ‖g p₀ - 1‖ := by
      field_simp
    rw [hmul_cancel, le_div_iff₀ hnorm_pos]
    exact hnorm_sum
  exact le_trans hprod_le hgeom

/- ### Part 4: Modular Residue Counting in `Icc 1 N` -/

/-- For `d ≥ 1` and `r < d`, the number of `n ∈ Icc 1 N` with `n % d = r` lies in `[N/d, N/d + 1]`. -/
lemma card_mod_Icc_bounds (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    N / d ≤ ((Finset.Icc 1 N).filter (fun n => n % d = r)).card ∧
    ((Finset.Icc 1 N).filter (fun n => n % d = r)).card ≤ N / d + 1 := by
  let r' : ℕ := if r = 0 then d else r
  have hr'_pos : 1 ≤ r' := by dsimp [r']; split_ifs <;> omega
  have hr'_le : r' ≤ d := by dsimp [r']; split_ifs <;> omega
  have hr'_mod : r' % d = r := by
    dsimp [r']
    split_ifs with h0
    · subst h0; exact Nat.mod_self d
    · exact Nat.mod_eq_of_lt hr
  have hiff : ∀ n : ℕ, n ∈ (Finset.Icc 1 N).filter (fun n => n % d = r) ↔
      ∃ j : ℕ, n = j * d + r' ∧ j * d + r' ≤ N := by
    intro n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hmod⟩
      refine ⟨(n - r') / d, ?_, ?_⟩
      · have hle : r' ≤ n := by
          by_cases h0 : r = 0
          · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (h0 ▸ hmod)
            have : d ≤ n := Nat.le_of_dvd (by omega) hdvd
            simp [r', h0, this]
          · have hlt : r ≤ n := by
              have := Nat.mod_le n d; omega
            simp [r', h0, hlt]
        have hsub : (n - r') % d = 0 := by
          have : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
          have hr'd : d ∣ n - r' := by
            by_cases h0 : r = 0
            · simp only [r', if_pos h0]
              have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (h0 ▸ hmod)
              exact Nat.dvd_sub hdvd dvd_rfl
            · simp only [r', if_neg h0]
              refine ⟨n / d, ?_⟩
              omega
          exact Nat.mod_eq_zero_of_dvd hr'd
        have hdiv := Nat.div_add_mod (n - r') d
        rw [hsub, add_zero] at hdiv
        rw [Nat.mul_comm]
        omega
      · have hle : r' ≤ n := by
          by_cases h0 : r = 0
          · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (h0 ▸ hmod)
            have : d ≤ n := Nat.le_of_dvd (by omega) hdvd
            simp [r', h0, this]
          · have hlt : r ≤ n := by have := Nat.mod_le n d; omega
            simp [r', h0, hlt]
        have hsub : (n - r') % d = 0 := by
          by_cases h0 : r = 0
          · simp only [r', if_pos h0]
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero (h0 ▸ hmod)) dvd_rfl)
          · simp only [r', if_neg h0]
            exact Nat.mod_eq_zero_of_dvd ⟨n / d, by have := Nat.div_add_mod n d; omega⟩
        have hdiv := Nat.div_add_mod (n - r') d
        rw [hsub, add_zero] at hdiv
        rw [Nat.mul_comm]
        omega
    · rintro ⟨j, rfl, hle⟩
      refine ⟨⟨by omega, hle⟩, ?_⟩
      rw [Nat.mul_comm, Nat.mul_add_mod, hr'_mod]
  let f : ℕ → ℕ := fun j => j * d + r'
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    have : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd this
  constructor
  · have hsub : (Finset.range (N / d)).image f ⊆ (Finset.Icc 1 N).filter (fun n => n % d = r) := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      rw [Finset.mem_range] at hj
      rw [hiff]
      refine ⟨j, rfl, ?_⟩
      have h1 : (j + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hj
      have h2 : (N / d) * d ≤ N := Nat.div_mul_le_self N d
      have h3 : j * d + r' ≤ (j + 1) * d := by rw [Nat.add_mul, one_mul]; omega
      omega
    calc N / d = (Finset.range (N / d)).card := (Finset.card_range _).symm
      _ = ((Finset.range (N / d)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.Icc 1 N).filter (fun n => n % d = r)).card := Finset.card_le_card hsub
  · have hsub : (Finset.Icc 1 N).filter (fun n => n % d = r) ⊆ (Finset.range (N / d + 1)).image f := by
      intro n hn
      obtain ⟨j, rfl, hle⟩ := (hiff n).mp hn
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      have hj : j * d ≤ N := by omega
      have : j ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hj
      omega
    calc ((Finset.Icc 1 N).filter (fun n => n % d = r)).card
        ≤ ((Finset.range (N / d + 1)).image f).card := Finset.card_le_card hsub
      _ = (Finset.range (N / d + 1)).card := Finset.card_image_of_injective _ hf_inj
      _ = N / d + 1 := Finset.card_range _

/-- When `Coprime d Q` and `0 < d`, `d ∣ Q * n + 1` is a single residue class modulo `d`. -/
lemma exists_unique_mod_dvd_mul_add_one {Q d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d Q) :
    ∃ r < d, ∀ n : ℕ, d ∣ Q * n + 1 ↔ n % d = r := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime Q d).mpr hcop.symm
  let r0 : ZMod d := -((u⁻¹ : (ZMod d)ˣ) : ZMod d)
  refine ⟨r0.val, r0.val_lt, fun n => ?_⟩
  have h1 : d ∣ Q * n + 1 ↔ ((Q * n + 1 : ℕ) : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff (Q * n + 1) d).symm
  rw [h1]
  push_cast
  have hu_mul : ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * (Q : ZMod d) = 1 := by
    rw [← hu]; exact_mod_cast u.inv_mul
  have hu_mul' : (Q : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
    rw [← hu]; exact_mod_cast u.mul_inv
  have h2 : (Q : ZMod d) * (n : ZMod d) + 1 = 0 ↔ (n : ZMod d) = r0 := by
    constructor
    · intro h
      have h' : (Q : ZMod d) * (n : ZMod d) = -1 := eq_neg_of_add_eq_zero_left h
      have hmul := congrArg (fun x : ZMod d => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * x) h'
      rw [← mul_assoc, hu_mul, one_mul, mul_neg, mul_one] at hmul
      exact hmul
    · intro h
      rw [h]
      dsimp only [r0]
      rw [mul_neg, hu_mul', neg_add_cancel]
  rw [h2]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at hv
  · intro h
    have : ((n % d : ℕ) : ZMod d) = (r0.val : ZMod d) := by rw [h]
    rw [ZMod.natCast_mod, ZMod.natCast_zmod_val] at this
    exact this

/-- Core residue count error bound: `|#{n ∈ Icc 1 N : d ∣ Q*n + 1} - N / d| ≤ 1`. -/
lemma abs_card_dvd_mul_add_one_sub_div_le_one (N Q d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime d Q) :
    |(((Finset.Icc 1 N).filter (fun n => d ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  obtain ⟨r, hr, hiff⟩ := exists_unique_mod_dvd_mul_add_one hd hcop
  have hfilt : (Finset.Icc 1 N).filter (fun n => d ∣ Q * n + 1) =
      (Finset.Icc 1 N).filter (fun n => n % d = r) :=
    Finset.filter_congr (fun n _ => hiff n)
  rw [hfilt]
  obtain ⟨hlo, hhi⟩ := card_mod_Icc_bounds N d r hd hr
  have hd_pos : (0 : ℝ) < d := by positivity
  have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self N d
  have hq_gt : (N : ℝ) / (d : ℝ) - 1 < ((N / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
    have : N < (N / d + 1) * d := by
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.mod_lt N hd
      rw [Nat.add_mul, one_mul, Nat.mul_comm d] at *
      omega
    exact_mod_cast this
  have hlo' : ((N / d : ℕ) : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n => n % d = r)).card : ℝ) := by
    exact_mod_cast hlo
  have hhi' : (((Finset.Icc 1 N).filter (fun n => n % d = r)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

lemma card_dvd_mul_add_one_le (N Q d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime d Q) :
    (((Finset.Icc 1 N).filter (fun n => d ∣ Q * n + 1)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
  have h := (abs_le.mp (abs_card_dvd_mul_add_one_sub_div_le_one N Q d hd hcop)).2
  linarith

lemma card_dvd_mul_add_one_le_one_of_lt (N Q d : ℕ) (hd : N < d) (hcop : Nat.Coprime d Q) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ Q * n + 1)).card ≤ 1 := by
  obtain ⟨r, hr, hiff⟩ := exists_unique_mod_dvd_mul_add_one (by omega) hcop
  have hfilt : (Finset.Icc 1 N).filter (fun n => d ∣ Q * n + 1) =
      (Finset.Icc 1 N).filter (fun n => n % d = r) :=
    Finset.filter_congr (fun n _ => hiff n)
  rw [hfilt]
  have hhi := (card_mod_Icc_bounds N d r (by omega) hr).2
  have hzero : N / d = 0 := Nat.div_eq_of_lt hd
  omega

/- ### Part 5: Elementary 2-Variable Turan-Kubilius Variance on `Q * n + 1` -/

/-- Exact Turan-Kubilius `L^2` bound for the additive prime sum over `P_small = (K, y]`. -/
lemma turan_kubilius_L2 (N Q : ℕ) (P : Finset ℕ) (c : ℕ → ℂ)
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p Q)
    (hP_le : ∀ p ∈ P, p ≤ N)
    (hc_le : ∀ p ∈ P, ‖c p‖ ≤ 2) :
    ∑ n ∈ Finset.Icc 1 N,
      ‖(∑ p ∈ P.filter (fun p => p ∣ Q * n + 1), c p) - (∑ p ∈ P, c p / (p : ℂ))‖ ^ 2 ≤
      2 * (N : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) + 12 * ((P.card : ℝ) ^ 2) := by
  -- Rewrite the inner difference as ∑ p ∈ P, c p * (I_p n - 1/p)
  let I : ℕ → ℕ → ℝ := fun p n => if p ∣ Q * n + 1 then 1 else 0
  have hrew : ∀ n ∈ Finset.Icc 1 N,
      (∑ p ∈ P.filter (fun p => p ∣ Q * n + 1), c p) - (∑ p ∈ P, c p / (p : ℂ)) =
        ∑ p ∈ P, c p * (((I p n - 1 / (p : ℝ)) : ℝ) : ℂ) := by
    intro n _
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp [I]
    split_ifs <;> push_cast <;> ring
  have hnormSq : ∀ n ∈ Finset.Icc 1 N,
      ‖∑ p ∈ P, c p * (((I p n - 1 / (p : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
        (∑ p ∈ P, ∑ r ∈ P,
          (c p * star (c r)).re * ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ)))) := by
    intro n _
    have hmul_star : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    have hre : ‖∑ p ∈ P, c p * (((I p n - 1 / (p : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
        ((∑ p ∈ P, c p * (((I p n - 1 / (p : ℝ)) : ℝ) : ℂ)) *
          star (∑ r ∈ P, c r * (((I r n - 1 / (r : ℝ)) : ℝ) : ℂ))).re :=
      hmul_star _
    rw [hre, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hcomm' : c p * (((I p n - 1 / (p : ℝ)) : ℝ) : ℂ) *
        ((starRingEnd ℂ) (c r) * (((I r n - 1 / (r : ℝ)) : ℝ) : ℂ)) =
        (c p * (starRingEnd ℂ) (c r)) * ((((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcomm', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc ∑ n ∈ Finset.Icc 1 N,
        ‖(∑ p ∈ P.filter (fun p => p ∣ Q * n + 1), c p) - (∑ p ∈ P, c p / (p : ℂ))‖ ^ 2
      = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P, ∑ r ∈ P,
          (c p * star (c r)).re * ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ))) := by
        refine Finset.sum_congr rfl (fun n hn => by rw [hrew n hn, hnormSq n hn])
    _ = ∑ p ∈ P, ∑ r ∈ P,
          (c p * star (c r)).re *
            ∑ n ∈ Finset.Icc 1 N, ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => by rw [Finset.mul_sum])
    _ ≤ ∑ p ∈ P, ∑ r ∈ P,
          (if p = r then 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else 12) := by
        refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun r hr => ?_))
        have hp_pr := hP_prime p hp
        have hr_pr := hP_prime r hr
        have hp_pos : 0 < p := hp_pr.pos
        have hr_pos : 0 < r := hr_pr.pos
        have hsum_I : ∀ d : ℕ, ∑ n ∈ Finset.Icc 1 N, I d n =
            (((Finset.Icc 1 N).filter (fun n => d ∣ Q * n + 1)).card : ℝ) := by
          intro d; simp [I]
        by_cases hpr : p = r
        · subst hpr
          rw [if_pos rfl]
          have hre_diag : (c p * star (c p)).re = ‖c p‖ ^ 2 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
          rw [hre_diag]
          have hsq : ∀ n ∈ Finset.Icc 1 N,
              (I p n - 1 / (p : ℝ)) * (I p n - 1 / (p : ℝ)) =
                (1 - 2 / (p : ℝ)) * I p n + 1 / ((p : ℝ) ^ 2) := by
            intro n _; dsimp [I]; split_ifs <;> ring
          rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_I p,
            Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have hcnt := card_dvd_mul_add_one_le N Q p hp_pos (hP_cop p hp)
          have h12 : 0 ≤ 1 - 2 / (p : ℝ) := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            rw [sub_nonneg, div_le_one (by positivity)]; exact this
          have hbound : (1 - 2 / (p : ℝ)) *
              (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ) +
              (N : ℝ) * (1 / (p : ℝ) ^ 2) ≤ 2 * (N : ℝ) / (p : ℝ) := by
            have hstep : (1 - 2 / (p : ℝ)) *
                (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ) ≤
                (1 - 2 / (p : ℝ)) * ((N : ℝ) / (p : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hcnt h12
            have hp_le_N : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hP_le p hp
            have h1_le : (1 : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have hp_ne : (p : ℝ) ≠ 0 := by positivity
            have h2p : 0 ≤ (N : ℝ) / (p : ℝ) ^ 2 := by positivity
            have h3p : 0 ≤ 2 / (p : ℝ) := by positivity
            have halg : (1 - 2 / (p : ℝ)) * ((N : ℝ) / (p : ℝ) + 1) + (N : ℝ) * (1 / (p : ℝ) ^ 2) =
                (N : ℝ) / (p : ℝ) + 1 - 2 / (p : ℝ) - (N : ℝ) / (p : ℝ) ^ 2 := by
              field_simp; ring
            have h2Np : 2 * (N : ℝ) / (p : ℝ) = (N : ℝ) / (p : ℝ) + (N : ℝ) / (p : ℝ) := by ring
            linarith
          have hnn : 0 ≤ ‖c p‖ ^ 2 := sq_nonneg _
          calc ‖c p‖ ^ 2 * ((1 - 2 / (p : ℝ)) *
                (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ) +
                (N : ℝ) * (1 / (p : ℝ) ^ 2))
              ≤ ‖c p‖ ^ 2 * (2 * (N : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left hbound hnn
            _ = 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) := by ring
        · rw [if_neg hpr]
          have hcop_pr : Nat.Coprime p r := (Nat.coprime_primes hp_pr hr_pr).mpr hpr
          have hprod_I : ∀ n : ℕ, I p n * I r n = I (p * r) n := by
            intro n; dsimp [I]
            by_cases h1 : p ∣ Q * n + 1 <;> by_cases h2 : r ∣ Q * n + 1
            · simp [h1, h2, hcop_pr.mul_dvd_of_dvd_of_dvd h1 h2]
            · have : ¬ p * r ∣ Q * n + 1 := fun h => h2 (dvd_trans (dvd_mul_left r p) h)
              simp [h1, h2, this]
            · have : ¬ p * r ∣ Q * n + 1 := fun h => h1 (dvd_trans (dvd_mul_right p r) h)
              simp [h1, h2, this]
            · have : ¬ p * r ∣ Q * n + 1 := fun h => h1 (dvd_trans (dvd_mul_right p r) h)
              simp [h1, h2, this]
          have hexp : ∑ n ∈ Finset.Icc 1 N, ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ))) =
              ((((Finset.Icc 1 N).filter (fun n => p * r ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / ((p * r : ℕ) : ℝ)) -
              (1 / (r : ℝ)) * ((((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / (p : ℝ)) -
              (1 / (p : ℝ)) * ((((Finset.Icc 1 N).filter (fun n => r ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / (r : ℝ)) := by
            have hterm : ∀ n ∈ Finset.Icc 1 N,
                (I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ)) =
                  I (p * r) n - (1 / (r : ℝ)) * I p n - (1 / (p : ℝ)) * I r n +
                    (1 / (p : ℝ)) * (1 / (r : ℝ)) := by
              intro n _; rw [← hprod_I n]; ring
            rw [Finset.sum_congr rfl hterm]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_I,
              Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast
            field_simp
            ring
          have herr_pr := abs_card_dvd_mul_add_one_sub_div_le_one N Q (p * r)
            (Nat.mul_pos hp_pos hr_pos) ((hP_cop p hp).mul_left (hP_cop r hr))
          have herr_p := abs_card_dvd_mul_add_one_sub_div_le_one N Q p hp_pos (hP_cop p hp)
          have herr_r := abs_card_dvd_mul_add_one_sub_div_le_one N Q r hr_pos (hP_cop r hr)
          have habs_sum : |∑ n ∈ Finset.Icc 1 N, ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ)))| ≤ 3 := by
            rw [hexp]
            have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp_pr.one_lt.le) (by positivity)
            have h1r : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr_pr.one_lt.le) (by positivity)
            set e_pr : ℝ := (((Finset.Icc 1 N).filter (fun n => p * r ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / ((p * r : ℕ) : ℝ)
            set e_p : ℝ := (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / (p : ℝ)
            set e_r : ℝ := (((Finset.Icc 1 N).filter (fun n => r ∣ Q * n + 1)).card : ℝ) - (N : ℝ) / (r : ℝ)
            have htri1 : |e_pr - (1 / (r : ℝ)) * e_p - (1 / (p : ℝ)) * e_r| ≤
                |e_pr - (1 / (r : ℝ)) * e_p| + |(1 / (p : ℝ)) * e_r| := abs_sub _ _
            have htri2 : |e_pr - (1 / (r : ℝ)) * e_p| ≤ |e_pr| + |(1 / (r : ℝ)) * e_p| := abs_sub _ _
            have hmul_p : |(1 / (r : ℝ)) * e_p| = (1 / (r : ℝ)) * |e_p| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have hmul_r : |(1 / (p : ℝ)) * e_r| = (1 / (p : ℝ)) * |e_r| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            nlinarith [herr_pr, herr_p, herr_r, abs_nonneg e_p, abs_nonneg e_r]
          have hre_bd : |(c p * star (c r)).re| ≤ 4 := by
            calc |(c p * star (c r)).re| ≤ ‖c p * star (c r)‖ := Complex.abs_re_le_norm _
              _ = ‖c p‖ * ‖c r‖ := by rw [norm_mul, norm_star]
              _ ≤ 2 * 2 := mul_le_mul (hc_le p hp) (hc_le r hr) (norm_nonneg _) (by norm_num)
              _ = 4 := by norm_num
          calc (c p * star (c r)).re * ∑ n ∈ Finset.Icc 1 N, ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ)))
              ≤ |(c p * star (c r)).re * ∑ n ∈ Finset.Icc 1 N, ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ)))| := le_abs_self _
            _ = |(c p * star (c r)).re| * |∑ n ∈ Finset.Icc 1 N, ((I p n - 1 / (p : ℝ)) * (I r n - 1 / (r : ℝ)))| := abs_mul _ _
            _ ≤ 4 * 3 := mul_le_mul hre_bd habs_sum (abs_nonneg _) (by norm_num)
            _ = 12 := by norm_num
    _ ≤ 2 * (N : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) + 12 * ((P.card : ℝ) ^ 2) := by
        have hsplit : ∀ p ∈ P,
            ∑ r ∈ P, (if p = r then 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else (12 : ℝ)) ≤
              2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) + 12 * (P.card : ℝ) := by
          intro p hp
          calc ∑ r ∈ P, (if p = r then 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else (12 : ℝ))
              ≤ ∑ r ∈ P, ((if p = r then 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else 0) + (12 : ℝ)) := by
                refine Finset.sum_le_sum (fun r _ => ?_)
                split_ifs <;> linarith
            _ = (∑ r ∈ P, if p = r then 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else 0) +
                ∑ _r ∈ P, (12 : ℝ) := Finset.sum_add_distrib
            _ = 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) + 12 * (P.card : ℝ) := by
                rw [Finset.sum_ite_eq P p, if_pos hp, Finset.sum_const, nsmul_eq_mul]; ring
        calc ∑ p ∈ P, ∑ r ∈ P, (if p = r then 2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else (12 : ℝ))
            ≤ ∑ p ∈ P, (2 * (N : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) + 12 * (P.card : ℝ)) :=
              Finset.sum_le_sum hsplit
          _ = 2 * (N : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) + 12 * ((P.card : ℝ) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              ring

/- ### Part 6: Full Linear Concentration Along `Q * n + 1` (FKM Proposition 2.4 / KMPT21 Lemma 2.5) -/

/-- Telescoping bound `∑_{m ∈ Ioc K M} 1 / m^2 ≤ 1 / K` for `1 ≤ K`. -/
lemma sum_inv_sq_Ioc_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Ioc K M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  by_cases hKM : M ≤ K
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have htelesc : ∀ d : ℕ,
        ∑ m ∈ Finset.Ioc K (K + d), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          1 / (K : ℝ) - 1 / ((K + d : ℕ) : ℝ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hins : Finset.Ioc K (K + (d + 1)) = insert (K + d + 1) (Finset.Ioc K (K + d)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), ih]
        push_cast; ring
    have hM : M = K + (M - K) := by omega
    calc ∑ m ∈ Finset.Ioc K M, (1 : ℝ) / ((m : ℝ) ^ 2)
        ≤ ∑ m ∈ Finset.Ioc K M, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hm1 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            linarith
          have hsub : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
            field_simp; ring
          rw [hsub]
          refine one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos) ?_
          nlinarith
      _ = 1 / (K : ℝ) - 1 / (M : ℝ) := by
          conv_lhs => rw [hM]
          rw [htelesc (M - K), ← hM]
      _ ≤ 1 / (K : ℝ) := by
          have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
          linarith

/-- Factorization expansion of a function completely multiplicative on numbers coprime to `q`. -/
lemma mult_eq_prod_primeFactors {q : ℕ} (h : ℕ → ℂ)
    (h1 : h 1 = 1)
    (hmul : ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r q → Nat.Coprime s q → h (r * s) = h r * h s)
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m q) :
    h m = ∏ p ∈ m.primeFactors, h p ^ (m.factorization p) := by
  have hpow : ∀ p : ℕ, 0 < p → Nat.Coprime p q → ∀ e : ℕ, h (p ^ e) = h p ^ e := by
    intro p hp hpc e
    induction e with
    | zero => simpa using h1
    | succ e ih =>
      rw [pow_succ, pow_succ, hmul (p ^ e) p (pow_pos hp e) hp (hpc.pow_left e) hpc, ih]
  have hprod : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ i ∈ s, 0 < f i ∧ Nat.Coprime (f i) q) →
      h (∏ i ∈ s, f i) = ∏ i ∈ s, h (f i) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hi' := hf i (Finset.mem_insert_self i t)
      have ht_pos : 0 < ∏ j ∈ t, f j :=
        Finset.prod_pos (fun j hj => (hf j (Finset.mem_insert_of_mem hj)).1)
      have ht_cop : Nat.Coprime (∏ j ∈ t, f j) q :=
        Nat.Coprime.prod_left (fun j hj => (hf j (Finset.mem_insert_of_mem hj)).2)
      rw [hmul _ _ hi'.1 ht_pos hi'.2 ht_cop,
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
  have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm.ne'
    simpa [Finsupp.prod] using this
  conv_lhs => rw [← hfac]
  rw [hprod m.primeFactors (fun p => p ^ m.factorization p)]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact hpow p hp_pr.pos (hcop.coprime_dvd_left hp_dvd) _
  · intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨pow_pos hp_pr.pos _, (hcop.coprime_dvd_left hp_dvd).pow_left _⟩

/-- Tail of the pretentious distance series above `K`. -/
noncomputable def distTail (q : ℕ) (h : ℕ → ℂ) (K : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0

/-- Partial prime sum `F(K, N) = ∑_{K < p ≤ N} (h p - 1) / p`. -/
noncomputable def Fsum (h : ℕ → ℂ) (K N : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Ioc K N).filter Nat.Prime, (h p - 1) / (p : ℂ)

/-- Helper: `∑_{p ∈ (y, N]} 1/p ≤ 23` when `y = sqrt(sqrt N)` and `4 ≤ y`, `16 ≤ N`. -/
lemma sum_inv_prime_med_le_23 {N : ℕ} (hN16 : 16 ≤ N) (hy4 : 4 ≤ Nat.sqrt (Nat.sqrt N)) :
    ∑ p ∈ (Finset.Ioc (Nat.sqrt (Nat.sqrt N)) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 23 := by
  set y := Nat.sqrt (Nat.sqrt N)
  have hy_sq_le_sqrt : y * y ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
  have hy4_le_N : y ^ 4 ≤ N := by
    have h1 := Nat.sqrt_le N
    have h2 : y ^ 4 = (y * y) * (y * y) := by ring
    rw [h2]
    exact le_trans (Nat.mul_le_mul hy_sq_le_sqrt hy_sq_le_sqrt) h1
  have hy_le_N : y ≤ N := by
    have : y ≤ y ^ 4 := Nat.le_self_pow (by decide) y
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hexp2 : Real.exp 2 ≤ 16 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ ≤ 3 * 3 := mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
        _ ≤ 16 := by norm_num
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) (le_trans hexp2 h16)
  have hN_lt_2y4 : N ≤ (2 * y) ^ 4 := by
    have hs1 : Nat.sqrt N < (y + 1) * (y + 1) := Nat.lt_succ_sqrt (Nat.sqrt N)
    have hs2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    have hs1' : Nat.sqrt N + 1 ≤ (y + 1) * (y + 1) := hs1
    have h2y : y + 1 ≤ 2 * y := by omega
    have hmul1 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ ((y + 1) * (y + 1)) * ((y + 1) * (y + 1)) :=
      Nat.mul_le_mul hs1' hs1'
    have hmul2 : ((y + 1) * (y + 1)) * ((y + 1) * (y + 1)) ≤ ((2 * y) * (2 * y)) * ((2 * y) * (2 * y)) := by
      have := Nat.mul_le_mul h2y h2y
      exact Nat.mul_le_mul this this
    have hpow : ((2 * y) * (2 * y)) * ((2 * y) * (2 * y)) = (2 * y) ^ 4 := by ring
    omega
  have hlogN_le_8logy : Real.log (N : ℝ) ≤ 8 * Real.log (y : ℝ) := by
    have h2y_le_y2 : (2 * y : ℝ) ≤ (y : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
      nlinarith
    have hN_le_y8 : (N : ℝ) ≤ (y : ℝ) ^ 8 := by
      calc (N : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ 4 := by exact_mod_cast hN_lt_2y4
        _ = (2 * (y : ℝ)) ^ 4 := by push_cast; ring
        _ ≤ ((y : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h2y_le_y2 4
        _ = (y : ℝ) ^ 8 := by ring
    have hlg := Real.log_le_log hN_pos hN_le_y8
    rw [Real.log_pow] at hlg
    simpa using hlg
  have h1 := sum_inv_prime_Ioc_le y N (by omega) hy_le_N
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog4_le : Real.log 4 ≤ 1.4 := by
    have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hnum : Real.log 4 * (2 + Real.log (N : ℝ)) ≤ 23 * Real.log (y : ℝ) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith
    calc Real.log 4 * (2 + Real.log (N : ℝ))
        ≤ 1.4 * (2 * Real.log (N : ℝ)) := by nlinarith
      _ ≤ 1.4 * (2 * (8 * Real.log (y : ℝ))) := by nlinarith
      _ = 22.4 * Real.log (y : ℝ) := by ring
      _ ≤ 23 * Real.log (y : ℝ) := by nlinarith
  have hdiv : Real.log 4 * (2 + Real.log (N : ℝ)) / Real.log (y : ℝ) ≤ 23 :=
    (div_le_iff₀ hlogy_pos).mpr hnum
  linarith

/-- Helper: Cauchy-Schwarz bound on `∑_{p ∈ P_med} ‖h p - 1‖ / p ≤ 7 * √D`. -/
lemma sum_norm_sub_one_div_le {D : ℝ} (hD : 0 ≤ D) (P : Finset ℕ) (h : ℕ → ℂ)
    (hnorm : ∀ p ∈ P, ‖h p‖ = 1)
    (hinv : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 23)
    (hdist : ∑ p ∈ P, (1 - (h p).re) / (p : ℝ) ≤ D) :
    ∑ p ∈ P, ‖h p - 1‖ / (p : ℝ) ≤ 7 * Real.sqrt D := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun p => ‖h p - 1‖ / Real.sqrt (p : ℝ))
    (fun p => 1 / Real.sqrt (p : ℝ))
  have hlhs : ∑ p ∈ P, (‖h p - 1‖ / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) =
      ∑ p ∈ P, ‖h p - 1‖ / (p : ℝ) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)]
  have hrhs1 : ∑ p ∈ P, (‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 2 * D := by
    calc ∑ p ∈ P, (‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2
        = 2 * ∑ p ∈ P, (1 - (h p).re) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p hp => ?_)
          rw [div_pow, Real.sq_sqrt (by positivity),
              norm_sub_one_sq_of_norm_eq_one (hnorm p hp)]
          ring
      _ ≤ 2 * D := by linarith
  have hrhs2 : ∑ p ∈ P, (1 / Real.sqrt (p : ℝ)) ^ 2 ≤ 23 := by
    calc ∑ p ∈ P, (1 / Real.sqrt (p : ℝ)) ^ 2
        = ∑ p ∈ P, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_congr rfl (fun p _ => by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)])
      _ ≤ 23 := hinv
  rw [hlhs] at hcs
  have hsq : (∑ p ∈ P, ‖h p - 1‖ / (p : ℝ)) ^ 2 ≤ (7 * Real.sqrt D) ^ 2 := by
    calc (∑ p ∈ P, ‖h p - 1‖ / (p : ℝ)) ^ 2
        ≤ (2 * D) * 23 :=
          le_trans hcs (mul_le_mul hrhs1 hrhs2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
      _ ≤ 49 * D := by linarith
      _ = (7 * Real.sqrt D) ^ 2 := by rw [mul_pow, Real.sq_sqrt hD]; norm_num
  have hnn1 : 0 ≤ ∑ p ∈ P, ‖h p - 1‖ / (p : ℝ) :=
    Finset.sum_nonneg (fun _ _ => div_nonneg (norm_nonneg _) (by positivity))
  nlinarith [Real.sqrt_nonneg D]

/-- Helper: swap order of summation over `n ∈ Icc 1 N` and `p ∈ P`. -/
lemma swap_sum_filter_dvd (N Q : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) (rel : ℕ → ℕ → Prop)
    [DecidableRel rel] :
    ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P.filter (fun p => rel p (Q * n + 1)), g p =
      ∑ p ∈ P, g p * (((Finset.Icc 1 N).filter (fun n => rel p (Q * n + 1))).card : ℝ) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Helper: pointwise bound comparing `h (Q*n+1)` with `exp (u (Q*n+1))`. -/
lemma conc_piece12_pointwise {q K Q N y : ℕ} (hQ : 1 ≤ Q) (hqQ : q ∣ Q)
    (hpQ : ∀ p : ℕ, p.Prime → (p ∣ Q ↔ p ≤ K))
    (hKy : K < y) (hyN : y ≤ N)
    (h : ℕ → ℂ) (hh1 : h 1 = 1)
    (hp_norm : ∀ p : ℕ, p.Prime → K < p → ‖h p‖ = 1)
    (hmul : ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r q → Nat.Coprime s q → h (r * s) = h r * h s)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    let P_small := (Finset.Ioc K y).filter Nat.Prime
    let P_med := (Finset.Ioc y N).filter Nat.Prime
    let P_big := (Finset.Ioc N (Q * N + 1)).filter Nat.Prime
    let S_all := (Finset.Ioc K (Q * N + 1)).filter Nat.Prime
    let u := fun m => ∑ p ∈ P_small.filter (fun p => p ∣ m), (h p - 1)
    ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ ≤
      (∑ p ∈ P_small.filter (fun p => p ∣ Q * n + 1), 2 * (1 - (h p).re)) +
      (∑ p ∈ P_med.filter (fun p => p ∣ Q * n + 1), ‖h p - 1‖) +
      (∑ _p ∈ S_all.filter (fun p => p ^ 2 ∣ Q * n + 1), (2 : ℝ)) +
      (∑ _p ∈ P_big.filter (fun p => p ∣ Q * n + 1), (2 : ℝ)) := by
  intro P_small P_med P_big S_all u
  set m := Q * n + 1
  have hm_pos : 0 < m := by omega
  have hm_cop_Q : Nat.Coprime m Q := by simp [m, Nat.coprime_comm]
  have hm_cop_q : Nat.Coprime m q := hm_cop_Q.coprime_dvd_right hqQ
  have hp_re_le : ∀ p : ℕ, p.Prime → K < p → (h p).re ≤ 1 := fun p hp hpK => by
    linarith [Complex.re_le_norm (h p), hp_norm p hp hpK]
  have hm_pf_sub : m.primeFactors ⊆ S_all := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hnotQ : ¬ p ∣ Q := fun hQ' => by
      have := Nat.dvd_gcd hdvd hQ'
      rw [hm_cop_Q.gcd_eq_one] at this
      exact hpr.not_dvd_one this
    have hpK : K < p := by
      by_contra hle; push Not at hle
      exact hnotQ ((hpQ p hpr).mpr hle)
    have hple : p ≤ Q * N + 1 := by
      have hnN := (Finset.mem_Icc.mp hn).2
      have : p ≤ m := Nat.le_of_dvd hm_pos hdvd
      have : m ≤ Q * N + 1 := by
        dsimp [m]; exact Nat.add_le_add_right (Nat.mul_le_mul_left Q hnN) 1
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpK, hple⟩, hpr⟩
  have hh_prod : h m = ∏ p ∈ S_all, if p ∣ m then h p ^ (m.factorization p) else 1 := by
    rw [mult_eq_prod_primeFactors h hh1 hmul hm_pos hm_cop_q]
    symm
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpS, hdvd⟩
      exact ⟨(Finset.mem_filter.mp hpS).2, hdvd, hm_pos.ne'⟩
    · rintro ⟨hpr, hdvd, _⟩
      exact ⟨hm_pf_sub (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hm_pos.ne'⟩), hdvd⟩
  have hexp_prod : Complex.exp (u m) =
      ∏ p ∈ S_all, if p ≤ y ∧ p ∣ m then Complex.exp (h p - 1) else 1 := by
    dsimp only [u]
    rw [Complex.exp_sum]
    symm
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, P_small, S_all, Finset.mem_Ioc]
    have hy_le_QN : y ≤ Q * N + 1 := by
      have : N ≤ Q * N := Nat.le_mul_of_pos_left N hQ
      omega
    constructor
    · rintro ⟨⟨⟨hKp, _⟩, hpr⟩, hpy, hdvd⟩
      exact ⟨⟨⟨hKp, hpy⟩, hpr⟩, hdvd⟩
    · rintro ⟨⟨⟨hKp, hpy⟩, hpr⟩, hdvd⟩
      exact ⟨⟨⟨hKp, le_trans hpy hy_le_QN⟩, hpr⟩, hpy, hdvd⟩
  rw [hh_prod, hexp_prod]
  have ha_le : ∀ p ∈ S_all, ‖if p ∣ m then h p ^ (m.factorization p) else (1 : ℂ)‖ ≤ 1 := by
    intro p hp
    split_ifs
    · have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      rw [norm_pow, hp_norm p hpr (Finset.mem_Ioc.mp hIoc).1, one_pow]
    · simp
  have hb_le : ∀ p ∈ S_all, ‖if p ≤ y ∧ p ∣ m then Complex.exp (h p - 1) else (1 : ℂ)‖ ≤ 1 := by
    intro p hp
    split_ifs
    · have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      exact norm_exp_sub_one_le_one (hp_re_le p hpr (Finset.mem_Ioc.mp hIoc).1)
    · simp
  have hmain_prod := norm_prod_sub_prod_le S_all _ _ ha_le hb_le
  have hpt : ∀ p ∈ S_all,
      ‖(if p ∣ m then h p ^ (m.factorization p) else 1) -
        (if p ≤ y ∧ p ∣ m then Complex.exp (h p - 1) else 1)‖ ≤
        (if p ∈ P_small ∧ p ∣ m then 2 * (1 - (h p).re) else 0) +
        (if p ∈ P_med ∧ p ∣ m then ‖h p - 1‖ else 0) +
        (if p ^ 2 ∣ m then (2 : ℝ) else 0) +
        (if p ∈ P_big ∧ p ∣ m then (2 : ℝ) else 0) := by
    intro p hp
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hpK : K < p := (Finset.mem_Ioc.mp hIoc).1
    have hpQN : p ≤ Q * N + 1 := (Finset.mem_Ioc.mp hIoc).2
    have hre_le := hp_re_le p hpr hpK
    have hnm := hp_norm p hpr hpK
    set t1 : ℝ := if p ∈ P_small ∧ p ∣ m then 2 * (1 - (h p).re) else 0
    set t2 : ℝ := if p ∈ P_med ∧ p ∣ m then ‖h p - 1‖ else 0
    set t3 : ℝ := if p ^ 2 ∣ m then (2 : ℝ) else 0
    set t4 : ℝ := if p ∈ P_big ∧ p ∣ m then (2 : ℝ) else 0
    have hnn1 : 0 ≤ t1 := by dsimp [t1]; split_ifs <;> linarith
    have hnn2 : 0 ≤ t2 := by dsimp [t2]; split_ifs; exact norm_nonneg _; exact le_rfl
    have hnn3 : 0 ≤ t3 := by dsimp [t3]; split_ifs <;> norm_num
    have hnn4 : 0 ≤ t4 := by dsimp [t4]; split_ifs <;> norm_num
    by_cases hdvd : p ∣ m
    · have hfac_pos : 1 ≤ m.factorization p := hpr.dvd_iff_one_le_factorization hm_pos.ne' |>.mp hdvd
      by_cases hsq : p ^ 2 ∣ m
      · have htri : ‖(if p ∣ m then h p ^ m.factorization p else 1) -
            (if p ≤ y ∧ p ∣ m then Complex.exp (h p - 1) else 1)‖ ≤ 2 := by
          rw [if_pos hdvd]
          calc ‖h p ^ m.factorization p - (if p ≤ y ∧ p ∣ m then Complex.exp (h p - 1) else 1)‖
              ≤ ‖h p ^ m.factorization p‖ + ‖if p ≤ y ∧ p ∣ m then Complex.exp (h p - 1) else (1 : ℂ)‖ :=
                norm_sub_le _ _
            _ ≤ 1 + 1 := by
                rw [norm_pow, hnm, one_pow]
                gcongr
                split_ifs
                · exact norm_exp_sub_one_le_one hre_le
                · simp
            _ = 2 := by norm_num
        have ht3 : t3 = 2 := if_pos hsq
        linarith
      · have hfac_eq1 : m.factorization p = 1 := by
          have hlt : m.factorization p < 2 := by
            by_contra hge; push Not at hge
            exact hsq ((hpr.pow_dvd_iff_le_factorization hm_pos.ne').mpr hge)
          omega
        by_cases hpy : p ≤ y
        · have hmem : p ∈ P_small := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpK, hpy⟩, hpr⟩
          have ht1 : t1 = 2 * (1 - (h p).re) := if_pos ⟨hmem, hdvd⟩
          rw [if_pos hdvd, if_pos ⟨hpy, hdvd⟩, hfac_eq1, pow_one]
          have hsub := norm_exp_sub_one_sub_le hnm
          rw [norm_sub_rev] at hsub
          linarith
        · by_cases hpN : p ≤ N
          · have hmem : p ∈ P_med := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpN⟩, hpr⟩
            have ht2 : t2 = ‖h p - 1‖ := if_pos ⟨hmem, hdvd⟩
            rw [if_pos hdvd, if_neg (fun h' => hpy h'.1), hfac_eq1, pow_one]
            linarith
          · have hmem : p ∈ P_big := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpQN⟩, hpr⟩
            have ht4 : t4 = 2 := if_pos ⟨hmem, hdvd⟩
            rw [if_pos hdvd, if_neg (fun h' => hpy h'.1), hfac_eq1, pow_one]
            have hle2 : ‖h p - 1‖ ≤ 2 := by
              calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by rw [hnm, norm_one]; norm_num
            linarith
    · rw [if_neg hdvd, if_neg (fun h' => hdvd h'.2), sub_self, norm_zero]
      linarith
  have hsum_pt := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib] at hsum_pt
  have hP_small_sub : P_small ⊆ S_all := fun p hp => by
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hy_le_QN : y ≤ Q * N + 1 := by have := Nat.le_mul_of_pos_left N hQ; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hIoc).1,
      le_trans (Finset.mem_Ioc.mp hIoc).2 hy_le_QN⟩, hpr⟩
  have hP_med_sub : P_med ⊆ S_all := fun p hp => by
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hN_le_QN : N ≤ Q * N + 1 := by have := Nat.le_mul_of_pos_left N hQ; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_trans hKy (Finset.mem_Ioc.mp hIoc).1,
      le_trans (Finset.mem_Ioc.mp hIoc).2 hN_le_QN⟩, hpr⟩
  have hP_big_sub : P_big ⊆ S_all := fun p hp => by
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨lt_trans (lt_of_lt_of_le hKy hyN) (Finset.mem_Ioc.mp hIoc).1,
       (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
  have hs1 : ∑ p ∈ S_all, (if p ∈ P_small ∧ p ∣ m then 2 * (1 - (h p).re) else 0) =
      ∑ p ∈ P_small.filter (fun p => p ∣ m), 2 * (1 - (h p).re) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hP_small_sub h1, h1, h2⟩⟩
  have hs2 : ∑ p ∈ S_all, (if p ∈ P_med ∧ p ∣ m then ‖h p - 1‖ else 0) =
      ∑ p ∈ P_med.filter (fun p => p ∣ m), ‖h p - 1‖ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hP_med_sub h1, h1, h2⟩⟩
  have hs3 : ∑ p ∈ S_all, (if p ^ 2 ∣ m then (2 : ℝ) else 0) =
      ∑ p ∈ S_all.filter (fun p => p ^ 2 ∣ m), (2 : ℝ) := by
    rw [← Finset.sum_filter]
  have hs4 : ∑ p ∈ S_all, (if p ∈ P_big ∧ p ∣ m then (2 : ℝ) else 0) =
      ∑ p ∈ P_big.filter (fun p => p ∣ m), (2 : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hP_big_sub h1, h1, h2⟩⟩
  rw [hs1, hs2, hs3, hs4] at hsum_pt
  exact le_trans hmain_prod hsum_pt

/-- Helper: bound for prime squares `p^2 ∣ Q*n+1` averaged over `n ∈ Icc 1 N`. -/
lemma conc_termC_bound {K Q N : ℕ} (hK : 2 ≤ K) (hQ : 1 ≤ Q) (hN16 : 16 ≤ N)
    (hp_cop_Q : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p Q)
    (hN2 : 2 * Real.sqrt ((Q : ℝ) + 1) / Real.sqrt (N : ℝ) ≤ 1 / (3 * (K : ℝ))) :
    let S_all := (Finset.Ioc K (Q * N + 1)).filter Nat.Prime
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ∑ _p ∈ S_all.filter (fun p => p ^ 2 ∣ Q * n + 1), (2 : ℝ) ≤ 4 / (K : ℝ) + 1 / (3 * (K : ℝ)) := by
  intro S_all
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [swap_sum_filter_dvd N Q S_all (fun _ => (2 : ℝ)) (fun p m => p ^ 2 ∣ m)]
  let S_sq_lo := S_all.filter (fun p => p ≤ Nat.sqrt N)
  let S_sq_hi := S_all.filter (fun p => Nat.sqrt N < p ∧ p ≤ Nat.sqrt (Q * N + 1))
  have hsplit : ∑ p ∈ S_all, (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ) =
      (∑ p ∈ S_sq_lo, (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ)) +
      (∑ p ∈ S_sq_hi, (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ)) := by
    have hzero : ∀ p ∈ S_all, Nat.sqrt (Q * N + 1) < p →
        ((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card = 0 := by
      intro p _ hpgt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn hdvd
      have hnN := (Finset.mem_Icc.mp hn).2
      have hle : p ^ 2 ≤ Q * n + 1 := Nat.le_of_dvd (by omega) hdvd
      have hQN : Q * n + 1 ≤ Q * N + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left Q hnN) 1
      have hsq_le : p ≤ Nat.sqrt (Q * N + 1) :=
        Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans hle hQN)
      omega
    have hsub_sum : ∑ p ∈ S_all, (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ) =
        ∑ p ∈ S_all.filter (fun p => p ≤ Nat.sqrt (Q * N + 1)),
          (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
      have hgt : Nat.sqrt (Q * N + 1) < p := by
        simp only [Finset.mem_filter, hp, true_and] at hnot; omega
      simp [hzero p hp hgt]
    rw [hsub_sum]
    have hunion : S_all.filter (fun p => p ≤ Nat.sqrt (Q * N + 1)) = S_sq_lo ∪ S_sq_hi := by
      ext p
      simp only [S_sq_lo, S_sq_hi, Finset.mem_union, Finset.mem_filter]
      have hN_le_QN : Nat.sqrt N ≤ Nat.sqrt (Q * N + 1) :=
        Nat.sqrt_le_sqrt (by have := Nat.le_mul_of_pos_left N hQ; omega)
      constructor
      · rintro ⟨hp, hle⟩
        by_cases h : p ≤ Nat.sqrt N
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega, hle⟩
      · rintro (⟨hp, h⟩ | ⟨hp, _, hle⟩)
        · exact ⟨hp, le_trans h hN_le_QN⟩
        · exact ⟨hp, hle⟩
    have hdisj : Disjoint S_sq_lo S_sq_hi := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2.1
      omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit, mul_add]
  have hlo : (N : ℝ)⁻¹ * ∑ p ∈ S_sq_lo,
      (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ) ≤ 4 / (K : ℝ) := by
    calc (N : ℝ)⁻¹ * ∑ p ∈ S_sq_lo,
          (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ)
        ≤ (N : ℝ)⁻¹ * ∑ p ∈ S_sq_lo, (2 : ℝ) * (2 * (N : ℝ) / ((p : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (inv_nonneg.mpr hN_pos.le)
          have hpS := (Finset.mem_filter.mp hp).1
          have hp_sq := (Finset.mem_filter.mp hp).2
          have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hpS
          have hcnt := card_dvd_mul_add_one_le N Q (p ^ 2) (pow_pos hpr.pos 2)
            ((hp_cop_Q p hpr (Finset.mem_Ioc.mp hIoc).1).pow_left 2)
          have hp2N : p ^ 2 ≤ N := by
            have := Nat.mul_le_mul hp_sq hp_sq
            have hle := Nat.sqrt_le N
            have : p * p = p ^ 2 := by ring
            omega
          have hp2N' : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hp2N
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have h1 : (1 : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
          push_cast at hcnt
          linarith [show 2 * (N : ℝ) / (p : ℝ) ^ 2 = (N : ℝ) / (p : ℝ) ^ 2 + (N : ℝ) / (p : ℝ) ^ 2 by ring]
      _ = 4 * ∑ p ∈ S_sq_lo, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => by field_simp; ring)
      _ ≤ 4 * ∑ m ∈ Finset.Ioc K (Nat.sqrt N), (1 : ℝ) / ((m : ℝ) ^ 2) := by
          gcongr
          intro p hp
          have hpS := (Finset.mem_filter.mp hp).1
          have hp_sq := (Finset.mem_filter.mp hp).2
          exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hpS).1).1, hp_sq⟩
      _ ≤ 4 * (1 / (K : ℝ)) := by gcongr; exact sum_inv_sq_Ioc_le K (Nat.sqrt N) (by omega)
      _ = 4 / (K : ℝ) := by ring
  have hhi : (N : ℝ)⁻¹ * ∑ p ∈ S_sq_hi,
      (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ) ≤ 1 / (3 * (K : ℝ)) := by
    have hcard_hi : (S_sq_hi.card : ℝ) ≤ Real.sqrt ((Q : ℝ) + 1) * Real.sqrt (N : ℝ) := by
      have hsub : S_sq_hi ⊆ Finset.Icc 1 (Nat.sqrt (Q * N + 1)) := fun p hp => by
        have hpS := (Finset.mem_filter.mp hp).1
        have hle := (Finset.mem_filter.mp hp).2.2
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpS).2.pos, hle⟩
      have hc1 : S_sq_hi.card ≤ Nat.sqrt (Q * N + 1) := by
        calc S_sq_hi.card ≤ (Finset.Icc 1 (Nat.sqrt (Q * N + 1))).card := Finset.card_le_card hsub
          _ = Nat.sqrt (Q * N + 1) := by simp
      have hsq_le : ((Nat.sqrt (Q * N + 1) : ℕ) : ℝ) ^ 2 ≤ ((Q : ℝ) + 1) * (N : ℝ) := by
        have h1 : (Nat.sqrt (Q * N + 1)) * (Nat.sqrt (Q * N + 1)) ≤ Q * N + 1 := Nat.sqrt_le _
        have h2 : Q * N + 1 ≤ (Q + 1) * N := by rw [Nat.add_mul, one_mul]; omega
        have h3 : (Nat.sqrt (Q * N + 1)) ^ 2 ≤ (Q + 1) * N := by
          have : (Nat.sqrt (Q * N + 1)) ^ 2 = (Nat.sqrt (Q * N + 1)) * (Nat.sqrt (Q * N + 1)) := by ring
          omega
        exact_mod_cast h3
      calc (S_sq_hi.card : ℝ) ≤ (Nat.sqrt (Q * N + 1) : ℝ) := by exact_mod_cast hc1
        _ = Real.sqrt ((Nat.sqrt (Q * N + 1) : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (((Q : ℝ) + 1) * (N : ℝ)) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt ((Q : ℝ) + 1) * Real.sqrt (N : ℝ) := Real.sqrt_mul (by positivity) _
    calc (N : ℝ)⁻¹ * ∑ p ∈ S_sq_hi,
          (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ)
        ≤ (N : ℝ)⁻¹ * ∑ _p ∈ S_sq_hi, (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (inv_nonneg.mpr hN_pos.le)
          have hpS := (Finset.mem_filter.mp hp).1
          have hpgt := (Finset.mem_filter.mp hp).2.1
          have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hpS
          have hN_lt_p2 : N < p ^ 2 := by
            have h1 := Nat.lt_succ_sqrt N
            rw [Nat.succ_eq_add_one] at h1
            have h2 : Nat.sqrt N + 1 ≤ p := hpgt
            have h3 := Nat.mul_le_mul h2 h2
            have h4 : p * p = p ^ 2 := by ring
            omega
          have hle1 := card_dvd_mul_add_one_le_one_of_lt N Q (p ^ 2) hN_lt_p2
            ((hp_cop_Q p hpr (Finset.mem_Ioc.mp hIoc).1).pow_left 2)
          have hle1' : (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ Q * n + 1)).card : ℝ) ≤ 1 := by
            exact_mod_cast hle1
          linarith
      _ = (N : ℝ)⁻¹ * ((S_sq_hi.card : ℝ) * 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ)⁻¹ * ((Real.sqrt ((Q : ℝ) + 1) * Real.sqrt (N : ℝ)) * 2) := by gcongr
      _ = 2 * Real.sqrt ((Q : ℝ) + 1) / Real.sqrt (N : ℝ) := by
          have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp
          rw [Real.sq_sqrt hN_pos.le]
      _ ≤ 1 / (3 * (K : ℝ)) := hN2
  linarith

/-- Main linear concentration estimate on `Q * n + 1`:
for fixed `K ≥ max 2 q` and `Q ∈ Phi K` (so `q ∣ Q` and `p ∣ Q ↔ p ≤ K` for primes `p`),
eventually as `N → ∞`, the `L¹`-average of `‖h(Q*n+1) - exp(Fsum h K N)‖` is
at most `25 * √(distTail q h K) + 4 * distTail q h K + 5 / K`. -/
theorem concentration_linear {q K Q : ℕ} (hq : 0 < q) (hK : 2 ≤ K) (hqK : q ≤ K) (hQ : 1 ≤ Q)
    (hqQ : q ∣ Q) (hpQ : ∀ p : ℕ, p.Prime → (p ∣ Q ↔ p ≤ K))
    (h : ℕ → ℂ)
    (hnorm : ∀ r : ℕ, 0 < r → Nat.Coprime r q → ‖h r‖ = 1)
    (hmul : ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r q → Nat.Coprime s q → h (r * s) = h r * h s)
    (hsumm : Summable (fun p : ℕ =>
      if p.Prime ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (Q * n + 1) - Complex.exp (Fsum h K N)‖) ≤
        25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ) := by
  have hh1 : h 1 = 1 := by
    have hmul1 := hmul 1 1 one_pos one_pos (Nat.coprime_one_left q) (Nat.coprime_one_left q)
    have hne : h 1 ≠ 0 := by
      intro h0; have := hnorm 1 one_pos (Nat.coprime_one_left q); simp [h0] at this
    simpa using mul_left_cancel₀ hne (by simpa using hmul1.symm)
  have hp_not_dvd_q : ∀ p : ℕ, p.Prime → K < p → ¬ p ∣ q := by
    intro p hp hpK hdvd; have := Nat.le_of_dvd hq hdvd; omega
  have hp_cop_Q : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p Q := fun p hp hpK =>
    hp.coprime_iff_not_dvd.mpr (fun hdvd => by have := (hpQ p hp).mp hdvd; omega)
  have hp_cop_q : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p q := fun p hp hpK =>
    hp.coprime_iff_not_dvd.mpr (hp_not_dvd_q p hp hpK)
  have hp_norm : ∀ p : ℕ, p.Prime → K < p → ‖h p‖ = 1 := fun p hp hpK =>
    hnorm p hp.pos (hp_cop_q p hp hpK)
  have hp_re_le : ∀ p : ℕ, p.Prime → K < p → (h p).re ≤ 1 := fun p hp hpK => by
    linarith [Complex.re_le_norm (h p), hp_norm p hp hpK]
  have hterm_nn : ∀ p : ℕ,
      0 ≤ (if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) := by
    intro p; split_ifs with hp
    · exact div_nonneg (by linarith [hp_re_le p hp.1 hp.2.1]) (by positivity)
    · exact le_rfl
  have hterm_le : ∀ p : ℕ,
      (if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) ≤
        (if p.Prime ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) := by
    intro p; by_cases h1 : p.Prime ∧ K < p ∧ ¬ p ∣ q
    · simp [h1]
    · rw [if_neg h1]; split_ifs with h2
      · have hcop : Nat.Coprime p q := h2.1.coprime_iff_not_dvd.mpr h2.2
        have hre : (h p).re ≤ 1 := by linarith [Complex.re_le_norm (h p), hnorm p h2.1.pos hcop]
        exact div_nonneg (by linarith) (by positivity)
      · exact le_rfl
  have hsumm_tail : Summable (fun p : ℕ =>
      if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hsumm
  have hD_nn : 0 ≤ distTail q h K := tsum_nonneg hterm_nn
  have hsum_le_D : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ K < p) →
      ∑ p ∈ S, (1 - (h p).re) / (p : ℝ) ≤ distTail q h K := by
    intro S hS
    calc ∑ p ∈ S, (1 - (h p).re) / (p : ℝ)
        = ∑ p ∈ S, if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have ⟨hpr, hgt⟩ := hS p hp
          simp [hpr, hgt, hp_not_dvd_q p hpr hgt]
      _ ≤ distTail q h K := hsumm_tail.sum_le_tsum S (fun p _ => hterm_nn p)
  have htend_log : Tendsto (fun N : ℕ => (2 * Real.log 4 * ((Q : ℝ) + 1)) / Real.log (N : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_sq : Tendsto (fun N : ℕ => 2 * Real.sqrt ((Q : ℝ) + 1) / Real.sqrt (N : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_tk : Tendsto (fun N : ℕ => Real.sqrt (12 / Real.sqrt (N : ℝ)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ => (12 : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hc : Tendsto (fun x : ℝ => Real.sqrt x) (nhds 0) (nhds 0) := by
      simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
    exact hc.comp h0
  have hev1 : ∀ᶠ N : ℕ in atTop,
      (2 * Real.log 4 * ((Q : ℝ) + 1)) / Real.log (N : ℝ) ≤ 1 / (3 * (K : ℝ)) :=
    htend_log.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (3 * (K : ℝ))))
  have hev2 : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt ((Q : ℝ) + 1) / Real.sqrt (N : ℝ) ≤ 1 / (3 * (K : ℝ)) :=
    htend_sq.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (3 * (K : ℝ))))
  have hev3 : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (12 / Real.sqrt (N : ℝ)) ≤ 1 / (3 * (K : ℝ)) :=
    htend_tk.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (3 * (K : ℝ))))
  have hev4 : ∀ᶠ N : ℕ in atTop, (max 4 (K + 1)) ^ 4 ≤ N ∧ 16 ≤ N :=
    eventually_ge_atTop (max ((max 4 (K + 1)) ^ 4) 16) |>.mono (fun N hN =>
      ⟨le_trans (le_max_left _ _) hN, le_trans (le_max_right _ _) hN⟩)
  filter_upwards [hev1, hev2, hev3, hev4] with N hN1 hN2 hN3 ⟨hNy, hN16⟩
  set y : ℕ := Nat.sqrt (Nat.sqrt N)
  have hy_ge_max : max 4 (K + 1) ≤ y := by
    have h1 : (max 4 (K + 1)) ^ 2 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      have : (max 4 (K + 1)) ^ 2 * (max 4 (K + 1)) ^ 2 = (max 4 (K + 1)) ^ 4 := by ring
      omega
    rw [Nat.le_sqrt]
    have : max 4 (K + 1) * max 4 (K + 1) = (max 4 (K + 1)) ^ 2 := by ring
    omega
  have hy4 : 4 ≤ y := le_trans (le_max_left _ _) hy_ge_max
  have hKy : K < y := by have := le_trans (le_max_right _ _) hy_ge_max; omega
  have hy4_le_N : y ^ 4 ≤ N := by
    have h1 := Nat.sqrt_le N
    have h2 := Nat.sqrt_le (Nat.sqrt N)
    have h3 : y ^ 4 = (y * y) * (y * y) := by ring
    rw [h3]
    exact le_trans (Nat.mul_le_mul h2 h2) h1
  have hy_le_N : y ≤ N := by have := Nat.le_self_pow (by decide : 4 ≠ 0) y; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hP_med_inv : ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 23 :=
    sum_inv_prime_med_le_23 hN16 hy4
  let P_small : Finset ℕ := (Finset.Ioc K y).filter Nat.Prime
  let P_med : Finset ℕ := (Finset.Ioc y N).filter Nat.Prime
  let P_big : Finset ℕ := (Finset.Ioc N (Q * N + 1)).filter Nat.Prime
  let S_all : Finset ℕ := (Finset.Ioc K (Q * N + 1)).filter Nat.Prime
  let F_small : ℂ := ∑ p ∈ P_small, (h p - 1) / (p : ℂ)
  let u : ℕ → ℂ := fun m => ∑ p ∈ P_small.filter (fun p => p ∣ m), (h p - 1)
  have hmed_bd : ∑ p ∈ P_med, ‖h p - 1‖ / (p : ℝ) ≤ 7 * Real.sqrt (distTail q h K) :=
    sum_norm_sub_one_div_le hD_nn P_med h
      (fun p hp => by have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp; exact hp_norm p hpr (lt_trans hKy (Finset.mem_Ioc.mp hIoc).1))
      hP_med_inv
      (hsum_le_D P_med (fun p hp => by have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp; exact ⟨hpr, lt_trans hKy (Finset.mem_Ioc.mp hIoc).1⟩))
  have hF_small_re : F_small.re ≤ 0 := by
    dsimp only [F_small]; rw [Complex.re_sum]
    refine Finset.sum_nonpos (fun p hp => ?_)
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hdiv : ((h p - 1) / (p : ℂ)).re = ((h p).re - 1) / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; simp
    rw [hdiv]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hp_re_le p hpr (Finset.mem_Ioc.mp hIoc).1]) (by positivity)
  have hF_full_re : (Fsum h K N).re ≤ 0 := by
    unfold Fsum; rw [Complex.re_sum]
    refine Finset.sum_nonpos (fun p hp => ?_)
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hdiv : ((h p - 1) / (p : ℂ)).re = ((h p).re - 1) / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; simp
    rw [hdiv]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hp_re_le p hpr (Finset.mem_Ioc.mp hIoc).1]) (by positivity)
  have hu_re : ∀ m : ℕ, (u m).re ≤ 0 := fun m => by
    dsimp only [u]; rw [Complex.re_sum]
    refine Finset.sum_nonpos (fun p hp => ?_)
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    simp; linarith [hp_re_le p hpr (Finset.mem_Ioc.mp hIoc).1]
  -- Piece 4
  have hpiece4 : ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖ ≤ 7 * Real.sqrt (distTail q h K) := by
    have hdiff : F_small - Fsum h K N = - ∑ p ∈ P_med, (h p - 1) / (p : ℂ) := by
      have hunion : (Finset.Ioc K N).filter Nat.Prime = P_small ∪ P_med := by
        ext p; simp only [P_small, P_med, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          by_cases hpy : p ≤ y
          · exact Or.inl ⟨⟨h1, hpy⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
        · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
          · exact ⟨⟨h1, le_trans h2 hy_le_N⟩, hpr⟩
          · exact ⟨⟨lt_trans hKy h1, h2⟩, hpr⟩
      have hdisj : Disjoint P_small P_med := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      dsimp only [F_small, Fsum]; rw [hunion, Finset.sum_union hdisj]; ring
    calc ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖
        ≤ ‖F_small - Fsum h K N‖ := norm_exp_sub_exp_le_of_re_nonpos hF_small_re hF_full_re
      _ = ‖∑ p ∈ P_med, (h p - 1) / (p : ℂ)‖ := by rw [hdiff, norm_neg]
      _ ≤ ∑ p ∈ P_med, ‖(h p - 1) / (p : ℂ)‖ := norm_sum_le _ _
      _ = ∑ p ∈ P_med, ‖h p - 1‖ / (p : ℝ) :=
          Finset.sum_congr rfl (fun p _ => by rw [norm_div, Complex.norm_natCast])
      _ ≤ 7 * Real.sqrt (distTail q h K) := hmed_bd
  -- Piece 3
  have hpiece3 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖ ≤
      2 * Real.sqrt (distTail q h K) + 1 / (3 * (K : ℝ)) := by
    have hlip_sum : ∑ n ∈ Finset.Icc 1 N, ‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖ ≤
        ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖ :=
      Finset.sum_le_sum (fun n _ => norm_exp_sub_exp_le_of_re_nonpos (hu_re _) hF_small_re)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
      (fun _ => (1 : ℝ)) (fun n => ‖u (Q * n + 1) - F_small‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one] at hcs
    have htk := turan_kubilius_L2 N Q P_small (fun p => h p - 1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => hp_cop_Q p (Finset.mem_filter.mp hp).2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 hy_le_N)
      (fun p hp => by
        have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hp_norm p hpr (Finset.mem_Ioc.mp hIoc).1, norm_one]; norm_num)
    have hvar1 : ∑ p ∈ P_small, ‖h p - 1‖ ^ 2 / (p : ℝ) ≤ 2 * distTail q h K := by
      calc ∑ p ∈ P_small, ‖h p - 1‖ ^ 2 / (p : ℝ)
          = 2 * ∑ p ∈ P_small, (1 - (h p).re) / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p hp => ?_)
            have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
            rw [norm_sub_one_sq_of_norm_eq_one (hp_norm p hpr (Finset.mem_Ioc.mp hIoc).1)]; ring
        _ ≤ 2 * distTail q h K := by
            gcongr; exact hsum_le_D P_small (fun p hp => by
              have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp; exact ⟨hpr, (Finset.mem_Ioc.mp hIoc).1⟩)
    have hPcard : (P_small.card : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      have hsub : P_small.card ≤ y := by
        calc P_small.card ≤ (Finset.Ioc K y).card := Finset.card_filter_le _ _
          _ = y - K := Nat.card_Ioc K y
          _ ≤ y := Nat.sub_le y K
      have h1 : (P_small.card : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := by
        have : (P_small.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hsub
        nlinarith
      have h2 : ((y : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) := by
        have : (y : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hy4_le_N
        linarith [show ((y : ℝ) ^ 2) ^ 2 = (y : ℝ) ^ 4 by ring]
      calc (P_small.card : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := h1
        _ = Real.sqrt (((y : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h2
    have hL2 : ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖ ^ 2 ≤
        4 * (N : ℝ) * distTail q h K + 12 * Real.sqrt (N : ℝ) := by
      dsimp only [u, F_small]
      have h1 : 2 * (N : ℝ) * ∑ p ∈ P_small, ‖h p - 1‖ ^ 2 / (p : ℝ) ≤ 4 * (N : ℝ) * distTail q h K := by
        nlinarith
      linarith
    have havg_sq : ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖) ^ 2 ≤
        4 * distTail q h K + 12 / Real.sqrt (N : ℝ) := by
      rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
      have hsq_eq : (N : ℝ) ^ 2 * (4 * distTail q h K + 12 / Real.sqrt (N : ℝ)) =
          (N : ℝ) * (4 * (N : ℝ) * distTail q h K + 12 * Real.sqrt (N : ℝ)) := by
        have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        have hmulN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
        field_simp
        nlinarith [hmulN]
      rw [hsq_eq]
      exact le_trans hcs (mul_le_mul_of_nonneg_left hL2 hN_pos.le)
    have hsqrt_le : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖ ≤
        Real.sqrt (4 * distTail q h K + 12 / Real.sqrt (N : ℝ)) := by
      have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖ :=
        mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖
          = Real.sqrt (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖) ^ 2) :=
            (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (4 * distTail q h K + 12 / Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt havg_sq
    have hsqrt_add : Real.sqrt (4 * distTail q h K + 12 / Real.sqrt (N : ℝ)) ≤
        2 * Real.sqrt (distTail q h K) + Real.sqrt (12 / Real.sqrt (N : ℝ)) := by
      have h1 : 4 * distTail q h K + 12 / Real.sqrt (N : ℝ) ≤
          (2 * Real.sqrt (distTail q h K) + Real.sqrt (12 / Real.sqrt (N : ℝ))) ^ 2 := by
        rw [add_sq, mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt (by positivity)]
        have : 0 ≤ 2 * (2 * Real.sqrt (distTail q h K)) * Real.sqrt (12 / Real.sqrt (N : ℝ)) := by positivity
        linarith
      calc Real.sqrt (4 * distTail q h K + 12 / Real.sqrt (N : ℝ))
          ≤ Real.sqrt ((2 * Real.sqrt (distTail q h K) + Real.sqrt (12 / Real.sqrt (N : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (distTail q h K) + Real.sqrt (12 / Real.sqrt (N : ℝ)) := Real.sqrt_sq (by positivity)
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖u (Q * n + 1) - F_small‖ :=
          mul_le_mul_of_nonneg_left hlip_sum (inv_nonneg.mpr hN_pos.le)
      _ ≤ 2 * Real.sqrt (distTail q h K) + Real.sqrt (12 / Real.sqrt (N : ℝ)) :=
          le_trans hsqrt_le hsqrt_add
      _ ≤ 2 * Real.sqrt (distTail q h K) + 1 / (3 * (K : ℝ)) := by linarith
  -- Terms A, B, C, D of Pieces 1 + 2
  have hTermA : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ P_small.filter (fun p => p ∣ Q * n + 1), 2 * (1 - (h p).re) ≤ 4 * distTail q h K := by
    rw [swap_sum_filter_dvd N Q P_small (fun p => 2 * (1 - (h p).re)) (· ∣ ·)]
    calc (N : ℝ)⁻¹ * ∑ p ∈ P_small, 2 * (1 - (h p).re) *
          (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ)
        ≤ (N : ℝ)⁻¹ * ∑ p ∈ P_small, 2 * (1 - (h p).re) * (2 * (N : ℝ) / (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (inv_nonneg.mpr hN_pos.le)
          have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
          have hcnt := card_dvd_mul_add_one_le N Q p hpr.pos (hp_cop_Q p hpr (Finset.mem_Ioc.mp hIoc).1)
          have hpN : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (Finset.mem_Ioc.mp hIoc).2 hy_le_N
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have h1 : (1 : ℝ) ≤ (N : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
          have hnn : 0 ≤ 2 * (1 - (h p).re) := by linarith [hp_re_le p hpr (Finset.mem_Ioc.mp hIoc).1]
          exact mul_le_mul_of_nonneg_left (by linarith [show 2 * (N : ℝ) / (p : ℝ) = (N : ℝ) / (p : ℝ) + (N : ℝ) / (p : ℝ) by ring]) hnn
      _ = 4 * ∑ p ∈ P_small, (1 - (h p).re) / (p : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => by field_simp; ring)
      _ ≤ 4 * distTail q h K := by
          gcongr; exact hsum_le_D P_small (fun p hp => by
            have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp; exact ⟨hpr, (Finset.mem_Ioc.mp hIoc).1⟩)
  have hTermB : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ P_med.filter (fun p => p ∣ Q * n + 1), ‖h p - 1‖ ≤ 14 * Real.sqrt (distTail q h K) := by
    rw [swap_sum_filter_dvd N Q P_med (fun p => ‖h p - 1‖) (· ∣ ·)]
    calc (N : ℝ)⁻¹ * ∑ p ∈ P_med, ‖h p - 1‖ *
          (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ)
        ≤ (N : ℝ)⁻¹ * ∑ p ∈ P_med, ‖h p - 1‖ * (2 * (N : ℝ) / (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (inv_nonneg.mpr hN_pos.le)
          have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
          have hcnt := card_dvd_mul_add_one_le N Q p hpr.pos (hp_cop_Q p hpr (lt_trans hKy (Finset.mem_Ioc.mp hIoc).1))
          have hpN : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have h1 : (1 : ℝ) ≤ (N : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith [show 2 * (N : ℝ) / (p : ℝ) = (N : ℝ) / (p : ℝ) + (N : ℝ) / (p : ℝ) by ring]) (norm_nonneg _)
      _ = 2 * ∑ p ∈ P_med, ‖h p - 1‖ / (p : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => by field_simp)
      _ ≤ 14 * Real.sqrt (distTail q h K) := by linarith
  have hTermC : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ S_all.filter (fun p => p ^ 2 ∣ Q * n + 1), (2 : ℝ) ≤ 4 / (K : ℝ) + 1 / (3 * (K : ℝ)) :=
    conc_termC_bound hK hQ hN16 hp_cop_Q hN2
  have hTermD : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ P_big.filter (fun p => p ∣ Q * n + 1), (2 : ℝ) ≤ 1 / (3 * (K : ℝ)) := by
    rw [swap_sum_filter_dvd N Q P_big (fun _ => (2 : ℝ)) (· ∣ ·)]
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hPbig_card : (P_big.card : ℝ) ≤ Real.log 4 * (((Q : ℝ) + 1) * (N : ℝ)) / Real.log (N : ℝ) := by
      have h1 := card_prime_Ioc_le N (Q * N + 1) (by omega)
      have h2 : ((Q * N + 1 : ℕ) : ℝ) ≤ ((Q : ℝ) + 1) * (N : ℝ) := by
        have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        push_cast; nlinarith
      exact le_trans h1 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num))) hlogN_pos.le)
    calc (N : ℝ)⁻¹ * ∑ p ∈ P_big,
          (2 : ℝ) * (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ)
        ≤ (N : ℝ)⁻¹ * ∑ _p ∈ P_big, (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (inv_nonneg.mpr hN_pos.le)
          have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
          have hgtN : N < p := (Finset.mem_Ioc.mp hIoc).1
          have hle1 := card_dvd_mul_add_one_le_one_of_lt N Q p hgtN
            (hp_cop_Q p hpr (lt_trans (lt_of_lt_of_le hKy hy_le_N) hgtN))
          have hle1' : (((Finset.Icc 1 N).filter (fun n => p ∣ Q * n + 1)).card : ℝ) ≤ 1 := by
            exact_mod_cast hle1
          linarith
      _ = (N : ℝ)⁻¹ * ((P_big.card : ℝ) * 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ)⁻¹ * ((Real.log 4 * (((Q : ℝ) + 1) * (N : ℝ)) / Real.log (N : ℝ)) * 2) := by gcongr
      _ = (2 * Real.log 4 * ((Q : ℝ) + 1)) / Real.log (N : ℝ) := by
          have hlogN_ne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
          field_simp
      _ ≤ 1 / (3 * (K : ℝ)) := hN1
  -- Final assembly
  have hpiece12 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ ≤
      4 * distTail q h K + 14 * Real.sqrt (distTail q h K) + 4 / (K : ℝ) + 2 / (3 * (K : ℝ)) := by
    have hpt_all : ∀ n ∈ Finset.Icc 1 N,
        ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ ≤
          (∑ p ∈ P_small.filter (fun p => p ∣ Q * n + 1), 2 * (1 - (h p).re)) +
          (∑ p ∈ P_med.filter (fun p => p ∣ Q * n + 1), ‖h p - 1‖) +
          (∑ p ∈ S_all.filter (fun p => p ^ 2 ∣ Q * n + 1), (2 : ℝ)) +
          (∑ p ∈ P_big.filter (fun p => p ∣ Q * n + 1), (2 : ℝ)) :=
      fun n hn => conc_piece12_pointwise hQ hqQ hpQ hKy hy_le_N h hh1 hp_norm hmul hn
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ((∑ p ∈ P_small.filter (fun p => p ∣ Q * n + 1), 2 * (1 - (h p).re)) +
             (∑ p ∈ P_med.filter (fun p => p ∣ Q * n + 1), ‖h p - 1‖) +
             (∑ p ∈ S_all.filter (fun p => p ^ 2 ∣ Q * n + 1), (2 : ℝ)) +
             (∑ p ∈ P_big.filter (fun p => p ∣ Q * n + 1), (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_all) (inv_nonneg.mpr hN_pos.le)
      _ = ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P_small.filter (fun p => p ∣ Q * n + 1), 2 * (1 - (h p).re)) +
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P_med.filter (fun p => p ∣ Q * n + 1), ‖h p - 1‖) +
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ S_all.filter (fun p => p ^ 2 ∣ Q * n + 1), (2 : ℝ)) +
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P_big.filter (fun p => p ∣ Q * n + 1), (2 : ℝ)) := by
          simp only [Finset.sum_add_distrib, mul_add]
      _ ≤ 4 * distTail q h K + 14 * Real.sqrt (distTail q h K) + 4 / (K : ℝ) + 2 / (3 * (K : ℝ)) := by
          have h23 : 1 / (3 * (K : ℝ)) + 1 / (3 * (K : ℝ)) = 2 / (3 * (K : ℝ)) := by ring
          linarith [hTermA, hTermB, hTermC, hTermD, h23]
  have hpiece4_avg : (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖ ≤
      7 * Real.sqrt (distTail q h K) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul]
    exact hpiece4
  have htri_all : ∀ n ∈ Finset.Icc 1 N,
      ‖h (Q * n + 1) - Complex.exp (Fsum h K N)‖ ≤
        ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ +
        ‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖ +
        ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖ := fun n _ => by
    calc ‖h (Q * n + 1) - Complex.exp (Fsum h K N)‖
        ≤ ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ +
          ‖Complex.exp (u (Q * n + 1)) - Complex.exp (Fsum h K N)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ +
          (‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖ +
           ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖) := by
          gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by ring
  calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (Q * n + 1) - Complex.exp (Fsum h K N)‖
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖ +
           ‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖ +
           ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum htri_all) (inv_nonneg.mpr hN_pos.le)
    _ = ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (Q * n + 1) - Complex.exp (u (Q * n + 1))‖) +
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖Complex.exp (u (Q * n + 1)) - Complex.exp F_small‖) +
        ((N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, ‖Complex.exp F_small - Complex.exp (Fsum h K N)‖) := by
        simp only [Finset.sum_add_distrib, mul_add]
    _ ≤ 23 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ) := by
        have h3 : 2 / (3 * (K : ℝ)) + 1 / (3 * (K : ℝ)) = 1 / (K : ℝ) := by field_simp; ring
        have h45 : 4 / (K : ℝ) + 1 / (K : ℝ) = 5 / (K : ℝ) := by ring
        linarith [hpiece12, hpiece3, hpiece4_avg, h3, h45]
    _ ≤ 25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ) := by
        linarith [Real.sqrt_nonneg (distTail q h K)]

/- ### Part 7: FKM Lemma 3.2 (Pointwise Non-Archimedean Pretentious Vanishing) & Measure Assembly -/

/-- Exact prime divisibility characterization for elements of `Phi K`. -/
lemma prime_dvd_Phi_iff {K Q p : ℕ} (hQ : Q ∈ Phi K) (hp : p.Prime) :
    p ∣ Q ↔ p ≤ K := by
  constructor
  · intro hdvd
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hQ
    have hfac := hp.dvd_iff_one_le_factorization (evalBox_pos K e).ne' |>.mp hdvd
    rw [factorization_evalBox] at hfac
    split_ifs at hfac with hmem
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    · omega
  · exact prime_dvd_of_mem_Phi hQ hp

/-- For a periodic function `χ (n + q) = χ n` with `q ∣ Q`, `χ (Q * k + 1) = χ 1`. -/
lemma periodic_mul_add_one {q Q : ℕ} (hqQ : q ∣ Q) (χ : ℕ → ℂ)
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (k : ℕ) :
    χ (Q * k + 1) = χ 1 := by
  obtain ⟨c, rfl⟩ := hqQ
  have hstep : ∀ m : ℕ, χ (1 + m * q) = χ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hper, ih]
  have heq : q * c * k + 1 = 1 + (c * k) * q := by ring
  rw [heq, hstep]

lemma norm_cpow_I_mul_nat {r : ℕ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  have hr' : (0 : ℝ) < (r : ℝ) := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr']
  simp

lemma norm_cpow_neg_I_mul_nat {r : ℕ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have hr' : (0 : ℝ) < (r : ℝ) := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr']
  simp

lemma cpow_I_mul_nat_mul {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    ((r * s : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) =
      (r : ℂ) ^ (Complex.I * (t : ℂ)) * (s : ℂ) ^ (Complex.I * (t : ℂ)) := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast r, ← Complex.ofReal_natCast s,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]

lemma cpow_neg_I_mul_nat_mul {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    ((r * s : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      (r : ℂ) ^ (-(Complex.I * (t : ℂ))) * (s : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast r, ← Complex.ofReal_natCast s,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]

lemma star_cpow_I_mul_nat {r : ℕ} (hr : 0 < r) (t : ℝ) :
    star ((r : ℂ) ^ (Complex.I * (t : ℂ))) = (r : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hr_ne,
      Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity), Complex.conj_ofReal]
  ring

lemma cpow_I_mul_mul_neg {r : ℕ} (hr : 0 < r) (t : ℝ) :
    (r : ℂ) ^ (Complex.I * (t : ℂ)) * (r : ℂ) ^ (-(Complex.I * (t : ℂ))) = 1 := by
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Complex.cpow_add _ _ hr_ne, add_neg_cancel, Complex.cpow_zero]

lemma norm_cpow_I_mul_add_one_sub {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (t : ℝ) :
    ‖((Q * k + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) -
      (Q : ℂ) ^ (Complex.I * (t : ℂ)) * (k : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤ |t| / (k : ℝ) := by
  have hQk_pos : (0 : ℝ) < (Q * k : ℕ) := by positivity
  have hQk_ne : ((Q * k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hQ hk).ne'
  have hratio : ((Q * k + 1 : ℕ) : ℝ) = ((Q * k : ℕ) : ℝ) * (1 + 1 / ((Q * k : ℕ) : ℝ)) := by
    push_cast; field_simp
  have hcpow_split : ((Q * k + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) =
      ((Q * k : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
        (((1 + 1 / ((Q * k : ℕ) : ℝ) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) := by
    rw [← Complex.ofReal_natCast (Q * k + 1), hratio, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hQk_pos.le (by positivity), Complex.ofReal_natCast]
  rw [hcpow_split, ← cpow_I_mul_nat_mul hQ hk t, ← mul_sub_one, norm_mul,
      norm_cpow_I_mul_nat (Nat.mul_pos hQ hk) t, one_mul]
  set x : ℝ := 1 / ((Q * k : ℕ) : ℝ)
  have hx_pos : 0 < x := by positivity
  have h1x_pos : (0 : ℝ) < 1 + x := by linarith
  have hexp : (((1 + x : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * ((t * Real.log (1 + x) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h1x_pos.ne'),
        ← Complex.ofReal_log h1x_pos.le]
    congr 1; push_cast; ring
  rw [hexp]
  have hre0 : (Complex.I * ((t * Real.log (1 + x) : ℝ) : ℂ)).re ≤ 0 := by
    simp [Complex.mul_re]
  have hlip := norm_exp_sub_exp_le_of_re_nonpos hre0 (show (0 : ℂ).re ≤ 0 by norm_num)
  rw [Complex.exp_zero, sub_zero, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul] at hlip
  have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x_pos]
  have hx_le : x ≤ 1 / (k : ℝ) := by
    dsimp [x]
    have hkle : (k : ℝ) ≤ ((Q * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left k hQ
    exact one_div_le_one_div_of_le (by positivity) hkle
  calc ‖Complex.exp (Complex.I * ((t * Real.log (1 + x) : ℝ) : ℂ)) - 1‖
      ≤ |t| * |Real.log (1 + x)| := hlip
    _ = |t| * Real.log (1 + x) := by rw [abs_of_nonneg hlog_nn]
    _ ≤ |t| * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left (le_trans hlog_le hx_le) (abs_nonneg t)
    _ = |t| / (k : ℝ) := by ring

/-- Tent weight from `Green23.green_23.R3.H2.R1.H3`. -/
noncomputable def tentW (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
      (δ * (2 * (m : ℝ) * (n : ℝ))))
  else 0

lemma tentW_nonneg (δ : ℝ) (m n : ℕ) : 0 ≤ tentW δ m n := by
  unfold tentW; split_ifs; exact le_max_left _ _; exact le_rfl

lemma tentW_le_one {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) : tentW δ m n ≤ 1 := by
  unfold tentW; split_ifs with h
  · refine max_le zero_le_one ?_
    have hden : 0 < δ * (2 * (m : ℝ) * (n : ℝ)) := by
      have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h.1
      positivity
    have : 0 ≤ |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
        (δ * (2 * (m : ℝ) * (n : ℝ))) := div_nonneg (abs_nonneg _) hden.le
    linarith
  · exact zero_le_one

/-- Single Pythagorean correlation term for modulus `Q`. -/
noncomputable def pythTerm (δ : ℝ) (Q : ℕ) (f : ℕ → ℂ) (m n : ℕ) : ℂ :=
  ((tentW δ m n : ℝ) : ℂ) *
    f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))

/-- Average of `pythTerm` over `m, n ∈ Icc 1 N`. -/
noncomputable def pythAvg (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, pythTerm δ Q f m n

/-- Average of `pythAvg` over `Q ∈ Phi K`. -/
noncomputable def avgPhi (δ : ℝ) (K N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, pythAvg δ Q N f

lemma norm_pythAvg_le_one {δ : ℝ} (hδ : 0 < δ) {Q N : ℕ} (hQ : 1 ≤ Q)
    (f : ℕ → ℂ) (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1) :
    ‖pythAvg δ Q N f‖ ≤ 1 := by
  by_cases hN0 : N = 0
  · subst hN0; simp [pythAvg]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    unfold pythAvg
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2), mul_one]
    calc ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, pythTerm δ Q f m n‖
        ≤ ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 N, pythTerm δ Q f m n‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ‖pythTerm δ Q f m n‖ :=
          Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => ?_))
          unfold pythTerm
          by_cases hnm : 0 < n ∧ n < m
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (tentW_nonneg δ m n), norm_star]
            have h1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := by
              have hlt : Q * n < Q * m + 1 := by
                have := Nat.mul_lt_mul_of_pos_left hnm.2 hQ; omega
              have hsq : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
              omega
            have h2 : 0 < 2 * (Q * m + 1) * (Q * n) := by
              have := Nat.mul_pos hQ hnm.1; positivity
            rw [hnorm _ h1, hnorm _ h2, mul_one, mul_one]
            exact tentW_le_one hδ m n
          · have hz : tentW δ m n = 0 := if_neg hnm
            simp [hz]
      _ = (N : ℝ) ^ 2 := by
          simp [Finset.sum_const, Nat.card_Icc, sq]

lemma norm_avgPhi_le_one {δ : ℝ} (hδ : 0 < δ) {K N : ℕ} (hK : 1 ≤ K)
    (f : ℕ → ℂ) (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1) :
    ‖avgPhi δ K N f‖ ≤ 1 := by
  unfold avgPhi
  have hne : (Phi K).Nonempty := Phi_nonempty hK
  have hcard_pos : (0 : ℝ) < ((Phi K).card : ℝ) := by exact_mod_cast hne.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard_pos, mul_one]
  calc ‖∑ Q ∈ Phi K, pythAvg δ Q N f‖
      ≤ ∑ Q ∈ Phi K, ‖pythAvg δ Q N f‖ := norm_sum_le _ _
    _ ≤ ∑ _Q ∈ Phi K, (1 : ℝ) :=
        Finset.sum_le_sum (fun Q hQ => norm_pythAvg_le_one hδ (Phi_pos K hQ) f hnorm)
    _ = ((Phi K).card : ℝ) := by simp

/-- Change of variables upper bounds for sums over `0 < n < m ≤ N`. -/
lemma sum_Icc_add_le (N : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 0 < n ∧ n < m then g (m + n) else 0) ≤
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * N), g k := by
  calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 0 < n ∧ n < m then g (m + n) else 0)
      ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, g (m + n) := by
        refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => ?_))
        split_ifs; exact le_rfl; exact hg _
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (2 * N), g k := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm' := Finset.mem_Icc.mp hm
        have hrew : ∑ n ∈ Finset.Icc 1 N, g (m + n) =
            ∑ k ∈ (Finset.Icc 1 N).image (fun n => m + n), g k := by
          rw [Finset.sum_image (fun a _ b _ hab => Nat.add_left_cancel hab)]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hg k)
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have hn' := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * N), g k := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

lemma sum_Icc_sub_le (N : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 0 < n ∧ n < m then g (m - n) else 0) ≤
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, g k := by
  calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 0 < n ∧ n < m then g (m - n) else 0)
      ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, g k := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm' := Finset.mem_Icc.mp hm
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn (fun n => m - n)
            (((Finset.Icc 1 N).filter (fun n => 0 < n ∧ n < m) : Finset ℕ) : Set ℕ) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
          dsimp only at hab
          omega
        have hrew : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => 0 < n ∧ n < m), g (m - n) =
            ∑ k ∈ ((Finset.Icc 1 N).filter (fun n => 0 < n ∧ n < m)).image (fun n => m - n), g k :=
          (Finset.sum_image hinj).symm
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hg k)
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, g k := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

lemma sum_Icc_fst_le (N : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 0 < n ∧ n < m then g m else 0) ≤
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, g k := by
  calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if 0 < n ∧ n < m then g m else 0)
      ≤ ∑ m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, g m := by
        refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => ?_))
        split_ifs; exact le_rfl; exact hg _
    _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, g k := by
        simp_rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [← Finset.mul_sum]

/-- Helper: `distTail q h K → 0` as `K → ∞` whenever the full series is summable. -/
lemma tendsto_distTail_zero {q : ℕ} {h : ℕ → ℂ}
    (hsumm : Summable (fun p : ℕ =>
      if p.Prime ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0))
    (hnn : ∀ p : ℕ, 0 ≤ if p.Prime ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) :
    Tendsto (fun K : ℕ => distTail q h K) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun p => if p.Prime ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0
  have htail_eq : ∀ K : ℕ, distTail q h K = (∑' p : ℕ, a p) - ∑ p ∈ Finset.range (K + 1), a p := by
    intro K
    unfold distTail
    have hsplit : (∑' p : ℕ, a p) =
        (∑ p ∈ Finset.range (K + 1), a p) + ∑' p : ℕ, a (p + (K + 1)) :=
      (hsumm.sum_add_tsum_nat_add (K + 1)).symm
    have hshift : ∑' p : ℕ, (if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) =
        ∑' p : ℕ, a (p + (K + 1)) := by
      have hsub : (∑' p : ℕ, if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) =
          (∑ p ∈ Finset.range (K + 1),
            if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) +
          ∑' p : ℕ, (if (p + (K + 1)).Prime ∧ K < p + (K + 1) ∧ ¬ (p + (K + 1)) ∣ q then
            (1 - (h (p + (K + 1))).re) / ((p + (K + 1) : ℕ) : ℝ) else 0) := by
        have hst : Summable (fun p : ℕ =>
            if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) :=
          Summable.of_nonneg_of_le
            (fun p => by
              by_cases h1 : p.Prime ∧ K < p ∧ ¬ p ∣ q
              · have := hnn p; simp [h1] at this ⊢; exact this
              · simp [h1])
            (fun p => by
              by_cases h1 : p.Prime ∧ K < p ∧ ¬ p ∣ q
              · simp [h1]
              · simp only [h1, ↓reduceIte]; exact hnn p)
            hsumm
        exact (hst.sum_add_tsum_nat_add (K + 1)).symm
      rw [hsub]
      have hzero : ∑ p ∈ Finset.range (K + 1),
          (if p.Prime ∧ K < p ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun p hp => by
          have : ¬ K < p := by have := Finset.mem_range.mp hp; omega
          simp [this])
      rw [hzero, zero_add]
      refine tsum_congr (fun p => ?_)
      have hlt : K < p + (K + 1) := by omega
      simp [a, hlt]
    linarith [hsplit, hshift]
  simp_rw [htail_eq]
  have h1 : Tendsto (fun K : ℕ => ∑ p ∈ Finset.range (K + 1), a p) atTop (nhds (∑' p : ℕ, a p)) :=
    (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hsub := (tendsto_const_nhds (x := ∑' p : ℕ, a p)).sub h1
  rwa [sub_self] at hsub

/-- Pointwise non-Archimedean pretentious vanishing along `Phi K` (FKM Lemma 3.2):
for a single pretentious non-Archimedean completely multiplicative unit-modulus `f`,
`limsup_{N → ∞} ‖avgPhi δ K N f‖ → 0` as `K → ∞`. -/
theorem pointwise_pretentious_vanishing {δ : ℝ} (hδ : 0 < δ)
    (f : ℕ → ℂ)
    (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1)
    (hmul : ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    (hnarch : ¬ ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ)))
    (q : ℕ) (χ : ℕ → ℂ) (t : ℝ)
    (hq : 0 < q)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hχnorm : ∀ n : ℕ, 0 < n → Nat.Coprime n q → ‖χ n‖ = 1)
    (hχmul : ∀ r s : ℕ, χ (r * s) = χ r * χ s)
    (hχ1 : χ 1 = 1)
    (hsumm : Summable (fun p : ℕ =>
      if p.Prime ∧ ¬ p ∣ q then
        (1 - (f p * star (χ p) * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)
      else 0)) :
    Tendsto (fun K : ℕ => Filter.limsup (fun N : ℕ => ENNReal.ofReal ‖avgPhi δ K N f‖) atTop)
      atTop (nhds 0) := by
  let h : ℕ → ℂ := fun r => f r * star (χ r) * (r : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let g : ℕ → ℂ := fun r => star (f r) * (r : ℂ) ^ (Complex.I * (t : ℂ))
  have hh_norm : ∀ r : ℕ, 0 < r → Nat.Coprime r q → ‖h r‖ = 1 := fun r hr hcop => by
    dsimp only [h]
    rw [norm_mul, norm_mul, hnorm r hr, norm_star, hχnorm r hr hcop, norm_cpow_neg_I_mul_nat hr t]
    ring
  have hh_mul : ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r q → Nat.Coprime s q →
      h (r * s) = h r * h s := fun r s hr hs _ _ => by
    dsimp only [h]
    rw [hmul r s hr hs, hχmul r s, star_mul', cpow_neg_I_mul_nat_mul hr hs t]
    ring
  have hg_norm : ∀ r : ℕ, 0 < r → ‖g r‖ = 1 := fun r hr => by
    dsimp only [g]; rw [norm_mul, norm_star, hnorm r hr, norm_cpow_I_mul_nat hr t, mul_one]
  have hg_mul : ∀ r s : ℕ, 0 < r → 0 < s → g (r * s) = g r * g s := fun r s hr hs => by
    dsimp only [g]; rw [hmul r s hr hs, star_mul', cpow_I_mul_nat_mul hr hs t]; ring
  -- Since f ∉ Arch, there exists a prime p₀ with g p₀ ≠ 1!
  have hex_prime : ∃ p₀ : ℕ, p₀.Prime ∧ g p₀ ≠ 1 := by
    by_contra hall; push Not at hall
    apply hnarch
    refine ⟨t, fun r hr => ?_⟩
    have hg1 : g 1 = 1 := by
      have hm := hg_mul 1 1 one_pos one_pos
      have hne : g 1 ≠ 0 := by intro h0; have := hg_norm 1 one_pos; simp [h0] at this
      simpa using mul_left_cancel₀ hne (by simpa using hm.symm)
    have hgr : g r = 1 := by
      have := mult_eq_prod_primeFactors (q := 1) g hg1
        (fun a b ha hb _ _ => hg_mul a b ha hb) hr (Nat.coprime_one_right r)
      rw [this]
      refine Finset.prod_eq_one (fun p hp => ?_)
      rw [hall p (Nat.prime_of_mem_primeFactors hp), one_pow]
    have hmul_f : f r * g r = (r : ℂ) ^ (Complex.I * (t : ℂ)) := by
      dsimp [g]
      have hfs : f r * star (f r) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hnorm r hr]; norm_num
      calc f r * (star (f r) * (r : ℂ) ^ (Complex.I * (t : ℂ)))
          = (f r * star (f r)) * (r : ℂ) ^ (Complex.I * (t : ℂ)) := by ring
        _ = (r : ℂ) ^ (Complex.I * (t : ℂ)) := by rw [hfs, one_mul]
    rw [hgr, mul_one] at hmul_f
    exact hmul_f
  obtain ⟨p₀, hp₀, hgp₀⟩ := hex_prime
  -- Key per-K bound: for all K ≥ max (max 2 q) p₀,
  -- limsup_{N → ∞} ENNReal.ofReal ‖avgPhi δ K N f‖ ≤ ENNReal.ofReal (B K)
  let B : ℕ → ℝ := fun K =>
    2 / ((K : ℝ) * ‖g p₀ - 1‖) + 100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ)
  have hK_bound : ∀ K : ℕ, max (max 2 q) p₀ ≤ K →
      Filter.limsup (fun N : ℕ => ENNReal.ofReal ‖avgPhi δ K N f‖) atTop ≤ ENNReal.ofReal (B K) := by
    intro K hK_ge
    have hK2 : 2 ≤ K := le_trans (le_max_left 2 q) (le_trans (le_max_left _ _) hK_ge)
    have hqK : q ≤ K := le_trans (le_max_right 2 q) (le_trans (le_max_left _ _) hK_ge)
    have hp₀K : p₀ ≤ K := le_trans (le_max_right _ _) hK_ge
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    -- Show ∀ᶠ N in atTop, ‖avgPhi δ K N f‖ ≤ B K
    have hconc_all : ∀ Q ∈ Phi K, ∀ᶠ N : ℕ in atTop,
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - Complex.exp (Fsum h K N)‖ ≤
          25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) ∧
        (((2 * N : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - Complex.exp (Fsum h K (2 * N))‖ ≤
          25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) := by
      intro Q hQ
      have h1 := concentration_linear hq hK2 hqK (Phi_pos K hQ)
        (dvd_of_mem_Phi hq hqK hQ) (fun p hp => prime_dvd_Phi_iff hQ hp) h hh_norm hh_mul hsumm
      have h2 : ∀ᶠ N : ℕ in atTop,
          (((2 * N : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - Complex.exp (Fsum h K (2 * N))‖ ≤
            25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) :=
        (tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N) tendsto_id).eventually h1
      exact h1.and h2
    have hconc_fin : ∀ᶠ N : ℕ in atTop, ∀ Q ∈ Phi K,
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - Complex.exp (Fsum h K N)‖ ≤
          25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) ∧
        (((2 * N : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - Complex.exp (Fsum h K (2 * N))‖ ≤
          25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) :=
      (Finset.eventually_all (Phi K)).mpr hconc_all
    -- Archimedean shift tail: 4 * |t| * (1 + log(2*N)) / N ≤ 1 / K eventually
    have htend_arch : Tendsto (fun N : ℕ => 4 * |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) / (N : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
        have hl := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simp only [pow_one, one_mul, add_zero] at hl
        have hcomp : Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) atTop (nhds 0) :=
          hl.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N) tendsto_id))
        have hmul2 := hcomp.const_mul 2
        rw [mul_zero] at hmul2
        refine hmul2.congr' (eventually_ge_atTop 1 |>.mono (fun N hN => ?_))
        have hNne : (N : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      have hsum := (h1.add h2).const_mul (4 * |t|)
      rw [add_zero, mul_zero] at hsum
      refine hsum.congr' (eventually_ge_atTop 1 |>.mono (fun N hN => ?_))
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp
    have hev_arch : ∀ᶠ N : ℕ in atTop,
        4 * |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) / (N : ℝ) ≤ 1 / (K : ℝ) :=
      htend_arch.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (K : ℝ)))
    filter_upwards [hconc_fin, hev_arch, eventually_ge_atTop 2] with N hN_conc hN_arch hN2
    refine ENNReal.ofReal_le_ofReal ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    -- Define the Q-independent factor B_avg N (with ‖B_avg N‖ ≤ 1)
    let E1 : ℂ := Complex.exp (Fsum h K (2 * N))
    let E2 : ℂ := Complex.exp (Fsum h K N)
    have hF_re_nonpos : ∀ M : ℕ, (Fsum h K M).re ≤ 0 := fun M => by
      unfold Fsum; rw [Complex.re_sum]
      refine Finset.sum_nonpos (fun p hp => ?_)
      have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      have hcop : Nat.Coprime p q := hpr.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd hq hd; have := (Finset.mem_Ioc.mp hIoc).1; omega)
      have hre : (h p).re ≤ 1 := by linarith [Complex.re_le_norm (h p), hh_norm p hpr.pos hcop]
      have hdiv : ((h p - 1) / (p : ℂ)).re = ((h p).re - 1) / (p : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; simp
      rw [hdiv]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hE1_le : ‖E1‖ ≤ 1 := by
      dsimp [E1]; rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (hF_re_nonpos (2 * N))
    have hE2_le : ‖E2‖ ≤ 1 := by
      dsimp [E2]; rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (hF_re_nonpos N)
    let Bterm : ℕ → ℕ → ℂ := fun m n =>
      ((tentW δ m n : ℝ) : ℂ) * star (f 2) * star (f n) *
        ((m + n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
        ((m - n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
        star ((m : ℂ) ^ (Complex.I * (t : ℂ))) *
        (E1 * E2 * star E2)
    let Bavg : ℂ := ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, Bterm m n
    have hBavg_le : ‖Bavg‖ ≤ 1 := by
      dsimp [Bavg]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
          inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2), mul_one]
      calc ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, Bterm m n‖
          ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ‖Bterm m n‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
        _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => ?_))
            dsimp only [Bterm]
            by_cases hnm : 0 < n ∧ n < m
            · have hm_pos : 0 < m := by omega
              have hmn_pos : 0 < m - n := by omega
              have hmp_pos : 0 < m + n := by omega
              simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (tentW_nonneg δ m n), hnorm 2 (by decide), hnorm n hnm.1,
                norm_cpow_I_mul_nat hmp_pos t, norm_cpow_I_mul_nat hmn_pos t,
                norm_cpow_I_mul_nat hm_pos t, mul_one]
              have hEprod : ‖E1‖ * ‖E2‖ * ‖E2‖ ≤ 1 := by
                have h1 : ‖E1‖ * ‖E2‖ ≤ 1 := mul_le_one₀ hE1_le (norm_nonneg _) hE2_le
                exact mul_le_one₀ h1 (norm_nonneg _) hE2_le
              exact mul_le_one₀ (tentW_le_one hδ m n) (by positivity) hEprod
            · have hz : tentW δ m n = 0 := if_neg hnm
              simp [hz]
        _ = (N : ℝ) ^ 2 := by simp [Finset.sum_const, Nat.card_Icc, sq]
    -- Per-Q error bound: ‖pythAvg δ Q N f - g Q * Bavg‖ ≤ 4 * (25*√D + 4*D + 5/K) + 1/K
    have hQ_err : ∀ Q ∈ Phi K,
        ‖pythAvg δ Q N f - g Q * Bavg‖ ≤
          100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ) := by
      intro Q hQ
      have hQ1 : 1 ≤ Q := Phi_pos K hQ
      have hqQ : q ∣ Q := dvd_of_mem_Phi hq hqK hQ
      have hf_eq_h : ∀ k : ℕ, 1 ≤ k →
          f (Q * k + 1) = h (Q * k + 1) * ((Q * k + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) := by
        intro k hk
        have hpos : 0 < Q * k + 1 := by omega
        have hχval : χ (Q * k + 1) = 1 := by rw [periodic_mul_add_one hqQ χ hper k, hχ1]
        dsimp only [h]
        rw [hχval, star_one, mul_one, mul_assoc,
            mul_comm (((Q * k + 1 : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))),
            cpow_I_mul_mul_neg hpos t, mul_one]
      -- Pointwise difference for each (m, n)
      have hpt_mn : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
          ‖pythTerm δ Q f m n - g Q * Bterm m n‖ ≤
            (if 0 < n ∧ n < m then
              ‖h (Q * (m + n) + 1) - E1‖ + ‖h (Q * (m - n) + 1) - E2‖ + ‖h (Q * m + 1) - E2‖ +
              |t| / ((m + n : ℕ) : ℝ) + |t| / ((m - n : ℕ) : ℝ) + |t| / (m : ℝ)
             else 0) := by
        intro m hm n hn
        by_cases hnm : 0 < n ∧ n < m
        · rw [if_pos hnm]
          have hm_pos : 0 < m := by omega
          have hmn_pos : 0 < m - n := by omega
          have hmp_pos : 0 < m + n := by omega
          have hdiff_fac : (Q * m + 1) ^ 2 - (Q * n) ^ 2 = (Q * (m + n) + 1) * (Q * (m - n) + 1) := by
            zify [show (Q * n) ^ 2 ≤ (Q * m + 1) ^ 2 by
                    have : Q * n ≤ Q * m + 1 := by have := Nat.mul_le_mul_left Q hnm.2.le; omega
                    exact Nat.pow_le_pow_left this 2,
                  show n ≤ m from hnm.2.le]
            ring
          have hprod_den : 2 * (Q * m + 1) * (Q * n) = (2 * Q) * (n * (Q * m + 1)) := by ring
          have hf_num : f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) =
              f (Q * (m + n) + 1) * f (Q * (m - n) + 1) := by
            rw [hdiff_fac, hmul _ _ (by omega) (by omega)]
          have hf_den : f (2 * (Q * m + 1) * (Q * n)) =
              f 2 * f Q * f n * f (Q * m + 1) := by
            rw [hprod_den, hmul _ _ (Nat.mul_pos (by decide) hQ1) (Nat.mul_pos hnm.1 (by omega)),
                hmul 2 Q (by decide) hQ1, hmul n (Q * m + 1) hnm.1 (by omega)]
            ring
          -- Express pythTerm and g Q * Bterm as common prefix (norm ≤ 1) times 6-factor products
          let c_pre : ℂ := ((tentW δ m n : ℝ) : ℂ) * star (f 2) * star (f n) * star (f Q)
          have hc_pre_le : ‖c_pre‖ ≤ 1 := by
            dsimp only [c_pre]
            simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (tentW_nonneg δ m n), hnorm 2 (by decide), hnorm n hnm.1,
              hnorm Q hQ1, mul_one]
            exact tentW_le_one hδ m n
          let z1 : ℂ := h (Q * (m + n) + 1)
          let z2 : ℂ := h (Q * (m - n) + 1)
          let z3 : ℂ := star (h (Q * m + 1))
          let z4 : ℂ := ((Q * (m + n) + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))
          let z5 : ℂ := ((Q * (m - n) + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))
          let z6 : ℂ := star (((Q * m + 1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)))
          let w1 : ℂ := E1
          let w2 : ℂ := E2
          let w3 : ℂ := star E2
          let w4 : ℂ := (Q : ℂ) ^ (Complex.I * (t : ℂ)) * ((m + n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))
          let w5 : ℂ := (Q : ℂ) ^ (Complex.I * (t : ℂ)) * ((m - n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))
          let w6 : ℂ := star ((Q : ℂ) ^ (Complex.I * (t : ℂ)) * (m : ℂ) ^ (Complex.I * (t : ℂ)))
          have hpyth_eq : pythTerm δ Q f m n = c_pre * (z1 * z2 * z3 * z4 * z5 * z6) := by
            unfold pythTerm
            rw [hf_num, hf_den, hf_eq_h (m + n) hmp_pos, hf_eq_h (m - n) hmn_pos, hf_eq_h m hm_pos]
            simp only [star_mul', c_pre, z1, z2, z3, z4, z5, z6]
            ring
          have hB_eq : g Q * Bterm m n = c_pre * (w1 * w2 * w3 * w4 * w5 * w6) := by
            have hQstar : (Q : ℂ) ^ (Complex.I * (t : ℂ)) * star ((Q : ℂ) ^ (Complex.I * (t : ℂ))) = 1 := by
              rw [star_cpow_I_mul_nat hQ1 t, cpow_I_mul_mul_neg hQ1 t]
            simp only [g, Bterm, c_pre, w1, w2, w3, w4, w5, w6, star_mul']
            calc star (f Q) * (Q : ℂ) ^ (Complex.I * (t : ℂ)) *
                  (((tentW δ m n : ℝ) : ℂ) * star (f 2) * star (f n) *
                    ((m + n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
                    ((m - n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
                    star ((m : ℂ) ^ (Complex.I * (t : ℂ))) * (E1 * E2 * star E2))
                = ((tentW δ m n : ℝ) : ℂ) * star (f 2) * star (f n) * star (f Q) *
                  (E1 * E2 * star E2 * ((m + n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
                    ((m - n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
                    star ((m : ℂ) ^ (Complex.I * (t : ℂ))) *
                    (Q : ℂ) ^ (Complex.I * (t : ℂ)) *
                    ((Q : ℂ) ^ (Complex.I * (t : ℂ)) * star ((Q : ℂ) ^ (Complex.I * (t : ℂ))))) := by
                  rw [hQstar]; ring
              _ = _ := by ring
          rw [hpyth_eq, hB_eq, ← mul_sub, norm_mul]
          have h6 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℂ,
              ‖a₁‖ ≤ 1 → ‖a₂‖ ≤ 1 → ‖a₃‖ ≤ 1 → ‖a₄‖ ≤ 1 → ‖a₅‖ ≤ 1 → ‖a₆‖ ≤ 1 →
              ‖b₁‖ ≤ 1 → ‖b₂‖ ≤ 1 → ‖b₃‖ ≤ 1 → ‖b₄‖ ≤ 1 → ‖b₅‖ ≤ 1 → ‖b₆‖ ≤ 1 →
              ‖a₁ * a₂ * a₃ * a₄ * a₅ * a₆ - b₁ * b₂ * b₃ * b₄ * b₅ * b₆‖ ≤
                ‖a₁ - b₁‖ + ‖a₂ - b₂‖ + ‖a₃ - b₃‖ + ‖a₄ - b₄‖ + ‖a₅ - b₅‖ + ‖a₆ - b₆‖ := by
            intro a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ ha1 ha2 ha3 ha4 ha5 ha6 hb1 hb2 hb3 hb4 hb5 hb6
            let a : Fin 6 → ℂ := ![a₁, a₂, a₃, a₄, a₅, a₆]
            let b : Fin 6 → ℂ := ![b₁, b₂, b₃, b₄, b₅, b₆]
            have hpr := norm_prod_sub_prod_le Finset.univ a b
              (fun i _ => by fin_cases i <;> assumption)
              (fun i _ => by fin_cases i <;> assumption)
            simp only [Fin.prod_univ_six, Fin.sum_univ_six, a, b, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at hpr
            have hassoc : a₁ * (a₂ * (a₃ * (a₄ * (a₅ * a₆)))) = a₁ * a₂ * a₃ * a₄ * a₅ * a₆ := by ring
            have hbass : b₁ * (b₂ * (b₃ * (b₄ * (b₅ * b₆)))) = b₁ * b₂ * b₃ * b₄ * b₅ * b₆ := by ring
            have hadd : ‖a₁ - b₁‖ + (‖a₂ - b₂‖ + (‖a₃ - b₃‖ + (‖a₄ - b₄‖ + (‖a₅ - b₅‖ + ‖a₆ - b₆‖)))) =
                ‖a₁ - b₁‖ + ‖a₂ - b₂‖ + ‖a₃ - b₃‖ + ‖a₄ - b₄‖ + ‖a₅ - b₅‖ + ‖a₆ - b₆‖ := by ring
            linarith [hpr]
          have hcop_Qk : ∀ k : ℕ, Nat.Coprime (Q * k + 1) q := fun k =>
            (show Nat.Coprime (Q * k + 1) Q by simp [Nat.coprime_comm]).coprime_dvd_right hqQ
          have hz1_le : ‖z1‖ ≤ 1 := by rw [hh_norm _ (by omega) (hcop_Qk _)]
          have hz2_le : ‖z2‖ ≤ 1 := by rw [hh_norm _ (by omega) (hcop_Qk _)]
          have hz3_le : ‖z3‖ ≤ 1 := by dsimp only [z3]; rw [norm_star, hh_norm _ (by omega) (hcop_Qk _)]
          have hz4_le : ‖z4‖ ≤ 1 := by rw [norm_cpow_I_mul_nat (by omega) t]
          have hz5_le : ‖z5‖ ≤ 1 := by rw [norm_cpow_I_mul_nat (by omega) t]
          have hz6_le : ‖z6‖ ≤ 1 := by dsimp only [z6]; rw [norm_star, norm_cpow_I_mul_nat (by omega) t]
          have hw3_le : ‖w3‖ ≤ 1 := by dsimp only [w3]; rw [norm_star]; exact hE2_le
          have hw4_le : ‖w4‖ ≤ 1 := by
            dsimp only [w4]; rw [norm_mul, norm_cpow_I_mul_nat hQ1 t, norm_cpow_I_mul_nat hmp_pos t, mul_one]
          have hw5_le : ‖w5‖ ≤ 1 := by
            dsimp only [w5]; rw [norm_mul, norm_cpow_I_mul_nat hQ1 t, norm_cpow_I_mul_nat hmn_pos t, mul_one]
          have hw6_le : ‖w6‖ ≤ 1 := by
            dsimp only [w6]; rw [norm_star, norm_mul, norm_cpow_I_mul_nat hQ1 t, norm_cpow_I_mul_nat hm_pos t, mul_one]
          have hstep := h6 z1 z2 z3 z4 z5 z6 w1 w2 w3 w4 w5 w6
            hz1_le hz2_le hz3_le hz4_le hz5_le hz6_le hE1_le hE2_le hw3_le hw4_le hw5_le hw6_le
          have hd3 : ‖z3 - w3‖ = ‖h (Q * m + 1) - E2‖ := by
            dsimp only [z3, w3]; rw [← star_sub, norm_star]
          have hd4 : ‖z4 - w4‖ ≤ |t| / ((m + n : ℕ) : ℝ) :=
            norm_cpow_I_mul_add_one_sub hQ1 hmp_pos t
          have hd5 : ‖z5 - w5‖ ≤ |t| / ((m - n : ℕ) : ℝ) :=
            norm_cpow_I_mul_add_one_sub hQ1 hmn_pos t
          have hd6 : ‖z6 - w6‖ ≤ |t| / (m : ℝ) := by
            dsimp only [z6, w6]; rw [← star_sub, norm_star]
            exact norm_cpow_I_mul_add_one_sub hQ1 hm_pos t
          have hmul_le : ‖c_pre‖ * ‖z1 * z2 * z3 * z4 * z5 * z6 - w1 * w2 * w3 * w4 * w5 * w6‖ ≤
              ‖z1 * z2 * z3 * z4 * z5 * z6 - w1 * w2 * w3 * w4 * w5 * w6‖ :=
            mul_le_of_le_one_left (norm_nonneg _) hc_pre_le
          linarith [hmul_le, hstep, hd3, hd4, hd5, hd6]
        · rw [if_neg hnm]
          have hz : tentW δ m n = 0 := if_neg hnm
          simp [pythTerm, Bterm, hz]
      -- Sum hpt_mn over m, n ∈ Icc 1 N and divide by N^2
      have hdiff_eq : pythAvg δ Q N f - g Q * Bavg =
          ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (pythTerm δ Q f m n - g Q * Bterm m n) := by
        dsimp only [pythAvg, Bavg]
        rw [← mul_assoc, mul_comm (g Q), mul_assoc, ← mul_sub, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hdiff_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hsum_bd : ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (pythTerm δ Q f m n - g Q * Bterm m n)‖ ≤
          (N : ℝ) * (∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - E1‖) +
          (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - E2‖) +
          (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - E2‖) +
          (N : ℝ) * (∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ)) +
          (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)) +
          (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)) := by
        calc ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (pythTerm δ Q f m n - g Q * Bterm m n)‖
            ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ‖pythTerm δ Q f m n - g Q * Bterm m n‖ :=
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
          _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
                (if 0 < n ∧ n < m then
                  ‖h (Q * (m + n) + 1) - E1‖ + ‖h (Q * (m - n) + 1) - E2‖ + ‖h (Q * m + 1) - E2‖ +
                  |t| / ((m + n : ℕ) : ℝ) + |t| / ((m - n : ℕ) : ℝ) + |t| / (m : ℝ)
                 else 0) :=
              Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hpt_mn m hm n hn))
          _ = (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if 0 < n ∧ n < m then ‖h (Q * (m + n) + 1) - E1‖ else 0) +
              (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if 0 < n ∧ n < m then ‖h (Q * (m - n) + 1) - E2‖ else 0) +
              (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if 0 < n ∧ n < m then ‖h (Q * m + 1) - E2‖ else 0) +
              (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if 0 < n ∧ n < m then |t| / ((m + n : ℕ) : ℝ) else 0) +
              (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if 0 < n ∧ n < m then |t| / ((m - n : ℕ) : ℝ) else 0) +
              (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if 0 < n ∧ n < m then |t| / (m : ℝ) else 0) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
              split_ifs <;> ring
          _ ≤ _ := by
              have s1 := sum_Icc_add_le N (fun k => ‖h (Q * k + 1) - E1‖) (fun _ => norm_nonneg _)
              have s2 := sum_Icc_sub_le N (fun k => ‖h (Q * k + 1) - E2‖) (fun _ => norm_nonneg _)
              have s3 := sum_Icc_fst_le N (fun k => ‖h (Q * k + 1) - E2‖) (fun _ => norm_nonneg _)
              have s4 := sum_Icc_add_le N (fun k => |t| / (k : ℝ)) (fun _ => by positivity)
              have s5 := sum_Icc_sub_le N (fun k => |t| / (k : ℝ)) (fun _ => by positivity)
              have s6 := sum_Icc_fst_le N (fun k => |t| / (k : ℝ)) (fun _ => by positivity)
              linarith
      -- Bound harmonic sums ∑_{k=1}^M 1/k ≤ 1 + log M
      have hharm : ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
        intro M hM
        have hins : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), Nat.cast_one, div_one]
        have hshift : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) =
            ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro b hb; simp only [Finset.mem_Icc] at hb
            exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
            rw [this]
        rw [hshift]
        linarith [sum_inv_succ_le_log M hM]
      have hharm_2N : ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ) ≤ |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) := by
        calc ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ)
            = |t| * ∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (k : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
          _ ≤ |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (hharm (2 * N) (by omega)) (abs_nonneg t)
      have hharm_N : ∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ) ≤ |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) := by
        calc ∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)
            ≤ ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
                (fun _ _ _ => by positivity)
          _ ≤ |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) := hharm_2N
      obtain ⟨hconc1, hconc2⟩ := hN_conc Q hQ
      have hdiv_step : ((N : ℝ) ^ 2)⁻¹ *
            ((N : ℝ) * (∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - E1‖) +
             (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - E2‖) +
             (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - E2‖) +
             (N : ℝ) * (∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ)) +
             (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)) +
             (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ))) =
          2 * ((((2 * N : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - E1‖) +
          2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - E2‖) +
          ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ)) +
          2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
        push_cast; field_simp; ring
      have ht_bd : ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ)) +
          2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)) ≤ 1 / (K : ℝ) := by
        have h1 : (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ) ≤
            |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) / (N : ℝ) := by
          rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hharm_2N hN_pos.le
        have h2 : (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ) ≤
            |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) / (N : ℝ) := by
          rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hharm_N hN_pos.le
        have hnn : 0 ≤ |t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) / (N : ℝ) := by
          have : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
          positivity
        have hN_arch' : 4 * (|t| * (1 + Real.log ((2 * N : ℕ) : ℝ)) / (N : ℝ)) ≤ 1 / (K : ℝ) := by
          convert hN_arch using 1; ring
        linarith
      calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (pythTerm δ Q f m n - g Q * Bterm m n)‖
          ≤ ((N : ℝ) ^ 2)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = 2 * ((((2 * N : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 (2 * N), ‖h (Q * k + 1) - E1‖) +
            2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖h (Q * k + 1) - E2‖) +
            ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 * N), |t| / (k : ℝ)) +
            2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, |t| / (k : ℝ)) := hdiv_step
        _ ≤ 2 * (25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) +
            2 * (25 * Real.sqrt (distTail q h K) + 4 * distTail q h K + 5 / (K : ℝ)) +
            1 / (K : ℝ) := by dsimp [E1, E2]; linarith
        _ = 100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ) := by ring
    -- Average over Q ∈ Phi K!
    have hsplit_avg : avgPhi δ K N f =
        (((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, g Q) * Bavg +
        ((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, (pythAvg δ Q N f - g Q * Bavg) := by
      unfold avgPhi
      rw [mul_assoc, Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun Q _ => by ring)
    have hcard_pos : (0 : ℝ) < ((Phi K).card : ℝ) := by
      exact_mod_cast (Phi_nonempty (by omega : 1 ≤ K)).card_pos
    have hgeom_bd := norm_avg_Phi_le (by omega : 1 ≤ K) hp₀ hp₀K g hg_norm hg_mul hgp₀
    have herr_avg : ‖((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, (pythAvg δ Q N f - g Q * Bavg)‖ ≤
        100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard_pos]
      calc ‖∑ Q ∈ Phi K, (pythAvg δ Q N f - g Q * Bavg)‖
          ≤ ∑ Q ∈ Phi K, ‖pythAvg δ Q N f - g Q * Bavg‖ := norm_sum_le _ _
        _ ≤ ∑ _Q ∈ Phi K, (100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ)) :=
            Finset.sum_le_sum hQ_err
        _ = ((Phi K).card : ℝ) * (100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit_avg]
    calc ‖(((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, g Q) * Bavg +
            ((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, (pythAvg δ Q N f - g Q * Bavg)‖
        ≤ ‖(((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, g Q) * Bavg‖ +
          ‖((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, (pythAvg δ Q N f - g Q * Bavg)‖ := norm_add_le _ _
      _ = ‖((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, g Q‖ * ‖Bavg‖ +
          ‖((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, (pythAvg δ Q N f - g Q * Bavg)‖ := by rw [norm_mul]
      _ ≤ ‖((Phi K).card : ℂ)⁻¹ * ∑ Q ∈ Phi K, g Q‖ * 1 +
          (100 * Real.sqrt (distTail q h K) + 16 * distTail q h K + 21 / (K : ℝ)) := by
          gcongr
      _ ≤ B K := by dsimp [B]; linarith
  -- Finally, B K → 0 as K → ∞, so squeeze limsup to 0 in ENNReal!
  have hB_zero : Tendsto B atTop (nhds 0) := by
    have hnn_all : ∀ p : ℕ, 0 ≤ if p.Prime ∧ ¬ p ∣ q then (1 - (h p).re) / (p : ℝ) else 0 := by
      intro p; split_ifs with hp
      · have hcop : Nat.Coprime p q := hp.1.coprime_iff_not_dvd.mpr hp.2
        have hre : (h p).re ≤ 1 := by linarith [Complex.re_le_norm (h p), hh_norm p hp.1.pos hcop]
        exact div_nonneg (by linarith) (by positivity)
      · exact le_rfl
    have hD0 : Tendsto (fun K : ℕ => distTail q h K) atTop (nhds 0) :=
      tendsto_distTail_zero hsumm hnn_all
    have hsqrtD0 : Tendsto (fun K : ℕ => Real.sqrt (distTail q h K)) atTop (nhds 0) := by
      have hc : Tendsto Real.sqrt (nhds 0) (nhds 0) := by
        simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
      exact hc.comp hD0
    have h1 : Tendsto (fun K : ℕ => 2 / ((K : ℝ) * ‖g p₀ - 1‖)) atTop (nhds 0) := by
      have hden : Tendsto (fun K : ℕ => (K : ℝ) * ‖g p₀ - 1‖) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr (sub_ne_zero.mpr hgp₀))
      exact tendsto_const_nhds.div_atTop hden
    have h2 : Tendsto (fun K : ℕ => 100 * Real.sqrt (distTail q h K)) atTop (nhds 0) := by
      simpa using hsqrtD0.const_mul 100
    have h3 : Tendsto (fun K : ℕ => 16 * distTail q h K) atTop (nhds 0) := by
      simpa using hD0.const_mul 16
    have h4 : Tendsto (fun K : ℕ => 21 / (K : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htot := ((h1.add h2).add h3).add h4
    simpa [B] using htot
  have hB_enn : Tendsto (fun K : ℕ => ENNReal.ofReal (B K)) atTop (nhds 0) := by
    have hc : Tendsto ENNReal.ofReal (nhds 0) (nhds 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto 0
    exact hc.comp hB_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_enn
    (Eventually.of_forall (fun _ => zero_le))
    (eventually_ge_atTop (max (max 2 q) p₀) |>.mono hK_bound)

/-- Measurability of `f ↦ avgPhi δ K N f` on the product space `ℕ → ℂ`. -/
lemma measurable_avgPhi (δ : ℝ) (K N : ℕ) :
    Measurable (fun f : ℕ → ℂ => avgPhi δ K N f) := by
  unfold avgPhi pythAvg pythTerm
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Phi K) (fun Q _ => ?_)
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Finset.Icc 1 N) (fun m _ => ?_)
  refine Finset.measurable_sum (Finset.Icc 1 N) (fun n _ => ?_)
  have h1 : Measurable (fun f : ℕ → ℂ => f ((Q * m + 1) ^ 2 - (Q * n) ^ 2)) :=
    measurable_pi_apply _
  have h2 : Measurable (fun f : ℕ → ℂ => star (f (2 * (Q * m + 1) * (Q * n)))) :=
    continuous_star.measurable.comp (measurable_pi_apply _)
  exact (h1.const_mul _).mul h2

/-- Final assembly of `Green23.green_23.R3.H2.R1.H3` from `not_aperiodic_implies_pretentious`
via Reverse Fatou (`limsup_lintegral_le`) and Dominated Convergence (`tendsto_lintegral_of_dominated_convergence`). -/
theorem H3_of_halasz
    (h_halasz : ∀ (f : ℕ → ℂ),
      (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
      ¬ (∀ q : ℕ, 0 < q → ∀ a : ℕ,
          Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)) →
      ∃ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
        0 < q ∧
        (∀ n : ℕ, χ (n + q) = χ n) ∧
        (∀ n : ℕ, 0 < n → Nat.Coprime n q → ‖χ n‖ = 1) ∧
        (∀ n : ℕ, ¬ Nat.Coprime n q → χ n = 0) ∧
        (∀ r s : ℕ, χ (r * s) = χ r * χ s) ∧
        χ 1 = 1 ∧
        Summable (fun p : ℕ =>
          if p.Prime ∧ ¬ p ∣ q then
            (1 - (f p * star (χ p) * ((p : ℂ) ^ (-(Complex.I * (t : ℂ))))).re) / (p : ℝ)
          else 0)) :
    OMA.R_Green23_green_23_R3_H2_R1.H3 := by
  intro ν hfin hae δ ε hδ _hδhalf hε
  -- Define L(K, f) := limsup_{N → ∞} ENNReal.ofReal ‖avgPhi δ K N f‖
  let G : ℕ → ℕ → (ℕ → ℂ) → ENNReal := fun K N f => ENNReal.ofReal ‖avgPhi δ K N f‖
  let L : ℕ → (ℕ → ℂ) → ENNReal := fun K f => Filter.limsup (fun N => G K N f) atTop
  have hG_meas : ∀ K N : ℕ, Measurable (G K N) := fun K N =>
    ENNReal.measurable_ofReal.comp ((measurable_avgPhi δ K N).norm)
  have hL_meas : ∀ K : ℕ, Measurable (L K) := fun K =>
    Measurable.limsup (fun N => hG_meas K N)
  have hG_le1 : ∀ K : ℕ, 1 ≤ K → ∀ N : ℕ, G K N ≤ᵐ[ν] fun _ => (1 : ENNReal) := by
    intro K hK N
    filter_upwards [hae] with f hf
    dsimp [G]
    exact ENNReal.ofReal_le_one.mpr (norm_avgPhi_le_one hδ hK f hf.1)
  have hL_le1 : ∀ K : ℕ, 1 ≤ K → L K ≤ᵐ[ν] fun _ => (1 : ENNReal) := by
    intro K hK
    filter_upwards [hae] with f hf
    dsimp [L, G]
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (fun N => ?_))
    exact ENNReal.ofReal_le_one.mpr (norm_avgPhi_le_one hδ hK f hf.1)
  have hconst_ne_top : ∫⁻ _ : ℕ → ℂ, (1 : ENNReal) ∂ν ≠ ⊤ := by
    simp [measure_ne_top ν Set.univ]
  -- Pointwise a.e. convergence L(K, f) → 0 as K → ∞
  have hL_ae_zero : ∀ᵐ f ∂ν, Tendsto (fun K : ℕ => L K f) atTop (nhds 0) := by
    filter_upwards [hae] with f ⟨hnorm, hmul, hnaper, hnarch⟩
    obtain ⟨q, χ, t, hq, hper, hχnorm, _, hχmul, hχ1, hsumm⟩ := h_halasz f hnorm hmul hnaper
    exact pointwise_pretentious_vanishing hδ f hnorm hmul hnarch q χ t hq hper hχnorm hχmul hχ1 hsumm
  -- Dominated convergence on ENNReal: ∫⁻ f, L(K + 1, f) ∂ν → 0 as K → ∞
  have hDCT : Tendsto (fun K : ℕ => ∫⁻ f, L (K + 1) f ∂ν) atTop (nhds 0) := by
    have h0 : ∫⁻ _ : ℕ → ℂ, (0 : ENNReal) ∂ν = 0 := by simp
    rw [← h0]
    exact MeasureTheory.tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ENNReal))
      (fun K => hL_meas (K + 1))
      (fun K => hL_le1 (K + 1) (by omega))
      hconst_ne_top
      (hL_ae_zero.mono (fun f hf => hf.comp (tendsto_add_atTop_nat 1)))
  -- Pick K₀ ≥ 1 so ∫⁻ f, L K₀ f ∂ν < ENNReal.ofReal ε
  have hε_pos : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨K', hK'⟩ := (hDCT.eventually (gt_mem_nhds hε_pos)).exists
  let K : ℕ := K' + 1
  have hK1 : 1 ≤ K := by omega
  -- Apply Reverse Fatou: limsup_{N → ∞} ∫⁻ f, G K N f ∂ν ≤ ∫⁻ f, L K f ∂ν < ENNReal.ofReal ε
  have hFatou : Filter.limsup (fun N : ℕ => ∫⁻ f, G K N f ∂ν) atTop ≤ ∫⁻ f, L K f ∂ν :=
    MeasureTheory.limsup_lintegral_le (fun _ => (1 : ENNReal))
      (fun N => hG_meas K N) (fun N => hG_le1 K hK1 N) hconst_ne_top
  have hlt : Filter.limsup (fun N : ℕ => ∫⁻ f, G K N f ∂ν) atTop < ENNReal.ofReal ε :=
    lt_of_le_of_lt hFatou hK'
  have hev_lint : ∀ᶠ N : ℕ in atTop, ∫⁻ f, G K N f ∂ν < ENNReal.ofReal ε :=
    Filter.eventually_lt_of_limsup_lt hlt
  refine ⟨Phi K, Phi_nonempty hK1, fun Q hQ => Phi_pos K hQ, ?_⟩
  filter_upwards [hev_lint] with N hN
  have hbd_int : ‖∫ f, avgPhi δ K N f ∂ν‖ ≤ (∫⁻ f, G K N f ∂ν).toReal := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (f := fun f => avgPhi δ K N f) (μ := ν)
    have h2 : ∫ f, ‖avgPhi δ K N f‖ ∂ν = (∫⁻ f, G K N f ∂ν).toReal := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun _ => norm_nonneg _))
        ((measurable_avgPhi δ K N).norm.aestronglyMeasurable)]
    linarith
  have htoReal : (∫⁻ f, G K N f ∂ν).toReal ≤ ε := by
    have hle := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hN.le
    rwa [ENNReal.toReal_ofReal hε.le] at hle
  -- Note avgPhi δ K N f is definitionally equal to the target integrand!
  exact le_trans hbd_int htoReal

end OMA.G23H3.TK

theorem OMA.solution : OMA.R_Green23_green_23_R3_H2_R1.H3 :=
  OMA.G23H3.TK.H3_of_halasz OMA.G23H3.Halasz.not_aperiodic_implies_pretentious
