import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Littlewood-Mertens analytic continuation reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.

We reduce the Riemann Hypothesis on Re(s) > 1/2
  forall s : C, 1/2 < s.re -> s != 1 -> riemannZeta s != 0
to three hypotheses via the Abel-transformed inverse zeta Dirichlet series
  F(s) = sum'_{n : N} M(n) * (n^(-s) - (n + 1)^(-s)),
where M(n) = sum_{1 <= k <= n} moebius(k) is the Mertens function:
  H1: Holomorphy on {s : C | sigma < s.re} of the Abel-difference Dirichlet series
      associated to any real sequence M with M 0 = 0 and |M(N)| <= C * N^sigma (unconditional);
  H2: Unconditional Abel summation identity equating F(s) to LSeries moebius s on 1 < s.re;
  H3: Square-root cancellation of the Mertens function,
      |sum_{1 <= k <= N} moebius(k)| <= C * N^(1/2 + eps) for every eps > 0.

Inside this reduction we prove unconditionally:
  1. Connectedness (IsPreconnected) of the punctured half-plane {s : C | sigma < s.re} \ {1}
     for any sigma < 1 via four overlapping convex regions.
  2. Exact inverse identity F(s) * riemannZeta s = 1 on Re(s) > 1 from H2 and
     ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius.
  3. Analytic continuation of F(s) * riemannZeta s = 1 to {s : C | sigma < s.re} \ {1}
     by the identity principle for analytic functions, yielding riemannZeta s != 0.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Filter Complex Set
open scoped BigOperators Topology

/-- Hypothesis 1: Holomorphy of an Abel-difference Dirichlet series on Re(s) > sigma
under a power bound |M(N)| <= C * N^sigma. -/
def H1 : Prop :=
  ∀ (M : ℕ → ℝ) (σ C : ℝ), 0 < σ → 0 ≤ C → M 0 = 0 →
    (∀ N : ℕ, 1 ≤ N → |M N| ≤ C * (N : ℝ) ^ σ) →
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' n : ℕ, (M n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))))
      {s : ℂ | σ < s.re}

/-- Hypothesis 2: Unconditional Abel summation identity on Re(s) > 1 equating the
Mertens difference series to the Moebius L-series. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 < s.re →
    (∑' n : ℕ,
      ((∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) : ℝ) : ℂ) *
        (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) =
    LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s

/-- Hypothesis 3: Square-root cancellation of the Mertens function M(N) = O_eps(N^(1/2 + eps)). -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ)| ≤
      C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

section Helpers

private noncomputable def mertens (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)

private lemma mertens_zero : mertens 0 = 0 := by
  simp [mertens]

private lemma mertens_one : mertens 1 = 1 := by
  simp [mertens]

private noncomputable def invZetaSeries (s : ℂ) : ℂ :=
  ∑' n : ℕ, (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))

private lemma convex_combo_gt {a b u v c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : c < u) (hv : c < v) :
    c < a * u + b * v := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha'
    have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_combo_lt {a b u v c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : u < c) (hv : v < c) :
    a * u + b * v < c := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha'
    have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma isOpen_puncturedHalfPlane (σ : ℝ) :
    IsOpen ({z : ℂ | σ < z.re} \ {1}) := by
  have h1 : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen ({(1 : ℂ)}ᶜ) := isOpen_compl_singleton
  simpa [Set.sdiff_eq] using h1.inter h2

private lemma convex_strip (σ : ℝ) : Convex ℝ {z : ℂ | σ < z.re ∧ z.re < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2 hy.2⟩

private lemma convex_rightHalf : Convex ℝ {z : ℂ | (1 : ℝ) < z.re} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  exact convex_combo_gt ha hb hab hx hy

private lemma convex_upperHalf (σ : ℝ) : Convex ℝ {z : ℂ | σ < z.re ∧ (0 : ℝ) < z.im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hx hy ⊢
  exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_gt ha hb hab hx.2 hy.2⟩

private lemma convex_lowerHalf (σ : ℝ) : Convex ℝ {z : ℂ | σ < z.re ∧ z.im < (0 : ℝ)} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hx hy ⊢
  exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2 hy.2⟩

private lemma isPreconnected_puncturedHalfPlane {σ : ℝ} (hσ : σ < 1) :
    IsPreconnected ({z : ℂ | σ < z.re} \ {1}) := by
  let S1 : Set ℂ := {z : ℂ | σ < z.re ∧ z.re < 1}
  let S2 : Set ℂ := {z : ℂ | (1 : ℝ) < z.re}
  let S3 : Set ℂ := {z : ℂ | σ < z.re ∧ (0 : ℝ) < z.im}
  let S4 : Set ℂ := {z : ℂ | σ < z.re ∧ z.im < (0 : ℝ)}
  have hEq : ({z : ℂ | σ < z.re} \ {1}) = ((S1 ∪ S3) ∪ S2) ∪ S4 := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union,
      S1, S2, S3, S4]
    constructor
    · rintro ⟨hzre, hne1⟩
      rcases lt_trichotomy z.re 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨hzre, hlt⟩))
      · have him : z.im ≠ 0 := by
          intro him0
          apply hne1
          apply Complex.ext
          · simpa using heq
          · simpa using him0
        rcases lt_or_gt_of_ne him with hneg | hpos
        · exact Or.inr ⟨hzre, hneg⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hzre, hpos⟩))
      · exact Or.inl (Or.inr hgt)
    · rintro (((⟨hzre, hlt⟩ | ⟨hzre, hpos⟩) | hgt) | ⟨hzre, hneg⟩)
      · refine ⟨hzre, fun h => ?_⟩
        rw [h, Complex.one_re] at hlt
        linarith
      · refine ⟨hzre, fun h => ?_⟩
        rw [h, Complex.one_im] at hpos
        linarith
      · refine ⟨by linarith, fun h => ?_⟩
        rw [h, Complex.one_re] at hgt
        linarith
      · refine ⟨hzre, fun h => ?_⟩
        rw [h, Complex.one_im] at hneg
        linarith
  rw [hEq]
  have h1 : IsPreconnected S1 := (convex_strip σ).isPreconnected
  have h2 : IsPreconnected S2 := convex_rightHalf.isPreconnected
  have h3 : IsPreconnected S3 := (convex_upperHalf σ).isPreconnected
  have h4 : IsPreconnected S4 := (convex_lowerHalf σ).isPreconnected
  have p13 : (((σ + 1) / 2 : ℝ) : ℂ) + Complex.I ∈ S1 := by
    simp only [S1, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
    constructor <;> linarith
  have p13' : (((σ + 1) / 2 : ℝ) : ℂ) + Complex.I ∈ S3 := by
    simp only [S3, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add]
    constructor <;> linarith
  have h13 : IsPreconnected (S1 ∪ S3) := h1.union _ p13 p13' h3
  have p23 : (2 : ℂ) + Complex.I ∈ S1 ∪ S3 := by
    right
    simp only [S3, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.I_re, Complex.I_im, add_zero, zero_add]
    constructor <;> linarith
  have p23' : (2 : ℂ) + Complex.I ∈ S2 := by
    simp only [S2, Set.mem_ofPred_eq, Complex.add_re, Complex.re_ofNat, Complex.I_re, add_zero]
    norm_num
  have h132 : IsPreconnected ((S1 ∪ S3) ∪ S2) := h13.union _ p23 p23' h2
  have p24 : (2 : ℂ) - Complex.I ∈ (S1 ∪ S3) ∪ S2 := by
    right
    simp only [S2, Set.mem_ofPred_eq, Complex.sub_re, Complex.re_ofNat, Complex.I_re, sub_zero]
    norm_num
  have p24' : (2 : ℂ) - Complex.I ∈ S4 := by
    simp only [S4, Set.mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.I_re, Complex.I_im, sub_zero, zero_sub]
    constructor <;> linarith
  exact h132.union _ p24 p24' h4

private lemma invZetaSeries_mul_riemannZeta_eq_one_of_one_lt_re
    (h2 : H2) {z : ℂ} (hz : 1 < z.re) :
    invZetaSeries z * riemannZeta z = 1 := by
  have hF : invZetaSeries z = LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) z :=
    h2 z hz
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz] at hmul
  rw [hF, mul_comm]
  refine Eq.trans ?_ hmul
  congr 1

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 s hs_re hs_ne1
  by_cases hge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hge1
  · have hlt1 : s.re < 1 := lt_of_not_ge hge1
    set ε : ℝ := (s.re - (1 : ℝ) / 2) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    set σ : ℝ := (1 : ℝ) / 2 + ε
    have hσ_pos : 0 < σ := by dsimp only [σ]; linarith
    have hσ_lt_s : σ < s.re := by dsimp only [σ, ε]; linarith
    have hσ_lt_one : σ < 1 := lt_trans hσ_lt_s hlt1
    obtain ⟨C, hC⟩ := h3 ε hε
    have hC_nn : 0 ≤ C := by
      have h1_bd := hC 1 le_rfl
      have hm1 : |mertens 1| = 1 := by rw [mertens_one, abs_one]
      have hpow1 : ((1 : ℕ) : ℝ) ^ σ = 1 := by simp
      change |mertens 1| ≤ C * ((1 : ℕ) : ℝ) ^ σ at h1_bd
      rw [hm1, hpow1, mul_one] at h1_bd
      linarith
    have hdiffF : DifferentiableOn ℂ invZetaSeries {z : ℂ | σ < z.re} :=
      h1 mertens σ C hσ_pos hC_nn mertens_zero hC
    set U : Set ℂ := {z : ℂ | σ < z.re} \ {1}
    have hU_open : IsOpen U := isOpen_puncturedHalfPlane σ
    have hU_preconn : IsPreconnected U := isPreconnected_puncturedHalfPlane hσ_lt_one
    have hF_an : AnalyticOnNhd ℂ invZetaSeries U :=
      (hdiffF.mono Set.sdiff_subset).analyticOnNhd hU_open
    have hZ_an : AnalyticOnNhd ℂ riemannZeta U :=
      analyticOn_riemannZeta.mono (fun z hz => hz.2)
    have hprod_an : AnalyticOnNhd ℂ (fun z : ℂ => invZetaSeries z * riemannZeta z) U :=
      hF_an.mul hZ_an
    have hconst_an : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
    have h2_mem : (2 : ℂ) ∈ U := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, Complex.re_ofNat]
        linarith
      · norm_num
    have hev : (fun z : ℂ => invZetaSeries z * riemannZeta z) =ᶠ[𝓝 (2 : ℂ)] (fun _ => (1 : ℂ)) := by
      have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hmem : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
        simp only [Set.mem_ofPred_eq, Complex.re_ofNat]
        norm_num
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact invZetaSeries_mul_riemannZeta_eq_one_of_one_lt_re h2 hz
    have heqOn := hprod_an.eqOn_of_preconnected_of_eventuallyEq hconst_an hU_preconn h2_mem hev
    have hs_mem : s ∈ U := ⟨hσ_lt_s, hs_ne1⟩
    have hmul1 : invZetaSeries s * riemannZeta s = 1 := heqOn hs_mem
    intro hzero
    rw [hzero, mul_zero] at hmul1
    exact zero_ne_one hmul1

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
