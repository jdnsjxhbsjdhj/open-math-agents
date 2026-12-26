import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H3.R1
-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1.H3`
(Platt-Trudgian finite-height Riemann Hypothesis up to `3 * 10^12` and no zeros below `14`).

In this file we prove unconditionally from Mathlib:
1. Conjugation and functional-equation symmetry of `completedRiemannZeta` and `riemannZeta`,
   reducing zero-free regions in `(0, 1) x (0, 14)` to `[1/2, 1) x (0, 14)`.
2. Reality and continuity of `t ↦ completedRiemannZeta (1/2 + I * t)` for `t > 0`, and
   equivalence of its zeros with critical-line zeros of `riemannZeta`.
3. Finiteness of nontrivial zeros of `riemannZeta` in `(0, 1) x (0, T]` for every `T > 0`
   via the entire completion `xi s = s * (1 - s) * completedRiemannZeta₀ s - 1`, together with
   positivity of `analyticOrderAt riemannZeta ρ` at every nontrivial zero.
4. Turing critical-line zero-matching: `K` consecutive sign changes of
   `Re (completedRiemannZeta (1/2 + I * t))` in `(0, T]` together with total multiplicity
   at most `K` in `(0, 1) x (0, T]` force every zero in `(0, 1) x (0, T]` onto `Re ρ = 1/2`.

This reduces `H3` to two decoupled inputs:
- `H1`: no zeros of `riemannZeta` in `[1/2, 1) x (0, 14)`,
- `H2`: Turing sign-change matching for `completedRiemannZeta` on the critical line up to
        some `T ≥ 3 * 10^12` (Platt-Trudgian 2021).
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1

open Complex Real Set Filter Topology
open scoped ComplexConjugate

/- Part 1: Symmetry and critical-line reality of `completedRiemannZeta` -/

private lemma gammaR_conj (s : ℂ) : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi
  rw [Complex.conj_ofReal] at h
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj, ← h]
  congr 2 <;> simp [map_div₀, map_neg, map_ofNat]

private lemma completedZeta_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hcs : 0 < (conj s).re := by simpa using hs
  have key {z : ℂ} (hz : 0 < z.re) : completedRiemannZeta z = riemannZeta z * Complex.Gammaℝ z := by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [riemannZeta_def_of_ne_zero hz0]
    exact (div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hz)).symm
  rw [key hcs, key hs, map_mul, riemannZeta_conj, gammaR_conj]

private lemma completedZeta_conj (s : ℂ) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  rcases lt_or_ge 0 s.re with hs | hs
  · exact completedZeta_conj_of_re_pos hs
  · have h1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
    have hcs : conj (1 - s) = 1 - conj s := by simp
    have h := completedZeta_conj_of_re_pos h1
    rwa [hcs, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub] at h

private lemma riemannZeta_eq_zero_iff_completed {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  simp [Complex.Gammaℝ_ne_zero_of_re_pos hs]

private lemma riemannZeta_eq_zero_one_sub_conj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hζ : riemannZeta ρ = 0) : riemannZeta (1 - conj ρ) = 0 := by
  have hre : 0 < (1 - conj ρ).re := by simp; linarith
  rw [riemannZeta_eq_zero_iff_completed hre, completedRiemannZeta_one_sub, completedZeta_conj]
  have hΛ : completedRiemannZeta ρ = 0 := (riemannZeta_eq_zero_iff_completed h0).mp hζ
  simp [hΛ]

private lemma completedZeta_critical_im_eq_zero (t : ℝ) :
    (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).im = 0 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have h1s : 1 - s = conj s := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have hconj : conj (completedRiemannZeta s) = completedRiemannZeta s := by
    rw [← completedZeta_conj, ← h1s, completedRiemannZeta_one_sub]
  have him := congrArg Complex.im hconj
  simp at him
  linarith

private lemma completedZeta_critical_eq_zero_iff (t : ℝ) :
    (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re = 0 ↔
      riemannZeta (1 / 2 + (t : ℂ) * Complex.I) = 0 := by
  have hre : 0 < (1 / 2 + (t : ℂ) * Complex.I).re := by simp
  rw [riemannZeta_eq_zero_iff_completed hre]
  constructor
  · intro h
    apply Complex.ext
    · simpa using h
    · simpa using completedZeta_critical_im_eq_zero t
  · intro h
    rw [h]; simp

private lemma continuousOn_completedZeta_critical_re :
    ContinuousOn (fun t : ℝ => (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re)
      (Set.Ioi 0) := by
  intro t ht
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hdiff : DifferentiableAt ℂ completedRiemannZeta s :=
    differentiableAt_completedZeta hs0 hs1
  let path : ℝ → ℂ := fun u => (1 / 2 : ℂ) + (u : ℂ) * Complex.I
  have hpath : Continuous path := by unfold path; fun_prop
  have hcomp : ContinuousAt (completedRiemannZeta ∘ path) t :=
    ContinuousAt.comp (g := completedRiemannZeta) (f := path) hdiff.continuousAt hpath.continuousAt
  exact (ContinuousAt.comp (g := Complex.re) (f := completedRiemannZeta ∘ path)
    Complex.continuous_re.continuousAt hcomp).continuousWithinAt

/- Part 2: Finiteness of nontrivial zeros up to height `T` and positive analytic order -/

private noncomputable def xi (s : ℂ) : ℂ :=
  s * (1 - s) * completedRiemannZeta₀ s - 1

private lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_const 1 |>.sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const 1)

private lemma xi_zero : xi 0 = -1 := by
  simp [xi]

private lemma xi_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (1 - s) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

private lemma xi_eventually_ne_zero (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, xi w ≠ 0 := by
  have han : AnalyticOnNhd ℂ xi Set.univ :=
    differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ
  have hloc := (han z (Set.mem_univ z)).eventually_eq_zero_or_eventually_ne_zero
  rcases hloc with hzero | hne
  · exfalso
    have heq : Set.EqOn xi 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hzero
    have h0 := heq (Set.mem_univ (0 : ℂ))
    simp [xi_zero] at h0
  · exact hne

private lemma finite_zeros_up_to (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  set K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) T
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  set Z : Set ℂ := {z ∈ K | xi z = 0}
  have hZ_closed : IsClosed Z :=
    hK_compact.isClosed.inter (isClosed_eq differentiable_xi.continuous continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (fun _ hz => hz.1)
  have hZ_fin : Z.Finite := by
    have hcov : ∀ z ∈ Z, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ∩ Z ⊆ {z} := by
      intro z _
      have hne := xi_eventually_ne_zero z
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨r, hr, hball⟩ := hne
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
      intro w ⟨hwU, hwZ⟩
      by_contra hne_wz
      exact hball hwU hne_wz hwZ.2
    choose U hU_open hU_mem hU_sub using hcov
    have hZ_sub : Z ⊆ ⋃ z : Z, U z.1 z.2 := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hU_mem z hz⟩
    obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover (fun z : Z => U z.1 z.2)
      (fun z => hU_open z.1 z.2) hZ_sub
    have hsub_fin : Z ⊆ ↑(t.image Subtype.val) := by
      intro w hw
      have hw' := ht hw
      simp only [Set.mem_iUnion, Finset.mem_coe] at hw' ⊢
      obtain ⟨z, hz_t, hwU⟩ := hw'
      have hweq : w = z.1 := hU_sub z.1 z.2 ⟨hwU, hw⟩
      exact Finset.mem_image.mpr ⟨z, hz_t, hweq.symm⟩
    exact (t.image Subtype.val).finite_toSet.subset hsub_fin
  refine hZ_fin.subset ?_
  intro ρ ⟨hζ, hre0, hre1, him0, himT⟩
  refine ⟨⟨⟨hre0.le, hre1.le⟩, ⟨him0.le, himT⟩⟩, ?_⟩
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hre0
  have hρ1 : ρ ≠ 1 := fun h => by simp [h] at hre1
  rw [xi_eq_mul_completed hρ0 hρ1, (riemannZeta_eq_zero_iff_completed hre0).mp hζ, mul_zero]

private lemma analyticOrderAt_pos_of_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (hre0 : 0 < ρ.re) (_hre1 : ρ.re < 1) (him0 : 0 < ρ.im) :
    1 ≤ (analyticOrderAt riemannZeta ρ).toNat := by
  set Q : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    constructor
    · simp only [add_re, Complex.smul_re, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.1
      · nlinarith [hx.1, hy.1]
    · simp only [add_im, Complex.smul_im, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2
      · nlinarith [hx.2, hy.2]
  have hQ_pre : IsPreconnected Q := hQ_conv.isPreconnected
  have hQ_diff : DifferentiableOn ℂ riemannZeta Q := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [hs.2]
    exact (differentiableAt_riemannZeta hs1).differentiableWithinAt
  have hQ_an : AnalyticOnNhd ℂ riemannZeta Q := hQ_diff.analyticOnNhd hQ_open
  have hρQ : ρ ∈ Q := ⟨hre0, him0⟩
  have hne_zero : analyticOrderAt riemannZeta ρ ≠ 0 := by
    intro h0
    have h := analyticOrderAt_eq_zero.mp h0
    rcases h with hna | hnz
    · exact hna (hQ_an ρ hρQ)
    · exact hnz hζ
  have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hev : riemannZeta =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have heq : Set.EqOn riemannZeta 0 Q :=
      hQ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hQ_pre hρQ hev
    have h2I : (2 : ℂ) + Complex.I ∈ Q := by simp [Q]
    have hval := heq h2I
    have hnz : riemannZeta ((2 : ℂ) + Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp)
    exact hnz hval
  have hpos : (0 : ℕ) < (analyticOrderAt riemannZeta ρ).toNat := by
    rcases ENat.ne_top_iff_exists.mp hne_top with ⟨n, hn⟩
    rw [← hn] at hne_zero ⊢
    simp only [ENat.toNat_natCast]
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      exact hne_zero rfl
    omega
  omega

/- Part 3: Turing sign-change matching on the critical line -/

private lemma critical_zeros_of_sign_changes {T : ℝ} {K : ℕ} {t : Fin (K + 1) → ℝ}
    (ht0 : 0 < t 0) (htT : t (Fin.last K) ≤ T) (hmono : StrictMono t)
    (hsign : ∀ j : Fin K,
      (completedRiemannZeta (1 / 2 + (t j.castSucc : ℂ) * Complex.I)).re *
        (completedRiemannZeta (1 / 2 + (t j.succ : ℂ) * Complex.I)).re < 0) :
    ∃ S : Finset ℂ, S.card = K ∧
      ∀ z ∈ S, z.re = 1 / 2 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0 := by
  set g : ℝ → ℝ := fun u => (completedRiemannZeta (1 / 2 + (u : ℂ) * Complex.I)).re
  have hex : ∀ j : Fin K, ∃ γ : ℝ, t j.castSucc < γ ∧ γ < t j.succ ∧ g γ = 0 := by
    intro j
    have hlt : t j.castSucc < t j.succ := hmono Fin.castSucc_lt_succ
    have hpos : 0 < t j.castSucc := by
      rcases eq_or_lt_of_le (Fin.zero_le j.castSucc) with h0 | h0
      · rw [← h0]; exact ht0
      · exact ht0.trans (hmono h0)
    have hcont : ContinuousOn g (Set.Icc (t j.castSucc) (t j.succ)) :=
      continuousOn_completedZeta_critical_re.mono (fun u hu => lt_of_lt_of_le hpos hu.1)
    have hprod : g (t j.castSucc) * g (t j.succ) < 0 := hsign j
    have hzero_mem : ∃ γ ∈ Set.Icc (t j.castSucc) (t j.succ), g γ = 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with hneg | hpos_a
      · have hpos_b : 0 < g (t j.succ) := by nlinarith
        exact intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos_b.le⟩
      · have hneg_b : g (t j.succ) < 0 := by nlinarith
        exact intermediate_value_Icc' hlt.le hcont ⟨hneg_b.le, hpos_a.le⟩
    obtain ⟨γ, ⟨hlo, hhi⟩, hγ0⟩ := hzero_mem
    have hne_a : γ ≠ t j.castSucc := by
      intro h; rw [h] at hγ0; simp [hγ0] at hprod
    have hne_b : γ ≠ t j.succ := by
      intro h; rw [h] at hγ0; simp [hγ0] at hprod
    exact ⟨γ, lt_of_le_of_ne hlo hne_a.symm, lt_of_le_of_ne hhi hne_b, hγ0⟩
  choose γ hγ_lo hγ_hi hγ_zero using hex
  have hγ_strict : StrictMono γ := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      change i.1 + 1 ≤ j.1
      exact hij
    have ht_le : t i.succ ≤ t j.castSucc := hmono.monotone hle
    exact (hγ_hi i).trans (ht_le.trans_lt (hγ_lo j))
  let f : Fin K → ℂ := fun j => 1 / 2 + (γ j : ℂ) * Complex.I
  have hf_inj : Function.Injective f := by
    intro i j hij
    have him := congrArg Complex.im hij
    simp [f] at him
    exact hγ_strict.injective him
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    have hre : (f j).re = 1 / 2 := by simp [f]
    have him0 : 0 < (f j).im := by
      simp only [f, add_im, one_div, inv_im, im_ofNat, neg_zero, zero_div, mul_im,
        ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add]
      have hpos : 0 < t j.castSucc := by
        rcases eq_or_lt_of_le (Fin.zero_le j.castSucc) with h0 | h0
        · rw [← h0]; exact ht0
        · exact ht0.trans (hmono h0)
      exact hpos.trans (hγ_lo j)
    have himT : (f j).im ≤ T := by
      simp only [f, add_im, one_div, inv_im, im_ofNat, neg_zero, zero_div, mul_im,
        ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add]
      have hle : t j.succ ≤ t (Fin.last K) := hmono.monotone (Fin.le_last j.succ)
      exact (hγ_hi j).le.trans (hle.trans htT)
    have hζ : riemannZeta (f j) = 0 :=
      (completedZeta_critical_eq_zero_iff (γ j)).mp (hγ_zero j)
    exact ⟨hre, him0, himT, hζ⟩

/- Part 4: Public hypotheses and main theorem -/

/-- No zeros of `riemannZeta` in the right half of the critical strip with `0 < ρ.im < 14`. -/
def H1 : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im < 14 → False

/-- Turing sign-change matching for `completedRiemannZeta` on the critical line up to `3 * 10^12`:
there exist `T ≥ 3 * 10^12`, `K : ℕ`, and `K + 1` strictly increasing heights in `(0, T]` with
consecutive sign changes of `Re (completedRiemannZeta (1/2 + I * t))` matching the total
multiplicity of critical-strip zeros up to height `T` (Platt-Trudgian 2021). -/
def H2 : Prop :=
  ∃ T : ℝ, 3 * 10 ^ 12 ≤ T ∧
  ∃ K : ℕ, ∃ t : Fin (K + 1) → ℝ,
    0 < t 0 ∧
    t (Fin.last K) ≤ T ∧
    StrictMono t ∧
    (∀ j : Fin K,
      (completedRiemannZeta (1 / 2 + (t j.castSucc : ℂ) * Complex.I)).re *
        (completedRiemannZeta (1 / 2 + (t j.succ : ℂ) * Complex.I)).re < 0) ∧
    (∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤ (K : ℝ)

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1.H3 := by
  classical
  intro h1 h2 ρ hζ hre0 hre1 him0 himT
  constructor
  · obtain ⟨T, hT, K, t, ht0, htT, hmono, hsign, hcount⟩ := h2
    obtain ⟨S, hScard, hS⟩ := critical_zeros_of_sign_changes ht0 htT hmono hsign
    have hfin := finite_zeros_up_to T
    set F : Finset ℂ := hfin.toFinset
    let w : ℂ → ℝ := fun z =>
      if 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T then
        ((analyticOrderAt riemannZeta z).toNat : ℝ)
      else 0
    have hsupp : ∀ z ∉ F, w z = 0 := by
      intro z hz
      dsimp [w]
      split_ifs with hc
      · rcases hc with ⟨hzre0, hzre1, hzim0, hzimT⟩
        have hnz : riemannZeta z ≠ 0 := by
          intro h0
          exact hz (hfin.mem_toFinset.mpr ⟨h0, hzre0, hzre1, hzim0, hzimT⟩)
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hnz)]
        simp
      · rfl
    have htsum_eq : (∑' z : ℂ, w z) = ∑ z ∈ F, w z := tsum_eq_sum hsupp
    have hF_le : ∑ z ∈ F, w z ≤ (K : ℝ) := htsum_eq ▸ hcount
    have hS_sub : S ⊆ F := by
      intro z hz
      obtain ⟨hzre, hzim0, hzimT, hzζ⟩ := hS z hz
      exact hfin.mem_toFinset.mpr ⟨hzζ, by linarith, by linarith, hzim0, hzimT⟩
    have hρ_mem : ρ ∈ F :=
      hfin.mem_toFinset.mpr ⟨hζ, hre0, hre1, him0, himT.trans hT⟩
    have hw_nn : ∀ z : ℂ, 0 ≤ w z := by
      intro z; dsimp [w]; split_ifs <;> positivity
    have hw_ge_one : ∀ z ∈ F, (1 : ℝ) ≤ w z := by
      intro z hz
      obtain ⟨hzζ, hzre0, hzre1, hzim0, hzimT⟩ := hfin.mem_toFinset.mp hz
      dsimp [w]
      rw [if_pos ⟨hzre0, hzre1, hzim0, hzimT⟩]
      exact_mod_cast analyticOrderAt_pos_of_zero hzζ hzre0 hzre1 hzim0
    by_cases hρS : ρ ∈ S
    · exact (hS ρ hρS).1
    · exfalso
      have hins_sub : insert ρ S ⊆ F := Finset.insert_subset_iff.mpr ⟨hρ_mem, hS_sub⟩
      have hcard_ins : (insert ρ S).card = K + 1 := by
        rw [Finset.card_insert_of_notMem hρS, hScard]
      have hsum_ins : ((K + 1 : ℕ) : ℝ) ≤ ∑ z ∈ insert ρ S, w z := by
        calc
          ((K + 1 : ℕ) : ℝ) = ∑ _z ∈ insert ρ S, (1 : ℝ) := by
            simp [hcard_ins]
          _ ≤ ∑ z ∈ insert ρ S, w z :=
            Finset.sum_le_sum fun z hz => hw_ge_one z (hins_sub hz)
      have hsum_le : ∑ z ∈ insert ρ S, w z ≤ ∑ z ∈ F, w z :=
        Finset.sum_le_sum_of_subset_of_nonneg hins_sub (fun z _ _ => hw_nn z)
      push_cast at hsum_ins
      linarith
  · by_contra hlt
    push Not at hlt
    rcases le_or_gt (1 / 2 : ℝ) ρ.re with hge | hlow
    · exact h1 ρ hζ hge hre1 him0 hlt
    · have hζ' : riemannZeta (1 - conj ρ) = 0 := riemannZeta_eq_zero_one_sub_conj hre0 hre1 hζ
      have hge' : 1 / 2 ≤ (1 - conj ρ).re := by simp; linarith
      have hlt1' : (1 - conj ρ).re < 1 := by simp; linarith
      have him0' : 0 < (1 - conj ρ).im := by simp; exact him0
      have him14' : (1 - conj ρ).im < 14 := by simp; exact hlt
      exact h1 (1 - conj ρ) hζ' hge' hlt1' him0' him14'

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1
