import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos5.erdos_5.variants.hildebrand_maier_measure.R2.H1.R1.H1.R1.H2
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier case triage: Kimi (OpenResearch | OpenCode).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/41abc6edd48a0edc82f0636438f3c957a730f5aa/proofs/Erdos10.erdos_10.variants.gallagher.R1.H2.R2.H2.lean
-- Adapted from the merged Gallagher development (PR #182295 by krumaleksandrov-hub, Apache-2.0).
-- The original provenance follows. We use its Landau bounds, including the exclusion of nonquadratic characters.
/- Original source description of the imported lemmas.
Step Erdos10.erdos_10.variants.gallagher.R1.H2.R2.H2 (Erdős 10, Gallagher variant), Lean 4 / Mathlib.
H2: explicit formula ⇒ short-interval estimate over primitive characters (log-free zero density by the Selberg-sieve zero detector and a Bessel-Schur duality, Landau zero-free region, dyadic assembly).
The modules of the Gallagher development are concatenated below in dependency order, restricted to
the declarations this step uses; each sits in its own section.

Ported code (Apache-2.0), kept with its provenance notes:
  UpLBlock: # Block-series continuation of `L(s, χ)` (ported)

  Ported verbatim (namespace renamed) from the merged Apache-2.0 Bombieri–Vinogradov proof
  `ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H1`
  (section `BVHeight`, adapted there from kimihiro64/bombieri-vinogradov and PrimeNumberTheoremAnd,
  Apache-2.0).

  For a nonprincipal `χ` mod `N`, on `ball (2 + i t) (7/4)`:
  `L(s, χ) = ∑_k ∑_{j mod N} χ(j) (kN + j)^{-s}` with block majorant `(4 + |t|) N² (k+1)^{-5/4}`.
  UpZetaEM: # Euler–Maclaurin series for `(s - 1) ζ(s)` (ported)

  Ported verbatim (namespace renamed) from the merged Apache-2.0 proof
  `Erdos32.erdos_32.variants.log_squared` (namespace `OMAHoheisel`, section
  (Polynomial growth of `Z` on `Re s ≥ 1/20`)).
  `En n s = (s-1) n^{-s} + (n+1)^{1-s} - n^{1-s}`, `‖En n s‖ ≤ ‖s-1‖ ‖s‖ n^{-σ-1}`,
  `Sser s = ∑ En (n+1) s = (s - 1) ζ(s) - 1` for `Re s > 1`.
-/

section
open scoped BigOperators Classical
open Finset Real Complex Filter Topology
namespace Gallagher
noncomputable def Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ :=
  if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; DirichletCharacter.LFunction χ s
lemma Lfun_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) : Lfun χ = χ.LFunction := by
  funext s; unfold Lfun; rw [dif_neg (NeZero.ne r)]
end Gallagher
end
section
section
noncomputable section
open Complex Filter LSeries Metric Set Topology
namespace Gallagher.BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith
noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)
theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)
theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring
noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s
theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)
theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)
theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl
  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _
theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs
end
end Gallagher.BVHeight
end
end
end
section
open Complex Filter Topology
namespace Gallagher
noncomputable def Lzeta : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma Lzeta_of_ne {s : ℂ} (hs : s ≠ 1) : Lzeta s = (s - 1) * riemannZeta s := by
  unfold Lzeta; rw [Function.update_of_ne hs]
lemma Lzeta_one : Lzeta 1 = 1 := by unfold Lzeta; simp
lemma Lzeta_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    Lzeta =ᶠ[𝓝 s] (fun w => (w - 1) * riemannZeta w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Lzeta_of_ne hw
lemma differentiable_Lzeta : Differentiable ℂ Lzeta := by
  have hcont : ContinuousAt Lzeta 1 := by
    unfold Lzeta
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one
  have hoff : DifferentiableOn ℂ Lzeta (Set.univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const _)).mul (differentiableAt_riemannZeta hs1)
    exact (hd.congr_of_eventuallyEq (Lzeta_eventuallyEq hs1)).differentiableWithinAt
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (s := Set.univ) (c := 1) Filter.univ_mem).mp ⟨hoff, hcont⟩
  exact fun s => (h s (Set.mem_univ s)).differentiableAt Filter.univ_mem
noncomputable def Lent {r : ℕ} (χ : DirichletCharacter ℂ r) : ℂ → ℂ :=
  if r = 1 then Lzeta else Lfun χ
lemma ne_one_of_primitive {r : ℕ} (hr : 2 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    χ ≠ 1 := by
  intro h
  have : NeZero r := ⟨by omega⟩
  have hc := hχ
  unfold DirichletCharacter.IsPrimitive at hc
  rw [h, DirichletCharacter.conductor_one] at hc
  omega
lemma differentiable_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Differentiable ℂ (Lent χ) := by
  unfold Lent
  split_ifs with h1
  · exact differentiable_Lzeta
  · have : NeZero r := ⟨by omega⟩
    rw [Lfun_eq]
    exact DirichletCharacter.differentiable_LFunction (ne_one_of_primitive (by omega) χ hχ)
lemma Lent_eq_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = (s - 1) * Lfun χ s := by
  subst hr1
  unfold Lent
  rw [if_pos rfl, Lzeta_of_ne hs, Lfun_eq, DirichletCharacter.LFunction_modOne_eq]
lemma Lent_eventuallyEq_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ =ᶠ[𝓝 s] (fun w => (w - 1) * Lfun χ w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Lent_eq_mul χ hr1 hw
lemma Lent_eq_Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r ≠ 1) : Lent χ = Lfun χ := by
  unfold Lent; rw [if_neg hr1]
lemma Lent_zero_iff {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = 0 ↔ Lfun χ s = 0 := by
  by_cases hr1 : r = 1
  · rw [Lent_eq_mul χ hr1 hs, mul_eq_zero, sub_eq_zero]
    simp [hs]
  · rw [Lent_eq_Lfun χ hr1]
lemma Lent_one_ne_zero {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Lent χ 1 ≠ 0 := by
  by_cases hr1 : r = 1
  · unfold Lent; rw [if_pos hr1, Lzeta_one]; exact one_ne_zero
  · rw [Lent_eq_Lfun χ hr1]
    have : NeZero r := ⟨by omega⟩
    rw [Lfun_eq]
    exact DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_primitive (by omega) χ hχ)
lemma analyticAt_Lfun {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (Lfun χ) s := by
  have : NeZero r := ⟨by omega⟩
  rw [Lfun_eq]
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw)
lemma order_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) : analyticOrderAt (Lent χ) s = analyticOrderAt (Lfun χ) s := by
  by_cases hr1 : r = 1
  · rw [analyticOrderAt_congr (Lent_eventuallyEq_mul χ hr1 hs)]
    have h1 : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
    have : (fun w => (w - 1) * Lfun χ w) = (fun w : ℂ => w - 1) * Lfun χ := rfl
    rw [this, analyticOrderAt_mul h1 (analyticAt_Lfun hr χ hs),
      (analyticOrderAt_eq_zero (f := fun w : ℂ => w - 1)).mpr (Or.inr (sub_ne_zero.mpr hs)), zero_add]
  · rw [Lent_eq_Lfun χ hr1]
lemma logDeriv_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) (hL : Lfun χ s ≠ 0) :
    deriv (Lent χ) s / Lent χ s =
      deriv (Lfun χ) s / Lfun χ s + (if r = 1 then 1 / (s - 1) else 0) := by
  by_cases hr1 : r = 1
  · rw [if_pos hr1, (Lent_eventuallyEq_mul χ hr1 hs).deriv_eq, Lent_eq_mul χ hr1 hs]
    have hd : HasDerivAt (fun w => (w - 1) * Lfun χ w)
        (1 * Lfun χ s + (s - 1) * deriv (Lfun χ) s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (analyticAt_Lfun hr χ hs).differentiableAt.hasDerivAt
    rw [hd.deriv]
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp
    ring
  · rw [if_neg hr1, Lent_eq_Lfun χ hr1, add_zero]
end Gallagher
end
section
open Complex Metric Set Filter Topology LSeries
namespace Gallagher
noncomputable def Kz : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma Kz_nonneg : 0 ≤ Kz := tsum_nonneg fun _ => by positivity
theorem norm_LFunction_le_ball (t : ℝ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖χ.LFunction s‖ ≤ (4 + |t|) * (N : ℝ) ^ 2 * Kz := by
  have hsum := BVHeight.characterLBlockMajorant_summable t N
  have hle : ∀ k, ‖BVHeight.characterLBlock χ k s‖ ≤ BVHeight.characterLBlockMajorant t N k :=
    fun k => BVHeight.norm_characterLBlock_le t χ hχ k hs
  have hns : Summable (fun k => ‖BVHeight.characterLBlock χ k s‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hs, BVHeight.characterLBlockSeries]
  calc ‖∑' k, BVHeight.characterLBlock χ k s‖ ≤ ∑' k, ‖BVHeight.characterLBlock χ k s‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k, BVHeight.characterLBlockMajorant t N k := hns.tsum_le_tsum hle hsum
    _ = (4 + |t|) * (N : ℝ) ^ 2 * Kz := by
        unfold BVHeight.characterLBlockMajorant Kz
        rw [tsum_mul_left]
noncomputable def S₀ : ℝ := ∑' n : ℕ, ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖
lemma summable_S₀ : Summable (fun n : ℕ => ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖) :=
  (LSeriesSummable_one_iff.mpr (by simp; norm_num)).norm
lemma one_le_S₀ : 1 ≤ S₀ := by
  have h := summable_S₀.le_tsum 1 (fun n _ => norm_nonneg _)
  have h1 : ‖term 1 ((23 / 20 : ℝ) : ℂ) 1‖ = 1 := by simp [term]
  unfold S₀; linarith
lemma S₀_pos : 0 < S₀ := lt_of_lt_of_le one_pos one_le_S₀
theorem norm_LFunction_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 23 / 20) : 1 / S₀ ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  set f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod N)) *
    (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) with hf
  have hfs : LSeriesSummable f s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1)
  have hterm : ∀ n, ‖term f s n‖ ≤ ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_term_eq, norm_term_eq, if_neg hn, if_neg hn]
    have hre : ((23 / 20 : ℝ) : ℂ).re = s.re := by rw [hs]; simp
    rw [hre]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [hf, Pi.mul_apply, norm_mul, Pi.one_apply, norm_one]
    have h1 : ‖χ (n : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ (n : ZMod N)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbound : ‖LSeries f s‖ ≤ S₀ :=
    (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hterm summable_S₀)
  have h1 : (1 : ℝ) ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * S₀ := by
    calc (1 : ℝ) = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s * LSeries f s‖ := by
          rw [hf, hmul, norm_one]
      _ = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * ‖LSeries f s‖ := norm_mul _ _
      _ ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * S₀ :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  rw [div_le_iff₀ S₀_pos]
  linarith
end Gallagher
end
section
open Complex Metric Set Filter Topology LSeries
namespace Gallagher
noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)
lemma norm_etaTerm_le (t : ℝ) (k : ℕ) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖etaTerm k s‖ ≤ (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
  have hxy : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 * k + 1 ≤ 2 * k + 2 by omega)
  have h := BVHeight.norm_cpow_neg_sub_le t hx1 hxy (le_of_lt (BVHeight.hre t hs)) (BVHeight.hnorm t hs)
  have e1 : ((((2 * k + 1 : ℕ) : ℝ)) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : ((((2 * k + 2 : ℕ) : ℝ)) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [e1, e2] at h
  have hdiff : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h
  unfold etaTerm
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (show k + 1 ≤ 2 * k + 1 by omega))
    (by norm_num)
lemma differentiable_etaTerm (k : ℕ) : Differentiable ℂ (etaTerm k) := by
  intro s
  unfold etaTerm
  have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k + 2 ≠ 0 by omega)
  exact ((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
    ((differentiableAt_id.neg).const_cpow (Or.inl h2))
noncomputable def etaSeries (s : ℂ) : ℂ := ∑' k : ℕ, etaTerm k s
lemma summable_majorant (t : ℝ) : Summable (fun k : ℕ => (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).mul_left _
lemma etaSeries_differentiableOn (t : ℝ) :
    DifferentiableOn ℂ etaSeries (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_majorant t)
    (fun k => (differentiable_etaTerm k).differentiableOn) isOpen_ball
    (fun k _w hw => norm_etaTerm_le t k hw)
lemma norm_etaSeries_le (t : ℝ) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖etaSeries s‖ ≤ (4 + |t|) * Kz := by
  have hle := fun k => norm_etaTerm_le t k hs
  have hns : Summable (fun k => ‖etaTerm k s‖) :=
    (summable_majorant t).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖etaSeries s‖ ≤ ∑' k, ‖etaTerm k s‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := hns.tsum_le_tsum hle (summable_majorant t)
    _ = (4 + |t|) * Kz := by rw [tsum_mul_left]; rfl
lemma etaSeries_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaSeries s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) := by
    have := (LSeriesSummable_one_iff.mpr hs)
    have h2 := (summable_nat_add_iff 1).mpr this
    refine h2.congr fun n => ?_
    simp [LSeries.term, Nat.cast_add]
  have hz : riemannZeta s = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; push_cast; rfl
  set f : ℕ → ℂ := fun n => 1 / ((n + 1 : ℕ) : ℂ) ^ s with hf
  have he : Summable (fun k => f (2 * k)) := hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hsum.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd he ho
  have hodd : ∀ k, f (2 * k + 1) = (2 : ℂ) ^ (-s) * f k := by
    intro k
    simp only [hf]
    have : ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, natCast_mul_natCast_cpow, Complex.cpow_neg]
    push_cast
    field_simp
  have htodd : ∑' k, f (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    simp_rw [hodd]; rw [tsum_mul_left, hz]
  have h3 : ∑' n, f n = riemannZeta s := hz.symm
  have hteven : ∑' k, f (2 * k) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    linear_combination hsplit - htodd + h3
  have hterm : ∀ k, etaTerm k s = f (2 * k) - f (2 * k + 1) := by
    intro k
    simp only [etaTerm, hf, Complex.cpow_neg, one_div]
  unfold etaSeries
  simp_rw [hterm]
  rw [he.tsum_sub ho, hteven, htodd]
  ring
lemma one_notMem_ball {t : ℝ} (ht : 3 ≤ |t|) : (1 : ℂ) ∉ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
  rw [mem_ball, dist_eq_norm, not_lt]
  have h := Complex.abs_im_le_norm ((1 : ℂ) - (2 + I * t))
  simp at h
  linarith
lemma etaSeries_eq {t : ℝ} (ht : 3 ≤ |t|) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    etaSeries s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have h1 : (1 : ℂ) ∉ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := one_notMem_ball ht
  have hE : AnalyticOnNhd ℂ etaSeries (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
    (etaSeries_differentiableOn t).analyticOnNhd isOpen_ball
  have hZ : AnalyticOnNhd ℂ (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s)
      (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    have hw1 : w ≠ 1 := fun h => h1 (h ▸ hw)
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)))).mul
      (differentiableAt_riemannZeta hw1) |>.differentiableWithinAt
  have hc : (2 + I * t : ℂ) ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := mem_ball_self (by norm_num)
  have heq : etaSeries =ᶠ[𝓝 (2 + I * t : ℂ)] (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I * t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
    filter_upwards [hV] with z hz
    exact etaSeries_eq_of_one_lt_re hz
  exact hE.eqOn_of_preconnected_of_eventuallyEq hZ (convex_ball _ _).isPreconnected hc heq hs
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
noncomputable def etaZero (k : ℤ) : ℂ := 1 + ((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) * I
lemma two_mul_two_cpow (s : ℂ) :
    2 * (2 : ℂ) ^ (-s) = Complex.exp ((1 - s) * (Real.log 2 : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  rw [show (1 - s) * (Real.log 2 : ℂ) = (Real.log 2 : ℂ) + (Real.log 2 : ℂ) * -s by ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
theorem one_sub_two_cpow_lower : ∃ c > 0, ∀ s : ℂ, |s.re - 1| ≤ 2 →
    (∀ k : ℤ, 1 / 400 ≤ ‖s - etaZero k‖) → c ≤ ‖1 - 2 * (2 : ℂ) ^ (-s)‖ := by
  set l : ℝ := Real.log 2 with hl
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  set K : Set ℂ := {u : ℂ | |u.re| ≤ 2 * l ∧ |u.im| ≤ Real.pi ∧ l / 400 ≤ ‖u‖} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · exact isClosed_le (continuous_abs.comp continuous_re) continuous_const
      apply IsClosed.inter
      · exact isClosed_le (continuous_abs.comp continuous_im) continuous_const
      · exact isClosed_le continuous_const continuous_norm
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * l + Real.pi, fun u hu => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im u
      linarith [hu.1, hu.2.1]
  have hne : ∀ u ∈ K, 1 - Complex.exp u ≠ 0 := by
    intro u hu h
    have h1 : Complex.exp u = 1 := by linear_combination -h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have him : u.im = n * (2 * Real.pi) := by rw [hn]; simp
    have hn0 : n = 0 := by
      have h2 := hu.2.1
      rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
      have h3 : |(n : ℝ)| ≤ 1 / 2 := by
        by_contra hc; push Not at hc
        have : (1 / 2) * (2 * Real.pi) < |(n : ℝ)| * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hc (by positivity)
        linarith [Real.pi_pos]
      have : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) ≤ 1 / 2 := by rw [Int.cast_abs]; exact h3
        exact_mod_cast (show ((|n| : ℤ) : ℝ) < 1 by linarith)
      exact Int.abs_lt_one_iff.mp this
    rw [hn, hn0] at hu
    have := hu.2.2
    simp at this
    linarith
  by_cases hKn : K.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hKc.exists_isMinOn hKn
      ((continuous_const.sub Complex.continuous_exp).norm.continuousOn)
    refine ⟨‖1 - Complex.exp u₀‖, norm_pos_iff.mpr (hne u₀ hu₀), ?_⟩
    intro s hs hfar
    set u : ℂ := (1 - s) * (l : ℂ) with hu
    set n : ℤ := round (u.im / (2 * Real.pi)) with hn
    set u' : ℂ := u - n * (2 * Real.pi * I) with hu'
    have hexp : Complex.exp u' = Complex.exp u := by
      rw [hu', Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hu'K : u' ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · have : u'.re = (1 - s.re) * l := by simp [hu', hu]
        rw [this, abs_mul, abs_of_pos hl0, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hs hl0.le
      · have him : u'.im = u.im - n * (2 * Real.pi) := by simp [hu']
        rw [him]
        have hr := abs_sub_round (u.im / (2 * Real.pi))
        rw [← hn] at hr
        have hpi : 0 < 2 * Real.pi := by positivity
        have : u.im - n * (2 * Real.pi) = (u.im / (2 * Real.pi) - n) * (2 * Real.pi) := by
          field_simp
        rw [this, abs_mul, abs_of_pos hpi]
        nlinarith [Real.pi_pos]
      · have hk := hfar (-n)
        have heq : u' = -(l : ℂ) * (s - etaZero (-n)) := by
          simp only [hu', hu, etaZero, ← hl]
          have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
          push_cast
          field_simp
          ring
        rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
        nlinarith
    have hmin' := hmin hu'K
    simp only [Set.mem_ofPred_eq] at hmin'
    rw [two_mul_two_cpow, ← hexp]
    exact hmin'
  · refine ⟨1, one_pos, fun s hs hfar => ?_⟩
    exfalso
    apply hKn
    refine ⟨(l : ℂ), ?_, ?_, ?_⟩
    · simp [abs_of_pos hl0]; linarith
    · simp [Real.pi_pos.le]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]; linarith
lemma two_pi_div_log_two : 9 ≤ 2 * Real.pi / Real.log 2 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl0]
  linarith
theorem choose_radius (t : ℝ) : ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧
    ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R, ∀ k : ℤ, 1 / 400 ≤ ‖z - etaZero k‖ := by
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  set d : ℤ → ℝ := fun k => ‖etaZero k - z₀‖ with hd
  have hsph : ∀ R, (∀ k, 1 / 400 ≤ |d k - R|) → ∀ z ∈ sphere z₀ R, ∀ k : ℤ, 1 / 400 ≤ ‖z - etaZero k‖ := by
    intro R hR z hz k
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 := hR k
    have h2 : |d k - R| ≤ ‖z - etaZero k‖ := by
      have := abs_norm_sub_norm_le (etaZero k - z₀) (z - z₀)
      simp only [hd]
      rw [hz] at this
      calc |‖etaZero k - z₀‖ - R| ≤ ‖(etaZero k - z₀) - (z - z₀)‖ := this
        _ = ‖z - etaZero k‖ := by rw [norm_sub_rev]; congr 1; ring
    linarith
  by_cases h : ∀ k, 1 / 400 ≤ |d k - 7 / 8|
  · exact ⟨7 / 8, le_refl _, by norm_num, hsph _ h⟩
  · push Not at h
    obtain ⟨k₁, hk₁⟩ := h
    refine ⟨22 / 25, by norm_num, le_refl _, hsph _ fun k => ?_⟩
    by_cases hk : k = k₁
    · subst hk
      rw [abs_lt] at hk₁
      rw [le_abs]; right; linarith [hk₁.1, hk₁.2]
    ·
      have himk : ∀ j : ℤ, |2 * Real.pi * j / Real.log 2 - t| ≤ d j := by
        intro j
        have := Complex.abs_im_le_norm (etaZero j - z₀)
        simp only [hd]
        refine le_trans (le_of_eq ?_) this
        simp only [etaZero, hz₀, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
        have h2320 : (23 / 20 : ℂ).im = 0 := by norm_num
        rw [h2320]
        ring_nf
      have hdiff : 9 ≤ |2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2| := by
        have hkk : (1 : ℝ) ≤ |(k : ℝ) - k₁| := by
          have : (1 : ℤ) ≤ |k - k₁| := Int.one_le_abs (sub_ne_zero.mpr hk)
          exact_mod_cast this
        have e : 2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2 =
            (2 * Real.pi / Real.log 2) * ((k : ℝ) - k₁) := by ring
        rw [e, abs_mul, abs_of_pos (by positivity [Real.log_pos (show (1:ℝ) < 2 by norm_num)])]
        nlinarith [two_pi_div_log_two]
      have h1 := himk k
      have h2 := himk k₁
      have h3 : |2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2| ≤
          |2 * Real.pi * k / Real.log 2 - t| + |2 * Real.pi * k₁ / Real.log 2 - t| := by
        rw [abs_sub_comm (2 * Real.pi * k₁ / Real.log 2) t]
        exact abs_sub_le _ _ _
      rw [abs_lt] at hk₁
      rw [le_abs]; left; linarith
theorem Lzeta_sphere_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧
    ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R, ‖Lzeta z‖ ≤ C * (|t| + 5) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := one_sub_two_cpow_lower
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (23 / 20 : ℂ) 4).exists_bound_of_continuousOn
    differentiable_Lzeta.continuous.continuousOn
  refine ⟨max 1 (max B₀ (Kz / c)), le_max_left _ _, fun t => ?_⟩
  obtain ⟨R, hR1, hR2, hfar⟩ := choose_radius t
  refine ⟨R, hR1, hR2, fun z hz => ?_⟩
  have hzR : ‖z - (23 / 20 + I * t)‖ = R := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hIt : ‖I * (t : ℂ)‖ = |t| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht5 : (1 : ℝ) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have hC : 0 ≤ max 1 (max B₀ (Kz / c)) := le_trans zero_le_one (le_max_left _ _)
  by_cases ht : |t| < 3
  · have hmem : z ∈ closedBall (23 / 20 : ℂ) 4 := by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z - 23 / 20‖ = ‖(z - (23 / 20 + I * t)) + I * t‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
        _ ≤ 4 := by rw [hzR, hIt]; linarith
    calc ‖Lzeta z‖ ≤ B₀ := hB₀ z hmem
      _ ≤ max 1 (max B₀ (Kz / c)) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ = max 1 (max B₀ (Kz / c)) * 1 := (mul_one _).symm
      _ ≤ max 1 (max B₀ (Kz / c)) * (|t| + 5) ^ 2 := mul_le_mul_of_nonneg_left ht5 hC
  · push Not at ht
    have hball : z ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖z - (2 + I * t)‖ = ‖(z - (23 / 20 + I * t)) + (-(17 / 20 : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖(-(17 / 20 : ℂ))‖ := norm_add_le _ _
        _ < 7 / 4 := by
            rw [hzR, norm_neg]
            have : ‖(17 / 20 : ℂ)‖ = 17 / 20 := by
              rw [show (17 / 20 : ℂ) = ((17 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
              norm_num
            rw [this]; linarith
    have hz1 : z ≠ 1 := fun h => one_notMem_ball ht (h ▸ hball)
    have hre : |z.re - 1| ≤ 2 := by
      have h := Complex.abs_re_le_norm (z - (23 / 20 + I * t))
      rw [hzR] at h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at h
      have h2320 : (23 / 20 : ℂ).re = 23 / 20 := by norm_num
      rw [h2320] at h
      rw [abs_le] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
    have hlow' := hlow z hre (hfar z hz)
    have heta := etaSeries_eq ht hball
    have hetab := norm_etaSeries_le t hball
    have hζ : ‖riemannZeta z‖ ≤ (4 + |t|) * Kz / c := by
      rw [le_div_iff₀ hc]
      have h1 : ‖etaSeries z‖ = ‖1 - 2 * (2 : ℂ) ^ (-z)‖ * ‖riemannZeta z‖ := by
        rw [heta, norm_mul]
      have h2 : c * ‖riemannZeta z‖ ≤ ‖1 - 2 * (2 : ℂ) ^ (-z)‖ * ‖riemannZeta z‖ :=
        mul_le_mul_of_nonneg_right hlow' (norm_nonneg _)
      nlinarith [norm_nonneg (riemannZeta z)]
    have hz1n : ‖z - 1‖ ≤ |t| + 5 := by
      calc ‖z - 1‖ = ‖(z - (23 / 20 + I * t)) + (3 / 20 + I * t)‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖(3 / 20 : ℂ) + I * t‖ := norm_add_le _ _
        _ ≤ R + (3 / 20 + |t|) := by
            rw [hzR]
            gcongr
            calc ‖(3 / 20 : ℂ) + I * t‖ ≤ ‖(3 / 20 : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
              _ = 3 / 20 + |t| := by
                rw [hIt, show (3 / 20 : ℂ) = ((3 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
                norm_num
        _ ≤ |t| + 5 := by linarith
    have hKc : 0 ≤ Kz / c := div_nonneg Kz_nonneg hc.le
    rw [Lzeta_of_ne hz1, norm_mul]
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ (|t| + 5) * ((4 + |t|) * Kz / c) :=
          mul_le_mul hz1n hζ (norm_nonneg _) (by positivity)
      _ ≤ (|t| + 5) * ((|t| + 5) * (Kz / c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hKc
      _ = (Kz / c) * (|t| + 5) ^ 2 := by ring
      _ ≤ max 1 (max B₀ (Kz / c)) * (|t| + 5) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)
theorem Lzeta_center_lower (t : ℝ) : (3 / 20) / S₀ ≤ ‖Lzeta (23 / 20 + I * t)‖ := by
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  have hre : z₀.re = 23 / 20 := by simp [hz₀]
  have hz1 : z₀ ≠ 1 := by
    intro h; rw [h] at hre; simp at hre; norm_num at hre
  rw [Lzeta_of_ne hz1, norm_mul]
  have h1 : 3 / 20 ≤ ‖z₀ - 1‖ := by
    have := Complex.abs_re_le_norm (z₀ - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at this
    norm_num at this ⊢; linarith
  have h2 : 1 / S₀ ≤ ‖riemannZeta z₀‖ := by
    have := norm_LFunction_ge (1 : DirichletCharacter ℂ 1) hre
    rwa [DirichletCharacter.LFunction_modOne_eq] at this
  calc 3 / 20 / S₀ = (3 / 20) * (1 / S₀) := by ring
    _ ≤ ‖z₀ - 1‖ * ‖riemannZeta z₀‖ :=
        mul_le_mul h1 h2 (by have := S₀_pos; positivity) (norm_nonneg _)
end Gallagher
end
section
open Complex Metric Set
namespace Gallagher
theorem logDeriv_le_of_zeroFree {G : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hG : DifferentiableOn ℂ G (ball z₀ R)) (hG0 : ∀ z ∈ ball z₀ R, G z ≠ 0)
    (hGM : ∀ z ∈ ball z₀ R, ‖G z‖ ≤ M * ‖G z₀‖) {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 2) :
    ‖deriv G z / G z‖ ≤ 24 * (Real.log M + 1) / R := by
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hGz₀ : G z₀ ≠ 0 := hG0 z₀ hz₀
  set φ : ℂ → ℂ := fun w => deriv G w / G w with hφ
  have hderiv : DifferentiableOn ℂ (deriv G) (ball z₀ R) := hG.deriv isOpen_ball
  have hφd : DifferentiableOn ℂ φ (ball z₀ R) := hderiv.div hG hG0
  obtain ⟨h, hh0, hh⟩ := (hφd.isExactOn_ball).with_val_at z₀ 0
  have hhd : DifferentiableOn ℂ h (ball z₀ R) := fun w hw => (hh w hw).differentiableAt.differentiableWithinAt
  set ψ : ℂ → ℂ := fun w => G w * Complex.exp (-h w) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball z₀ R) :=
    hG.mul (hhd.neg.cexp)
  have hψ' : (ball z₀ R).EqOn (deriv ψ) 0 := by
    intro w hw
    have hGw : HasDerivAt G (deriv G w) w :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp : HasDerivAt (fun w => Complex.exp (-h w)) (Complex.exp (-h w) * (-φ w)) w :=
      ((hh w hw).neg).cexp
    have h2 : HasDerivAt ψ (deriv G w * Complex.exp (-h w) + G w * (Complex.exp (-h w) * -φ w)) w :=
      hGw.mul hexp
    rw [h2.deriv]
    simp only [Pi.zero_apply, hφ]
    field_simp [hG0 w hw]
    ring
  have hconst : ∀ w ∈ ball z₀ R, ψ w = ψ z₀ :=
    fun w hw => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected hψd hψ' hw hz₀
  have hψz₀ : ψ z₀ = G z₀ := by simp [hψ, hh0]
  have hGexp : ∀ w ∈ ball z₀ R, G w = G z₀ * Complex.exp (h w) := by
    intro w hw
    have := hconst w hw
    rw [hψz₀] at this
    simp only [hψ] at this
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre : ∀ w ∈ ball z₀ R, (h w).re ≤ Real.log M + 1 := by
    intro w hw
    have h1 := hGM w hw
    rw [hGexp w hw, norm_mul, Complex.norm_exp] at h1
    have hpos : 0 < ‖G z₀‖ := norm_pos_iff.mpr hGz₀
    have h2 : Real.exp (h w).re ≤ M := by
      have h1' : ‖G z₀‖ * Real.exp (h w).re ≤ ‖G z₀‖ * M := by linarith [h1]
      exact le_of_mul_le_mul_left h1' hpos
    have h3 : (h w).re ≤ Real.log M := by
      rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact h2
    linarith
  have hA : 0 < Real.log M + 1 := by have := Real.log_nonneg hM; linarith
  have hBC : ∀ w, ‖w - z₀‖ ≤ 3 * R / 4 → ‖h w‖ ≤ 6 * (Real.log M + 1) := by
    intro w hw
    set f : ℂ → ℂ := fun u => h (z₀ + u) with hf
    have hfd : DifferentiableOn ℂ f (ball 0 R) := by
      intro u hu
      have hu' : z₀ + u ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hu
      exact ((hhd.differentiableAt (isOpen_ball.mem_nhds hu')).comp u
        (differentiableAt_id.const_add z₀)).differentiableWithinAt
    have hfmaps : MapsTo f (ball 0 R) {u | u.re ≤ Real.log M + 1} := by
      intro u hu
      have hu' : z₀ + u ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hu
      exact hre _ hu'
    have hwu : w - z₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; linarith
    have hf0 : f 0 = 0 := by simp [hf, hh0]
    have hbc := Complex.borelCaratheodory_zero hA hfd hfmaps hR hwu hf0
    simp only [hf, add_sub_cancel] at hbc
    have hden : R / 4 ≤ R - ‖w - z₀‖ := by linarith
    calc ‖h w‖ ≤ 2 * (Real.log M + 1) * ‖w - z₀‖ / (R - ‖w - z₀‖) := hbc
      _ ≤ 2 * (Real.log M + 1) * (3 * R / 4) / (R / 4) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = 6 * (Real.log M + 1) := by field_simp; ring
  have hcl : closedBall z (R / 4) ⊆ ball z₀ R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ < R := by linarith
  have hdc : DiffContOnCl ℂ h (ball z (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z (by positivity : R / 4 ≠ 0)]
    exact hhd.mono hcl
  have hsph : ∀ w ∈ sphere z (R / 4), ‖h w‖ ≤ 6 * (Real.log M + 1) := by
    intro w hw
    apply hBC
    rw [mem_sphere, dist_eq_norm] at hw
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ 3 * R / 4 := by linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc hsph
  have hzball : z ∈ ball z₀ R := by rw [mem_ball, dist_eq_norm]; linarith
  have hhz : deriv h z = φ z := (hh z hzball).deriv
  rw [hhz] at hcauchy
  calc ‖deriv G z / G z‖ = ‖φ z‖ := rfl
    _ ≤ 6 * (Real.log M + 1) / (R / 4) := hcauchy
    _ = 24 * (Real.log M + 1) / R := by field_simp; ring
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
lemma remove_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {ρ : ℂ} (hρ : ρ ∈ U)
    {m : ℕ} (hm : analyticOrderAt f ρ = m) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ G ρ ≠ 0 ∧ ∀ z, f z = (z - ρ) ^ m * G z := by
  obtain ⟨g, hg, hgρ, hev⟩ := (hf ρ hρ).analyticOrderAt_eq_natCast.mp hm
  refine ⟨fun z => if z = ρ then g ρ else f z / (z - ρ) ^ m, ?_, by simpa using hgρ, ?_⟩
  · intro w hw
    by_cases hwρ : w = ρ
    · subst hwρ
      apply hg.congr
      filter_upwards [hev] with z hz
      by_cases hzρ : z = w
      · subst hzρ; simp
      · simp only [if_neg hzρ]
        rw [hz, smul_eq_mul]
        field_simp [pow_ne_zero m (sub_ne_zero.mpr hzρ)]
    · have hev2 : (fun z => f z / (z - ρ) ^ m) =ᶠ[𝓝 w]
          (fun z => if z = ρ then g ρ else f z / (z - ρ) ^ m) := by
        filter_upwards [isOpen_ne.mem_nhds hwρ] with z hz
        simp [hz]
      refine AnalyticAt.congr ?_ hev2
      exact (hf w hw).div ((analyticAt_id.sub analyticAt_const).pow m)
        (pow_ne_zero _ (sub_ne_zero.mpr hwρ))
  · intro z
    by_cases hzρ : z = ρ
    · subst hzρ
      have := hev.self_of_nhds
      simpa using this
    · simp only [if_neg hzρ]
      field_simp [pow_ne_zero m (sub_ne_zero.mpr hzρ)]
lemma remove_zeros {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (m : ℂ → ℕ)
    (Z : Finset ℂ) (hZU : ∀ ρ ∈ Z, ρ ∈ U) (hm : ∀ ρ ∈ Z, analyticOrderAt f ρ = m ρ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ (∀ ρ ∈ Z, G ρ ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * G z := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G₁, hG₁, hG₁0, hG₁eq⟩ := ih (fun ρ hρ => hZU ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hm ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZU a (Finset.mem_insert_self a S)
    have hPa : (∏ ρ ∈ S, (a - ρ) ^ (m ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (fun h => ha (h ▸ hρ)))
    have hPan : AnalyticAt ℂ (fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) a := by fun_prop
    have hord : analyticOrderAt G₁ a = m a := by
      have h1 : analyticOrderAt f a =
          analyticOrderAt ((fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) * G₁) a := by
        congr 1; funext z; exact hG₁eq z
      have h0 : analyticOrderAt (fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) a = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hPa)
      rw [analyticOrderAt_mul hPan (hG₁ a haU), h0, zero_add] at h1
      rw [← h1, hm a (Finset.mem_insert_self a S)]
    obtain ⟨G, hG, hGa, hGeq⟩ := remove_zero hG₁ haU hord
    refine ⟨G, hG, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρS
      · exact hGa
      · have := hG₁0 ρ hρS
        rw [hGeq ρ] at this
        exact right_ne_zero_of_mul this
    · intro z
      rw [hG₁eq z, hGeq z, Finset.prod_insert ha]
      ring
lemma orders_finite {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∀ ρ ∈ closedBall z₀ R, analyticOrderAt f ρ ≠ ⊤ := by
  intro ρ hρ
  have hz₀ : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR
  refine hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ R).isPreconnected hz₀ hρ ?_
  rw [(analyticOrderAt_eq_zero (f := f)).mpr (Or.inr hf0)]
  exact ENat.zero_ne_top
theorem landau_logDeriv {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0)
    (hfM : ∀ z ∈ sphere z₀ R, ‖f z‖ ≤ M * ‖f z₀‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ R / 2)
    {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 4) (hfz : f z ≠ 0) :
    ‖deriv f z / f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
      48 * (Real.log M + 1) / R := by
  set U : Set ℂ := {w | AnalyticAt ℂ f w} with hU
  have hfU : AnalyticOnNhd ℂ f U := fun w hw => hw
  have hcU : closedBall z₀ R ⊆ U := fun w hw => hf w hw
  have hZcl : ∀ ρ ∈ Z, ρ ∈ closedBall z₀ R := by
    intro ρ hρ
    rw [mem_closedBall, dist_eq_norm]
    have := ((hZ ρ).mp hρ).2; linarith
  have hfin := orders_finite hR.le hf hf0
  have hm : ∀ ρ ∈ Z, analyticOrderAt f ρ = (analyticOrderNatAt f ρ : ℕ∞) := fun ρ hρ =>
    (Nat.cast_analyticOrderNatAt (hfin ρ (hZcl ρ hρ))).symm
  obtain ⟨G, hG, hG0, hGeq⟩ :=
    remove_zeros hfU (analyticOrderNatAt f) Z (fun ρ hρ => hcU (hZcl ρ hρ)) hm
  set P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ (analyticOrderNatAt f ρ) with hP
  have hfPG : f = fun w => P w * G w := funext hGeq
  have hGnz : ∀ w ∈ closedBall z₀ (R / 2), G w ≠ 0 := by
    intro w hw
    by_cases hwZ : w ∈ Z
    · exact hG0 w hwZ
    · have hfw : f w ≠ 0 := by
        intro h0
        apply hwZ
        rw [hZ]
        refine ⟨h0, ?_⟩
        rw [mem_closedBall, dist_eq_norm] at hw; exact hw
      intro hGw
      apply hfw
      rw [hGeq w, hGw, mul_zero]
  have hz₀Z : P z₀ ≠ 0 := by
    intro h; apply hf0; rw [hGeq z₀]; simp only [hP] at h; rw [h, zero_mul]
  have hGbound : ∀ w ∈ closedBall z₀ R, ‖G w‖ ≤ M * ‖G z₀‖ := by
    have hdc : DiffContOnCl ℂ G (ball z₀ R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z₀ hR.ne']
      exact fun w hw => (hG w (hcU hw)).differentiableAt.differentiableWithinAt
    intro w hw
    have hw' : w ∈ closure (ball z₀ R) := by rw [closure_ball z₀ hR.ne']; exact hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_ hw'
    intro u hu
    rw [frontier_ball z₀ hR.ne', mem_sphere, dist_eq_norm] at hu
    have hfar : ∀ ρ ∈ Z, ‖z₀ - ρ‖ ≤ ‖u - ρ‖ := by
      intro ρ hρ
      have h1 := ((hZ ρ).mp hρ).2
      have h2 : ‖u - z₀‖ ≤ ‖u - ρ‖ + ‖ρ - z₀‖ := by
        calc ‖u - z₀‖ = ‖(u - ρ) + (ρ - z₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z₀ ρ]
      linarith
    have hPle : ‖P z₀‖ ≤ ‖P u‖ := by
      simp only [hP, norm_prod, norm_pow]
      exact Finset.prod_le_prod (fun ρ _ => by positivity)
        (fun ρ hρ => pow_le_pow_left₀ (norm_nonneg _) (hfar ρ hρ) _)
    have hPz₀pos : 0 < ‖P z₀‖ := norm_pos_iff.mpr hz₀Z
    have hfu := hfM u (by rw [mem_sphere, dist_eq_norm]; exact hu)
    rw [hGeq u, hGeq z₀, norm_mul, norm_mul] at hfu
    have hPupos : 0 < ‖P u‖ := lt_of_lt_of_le hPz₀pos hPle
    have : ‖P u‖ * ‖G u‖ ≤ ‖P u‖ * (M * ‖G z₀‖) := by
      calc ‖P u‖ * ‖G u‖ ≤ M * (‖P z₀‖ * ‖G z₀‖) := hfu
        _ ≤ M * (‖P u‖ * ‖G z₀‖) := by gcongr
        _ = ‖P u‖ * (M * ‖G z₀‖) := by ring
    exact le_of_mul_le_mul_left this hPupos
  have hGd : DifferentiableOn ℂ G (ball z₀ (R / 2)) := fun w hw =>
    (hG w (hcU (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw))).differentiableAt.differentiableWithinAt
  have hA := logDeriv_le_of_zeroFree (by positivity : 0 < R / 2) hM hGd
    (fun w hw => hGnz w (ball_subset_closedBall hw))
    (fun w hw => hGbound w (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw))
    (by linarith : ‖z - z₀‖ ≤ R / 2 / 2)
  have hzZ : ∀ ρ ∈ Z, z - ρ ≠ 0 := by
    intro ρ hρ h
    apply hfz
    rw [sub_eq_zero.mp h]
    exact ((hZ ρ).mp hρ).1
  have hPz : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzZ ρ hρ)
  have hGz : G z ≠ 0 := by
    intro h; apply hfz; rw [hGeq z, h, mul_zero]
  have hzU : z ∈ U := hcU (by rw [mem_closedBall, dist_eq_norm]; linarith)
  have hlog : deriv f z / f z = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + deriv G z / G z := by
    have h1 : deriv f z / f z = logDeriv (fun w => P w * G w) z := by
      rw [← hfPG]; rfl
    rw [h1, logDeriv_mul z hPz hGz (by simp only [hP]; fun_prop) (hG z hzU).differentiableAt]
    congr 1
    have hprod := logDeriv_prod (s := Z) (x := z)
      (f := fun ρ (w : ℂ) => (w - ρ) ^ (analyticOrderNatAt f ρ))
      (fun ρ hρ => pow_ne_zero _ (hzZ ρ hρ)) (fun ρ _ => by fun_prop)
    have hPeq : P = (fun w => ∏ ρ ∈ Z, (fun ρ (w : ℂ) => (w - ρ) ^ (analyticOrderNatAt f ρ)) ρ w) := by
      funext w; simp [hP]
    rw [hPeq, hprod]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - ρ) (x := z) (by fun_prop)
      (analyticOrderNatAt f ρ)
    rw [hp, logDeriv_apply]
    simp only [deriv_sub_const, deriv_id'']
    field_simp
  rw [hlog, add_sub_cancel_left]
  calc ‖deriv G z / G z‖ ≤ 24 * (Real.log M + 1) / (R / 2) := hA
    _ = 48 * (Real.log M + 1) / R := by field_simp; ring
end Gallagher
end
section
open Complex Metric Set Filter Topology MeromorphicOn
namespace Gallagher
lemma divisor_eq_order {F : ℂ → ℂ} {U : Set ℂ} (hF : AnalyticOnNhd ℂ F U) {u : ℂ} (hu : u ∈ U)
    (hfin : analyticOrderAt F u ≠ ⊤) :
    divisor F U u = (analyticOrderNatAt F u : ℤ) := by
  rw [hF.divisor_apply hu, ← Nat.cast_analyticOrderNatAt hfin]
  simp
theorem exists_zero_finset {f : ℂ → ℂ} {z₀ : ℂ} {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∃ Z : Finset ℂ, ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ r := by
  set U := closedBall z₀ r
  have hfU : AnalyticOnNhd ℂ f U := hf.mono (closedBall_subset_closedBall hrR)
  have hfinU := orders_finite hr hfU hf0
  have hsupp := (divisor f U).finiteSupport (isCompact_closedBall z₀ r)
  have hsub : {ρ | f ρ = 0 ∧ ‖ρ - z₀‖ ≤ r} ⊆ (divisor f U).support := by
    intro ρ ⟨h0, hρ⟩
    have hρU : ρ ∈ U := by rw [mem_closedBall, dist_eq_norm]; exact hρ
    rw [Function.mem_support, divisor_eq_order hfU hρU (hfinU ρ hρU)]
    have hpos : analyticOrderAt f ρ ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨hfU ρ hρU, h0⟩
    have : analyticOrderNatAt f ρ ≠ 0 := by
      intro h
      apply hpos
      rw [← Nat.cast_analyticOrderNatAt (hfinU ρ hρU), h, Nat.cast_zero]
    exact_mod_cast this
  refine ⟨(hsupp.subset hsub).toFinset, fun ρ => ?_⟩
  rw [Set.Finite.mem_toFinset]; rfl
theorem landau_count {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0)
    (hfM : ∀ z ∈ sphere z₀ R, ‖f z‖ ≤ M * ‖f z₀‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ R / 2) :
    ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) ≤ Real.log M / Real.log 2 := by
  set c : ℂ := (f z₀)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hf0
  set F : ℂ → ℂ := fun z => f z * c with hF
  have hFa : AnalyticOnNhd ℂ F (closedBall z₀ R) := fun z hz => (hf z hz).mul analyticAt_const
  have hFz₀ : F z₀ = 1 := by simp [hF, hc, hf0]
  have hord : ∀ u ∈ closedBall z₀ R, analyticOrderAt F u = analyticOrderAt f u := by
    intro u hu
    have : F = f * (fun _ => c) := rfl
    rw [this, analyticOrderAt_mul (hf u hu) analyticAt_const,
      (analyticOrderAt_eq_zero (f := fun _ : ℂ => c)).mpr (Or.inr hc0), add_zero]
  have habsR : |R| = R := abs_of_pos hR
  have habsr : |R / 2| = R / 2 := abs_of_pos (by positivity)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := z₀) (r := R / 2) (R := R) (M := M) (f := F)
    (by rw [habsr]; positivity) (by rw [habsr, habsR]; linarith) hM (by rw [habsR]; exact hFa)
    (by rw [hFz₀]; exact one_ne_zero)
    (by
      intro z hz
      rw [habsR] at hz
      have := hfM z hz
      simp only [hF, norm_mul, hc, norm_inv]
      rw [mul_inv_le_iff₀ (norm_pos_iff.mpr hf0)]
      linarith)
  rw [hFz₀, norm_one, div_one, show R / (R / 2) = 2 by field_simp] at hJ
  rw [habsr] at hJ
  set U := closedBall z₀ (R / 2)
  have hFU : AnalyticOnNhd ℂ F U := hFa.mono (closedBall_subset_closedBall (by linarith))
  have hfin := orders_finite hR.le hf hf0
  have hsupp : (Function.support (divisor F U)) ⊆ (Z : Set ℂ) := by
    intro u hu
    rw [Function.mem_support] at hu
    have huU : u ∈ U := by
      by_contra h
      exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h)
    have huR : u ∈ closedBall z₀ R := closedBall_subset_closedBall (by linarith) huU
    rw [Finset.mem_coe, hZ]
    refine ⟨?_, by rw [mem_closedBall, dist_eq_norm] at huU; exact huU⟩
    by_contra hfu
    apply hu
    rw [divisor_eq_order hFU huU (by rw [hord u huR]; exact hfin u huR)]
    have : analyticOrderAt F u = 0 := by
      rw [hord u huR]; exact analyticOrderAt_eq_zero.mpr (Or.inr hfu)
    simp [analyticOrderNatAt, this]
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hJ
  have hZU : ∀ ρ ∈ Z, ρ ∈ U := by
    intro ρ hρ; rw [mem_closedBall, dist_eq_norm]; exact ((hZ ρ).mp hρ).2
  have heq : ∀ ρ ∈ Z, (divisor F U ρ : ℝ) = (analyticOrderNatAt f ρ : ℝ) := by
    intro ρ hρ
    have hρR : ρ ∈ closedBall z₀ R := closedBall_subset_closedBall (by linarith) (hZU ρ hρ)
    rw [divisor_eq_order hFU (hZU ρ hρ) (by rw [hord ρ hρR]; exact hfin ρ hρR)]
    simp [analyticOrderNatAt, hord ρ hρR]
  push_cast at hJ
  calc ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) = ∑ ρ ∈ Z, (divisor F U ρ : ℝ) :=
        Finset.sum_congr rfl fun ρ hρ => (heq ρ hρ).symm
    _ ≤ Real.log M / Real.log 2 := hJ
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
noncomputable def Mland (K : ℝ) (r : ℕ) (t : ℝ) : ℝ := K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2
lemma one_le_Mland {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : 1 ≤ Mland K r t := by
  unfold Mland
  have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr)
  have h2 : (1 : ℝ) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have h3 : (1 : ℝ) ≤ K * (r : ℝ) ^ 2 := by nlinarith
  nlinarith
theorem Lent_setup : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ Lent χ (23 / 20 + I * t) ≠ 0 ∧
      ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R,
        ‖Lent χ z‖ ≤ Mland K r t * ‖Lent χ (23 / 20 + I * t)‖ := by
  obtain ⟨Cζ, hCζ, hζ⟩ := Lzeta_sphere_bound
  have hS := S₀_pos
  refine ⟨max 1 (max (Cζ * (20 * S₀ / 3)) (Kz * S₀)), le_max_left _ _, ?_⟩
  intro r χ hr hχ t
  set K := max 1 (max (Cζ * (20 * S₀ / 3)) (Kz * S₀)) with hKdef
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  have hre : z₀.re = 23 / 20 := by simp [hz₀]
  have ht5 : 0 ≤ (|t| + 5) ^ 2 := by positivity
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr)
  by_cases hr1 : r = 1
  · obtain ⟨R, hR1, hR2, hbd⟩ := hζ t
    have hL : Lent χ = Lzeta := by unfold Lent; rw [if_pos hr1]
    have hlow := Lzeta_center_lower t
    have hlow0 : 0 < ‖Lzeta z₀‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨R, hR1, hR2, ?_, ?_⟩
    · rw [hL]; exact norm_pos_iff.mp hlow0
    · intro z hz
      rw [hL]
      have h1 := hbd z hz
      have h2 : 1 ≤ (20 * S₀ / 3) * ‖Lzeta z₀‖ := by
        have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 20 * S₀ / 3 by positivity)
        rwa [show 20 * S₀ / 3 * (3 / 20 / S₀) = 1 by field_simp] at this
      calc ‖Lzeta z‖ ≤ Cζ * (|t| + 5) ^ 2 := h1
        _ ≤ Cζ * (|t| + 5) ^ 2 * ((20 * S₀ / 3) * ‖Lzeta z₀‖) := by
            have : 0 ≤ Cζ * (|t| + 5) ^ 2 := by positivity
            nlinarith
        _ = (Cζ * (20 * S₀ / 3)) * 1 * (|t| + 5) ^ 2 * ‖Lzeta z₀‖ := by ring
        _ ≤ K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖Lzeta z₀‖ := by
            gcongr
            exact le_trans (le_max_left _ _) (le_max_right _ _)
        _ = Mland K r t * ‖Lzeta z₀‖ := by rfl
  · have : NeZero r := ⟨by omega⟩
    have hχ1 := ne_one_of_primitive (by omega) χ hχ
    have hL : Lent χ = χ.LFunction := by rw [Lent_eq_Lfun χ hr1, Lfun_eq]
    have hlow := norm_LFunction_ge χ hre
    have hlow0 : 0 < ‖χ.LFunction z₀‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨22 / 25, by norm_num, le_refl _, ?_, ?_⟩
    · rw [hL]; exact norm_pos_iff.mp hlow0
    · intro z hz
      rw [hL]
      have hball : z ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
        rw [mem_sphere, dist_eq_norm] at hz
        rw [mem_ball, dist_eq_norm]
        calc ‖z - (2 + I * t)‖ = ‖(z - z₀) + (-(17 / 20 : ℂ))‖ := by rw [hz₀]; ring_nf
          _ ≤ ‖z - z₀‖ + ‖(-(17 / 20 : ℂ))‖ := norm_add_le _ _
          _ < 7 / 4 := by
              rw [hz, norm_neg]
              have : ‖(17 / 20 : ℂ)‖ = 17 / 20 := by
                rw [show (17 / 20 : ℂ) = ((17 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
                norm_num
              rw [this]; norm_num
      have h1 := norm_LFunction_le_ball t χ hχ1 hball
      have h2 : 1 ≤ S₀ * ‖χ.LFunction z₀‖ := by
        have := mul_le_mul_of_nonneg_left hlow hS.le
        rwa [show S₀ * (1 / S₀) = 1 by field_simp] at this
      have h4 : (4 + |t|) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
      calc ‖χ.LFunction z‖ ≤ (4 + |t|) * (r : ℝ) ^ 2 * Kz := h1
        _ ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz := by
            have := Kz_nonneg
            gcongr
        _ ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz * (S₀ * ‖χ.LFunction z₀‖) := by
            have : 0 ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz := by have := Kz_nonneg; positivity
            nlinarith
        _ = (Kz * S₀) * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖χ.LFunction z₀‖ := by ring
        _ ≤ K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖χ.LFunction z₀‖ := by
            gcongr
            exact le_trans (le_max_right _ _) (le_max_right _ _)
        _ = Mland K r t * ‖χ.LFunction z₀‖ := rfl
theorem Lent_landau : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ ‖ρ - (23 / 20 + I * t)‖ ≤ R / 2) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) ≤ Real.log (Mland K r t) / Real.log 2) ∧
      ∀ z : ℂ, ‖z - (23 / 20 + I * t)‖ ≤ R / 4 → Lent χ z ≠ 0 →
        ‖deriv (Lent χ) z / Lent χ z - ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ ≤
          55 * (Real.log (Mland K r t) + 1) := by
  obtain ⟨K, hK, hset⟩ := Lent_setup
  refine ⟨K, hK, fun r χ hr hχ t => ?_⟩
  obtain ⟨R, hR1, hR2, h0, hbd⟩ := hset r χ hr hχ t
  have hRpos : 0 < R := by linarith
  have hM := one_le_Mland hK hr t
  have hf : AnalyticOnNhd ℂ (Lent χ) (closedBall (23 / 20 + I * t) R) := fun z _ =>
    (differentiable_Lent hr χ hχ).analyticAt z
  obtain ⟨Z, hZ⟩ := exists_zero_finset (R := R) (r := R / 2) (by linarith) (by linarith) hf h0
  refine ⟨R, hR1, hR2, Z, hZ, landau_count hRpos hM hf h0 hbd Z hZ, ?_⟩
  intro z hz hzne
  have h := landau_logDeriv hRpos hM hf h0 hbd Z hZ hz hzne
  refine h.trans ?_
  have hlog : 0 ≤ Real.log (Mland K r t) + 1 := by have := Real.log_nonneg hM; linarith
  rw [div_le_iff₀ hRpos]
  nlinarith
end Gallagher
end
section
open Complex Filter Topology LSeries
namespace Gallagher
noncomputable def vmCoef {r : ℕ} (χ : DirichletCharacter ℂ r) : ℕ → ℂ :=
  fun n => χ (n : ZMod r) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
noncomputable def vmLS {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ := LSeries (vmCoef χ) s
lemma vmCoef_eq {r : ℕ} (χ : DirichletCharacter ℂ r) :
    vmCoef χ = (fun n : ℕ => χ (n : ZMod r)) *
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := rfl
lemma vmLS_summable {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (vmCoef χ) s := by
  rw [vmCoef_eq]; exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma vmLS_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    vmLS χ s = -deriv (Lfun χ) s / Lfun χ s := by
  rw [vmLS, vmCoef_eq, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, Lfun_eq]
  have hev : χ.LFunction =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ (n : ZMod r)) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 s := (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs
    filter_upwards [hV] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [hev.deriv_eq, DirichletCharacter.LFunction_eq_LSeries χ hs]
lemma re_three_four_one {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ (3 + 4 * z + z ^ 2).re := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  simp only [add_re, mul_re, pow_two, re_ofNat, im_ofNat]
  norm_num
  nlinarith [sq_nonneg (1 + z.re)]
lemma norm_natCast_cpow_I_mul {n : ℕ} (hn : n ≠ 0) (γ : ℝ) : ‖(n : ℂ) ^ (-(γ * I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma term_vm {r : ℕ} (χ : DirichletCharacter ℂ r) {n : ℕ} (hn : n ≠ 0) (σ γ : ℝ) :
    term (vmCoef χ) ((σ : ℂ) + γ * I) n =
      (((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod r) * (n : ℂ) ^ (-(γ * I))) := by
  rw [term_of_ne_zero hn, vmCoef]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e1 : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = ((n : ℂ) ^ (σ : ℂ))⁻¹ := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
      Complex.ofReal_natCast]
  rw [Complex.cpow_add _ _ hn', Complex.ofReal_mul, e1, Complex.cpow_neg]
  have h1 : (n : ℂ) ^ (σ : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have h2 : (n : ℂ) ^ ((γ : ℂ) * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  field_simp
lemma re_ofReal_mul' (x : ℝ) (w : ℂ) : ((x : ℂ) * w).re = x * w.re := by simp
lemma vmLS_re_eq {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    (vmLS χ s).re = ∑' n, (term (vmCoef χ) s n).re := by
  rw [vmLS, LSeries, Complex.re_tsum (vmLS_summable χ hs)]
lemma summable_re_term {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => (term (vmCoef χ) s n).re) :=
  (Complex.reCLM.summable (vmLS_summable χ hs))
lemma cpow_two_mul_I {n : ℕ} (γ : ℝ) :
    (n : ℂ) ^ (-(((2 * γ : ℝ) : ℂ) * I)) = ((n : ℂ) ^ (-((γ : ℂ) * I))) ^ 2 := by
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast; ring
theorem three_four_one {r : ℕ} (χ : DirichletCharacter ℂ r) {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    0 ≤ 3 * (vmLS (1 : DirichletCharacter ℂ r) ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re +
      4 * (vmLS χ ((σ : ℂ) + (γ : ℂ) * I)).re +
      (vmLS (χ ^ 2) ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re := by
  have hre : ∀ g : ℝ, 1 < ((σ : ℂ) + (g : ℂ) * I).re := fun g => by simpa using hσ
  rw [vmLS_re_eq _ (hre 0), vmLS_re_eq _ (hre γ), vmLS_re_eq _ (hre (2 * γ)),
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_re_term _ (hre 0)).mul_left 3).tsum_add ((summable_re_term _ (hre γ)).mul_left 4),
    ← (((summable_re_term _ (hre 0)).mul_left 3).add
      ((summable_re_term _ (hre γ)).mul_left 4)).tsum_add (summable_re_term _ (hre (2 * γ)))]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_vm _ hn, term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul', re_ofReal_mul']
  set Lx : ℝ := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) with hLx
  have hLx0 : 0 ≤ Lx := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set u : ℂ := (n : ℂ) ^ (-((γ : ℂ) * I)) with hu
  have hu1 : ‖u‖ = 1 := norm_natCast_cpow_I_mul hn γ
  have hu0 : (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
  rw [hu0, cpow_two_mul_I, ← hu, MulChar.pow_apply' χ (by norm_num)]
  by_cases hunit : IsUnit (n : ZMod r)
  · rw [MulChar.one_apply hunit]
    have hχ1 : ‖χ (n : ZMod r)‖ = 1 := χ.unit_norm_eq_one hunit.unit
    set z := χ (n : ZMod r) * u with hz
    have hz1 : ‖z‖ = 1 := by rw [hz, norm_mul, hχ1, hu1, one_mul]
    have hzz : χ (n : ZMod r) ^ 2 * u ^ 2 = z ^ 2 := by rw [hz]; ring
    rw [hzz]
    have h := re_three_four_one hz1
    simp only [add_re, mul_re, re_ofNat, im_ofNat] at h
    have e : 3 * (Lx * (1 * 1 : ℂ).re) + 4 * (Lx * z.re) + Lx * (z ^ 2).re =
        Lx * (3 + 4 * z.re + (z ^ 2).re) := by simp; ring
    rw [e]
    apply mul_nonneg hLx0
    norm_num at h ⊢
    linarith
  · rw [MulChar.map_nonunit _ hunit, χ.map_nonunit hunit]
    simp
theorem zeta_plus_nonneg {r : ℕ} (χ : DirichletCharacter ℂ r) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re +
      (vmLS χ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re := by
  have hre : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simpa using hσ
  rw [vmLS_re_eq _ hre, vmLS_re_eq _ hre,
    ← (summable_re_term _ hre).tsum_add (summable_re_term _ hre)]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul']
  have hLx0 : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hu0 : (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
  rw [hu0, mul_one, mul_one, ← mul_add]
  apply mul_nonneg hLx0
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [h1, one_re]
  have h2 := Complex.re_le_norm (-(χ (n : ZMod r)))
  rw [norm_neg] at h2
  have h3 := χ.norm_le_one (n : ZMod r)
  simp at h2
  linarith
end Gallagher
end
section
open Complex Filter Topology LSeries
namespace Gallagher
theorem primePow_vm_le {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if IsPrimePow n ∧ n.minFac = p then
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0) ≤ Real.log p := by
  set f : ℕ → ℝ := fun n => if IsPrimePow n ∧ n.minFac = p then
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0 with hf
  have hinj : Function.Injective (fun k : ℕ => p ^ (k + 1)) := by
    intro a b h
    have := Nat.pow_right_injective hp.two_le h
    omega
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ => p ^ (k + 1)) := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [hf] at hn
    split_ifs at hn with h
    · obtain ⟨hpp, hmin⟩ := h
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [Nat.Prime.pow_minFac hq hk.ne'] at hmin
      subst hmin
      exact ⟨k - 1, by show q ^ (k - 1 + 1) = q ^ k; rw [Nat.sub_add_cancel hk]⟩
    · exact absurd rfl hn
  rw [← hinj.tsum_eq hsupp]
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx0 : 0 < x := by positivity
  have hxh : x ≤ 1 / 2 := by
    have h1 : x ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hp.two_le
    linarith
  have hterm : ∀ k : ℕ, f (p ^ (k + 1)) = Real.log p * x ^ (k + 1) := by
    intro k
    have hpp : IsPrimePow (p ^ (k + 1)) := (hp.isPrimePow).pow (by omega)
    simp only [hf, hpp, Nat.Prime.pow_minFac hp (by omega : k + 1 ≠ 0), and_self, if_true,
      ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 1 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    congr 1
    rw [hx, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  simp_rw [hterm]
  have hgeom : Summable (fun k : ℕ => x ^ k) := summable_geometric_of_lt_one hx0.le (by linarith)
  rw [tsum_mul_left]
  have h1 : ∑' k : ℕ, x ^ (k + 1) = x * (1 - x)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hx0.le (by linarith)]
  rw [h1]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have h2 : x * (1 - x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  calc Real.log p * (x * (1 - x)⁻¹) ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left h2 hlog
    _ = Real.log p := mul_one _
lemma summable_vm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  have h2 := h.norm
  refine h2.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [norm_term_eq, if_neg hn]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.ofReal_re]
  rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
theorem nonCoprime_vm_le {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if Nat.Coprime n r then 0 else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) ≤ Real.log r := by
  have hpt : ∀ n : ℕ, (if Nat.Coprime n r then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) =
      ∑ p ∈ r.primeFactors, (if IsPrimePow n ∧ n.minFac = p then
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0) := by
    intro n
    by_cases hpp : IsPrimePow n
    · obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [Nat.Prime.pow_minFac hq hk.ne']
      simp only [hpp, true_and, Finset.sum_ite_eq]
      have hcop : Nat.Coprime (q ^ k) r ↔ ¬ q ∣ r := by
        rw [Nat.coprime_pow_left_iff hk, Nat.Prime.coprime_iff_not_dvd hq]
      have hmem : q ∈ r.primeFactors ↔ q ∣ r := by
        rw [Nat.mem_primeFactors]; constructor
        · exact fun h => h.2.1
        · exact fun h => ⟨hq, h, by omega⟩
      by_cases hd : q ∣ r
      · rw [if_neg (by rw [hcop]; exact not_not.mpr hd), if_pos (hmem.mpr hd)]
      · rw [if_pos (hcop.mpr hd), if_neg (fun h => hd (hmem.mp h))]
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
      simp [hpp, hΛ]
  simp_rw [hpt]
  have hsum : ∀ p ∈ r.primeFactors, Summable (fun n : ℕ => if IsPrimePow n ∧ n.minFac = p then
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0) := by
    intro p _
    refine (summable_vm_rpow hσ).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · exact le_refl 0
    · split_ifs
      · exact le_refl _
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  rw [Summable.tsum_finsetSum hsum]
  calc ∑ p ∈ r.primeFactors, ∑' n : ℕ, (if IsPrimePow n ∧ n.minFac = p then
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0)
      ≤ ∑ p ∈ r.primeFactors, Real.log p :=
        Finset.sum_le_sum fun p hp => primePow_vm_le (Nat.prime_of_mem_primeFactors hp) hσ
    _ = Real.log (∏ p ∈ r.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log r := by
        apply Real.log_le_log
        · exact Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        · have := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd r)
          rw [← Nat.cast_prod]
          exact_mod_cast this
theorem vmLS_re_le_of_agree {r r' : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ r') (h : ∀ n : ℕ, Nat.Coprime n r → χ (n : ZMod r) = ψ (n : ZMod r'))
    {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    (vmLS χ ((σ : ℂ) + (γ : ℂ) * I)).re ≤ (vmLS ψ ((σ : ℂ) + (γ : ℂ) * I)).re + Real.log r := by
  have hre : 1 < ((σ : ℂ) + (γ : ℂ) * I).re := by simpa using hσ
  set g : ℕ → ℝ := fun n => if Nat.Coprime n r then 0 else
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) with hg
  have hgs : Summable g := by
    refine (summable_vm_rpow hσ).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · show 0 ≤ (if Nat.Coprime n r then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ))
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · show (if Nat.Coprime n r then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) ≤ _
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · exact le_refl _
  rw [vmLS_re_eq _ hre, vmLS_re_eq _ hre]
  have hpt : ∀ n, (term (vmCoef χ) ((σ : ℂ) + (γ : ℂ) * I) n).re ≤
      (term (vmCoef ψ) ((σ : ℂ) + (γ : ℂ) * I) n).re + g n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [term_zero, zero_re, zero_add]
      show 0 ≤ (if Nat.Coprime 0 r then 0 else ArithmeticFunction.vonMangoldt 0 * ((0 : ℕ) : ℝ) ^ (-σ))
      split_ifs <;> simp
    rw [term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul']
    set Lx : ℝ := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) with hLx
    have hLx0 : 0 ≤ Lx := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    by_cases hc : Nat.Coprime n r
    · rw [h n hc]
      have hg0 : g n = 0 := by
        show (if Nat.Coprime n r then (0 : ℝ) else _) = 0
        exact if_pos hc
      rw [hg0, add_zero]
    · have hnu : ¬ IsUnit (n : ZMod r) := by
        rwa [ZMod.isUnit_iff_coprime]
      rw [χ.map_nonunit hnu, zero_mul, zero_re, mul_zero]
      simp only [hg, if_neg hc]
      have hb : -(ψ (n : ZMod r') * (n : ℂ) ^ (-((γ : ℂ) * I))).re ≤ 1 := by
        have h1 := Complex.abs_re_le_norm (ψ (n : ZMod r') * (n : ℂ) ^ (-((γ : ℂ) * I)))
        rw [norm_mul, norm_natCast_cpow_I_mul hn γ, mul_one] at h1
        have h2 := neg_abs_le (ψ (n : ZMod r') * (n : ℂ) ^ (-((γ : ℂ) * I))).re
        have h3 := ψ.norm_le_one (n : ZMod r')
        linarith
      nlinarith
  calc ∑' n, (term (vmCoef χ) ((σ : ℂ) + (γ : ℂ) * I) n).re
      ≤ ∑' n, ((term (vmCoef ψ) ((σ : ℂ) + (γ : ℂ) * I) n).re + g n) :=
        (summable_re_term χ hre).tsum_le_tsum hpt ((summable_re_term ψ hre).add hgs)
    _ = ∑' n, (term (vmCoef ψ) ((σ : ℂ) + (γ : ℂ) * I) n).re + ∑' n, g n :=
        (summable_re_term ψ hre).tsum_add hgs
    _ ≤ _ := by
        have := nonCoprime_vm_le hr hσ
        linarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate
namespace Gallagher
lemma re_one_div_nonneg {s ρ : ℂ} (h : ρ.re ≤ s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp; linarith
lemma re_lt_one_of_zero {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {ρ : ℂ} (h0 : Lfun χ ρ = 0)
    (h1 : ρ ≠ 1) : ρ.re < 1 := by
  by_contra hge
  push Not at hge
  rw [Lfun_eq] at h0
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h1) hge h0
theorem vmLS_re_upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ψ.IsPrimitive → ∀ (σ γ : ℝ), 1 < σ → σ ≤ 6 / 5 →
    ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun ψ ρ = 0 ∧ ρ ≠ 1 ∧ ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (Lent ψ) ρ) ∧
      (∀ ρ, Lfun ψ ρ = 0 → ρ ≠ 1 → ‖ρ - (23 / 20 + I * γ)‖ ≤ 7 / 16 → ρ ∈ Z) ∧
      (vmLS ψ ((σ : ℂ) + (γ : ℂ) * I)).re ≤
        -(∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re) +
          (if r = 1 then (1 / ((σ : ℂ) + (γ : ℂ) * I - 1)).re else 0) +
          55 * (Real.log (Mland K r γ) + 1) := by
  obtain ⟨K, hK, hland⟩ := Lent_landau
  refine ⟨K, hK, fun r ψ hr hψ σ γ hσ hσ2 => ?_⟩
  have : NeZero r := ⟨by omega⟩
  obtain ⟨R, hR1, hR2, Z, hZ, -, hlog⟩ := hland r ψ hr hψ γ
  set z : ℂ := (σ : ℂ) + (γ : ℂ) * I with hz
  have hzre : z.re = σ := by simp [hz]
  have hz1 : z ≠ 1 := by intro h; rw [h] at hzre; simp at hzre; linarith
  have hzL : Lfun ψ z ≠ 0 := by
    intro h; exact absurd (re_lt_one_of_zero ψ h hz1) (by rw [hzre]; linarith)
  have hzE : Lent ψ z ≠ 0 := by rw [Ne, Lent_zero_iff ψ hz1]; exact hzL
  have hzdist : ‖z - (23 / 20 + I * γ)‖ ≤ R / 4 := by
    have e : z - (23 / 20 + I * γ) = ((σ - 23 / 20 : ℝ) : ℂ) := by
      rw [hz]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hE := hlog z hzdist hzE
  have hmemZ : ∀ ρ ∈ Z, Lfun ψ ρ = 0 ∧ ρ ≠ 1 ∧ ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (Lent ψ) ρ := by
    intro ρ hρ
    obtain ⟨h0, -⟩ := (hZ ρ).mp hρ
    have hρ1 : ρ ≠ 1 := fun h => Lent_one_ne_zero hr ψ hψ (h ▸ h0)
    have hL0 : Lfun ψ ρ = 0 := (Lent_zero_iff ψ hρ1).mp h0
    refine ⟨hL0, hρ1, re_lt_one_of_zero ψ hL0 hρ1, ?_⟩
    have han : AnalyticAt ℂ (Lent ψ) ρ := (differentiable_Lent hr ψ hψ).analyticAt ρ
    have hfin : analyticOrderAt (Lent ψ) ρ ≠ ⊤ := by
      have := orders_finite (R := ‖ρ - 1‖) (z₀ := 1) (norm_nonneg _)
        (fun w _ => (differentiable_Lent hr ψ hψ).analyticAt w) (Lent_one_ne_zero hr ψ hψ)
      exact this ρ (by rw [Metric.mem_closedBall, dist_eq_norm])
    have hpos : analyticOrderAt (Lent ψ) ρ ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨han, h0⟩
    by_contra hlt
    push Not at hlt
    have h00 : analyticOrderNatAt (Lent ψ) ρ = 0 := by omega
    apply hpos
    rw [← Nat.cast_analyticOrderNatAt hfin, h00, Nat.cast_zero]
  refine ⟨Z, hmemZ, ?_, ?_⟩
  · intro ρ h0 h1 hd
    rw [hZ]
    refine ⟨(Lent_zero_iff ψ h1).mpr h0, ?_⟩
    linarith
  ·
    have hvm := vmLS_eq ψ (s := z) (by rw [hzre]; exact hσ)
    have hld := logDeriv_Lent hr ψ hz1 hzL
    set S : ℂ := ∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℂ) / (z - ρ) with hS
    set D : ℂ := deriv (Lent ψ) z / Lent ψ z with hD
    have hv : vmLS ψ z = -(D - (if r = 1 then 1 / (z - 1) else 0)) := by
      rw [hvm, hld]; ring
    have hSre : S.re = ∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℝ) * (1 / (z - ρ)).re := by
      rw [hS, Complex.re_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [div_eq_mul_one_div]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hDre : D.re ≥ S.re - 55 * (Real.log (Mland K r γ) + 1) := by
      have h1 := Complex.abs_re_le_norm (D - S)
      rw [Complex.sub_re] at h1
      have := abs_le.mp (h1.trans hE)
      linarith [this.1]
    rw [hv]
    have hpole : (-(D - (if r = 1 then 1 / (z - 1) else 0))).re =
        -D.re + (if r = 1 then (1 / (z - 1)).re else 0) := by
      split_ifs <;> simp only [Complex.neg_re, Complex.sub_re, Complex.zero_re] <;> ring
    rw [hpole, ← hSre]
    linarith
lemma conj_apply_of_sq_eq_one {r : ℕ} (χ : DirichletCharacter ℂ r) (hχ : χ ^ 2 = 1) (a : ZMod r) :
    conj (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have h1 : χ a ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ (by norm_num), hχ, MulChar.one_apply hu]
    have h2 : χ a = 1 ∨ χ a = -1 := by
      have : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases h2 with h | h <;> rw [h] <;> simp
  · rw [χ.map_nonunit hu, map_zero]
lemma conj_LSeries {f : ℕ → ℂ} (hf : ∀ n, conj (f n) = f n) (s : ℂ) :
    conj (LSeries f (conj s)) = LSeries f s := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_of_ne_zero hn, term_of_ne_zero hn, map_div₀, hf n]
  congr 1
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
theorem Lent_conj {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (s : ℂ) : Lent χ (conj s) = conj (Lent χ s) := by
  have : NeZero r := ⟨by omega⟩
  set G : ℂ → ℂ := conj ∘ Lent χ ∘ conj with hG
  have hd := differentiable_Lent hr χ hχ
  have hGd : Differentiable ℂ G := fun x => by
    rw [hG]; exact differentiableAt_conj_conj_iff.mpr (hd (conj x))
  have hcoef : ∀ n : ℕ, conj (χ (n : ZMod r)) = χ (n : ZMod r) := fun n =>
    conj_apply_of_sq_eq_one χ hreal _
  have heq : Lent χ =ᶠ[𝓝 (2 : ℂ)] G := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hcz : (conj z).re = z.re := Complex.conj_re z
    have hcz1 : conj z ≠ 1 := by intro h; rw [h] at hcz; simp at hcz; linarith
    have hL : ∀ w : ℂ, 1 < w.re → Lfun χ w = LSeries (fun n : ℕ => χ (n : ZMod r)) w := fun w hw => by
      rw [Lfun_eq]; exact DirichletCharacter.LFunction_eq_LSeries χ hw
    have hconjL : conj (Lfun χ (conj z)) = Lfun χ z := by
      rw [hL _ (by rw [hcz]; exact hz), hL _ hz]
      exact conj_LSeries hcoef z
    simp only [hG, Function.comp_apply]
    by_cases hr1 : r = 1
    · rw [Lent_eq_mul χ hr1 hz1, Lent_eq_mul χ hr1 hcz1, map_mul, hconjL, map_sub, Complex.conj_conj,
        map_one]
    · rw [Lent_eq_Lfun χ hr1, hconjL]
  have hA : AnalyticOnNhd ℂ (Lent χ) Set.univ := fun z _ => hd.analyticAt z
  have hB : AnalyticOnNhd ℂ G Set.univ := fun z _ => hGd.analyticAt z
  have h := hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (Set.mem_univ 2) heq
    (Set.mem_univ (conj s))
  rw [h]
  simp [hG]
theorem Lfun_conj_zero {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) : Lfun χ (conj ρ) = 0 := by
  have hc1 : conj ρ ≠ 1 := by
    intro h; apply h1; rw [← Complex.conj_conj ρ, h, map_one]
  rw [← Lent_zero_iff χ hc1, Lent_conj hr χ hχ hreal, (Lent_zero_iff χ h1).mpr h0, map_zero]
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate
namespace Gallagher
noncomputable def C1 (K : ℝ) : ℝ := 55 * (Real.log K + 3 + 2 * Real.log 5)
lemma one_le_log_four : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith
lemma log_Mland_le {K : ℝ} (hK : 1 ≤ K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T) (hr : 1 ≤ r)
    (hrQ : r ≤ Q) {t : ℝ} (ht : |t| ≤ 2 * T) :
    55 * (Real.log (Mland K r t) + 1) ≤ C1 K * Real.log ((Q : ℝ) * T) := by
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrQR : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
  have hL : Real.log ((Q : ℝ) * T) = Real.log Q + Real.log T :=
    Real.log_mul (by positivity) (by positivity)
  have hL1 : 1 ≤ Real.log ((Q : ℝ) * T) := by
    have : (4 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
    exact one_le_log_four.trans (Real.log_le_log (by norm_num) this)
  have hM : Real.log (Mland K r t) = Real.log K + 2 * Real.log r + 2 * Real.log (|t| + 5) := by
    unfold Mland
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h1 : Real.log r ≤ Real.log Q := Real.log_le_log (by linarith) hrQR
  have h2 : Real.log (|t| + 5) ≤ Real.log 5 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    have := abs_nonneg t
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  unfold C1
  rw [hM]
  have hB : 0 ≤ Real.log K + 1 + 2 * Real.log 5 := by positivity
  nlinarith
lemma sum_drop_le {Z : Finset ℂ} (f : ℂ → ℝ) (hf : ∀ ρ ∈ Z, 0 ≤ f ρ) : -(∑ ρ ∈ Z, f ρ) ≤ 0 := by
  have := Finset.sum_nonneg hf; linarith
lemma sum_drop_one {Z : Finset ℂ} (m : ℂ → ℕ) (g : ℂ → ℝ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ)
    (hg : ∀ ρ ∈ Z, 0 ≤ g ρ) {ρ₀ : ℂ} (h₀ : ρ₀ ∈ Z) :
    -(∑ ρ ∈ Z, (m ρ : ℝ) * g ρ) ≤ -g ρ₀ := by
  have hnn : ∀ ρ ∈ Z, 0 ≤ (m ρ : ℝ) * g ρ := fun ρ hρ => mul_nonneg (Nat.cast_nonneg _) (hg ρ hρ)
  have h1 := Finset.single_le_sum hnn h₀
  have h2 : g ρ₀ ≤ (m ρ₀ : ℝ) * g ρ₀ := by
    have : (1 : ℝ) ≤ m ρ₀ := by exact_mod_cast hm ρ₀ h₀
    nlinarith [hg ρ₀ h₀]
  linarith
lemma sum_drop_two {Z : Finset ℂ} (m : ℂ → ℕ) (g : ℂ → ℝ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ)
    (hg : ∀ ρ ∈ Z, 0 ≤ g ρ) {ρ₁ ρ₂ : ℂ} (h₁ : ρ₁ ∈ Z) (h₂ : ρ₂ ∈ Z) (hne : ρ₁ ≠ ρ₂) :
    -(∑ ρ ∈ Z, (m ρ : ℝ) * g ρ) ≤ -(g ρ₁ + g ρ₂) := by
  have hnn : ∀ ρ ∈ Z, 0 ≤ (m ρ : ℝ) * g ρ := fun ρ hρ => mul_nonneg (Nat.cast_nonneg _) (hg ρ hρ)
  have hsub : ({ρ₁, ρ₂} : Finset ℂ) ⊆ Z := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₁
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact h₂
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ hρ _ => hnn ρ hρ)
  rw [Finset.sum_pair hne] at h1
  have e1 : g ρ₁ ≤ (m ρ₁ : ℝ) * g ρ₁ := by
    have : (1 : ℝ) ≤ m ρ₁ := by exact_mod_cast hm ρ₁ h₁
    nlinarith [hg ρ₁ h₁]
  have e2 : g ρ₂ ≤ (m ρ₂ : ℝ) * g ρ₂ := by
    have : (1 : ℝ) ≤ m ρ₂ := by exact_mod_cast hm ρ₂ h₂
    nlinarith [hg ρ₂ h₂]
  linarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
lemma re_one_div_sub (σ t : ℝ) (ρ : ℂ) :
    (1 / ((σ : ℂ) + (t : ℂ) * I - ρ)).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf
lemma C1_ge {K : ℝ} (hK : 1 ≤ K) : 165 ≤ C1 K := by
  unfold C1
  have := Real.log_nonneg hK
  have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
  nlinarith
theorem zeta_zero_gap : ∃ δ₀ > 0, ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ≠ 1 → |ρ.im| ≤ 1 →
    ρ.re ≤ 1 - δ₀ := by
  set K₁ : Set ℂ := {s | s.re = 1 ∧ |s.im| ≤ 1} with hK₁
  have hK₁c : IsCompact K₁ := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_eq continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2, fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [hs.1] at h; simp at h; linarith [hs.2]
  set U : Set ℂ := {s | Lzeta s ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun differentiable_Lzeta.continuous continuous_const
  have hsub : K₁ ⊆ U := by
    intro s hs
    show Lzeta s ≠ 0
    by_cases h1 : s = 1
    · rw [h1, Lzeta_one]; exact one_ne_zero
    · rw [Lzeta_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re (by rw [hs.1]))
  obtain ⟨δ, hδ, hcth⟩ := hK₁c.exists_cthickening_subset_open hUo hsub
  refine ⟨δ, hδ, fun ρ h0 h1 him => ?_⟩
  by_contra hlt
  push Not at hlt
  have hre1 : ρ.re < 1 := by
    by_contra hge; push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge h0
  set s : ℂ := 1 + (ρ.im : ℂ) * I with hs
  have hsK : s ∈ K₁ := ⟨by simp [hs], by simpa [hs] using him⟩
  have hdist : dist ρ s ≤ δ := by
    rw [dist_eq_norm]
    have e : ρ - s = ((ρ.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hρU := hcth (mem_cthickening_of_dist_le ρ s δ K₁ hsK hdist)
  apply hρU
  show Lzeta ρ = 0
  rw [Lzeta_of_ne h1, h0, mul_zero]
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
def UpperProp (K : ℝ) : Prop :=
  ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ψ.IsPrimitive → ∀ (σ γ : ℝ), 1 < σ → σ ≤ 6 / 5 →
    ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun ψ ρ = 0 ∧ ρ ≠ 1 ∧ ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (Lent ψ) ρ) ∧
      (∀ ρ, Lfun ψ ρ = 0 → ρ ≠ 1 → ‖ρ - (23 / 20 + I * γ)‖ ≤ 7 / 16 → ρ ∈ Z) ∧
      (vmLS ψ ((σ : ℂ) + (γ : ℂ) * I)).re ≤
        -(∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re) +
          (if r = 1 then (1 / ((σ : ℂ) + (γ : ℂ) * I - 1)).re else 0) +
          55 * (Real.log (Mland K r γ) + 1)
theorem exists_upperProp : ∃ K : ℝ, 1 ≤ K ∧ UpperProp K := vmLS_re_upper
theorem zeta_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    {σ t : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 6 / 5) (ht : |t| ≤ 2 * T) :
    (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C1 K * Real.log ((Q : ℝ) * T) := by
  obtain ⟨Z, hZ, -, hb⟩ := hup 1 1 le_rfl DirichletCharacter.isPrimitive_one_level_one σ t hσ hσ2
  have hdrop := sum_drop_le (Z := Z)
    (fun ρ' => (analyticOrderNatAt (Lent (1 : DirichletCharacter ℂ 1)) ρ' : ℝ) *
      (1 / ((σ : ℂ) + (t : ℂ) * I - ρ')).re)
    (fun ρ' hρ' => mul_nonneg (Nat.cast_nonneg _) (re_one_div_nonneg (by
      have := (hZ ρ' hρ').2.2.1; simp; linarith)))
  rw [if_pos rfl] at hb
  have hpole : (1 / ((σ : ℂ) + (t : ℂ) * I - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    rw [re_one_div_sub]; simp
  have := log_Mland_le hK hQ hT le_rfl (by omega) ht
  linarith
theorem zero_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) (hγ : |ρ.im| ≤ 2 * T) (hβ : 99 / 100 < ρ.re) (hβ1 : ρ.re < 1)
    {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 6 / 5) :
    (vmLS χ ((σ : ℂ) + (ρ.im : ℂ) * I)).re ≤
      -(1 / (σ - ρ.re)) + (if r = 1 then (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) else 0) +
        C1 K * Real.log ((Q : ℝ) * T) := by
  obtain ⟨Z, hZ, hZmem, hb⟩ := hup r χ hr hχ σ ρ.im hσ hσ2
  have hρZ : ρ ∈ Z := by
    apply hZmem ρ h0 h1
    have e : ρ - (23 / 20 + I * ρ.im) = ((ρ.re - 23 / 20 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdrop := sum_drop_one (Z := Z) (fun ρ' => analyticOrderNatAt (Lent χ) ρ')
    (fun ρ' => (1 / ((σ : ℂ) + (ρ.im : ℂ) * I - ρ')).re) (fun ρ' hρ' => (hZ ρ' hρ').2.2.2)
    (fun ρ' hρ' => re_one_div_nonneg (by have := (hZ ρ' hρ').2.2.1; simp; linarith)) hρZ
  have hval : (1 / ((σ : ℂ) + (ρ.im : ℂ) * I - ρ)).re = 1 / (σ - ρ.re) := by
    rw [re_one_div_sub, sub_self]
    have : σ - ρ.re ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hdrop
  have hpole : (if r = 1 then (1 / ((σ : ℂ) + (ρ.im : ℂ) * I - 1)).re else 0) =
      (if r = 1 then (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) else 0) := by
    split_ifs
    · rw [re_one_div_sub]; simp
    · rfl
  have := log_Mland_le hK hQ hT hr hrQ hγ
  linarith
theorem prim_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hr1 : r ≠ 1) (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive)
    {σ t : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 6 / 5) (ht : |t| ≤ 2 * T) :
    (vmLS ψ ((σ : ℂ) + (t : ℂ) * I)).re ≤ C1 K * Real.log ((Q : ℝ) * T) := by
  obtain ⟨Z, hZ, -, hb⟩ := hup r ψ hr hψ σ t hσ hσ2
  rw [if_neg hr1, add_zero] at hb
  have hdrop := sum_drop_le (Z := Z)
    (fun ρ' => (analyticOrderNatAt (Lent ψ) ρ' : ℝ) * (1 / ((σ : ℂ) + (t : ℂ) * I - ρ')).re)
    (fun ρ' hρ' => mul_nonneg (Nat.cast_nonneg _) (re_one_div_nonneg (by
      have := (hZ ρ' hρ').2.2.1; simp; linarith)))
  have := log_Mland_le hK hQ hT hr hrQ ht
  linarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
lemma arith341 {C₁ 𝓛 X P1 P2 P3 E F : ℝ} (hC₁ : 0 < C₁) (h𝓛 : 1 ≤ 𝓛)
    (h : 0 ≤ 3 * P1 + 4 * P2 + P3) (hP1 : P1 ≤ 4 * ((8 * C₁ + 8) * 𝓛) + C₁ * 𝓛 + 𝓛)
    (hP2 : P2 ≤ -X + E + C₁ * 𝓛) (hP3 : P3 ≤ F + C₁ * 𝓛 + 𝓛)
    (hX : 40 / 11 * ((8 * C₁ + 8) * 𝓛) ≤ X) (hE : 4 * E + F ≤ 4 / 5 * ((8 * C₁ + 8) * 𝓛)) :
    False := by
  have hCL : 0 < C₁ * 𝓛 := by positivity
  nlinarith
lemma arith_two {C₁ 𝓛 G : ℝ} (hC₁ : 0 < C₁) (h𝓛 : 1 ≤ 𝓛)
    (hG : 95 / 1000 * (4 * ((8 * C₁ + 8) * 𝓛)) ≤ G)
    (h : 2 * G ≤ 4 / 10 * ((8 * C₁ + 8) * 𝓛) + 2 * (C₁ * 𝓛)) : False := by
  have hCL : 0 < C₁ * 𝓛 := by positivity
  nlinarith
lemma X_bound {C₂ 𝓛 η σ β : ℝ} (hη : 0 < η) (hinv : 1 / η = 4 * (C₂ * 𝓛)) (hσ : σ = 1 + η)
    (hδ : 1 - β < η / 10) (hβ1 : β < 1) : 40 / 11 * (C₂ * 𝓛) ≤ 1 / (σ - β) := by
  have hpos : 0 < σ - β := by linarith
  have hle : σ - β ≤ 11 / 10 * η := by linarith
  have hCη : C₂ * 𝓛 * η = 1 / 4 := by
    have : C₂ * 𝓛 = 1 / η / 4 := by rw [hinv]; ring
    rw [this]; field_simp
  rw [le_div_iff₀ hpos]
  calc 40 / 11 * (C₂ * 𝓛) * (σ - β) ≤ 40 / 11 * (C₂ * 𝓛) * (11 / 10 * η) := by
        apply mul_le_mul_of_nonneg_left hle
        have : 0 ≤ C₂ * 𝓛 := by
          have h4 : 0 < 1 / η := by positivity
          rw [hinv] at h4; linarith
        positivity
    _ = 4 * (C₂ * 𝓛 * η) := by ring
    _ = 1 := by rw [hCη]; norm_num
lemma C1_pos {K : ℝ} (hK : 1 ≤ K) : 0 < C1 K := lt_of_lt_of_le (by norm_num) (C1_ge hK)
lemma log_QT_ge {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T) : 1 ≤ Real.log ((Q : ℝ) * T) := by
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have : (4 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
  exact one_le_log_four.trans (Real.log_le_log (by norm_num) this)
lemma log_r_le {Q T r : ℕ} (hT : 2 ≤ T) (hr : 1 ≤ r) (hrQ : r ≤ Q) :
    Real.log r ≤ Real.log ((Q : ℝ) * T) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrQR : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  exact Real.log_le_log (by linarith) (by nlinarith)
lemma principal_le {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (vmLS (1 : DirichletCharacter ℂ r) ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t : ℂ) * I)).re + Real.log r :=
  vmLS_re_le_of_agree hr _ _ (fun n hn => by
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n r).mpr hn),
      MulChar.one_apply (isUnit_of_subsingleton _)]) hσ t
lemma pole_zero_eq {η : ℝ} (hη : 0 < η) :
    (1 + η - 1) / ((1 + η - 1) ^ 2 + (0 : ℝ) ^ 2) = 1 / η := by
  have : (1 + η - 1) = η := by ring
  rw [this, zero_pow two_ne_zero, add_zero]; field_simp
theorem case_complex {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hr1 : r ≠ 1) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (hsq : χ ^ 2 ≠ 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) (hγ : |ρ.im| ≤ T) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hinv : 1 / η = 4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)))
    (hδ : 1 - ρ.re < η / 10) (hβ1 : ρ.re < 1) : False := by
  have : NeZero r := ⟨by omega⟩
  have h𝓛 := log_QT_ge hQ hT
  have hlogr := log_r_le hT hr hrQ
  have hβ99 : 99 / 100 < ρ.re := by linarith
  have hγ2 : |ρ.im| ≤ 2 * T := by linarith [show (0 : ℝ) ≤ T by positivity]
  have hσ1 : 1 < 1 + η := by linarith
  have hσ2 : 1 + η ≤ 6 / 5 := by linarith
  have hP1 : (vmLS (1 : DirichletCharacter ℂ r) (((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)).re ≤
      4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) + C1 K * Real.log ((Q : ℝ) * T) +
        Real.log ((Q : ℝ) * T) := by
    have h1' := principal_le hr hσ1 0
    have h2' := zeta_bound hK hup hQ hT hσ1 hσ2 (t := 0) (by simp)
    rw [pole_zero_eq hη, hinv] at h2'
    linarith
  have hP2 := zero_bound hK hup hQ hT hr hrQ χ hχ h0 h1 hγ2 hβ99 hβ1 hσ1 hσ2
  rw [if_neg hr1] at hP2
  set ψ := (χ ^ 2).primitiveCharacter with hψdef
  have hr'1 : 1 ≤ (χ ^ 2).conductor :=
    Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _)
  have hr'r : (χ ^ 2).conductor ≤ r :=
    Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level _)
  have hr'ne : (χ ^ 2).conductor ≠ 1 := fun h =>
    hsq ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
  have hψ : ψ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive _
  have hagree : ∀ n : ℕ, Nat.Coprime n r →
      (χ ^ 2) (n : ZMod r) = ψ (n : ZMod (χ ^ 2).conductor) := by
    intro n hn
    have hc : IsCoprime (n : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ ^ 2) hc
    simpa using this.symm
  have hP3a := vmLS_re_le_of_agree hr (χ ^ 2) ψ hagree hσ1 (2 * ρ.im)
  have hP3b := prim_bound hK hup hQ hT hr'1 (hr'r.trans hrQ) hr'ne ψ hψ hσ1 hσ2 (t := 2 * ρ.im)
    (by rw [abs_mul]; norm_num; linarith)
  have hX := X_bound hη hinv rfl hδ hβ1
  have h341 := three_four_one χ hσ1 ρ.im
  exact arith341 (C1_pos hK) h𝓛 h341 hP1 (E := 0) (by linarith) (F := 0) (by linarith) hX
    (by have hc := C1_pos hK; nlinarith)
end Gallagher
end

/- Landau–Page for divisors of a common modulus.
   At σ = 1 + η each close real zero subtracts at least 10/(11η).
   A single L-function cannot pay for two such terms. In the case of two
   different characters, lift to the common modulus and include their product.
   The four series have nonnegative combined coefficients and only one pole. -/
namespace Gallagher.Page
open Complex Filter Topology LSeries DirichletCharacter

noncomputable def V {r : ℕ} (χ : DirichletCharacter ℂ r) (σ : ℝ) : ℝ :=
  (vmLS χ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re

lemma four_nonneg {q : ℕ} (χ ψ : DirichletCharacter ℂ q)
    (hs : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ V (1 : DirichletCharacter ℂ q) σ + V χ σ + V ψ σ + V (χ * ψ) σ := by
  have hre : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simpa using hσ
  unfold V
  rw [vmLS_re_eq _ hre, vmLS_re_eq _ hre, vmLS_re_eq _ hre, vmLS_re_eq _ hre,
    ← (summable_re_term _ hre).tsum_add (summable_re_term _ hre),
    ← ((summable_re_term _ hre).add (summable_re_term _ hre)).tsum_add (summable_re_term _ hre),
    ← (((summable_re_term _ hre).add (summable_re_term _ hre)).add
      (summable_re_term _ hre)).tsum_add (summable_re_term _ hre)]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_vm _ hn, term_vm _ hn, term_vm _ hn, term_vm _ hn,
    re_ofReal_mul', re_ofReal_mul', re_ofReal_mul', re_ofReal_mul',
    ← mul_add, ← mul_add, ← mul_add]
  apply mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  have hu0 : (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
  rw [hu0, mul_one, mul_one, mul_one, mul_one, MulChar.mul_apply]
  by_cases hu : IsUnit (n : ZMod q)
  · rw [MulChar.one_apply hu]
    have hsq : χ (n : ZMod q) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, hs, MulChar.one_apply hu]
    have hval : χ (n : ZMod q) = 1 ∨ χ (n : ZMod q) = -1 := by
      have hh : (χ (n : ZMod q) - 1) * (χ (n : ZMod q) + 1) = 0 := by
        linear_combination hsq
      simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp hh
    rcases hval with h | h
    · rw [h, one_mul, one_re]
      have hψ := Complex.re_le_norm (-(ψ (n : ZMod q)))
      rw [norm_neg, neg_re] at hψ
      linarith [ψ.norm_le_one (n : ZMod q)]
    · rw [h, neg_one_mul, neg_re, neg_re, one_re]
      linarith
  · rw [MulChar.map_nonunit _ hu, χ.map_nonunit hu, ψ.map_nonunit hu]
    simp

lemma lift_upper {q r : ℕ} (hq : 1 ≤ q) (hd : r ∣ q) (χ : DirichletCharacter ℂ r)
    {σ : ℝ} (hσ : 1 < σ) :
    V (changeLevel hd χ) σ ≤ V χ σ + Real.log q := by
  refine vmLS_re_le_of_agree hq _ _ ?_ hσ 0
  intro n hn
  have hc : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
  simpa using changeLevel_eq_cast_of_dvd' χ hd hc

lemma nonprincipal_upper {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K)
    {q : ℕ} (hq : 2 ≤ q) (ω : DirichletCharacter ℂ q) (hω : ω ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 6/5) :
    V ω σ ≤ C1 K * Real.log ((q : ℝ) * (2 : ℕ)) + Real.log q := by
  have : NeZero q := ⟨by omega⟩
  have hd := ω.conductor_dvd_level
  have h1 : 1 ≤ ω.conductor := Nat.pos_of_ne_zero (conductor_ne_zero _)
  have hn : ω.conductor ≠ 1 := fun h => hω (eq_one_iff_conductor_eq_one.mpr h)
  have h2 := prim_bound hK hup hq (le_refl 2) h1 (Nat.le_of_dvd (by omega) hd) hn
    ω.primitiveCharacter ω.primitiveCharacter_isPrimitive hσ hσ' (t := 0) (by simp)
  have h3 := lift_upper (by omega : 1 ≤ q) hd ω.primitiveCharacter hσ
  rw [changeLevel_primitiveCharacter] at h3
  exact h3.trans (add_le_add_left h2 _)

lemma two_zero_upper {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K)
    {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hrq : r ≤ q) (hr1 : r ≠ 1)
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    {β γ : ℝ} (hβ : 99/100 < β) (hβ1 : β < 1) (hγ : 99/100 < γ) (hγ1 : γ < 1)
    (hb : Lfun χ (β : ℂ) = 0) (hg : Lfun χ (γ : ℂ) = 0) (hne : β ≠ γ)
    {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 6/5) :
    V χ σ ≤ -(1 / (σ - β) + 1 / (σ - γ)) + C1 K * Real.log ((q : ℝ) * (2 : ℕ)) := by
  obtain ⟨Z,hZ,hmem,hupper⟩ := hup r χ hr hχ σ 0 hσ hσ'
  rw [if_neg hr1, add_zero] at hupper
  have inside (x : ℝ) (hx : 99/100 < x) (hx1 : x < 1) (hz : Lfun χ (x : ℂ) = 0) :
      (x : ℂ) ∈ Z := by
    refine hmem _ hz (by exact_mod_cast hx1.ne) ?_
    have he : (x : ℂ) - (23 / 20 + I * ((0:ℝ):ℂ)) = ((x - 23/20 : ℝ) : ℂ) := by
      push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdrop := sum_drop_two (Z := Z) (fun ρ => analyticOrderNatAt (Lent χ) ρ)
    (fun ρ => (1 / ((σ : ℂ) + ((0 : ℝ) : ℂ) * I - ρ)).re)
    (fun ρ hρ => (hZ ρ hρ).2.2.2)
    (fun ρ hρ => re_one_div_nonneg (by have := (hZ ρ hρ).2.2.1; simp; linarith))
    (inside β hβ hβ1 hb) (inside γ hγ hγ1 hg) (by exact_mod_cast hne)
  have he (x : ℝ) (hx : x < 1) :
      (1 / ((σ : ℂ) + ((0:ℝ):ℂ) * I - (x : ℂ))).re = 1 / (σ - x) := by
    rw [re_one_div_sub, ofReal_im, ofReal_re, sub_zero, zero_pow two_ne_zero, add_zero]
    have : σ - x ≠ 0 := by linarith
    field_simp
  rw [he β hβ1,he γ hγ1] at hdrop
  exact hupper.trans (add_le_add hdrop (log_Mland_le hK hq (le_refl 2) hr hrq (t := 0) (by simp)))

lemma lifted_zero {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K)
    {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hd : r ∣ q) (hr1 : r ≠ 1)
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    {β : ℝ} (hβ : 99/100 < β) (hβ1 : β < 1) (hb : Lfun χ (β : ℂ) = 0)
    {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 6/5) :
    V (changeLevel hd χ) σ ≤ -(1 / (σ - β)) + C1 K * Real.log ((q : ℝ) * (2 : ℕ)) +
      Real.log q := by
  have hb' := zero_bound hK hup hq (le_refl 2) hr (Nat.le_of_dvd (by omega) hd) χ hχ
    hb (by exact_mod_cast hβ1.ne) (by simp) hβ hβ1 hσ hσ'
  rw [if_neg hr1, add_zero, ofReal_im, ofReal_re] at hb'
  exact (lift_upper (by omega) hd χ hσ).trans (add_le_add_left hb' _)

lemma same_lift {q r s : ℕ} [NeZero q] (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (he : changeLevel hr χ = changeLevel hs ψ) {γ : ℝ} (hg : Lfun ψ (γ : ℂ) = 0) :
    Lfun χ (γ : ℂ) = 0 := by
  have hrs : r = s := by
    have hc := congrArg (fun ω : DirichletCharacter ℂ q => ω.conductor) he
    change (changeLevel hr χ).conductor = (changeLevel hs ψ).conductor at hc
    rw [conductor_changeLevel, conductor_changeLevel] at hc
    exact (isPrimitive_def χ).mp hχ |>.symm.trans (hc.trans ((isPrimitive_def ψ).mp hψ))
  subst s
  have : χ = ψ := changeLevel_injective hr he
  rw [this]
  exact hg

lemma uniqueness {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K)
    {q r s : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (hrq : r ∣ q) (hsq : s ∣ q)
    (hr1 : r ≠ 1) (hs1 : s ≠ 1) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    {β γ : ℝ} (hb : Lfun χ (β : ℂ) = 0) (hg : Lfun ψ (γ : ℂ) = 0)
    (hβ1 : β < 1) (hγ1 : γ < 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hinv : 1 / η = 4 * ((8 * C1 K + 8) * Real.log ((q : ℝ) * (2 : ℕ))))
    (hdβ : 1 - β < η / 10) (hdγ : 1 - γ < η / 10) : β = γ := by
  by_contra hne
  have : NeZero q := ⟨by omega⟩
  have hL := log_QT_ge hq (le_refl 2)
  have hl := log_r_le (le_refl 2) (by omega : 1 ≤ q) (le_refl q)
  have hCL : 0 < C1 K * Real.log ((q : ℝ) * (2 : ℕ)) :=
    mul_pos (C1_pos hK) (by linarith only [hL])
  have hσ : 1 < 1 + η := by linarith
  have hσ' : 1 + η ≤ 6/5 := by linarith
  have hβ : 99/100 < β := by linarith
  have hγ : 99/100 < γ := by linarith
  have hr' := Nat.le_of_dvd (by omega : 0 < q) hrq
  have hb' := X_bound hη hinv rfl hdβ hβ1
  have hg' := X_bound hη hinv rfl hdγ hγ1
  have hz := zeta_bound hK hup hq (le_refl 2) hσ hσ' (t := 0) (by simp)
  rw [pole_zero_eq hη, hinv] at hz
  have hL0 : 0 < Real.log ((q : ℝ) * (2 : ℕ)) := by linarith only [hL]
  have hreal : χ ^ 2 = 1 := by
    by_contra h
    exact case_complex hK hup hq (le_refl 2) hr hr' hr1 χ hχ h hb
      (by exact_mod_cast hβ1.ne) (by simp) hη hη1 hinv hdβ hβ1
  let A := changeLevel hrq χ
  let B := changeLevel hsq ψ
  have hA : A ^ 2 = 1 := by
    unfold A
    rw [← map_pow, hreal, map_one]
  by_cases he : A = B
  · have hg2 := same_lift hrq hsq χ ψ hχ hψ he hg
    have hu := two_zero_upper hK hup hq hr hr' hr1 χ hχ hβ hβ1 hγ hγ1 hb hg2 hne hσ hσ'
    have hp := zeta_plus_nonneg χ hσ
    unfold V at hu
    have hfalse : (0 : ℝ) < 0 := by
      linear_combination 11 * hp + 11 * hz + 11 * hu + 11 * hb' + 11 * hg' +
        266 * hCL + 288 * hL0
    exact (lt_irrefl _ hfalse)
  · have hn : A * B ≠ 1 := by
      intro h
      apply he
      apply mul_left_cancel (a := A)
      rw [← sq,hA,h]
    have hpos := four_nonneg A B hA hσ
    have hprod := nonprincipal_upper hK hup hq (A*B) hn hσ hσ'
    have hx := lifted_zero hK hup hq hr hrq hr1 χ hχ hβ hβ1 hb hσ hσ'
    have hy := lifted_zero hK hup hq hs hsq hs1 ψ hψ hγ hγ1 hg hσ hσ'
    have h0 : V (1 : DirichletCharacter ℂ q) (1+η) ≤
        V (1 : DirichletCharacter ℂ 1) (1+η) + Real.log q :=
      principal_le (by omega) hσ 0
    change V (1 : DirichletCharacter ℂ 1) (1+η) ≤ _ at hz
    unfold A B at hpos hprod
    have hfalse : (0 : ℝ) < 0 := by
      linear_combination 11 * hpos + 11 * hprod + 11 * hx + 11 * hy + 11 * h0 +
        11 * hz + 11 * hb' + 11 * hg' + 44 * hl + 244 * hCL + 244 * hL0
    exact (lt_irrefl _ hfalse)

end Gallagher.Page

open Filter Gallagher Gallagher.Page

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1.H2 := by
  obtain ⟨K, hK, hup⟩ := exists_upperProp
  let a := 1 / (4 * (8 * C1 K + 8))
  have hC := C1_ge hK
  have ha : 0 < a := by
    unfold a
    have := C1_pos hK
    positivity
  have ha' : a ≤ 1 / 100 := by
    unfold a
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith
  refine ⟨a/20,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with q hq
  rintro β γ ⟨_,hβ,r,hr,χ,hχ,hχ1,hb⟩ ⟨_,hγ,s,hs,ψ,hψ,hψ1,hg⟩ hbq hgq
  have hr1 : r+1 ≠ 1 := by
    intro he
    apply hχ1
    exact DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
      (((DirichletCharacter.isPrimitive_def χ).mp hχ).trans he)
  have hs1 : s+1 ≠ 1 := by
    intro he
    apply hψ1
    exact DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
      (((DirichletCharacter.isPrimitive_def ψ).mp hψ).trans he)
  let L := Real.log ((q : ℝ) * (2 : ℕ))
  have hL : 1 ≤ L := log_QT_ge hq (le_refl 2)
  have hL0 : 0 < L := by linarith
  have hLq : L ≤ 2 * Real.log q := by
    unfold L
    push_cast
    rw [Real.log_mul (by positivity) (by norm_num)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ q by exact_mod_cast hq)]
  have he (x : ℝ) (hx : x < 1) (h : (1-x)*Real.log q < a/20) : 1-x < a/L/10 := by
    rw [div_right_comm, lt_div_iff₀ hL0]
    linarith only [mul_le_mul_of_nonneg_left hLq (sub_nonneg.mpr hx.le),h]
  have hinv : 1/(a/L) = 4*((8*C1 K+8)*L) := by
    unfold a
    have := C1_pos hK
    field_simp
  exact uniqueness hK hup hq (by omega) (by omega) hr hs hr1 hs1 χ ψ hχ hψ
    (by rw [Lfun_eq]; exact hb) (by rw [Lfun_eq]; exact hg)
    hβ hγ (by positivity) ((div_le_self ha.le hL).trans ha') hinv
    (he β hβ hbq) (he γ hγ hgq)
