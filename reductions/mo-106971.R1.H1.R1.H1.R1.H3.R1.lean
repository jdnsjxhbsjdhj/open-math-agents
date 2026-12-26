import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Credit: @bigdegenenergy

open OMA.S_mo_106971
open CategoryTheory Limits AlgebraicTopology
open scoped Topology unitInterval Polynomial

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1

noncomputable section

private abbrev S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}

private def s0 : S3 := ⟨fun i => if i = 0 then 1 else 0, by simp⟩

private def dot4 (u v : E) : ℝ := ∑ i : Fin 4, u i * v i

private def normSq4 (v : E) : ℝ := ∑ i : Fin 4, v i ^ 2

private lemma normSq4_eq (v : E) : normSq4 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [normSq4, Fin.sum_univ_four]

private lemma dot4_eq (u v : E) :
    dot4 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [dot4, Fin.sum_univ_four]

private lemma normSq4_nonneg (v : E) : 0 ≤ normSq4 v := by
  rw [normSq4_eq]
  positivity

private lemma normSq4_sub (u v : E) :
    normSq4 (fun i => u i - v i) = normSq4 u + normSq4 v - 2 * dot4 u v := by
  simp [normSq4_eq, dot4_eq]
  ring

private lemma normSq4_lincomb (a b : ℝ) (u v : E) :
    normSq4 (fun i => a * u i + b * v i) =
      a ^ 2 * normSq4 u + b ^ 2 * normSq4 v + 2 * a * b * dot4 u v := by
  simp [normSq4_eq, dot4_eq]
  ring

private lemma normS3_prop (v : E) (hv : 0 < normSq4 v) :
    ∑ i : Fin 4, (v i / Real.sqrt (normSq4 v)) ^ 2 = 1 := by
  have hsq : Real.sqrt (normSq4 v) ^ 2 = normSq4 v := Real.sq_sqrt (le_of_lt hv)
  have hne : normSq4 v ≠ 0 := ne_of_gt hv
  calc
    ∑ i : Fin 4, (v i / Real.sqrt (normSq4 v)) ^ 2
        = (∑ i : Fin 4, v i ^ 2) / Real.sqrt (normSq4 v) ^ 2 := by
          simp [div_pow, ← Finset.sum_div]
    _ = normSq4 v / normSq4 v := by rw [hsq]; rfl
    _ = 1 := div_self hne

private def normS3 (v : E) (hv : 0 < normSq4 v) : S3 :=
  ⟨fun i => v i / Real.sqrt (normSq4 v), normS3_prop v hv⟩

private lemma normSq4_convex_pos {u v : E} (hu : normSq4 u = 1) (hv : normSq4 v = 1)
    (hdot : -1 < dot4 u v) (t : I) :
    0 < normSq4 (fun i => (1 - (t : ℝ)) * u i + (t : ℝ) * v i) := by
  rw [normSq4_lincomb, hu, hv, mul_one, mul_one]
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have heq : (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * dot4 u v =
      (1 - 2 * (t : ℝ)) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * (1 + dot4 u v) := by ring
  rw [heq]
  by_cases hhalf : (t : ℝ) = 1 / 2
  · rw [hhalf]
    linarith
  · have hpos1 : 0 < (1 - 2 * (t : ℝ)) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hhalf; linarith)
    have hnonneg2 : 0 ≤ 2 * (1 - (t : ℝ)) * (t : ℝ) * (1 + dot4 u v) := by
      have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
      have h2 : 0 ≤ 1 + dot4 u v := by linarith
      positivity
    linarith

private lemma joined_of_dot_gt_neg_one (x y : S3) (hdot : -1 < dot4 x.val y.val) :
    Joined x y := by
  have hpos : ∀ t : I, 0 < normSq4 (fun i => (1 - (t : ℝ)) * x.val i + (t : ℝ) * y.val i) :=
    normSq4_convex_pos x.property y.property hdot
  refine ⟨{
    toFun := fun t => normS3 (fun i => (1 - (t : ℝ)) * x.val i + (t : ℝ) * y.val i) (hpos t)
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have hnum : Continuous (fun t : I => (1 - (t : ℝ)) * x.val i + (t : ℝ) * y.val i) := by
        fun_prop
      have hden : Continuous (fun t : I =>
          Real.sqrt (normSq4 (fun j => (1 - (t : ℝ)) * x.val j + (t : ℝ) * y.val j))) := by
        refine Real.continuous_sqrt.comp ?_
        unfold normSq4
        refine continuous_finsetSum Finset.univ fun j _ => ?_
        fun_prop
      exact hnum.div hden fun t => ne_of_gt (Real.sqrt_pos.mpr (hpos t))
    source' := by
      ext i
      have hx : normSq4 x.val = 1 := x.property
      simp [normS3, hx]
    target' := by
      ext i
      have hy : normSq4 y.val = 1 := y.property
      simp [normS3, hy]
  }⟩

private lemma pathConnectedSpace_S3 : PathConnectedSpace S3 := by
  refine pathConnectedSpace_iff_univ.mpr ⟨s0, Set.mem_univ _, fun y _ => ?_⟩
  rw [joinedIn_univ]
  by_cases h : -1 < dot4 s0.val y.val
  · exact joined_of_dot_gt_neg_one s0 y h
  · let e1 : S3 := ⟨fun i => if i = 1 then 1 else 0, by simp⟩
    have h1 : -1 < dot4 s0.val e1.val := by
      simp [dot4_eq, s0, e1]
    have h2 : -1 < dot4 e1.val y.val := by
      have hy0 : y.val 0 ≤ -1 := by
        have : dot4 s0.val y.val = y.val 0 := by simp [dot4_eq, s0]
        linarith
      have hsum : y.val 0 ^ 2 + y.val 1 ^ 2 + y.val 2 ^ 2 + y.val 3 ^ 2 = 1 := by
        simpa [Fin.sum_univ_four] using y.property
      have hy1 : y.val 1 = 0 := by nlinarith [sq_nonneg (y.val 1), sq_nonneg (y.val 2), sq_nonneg (y.val 3)]
      have hd : dot4 e1.val y.val = y.val 1 := by simp [dot4_eq, e1]
      linarith
    exact (joined_of_dot_gt_neg_one s0 e1 h1).trans (joined_of_dot_gt_neg_one e1 y h2)

-- Stereographic contraction of S3 \ {p} to s0

private lemma dot4_lt_one_of_ne {x p : S3} (hxp : x ≠ p) : dot4 x.val p.val < 1 := by
  have hsq : normSq4 (fun i => x.val i - p.val i) = 2 - 2 * dot4 x.val p.val := by
    rw [normSq4_sub]
    have hx : normSq4 x.val = 1 := x.property
    have hp : normSq4 p.val = 1 := p.property
    linarith
  have hpos : 0 < normSq4 (fun i => x.val i - p.val i) := by
    rw [normSq4_eq]
    by_contra hle
    push Not at hle
    have h0 : x.val 0 - p.val 0 = 0 := by nlinarith [sq_nonneg (x.val 0 - p.val 0), sq_nonneg (x.val 1 - p.val 1), sq_nonneg (x.val 2 - p.val 2), sq_nonneg (x.val 3 - p.val 3)]
    have h1 : x.val 1 - p.val 1 = 0 := by nlinarith [sq_nonneg (x.val 0 - p.val 0), sq_nonneg (x.val 1 - p.val 1), sq_nonneg (x.val 2 - p.val 2), sq_nonneg (x.val 3 - p.val 3)]
    have h2 : x.val 2 - p.val 2 = 0 := by nlinarith [sq_nonneg (x.val 0 - p.val 0), sq_nonneg (x.val 1 - p.val 1), sq_nonneg (x.val 2 - p.val 2), sq_nonneg (x.val 3 - p.val 3)]
    have h3 : x.val 3 - p.val 3 = 0 := by nlinarith [sq_nonneg (x.val 0 - p.val 0), sq_nonneg (x.val 1 - p.val 1), sq_nonneg (x.val 2 - p.val 2), sq_nonneg (x.val 3 - p.val 3)]
    apply hxp
    ext i
    fin_cases i <;> dsimp <;> linarith
  linarith

private def stereo (p x : E) : E :=
  fun i => (x i - dot4 x p * p i) / (1 - dot4 x p)

private def stereoInv (p y : E) : E :=
  fun i => (2 * y i + (normSq4 y - 1) * p i) / (normSq4 y + 1)

private lemma dot4_stereo (p x : E) (hp : normSq4 p = 1) :
    dot4 (stereo p x) p = 0 := by
  have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    rwa [normSq4_eq] at hp
  simp only [stereo, dot4_eq, div_mul_eq_mul_div, ← add_div]
  rw [div_eq_zero_iff]
  left
  linear_combination -(x 0 * p 0 + x 1 * p 1 + x 2 * p 2 + x 3 * p 3) * hp'

private lemma normSq4_stereoInv (p y : E) (hp : normSq4 p = 1) (hyp : dot4 y p = 0) :
    normSq4 (stereoInv p y) = 1 := by
  have hden : normSq4 y + 1 ≠ 0 := by linarith [normSq4_nonneg y]
  have hnum : normSq4 (fun i => 2 * y i + (normSq4 y - 1) * p i) = (normSq4 y + 1) ^ 2 := by
    rw [normSq4_lincomb, hp, hyp]
    ring
  calc
    normSq4 (stereoInv p y)
        = normSq4 (fun i => 2 * y i + (normSq4 y - 1) * p i) / (normSq4 y + 1) ^ 2 := by
          simp [normSq4, stereoInv, div_pow, ← Finset.sum_div]
    _ = (normSq4 y + 1) ^ 2 / (normSq4 y + 1) ^ 2 := by rw [hnum]
    _ = 1 := div_self (pow_ne_zero 2 hden)

private lemma stereoInv_stereo (p x : E) (hp : normSq4 p = 1) (hx : normSq4 x = 1)
    (hd : 1 - dot4 x p ≠ 0) :
    stereoInv p (stereo p x) = x := by
  have hny : normSq4 (stereo p x) = (1 + dot4 x p) / (1 - dot4 x p) := by
    have hnum : normSq4 (fun i => x i - dot4 x p * p i) = 1 - dot4 x p ^ 2 := by
      have hlin : normSq4 (fun i => 1 * x i + (-dot4 x p) * p i) =
          1 ^ 2 * normSq4 x + (-dot4 x p) ^ 2 * normSq4 p + 2 * 1 * (-dot4 x p) * dot4 x p :=
        normSq4_lincomb 1 (-dot4 x p) x p
      have heq : (fun i => x i - dot4 x p * p i) = (fun i => 1 * x i + (-dot4 x p) * p i) := by
        ext i; ring
      rw [heq, hlin, hx, hp]
      ring
    calc
      normSq4 (stereo p x)
          = normSq4 (fun i => x i - dot4 x p * p i) / (1 - dot4 x p) ^ 2 := by
            simp [normSq4, stereo, div_pow, ← Finset.sum_div]
      _ = (1 - dot4 x p ^ 2) / (1 - dot4 x p) ^ 2 := by rw [hnum]
      _ = (1 + dot4 x p) / (1 - dot4 x p) := by
            field_simp [hd]
            ring
  ext i
  simp only [stereoInv, stereo, hny]
  field_simp [hd]
  ring

private lemma path_null_of_avoids (γ : Path s0 s0) (p : S3) (hav : ∀ t : I, γ t ≠ p) :
    Path.Homotopic γ (Path.refl s0) := by
  have hdp : ∀ t : I, 1 - dot4 (γ t).val p.val ≠ 0 :=
    fun t => ne_of_gt (sub_pos.mpr (dot4_lt_one_of_ne (hav t)))
  have hds0 : 1 - dot4 s0.val p.val ≠ 0 := by
    simpa only [γ.source] using hdp 0
  let y : I × I → E := fun st i =>
    (1 - (st.1 : ℝ)) * stereo p.val (γ st.2).val i + (st.1 : ℝ) * stereo p.val s0.val i
  have hyp : ∀ st : I × I, dot4 (y st) p.val = 0 := by
    intro st
    have h1 : dot4 (stereo p.val (γ st.2).val) p.val = 0 :=
      dot4_stereo p.val (γ st.2).val p.property
    have h2 : dot4 (stereo p.val s0.val) p.val = 0 :=
      dot4_stereo p.val s0.val p.property
    simp only [y, dot4_eq] at h1 h2 ⊢
    linear_combination (1 - (st.1 : ℝ)) * h1 + (st.1 : ℝ) * h2
  have hcont_y : Continuous y := by
    refine continuous_pi fun i => ?_
    have hst : Continuous (fun t : I => stereo p.val (γ t).val i) := by
      unfold stereo
      have hdotc : Continuous (fun t : I => dot4 (γ t).val p.val) := by
        unfold dot4
        refine continuous_finsetSum Finset.univ fun j _ => ?_
        exact ((continuous_apply j).comp (continuous_subtype_val.comp γ.continuous)).mul continuous_const
      refine Continuous.div ?_ (continuous_const.sub hdotc) hdp
      exact ((continuous_apply i).comp (continuous_subtype_val.comp γ.continuous)).sub
        (hdotc.mul continuous_const)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hst.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hcont_ny : Continuous (fun st : I × I => normSq4 (y st)) := by
    unfold normSq4
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((continuous_apply j).comp hcont_y).pow 2
  refine ⟨{
    toFun := fun st => ⟨stereoInv p.val (y st), normSq4_stereoInv p.val (y st) p.property (hyp st)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      refine Continuous.div ?_ (hcont_ny.add continuous_const)
        (fun st => by linarith [normSq4_nonneg (y st)])
      exact (continuous_const.mul ((continuous_apply i).comp hcont_y)).add
        ((hcont_ny.sub continuous_const).mul continuous_const)
    map_zero_left := fun t => by
      ext i
      have hy0 : y (0, t) = stereo p.val (γ t).val := by ext j; simp [y]
      change stereoInv p.val (y (0, t)) i = (γ t).val i
      rw [hy0, stereoInv_stereo p.val (γ t).val p.property (γ t).property (hdp t)]
    map_one_left := fun t => by
      ext i
      have hy1 : y (1, t) = stereo p.val s0.val := by ext j; simp [y]
      change stereoInv p.val (y (1, t)) i = s0.val i
      rw [hy1, stereoInv_stereo p.val s0.val p.property s0.property hds0]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · ext i
        have hys : y (s, 0) = stereo p.val s0.val := by
          ext j; simp [y, γ.source]; ring
        change stereoInv p.val (y (s, 0)) i = (γ 0).val i
        rw [hys, stereoInv_stereo p.val s0.val p.property s0.property hds0, γ.source]
      · ext i
        have hys : y (s, 1) = stereo p.val s0.val := by
          ext j; simp [y, γ.target]; ring
        change stereoInv p.val (y (s, 1)) i = (γ 1).val i
        rw [hys, stereoInv_stereo p.val s0.val p.property s0.property hds0, γ.target]
  }⟩

-- Nonzero orthogonal vector to two vectors in R^4

private lemma exists_orth_two (u v : E) :
    ∃ a : E, a ≠ 0 ∧ dot4 a u = 0 ∧ dot4 a v = 0 := by
  by_cases h01 : u 0 * v 1 - u 1 * v 0 ≠ 0
  · refine ⟨![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0, 0], ?_, ?_, ?_⟩
    · intro h; exact h01 (by simpa using congrFun h 2)
    · simp [dot4_eq]; ring
    · simp [dot4_eq]; ring
  · by_cases h02 : u 0 * v 2 - u 2 * v 0 ≠ 0
    · refine ⟨![u 2 * v 1 - u 1 * v 2, u 0 * v 2 - u 2 * v 0, u 1 * v 0 - u 0 * v 1, 0], ?_, ?_, ?_⟩
      · intro h; exact h02 (by simpa using congrFun h 1)
      · simp [dot4_eq]; ring
      · simp [dot4_eq]; ring
    · by_cases h12 : u 1 * v 2 - u 2 * v 1 ≠ 0
      · refine ⟨![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0, 0], ?_, ?_, ?_⟩
        · intro h; exact h12 (by simpa using congrFun h 0)
        · simp [dot4_eq]; ring
        · simp [dot4_eq]; ring
      · by_cases h03 : u 0 * v 3 - u 3 * v 0 ≠ 0
        · refine ⟨![u 3 * v 1 - u 1 * v 3, u 0 * v 3 - u 3 * v 0, 0, u 1 * v 0 - u 0 * v 1], ?_, ?_, ?_⟩
          · intro h; exact h03 (by simpa using congrFun h 1)
          · simp [dot4_eq]; ring
          · simp [dot4_eq]; ring
        · by_cases h13 : u 1 * v 3 - u 3 * v 1 ≠ 0
          · refine ⟨![u 1 * v 3 - u 3 * v 1, u 3 * v 0 - u 0 * v 3, 0, u 0 * v 1 - u 1 * v 0], ?_, ?_, ?_⟩
            · intro h; exact h13 (by simpa using congrFun h 0)
            · simp [dot4_eq]; ring
            · simp [dot4_eq]; ring
          · by_cases h23 : u 2 * v 3 - u 3 * v 2 ≠ 0
            · refine ⟨![0, u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1], ?_, ?_, ?_⟩
              · intro h; exact h23 (by simpa using congrFun h 1)
              · simp [dot4_eq]; ring
              · simp [dot4_eq]; ring
            · push Not at h01 h02 h12 h03 h13 h23
              by_cases hu0 : u 0 ≠ 0
              · refine ⟨![-u 1, u 0, 0, 0], fun h => hu0 (by simpa using congrFun h 1), ?_, ?_⟩
                · simp [dot4_eq]; ring
                · simp [dot4_eq]; linarith
              · by_cases hu1 : u 1 ≠ 0
                · refine ⟨![u 1, -u 0, 0, 0], fun h => hu1 (by simpa using congrFun h 0), ?_, ?_⟩
                  · simp [dot4_eq]; ring
                  · simp [dot4_eq]; linarith
                · by_cases hu2 : u 2 ≠ 0
                  · refine ⟨![0, u 2, -u 1, 0], fun h => hu2 (by simpa using congrFun h 1), ?_, ?_⟩
                    · simp [dot4_eq]; ring
                    · simp [dot4_eq]; linarith
                  · by_cases hu3 : u 3 ≠ 0
                    · refine ⟨![0, 0, u 3, -u 2], fun h => hu3 (by simpa using congrFun h 2), ?_, ?_⟩
                      · simp [dot4_eq]; ring
                      · simp [dot4_eq]; linarith
                    · push Not at hu0 hu1 hu2 hu3
                      by_cases hv0 : v 0 ≠ 0
                      · refine ⟨![-v 1, v 0, 0, 0], fun h => hv0 (by simpa using congrFun h 1), ?_, ?_⟩
                        · simp [dot4_eq, hu0, hu1, hu2, hu3]
                        · simp [dot4_eq]; ring
                      · refine ⟨![1, 0, 0, 0], fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h 0), ?_, ?_⟩
                        · simp [dot4_eq, hu0, hu1, hu2, hu3]
                        · push Not at hv0; simp [dot4_eq, hv0]

-- Moment curve avoids finite family of hyperplanes in R^4

private lemma exists_moment_avoid {N : ℕ} (a : Fin N → E) (ha : ∀ k, a k ≠ 0) :
    ∃ r : ℝ, ∀ k : Fin N, dot4 (a k) ![1, r, r ^ 2, r ^ 3] ≠ 0 := by
  let poly : Fin N → ℝ[X] := fun k =>
    Polynomial.C (a k 0) + Polynomial.C (a k 1) * Polynomial.X +
    Polynomial.C (a k 2) * Polynomial.X ^ 2 + Polynomial.C (a k 3) * Polynomial.X ^ 3
  have hpoly_ne : ∀ k : Fin N, poly k ≠ 0 := by
    intro k h0
    apply ha k
    ext i
    have hc := congrArg (fun q : ℝ[X] => q.coeff i.val) h0
    fin_cases i <;>
      simp [poly, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc <;>
      exact hc
  have hfin : (⋃ k : Fin N, {r : ℝ | (poly k).eval r = 0}).Finite := by
    refine Set.finite_iUnion fun k => ?_
    have hsub : {r : ℝ | (poly k).eval r = 0} ⊆ ((poly k).roots.toFinset : Set ℝ) := by
      intro r hr
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpoly_ne k)).mpr hr))
    exact ((poly k).roots.toFinset.finite_toSet).subset hsub
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨r, _, hr⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨r, fun k hdot => hr (Set.mem_iUnion.mpr ⟨k, ?_⟩)⟩
  change (poly k).eval r = 0
  have hev : (poly k).eval r = dot4 (a k) ![1, r, r ^ 2, r ^ 3] := by
    simp [poly, dot4_eq]
  rw [hev]
  exact hdot

-- Piecewise-linear hat approximation and simple connectivity of S3

private lemma subsingleton_pi1_S3 : Subsingleton (HomotopyGroup.Pi 1 S3 s0) := by
  have heq : HomotopyGroup.Pi 1 S3 s0 ≃ FundamentalGroup S3 s0 :=
    homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)
  refine heq.subsingleton_congr.mpr ?_
  refine ⟨fun x y => ?_⟩
  have htriv : ∀ z : FundamentalGroup S3 s0, z = ⟦Path.refl s0⟧ := by
    intro z
    refine Quotient.inductionOn z fun γ => Quotient.sound ?_
    have huc : UniformContinuous (fun t : I => (γ t).val) :=
      CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδpos, hδ⟩ := huc (1 / 4) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0] at hN
      have : (0 : ℝ) < 1 / δ := by positivity
      linarith
    have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hinv_lt : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNreal]
      have h1 : 1 < (N : ℝ) * δ := by
        rwa [div_lt_iff₀ hδpos] at hN
      linarith
    let v : Fin (N + 1) → S3 := fun k =>
      γ ⟨(k.val : ℝ) / (N : ℝ),
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hNreal),
        (div_le_one hNreal).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
    have hv0 : v 0 = s0 := by
      simp [v, γ.source]
    have hvN : v (Fin.last N) = s0 := by
      have h1 : (⟨(N : ℝ) / (N : ℝ),
          div_nonneg (Nat.cast_nonneg _) (le_of_lt hNreal),
          (div_le_one hNreal).mpr (le_refl _)⟩ : I) = 1 :=
        Subtype.ext (div_self (ne_of_gt hNreal))
      change γ _ = s0
      simp [h1, γ.target]
    let hat : Fin (N + 1) → I → ℝ := fun k t => max 0 (1 - |(N : ℝ) * (t : ℝ) - (k.val : ℝ)|)
    let chord : I → E := fun t i => ∑ k : Fin (N + 1), hat k t * (v k).val i
    have hcont_chord : Continuous chord := by
      refine continuous_pi fun i => continuous_finsetSum Finset.univ fun k _ => ?_
      have hhat : Continuous (hat k) := by
        unfold hat
        exact continuous_const.max (continuous_const.sub
          (((continuous_const.mul continuous_subtype_val).sub continuous_const).abs))
      exact hhat.mul continuous_const
    have hseg : ∀ t : I, ∃ (k : Fin N) (α : ℝ),
        0 ≤ α ∧ α ≤ 1 ∧
        (N : ℝ) * (t : ℝ) = (k.val : ℝ) + α ∧
        chord t = fun i => (1 - α) * (v k.castSucc).val i + α * (v k.succ).val i := by
      intro t
      let m := min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ)))
      have hm_lt : m < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNpos Nat.one_pos)
      let k : Fin N := ⟨m, hm_lt⟩
      let α : ℝ := (N : ℝ) * (t : ℝ) - (k.val : ℝ)
      have hα0 : 0 ≤ α := by
        have hfl : (Nat.floor ((N : ℝ) * (t : ℝ)) : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
          Nat.floor_le (mul_nonneg (le_of_lt hNreal) t.2.1)
        have hle : (k.val : ℝ) ≤ (Nat.floor ((N : ℝ) * (t : ℝ)) : ℝ) := by
          exact_mod_cast min_le_right (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ)))
        linarith
      have hα1 : α ≤ 1 := by
        by_cases hcase : Nat.floor ((N : ℝ) * (t : ℝ)) ≤ N - 1
        · have hkm : k.val = Nat.floor ((N : ℝ) * (t : ℝ)) := min_eq_right hcase
          have hlt : (N : ℝ) * (t : ℝ) < (Nat.floor ((N : ℝ) * (t : ℝ)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          rw [show α = (N : ℝ) * (t : ℝ) - (k.val : ℝ) from rfl, hkm]
          linarith
        · push Not at hcase
          have hkm : k.val = N - 1 := min_eq_left (le_of_lt hcase)
          have h1 : (N : ℝ) * (t : ℝ) ≤ (N : ℝ) := by nlinarith [t.2.2]
          have hNsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hNpos
          rw [show α = (N : ℝ) * (t : ℝ) - (k.val : ℝ) from rfl, hkm]
          linarith
      refine ⟨k, α, hα0, hα1, by ring, ?_⟩
      ext i
      have hzero : ∀ j : Fin (N + 1), j ≠ k.castSucc → j ≠ k.succ → hat j t = 0 := by
        intro j hj1 hj2
        have hne1 : j.val ≠ k.val := fun h => hj1 (Fin.ext h)
        have hne2 : j.val ≠ k.val + 1 := fun h => hj2 (Fin.ext h)
        have hbig : 1 ≤ |(N : ℝ) * (t : ℝ) - (j.val : ℝ)| := by
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · have hjle : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have hge : k.val + 2 ≤ j.val := by omega
            have hjge : (k.val : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast hge
            rw [abs_of_nonpos (by linarith)]
            linarith
        simp [hat, max_eq_left (sub_nonpos.mpr hbig)]
      have hhat1 : hat k.castSucc t = 1 - α := by
        simp only [hat, Fin.val_castSucc]
        have heq : (N : ℝ) * (t : ℝ) - (k.val : ℝ) = α := rfl
        rw [heq, abs_of_nonneg hα0, max_eq_right (by linarith)]
      have hhat2 : hat k.succ t = α := by
        simp only [hat, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have heq : (N : ℝ) * (t : ℝ) - ((k.val : ℝ) + 1) = -(1 - α) := by simp [α]; ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith), show 1 - (1 - α) = α by ring,
          max_eq_right hα0]
      have hsum : ∑ j : Fin (N + 1), hat j t * (v j).val i =
          hat k.castSucc t * (v k.castSucc).val i + hat k.succ t * (v k.succ).val i := by
        have hne : k.castSucc ≠ k.succ := by
          intro h
          have := congrArg Fin.val h
          simp at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ, hat j t * (v j).val i = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [hzero j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj), zero_mul]
        rw [hrest, add_zero]
      change ∑ j : Fin (N + 1), hat j t * (v j).val i = _
      rw [hsum, hhat1, hhat2]
    have hdot_close : ∀ (s t : I), |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
        1 / 2 < dot4 (γ s).val (γ t).val := by
      intro s t hst
      have hdist : dist s t < δ := lt_of_le_of_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hst) hinv_lt
      have hval := hδ hdist
      have hcoord : ∀ i : Fin 4, |(γ s).val i - (γ t).val i| < 1 / 4 := by
        intro i
        have hle : dist ((γ s).val i) ((γ t).val i) ≤ dist (γ s).val (γ t).val :=
          dist_le_pi_dist (γ s).val (γ t).val i
        simpa [Real.dist_eq] using lt_of_le_of_lt hle hval
      have hnsq : normSq4 (fun i => (γ s).val i - (γ t).val i) < 1 := by
        rw [normSq4_eq]
        have h0 : ((γ s).val 0 - (γ t).val 0) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((γ s).val 0 - (γ t).val 0)]) (hcoord 0)
        have h1 : ((γ s).val 1 - (γ t).val 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((γ s).val 1 - (γ t).val 1)]) (hcoord 1)
        have h2 : ((γ s).val 2 - (γ t).val 2) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((γ s).val 2 - (γ t).val 2)]) (hcoord 2)
        have h3 : ((γ s).val 3 - (γ t).val 3) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((γ s).val 3 - (γ t).val 3)]) (hcoord 3)
        linarith
      rw [normSq4_sub] at hnsq
      have hs1 : normSq4 (γ s).val = 1 := (γ s).property
      have ht1 : normSq4 (γ t).val = 1 := (γ t).property
      linarith
    have hchord_pos : ∀ t : I, 1 / 2 < normSq4 (chord t) ∧ 1 / 2 < dot4 (γ t).val (chord t) := by
      intro t
      obtain ⟨k, α, hα0, hα1, hNt, hct⟩ := hseg t
      let tk : I := ⟨(k.val : ℝ) / (N : ℝ),
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hNreal),
        (div_le_one hNreal).mpr (by exact_mod_cast le_of_lt k.isLt)⟩
      let tk1 : I := ⟨((k.val + 1 : ℕ) : ℝ) / (N : ℝ),
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hNreal),
        (div_le_one hNreal).mpr (by exact_mod_cast Nat.succ_le_of_lt k.isLt)⟩
      have hd_vv : 1 / 2 < dot4 (v k.castSucc).val (v k.succ).val := by
        apply hdot_close tk tk1
        change |(k.val : ℝ) / (N : ℝ) - ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ)
        rw [Nat.cast_add, Nat.cast_one, show (k.val : ℝ) / (N : ℝ) - ((k.val : ℝ) + 1) / (N : ℝ) = -(1 / (N : ℝ)) by ring,
          abs_neg, abs_of_pos (div_pos zero_lt_one hNreal)]
      have hd_t1 : 1 / 2 < dot4 (γ t).val (v k.castSucc).val := by
        apply hdot_close t tk
        change |(t : ℝ) - (k.val : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ)
        have heq : (t : ℝ) - (k.val : ℝ) / (N : ℝ) = α / (N : ℝ) := by
          field_simp [ne_of_gt hNreal]; linarith
        rw [heq, abs_of_nonneg (div_nonneg hα0 (le_of_lt hNreal))]
        exact div_le_div_of_nonneg_right hα1 (le_of_lt hNreal)
      have hd_t2 : 1 / 2 < dot4 (γ t).val (v k.succ).val := by
        apply hdot_close t tk1
        change |(t : ℝ) - ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ)
        have heq : (t : ℝ) - ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) = -((1 - α) / (N : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one]; field_simp [ne_of_gt hNreal]; linarith
        rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hNreal))]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hNreal)
      constructor
      · rw [hct, normSq4_lincomb]
        have h1 : normSq4 (v k.castSucc).val = 1 := (v k.castSucc).property
        have h2 : normSq4 (v k.succ).val = 1 := (v k.succ).property
        rw [h1, h2]
        have hprod : 0 ≤ (1 - α) * α := mul_nonneg (sub_nonneg.mpr hα1) hα0
        have hmul : (1 - α) * α * (1 / 2) ≤ (1 - α) * α * dot4 (v k.castSucc).val (v k.succ).val :=
          mul_le_mul_of_nonneg_left (le_of_lt hd_vv) hprod
        nlinarith [sq_nonneg (1 - 2 * α)]
      · rw [hct]
        have hlin : dot4 (γ t).val (fun i => (1 - α) * (v k.castSucc).val i + α * (v k.succ).val i) =
            (1 - α) * dot4 (γ t).val (v k.castSucc).val + α * dot4 (γ t).val (v k.succ).val := by
          simp [dot4_eq]; ring
        rw [hlin]
        by_cases hαz : α = 0
        · rw [hαz]; linarith
        · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
          have h1 : (1 - α) * (1 / 2) ≤ (1 - α) * dot4 (γ t).val (v k.castSucc).val :=
            mul_le_mul_of_nonneg_left (le_of_lt hd_t1) (sub_nonneg.mpr hα1)
          have h2 : α * (1 / 2) < α * dot4 (γ t).val (v k.succ).val :=
            mul_lt_mul_of_pos_left hd_t2 hαp
          linarith
    have hinterp_pos : ∀ (u t : I),
        0 < normSq4 (fun i => (1 - (u : ℝ)) * (γ t).val i + (u : ℝ) * chord t i) := by
      intro u t
      rw [normSq4_lincomb]
      have hgt : normSq4 (γ t).val = 1 := (γ t).property
      obtain ⟨hcn, hcd⟩ := hchord_pos t
      rw [hgt]
      have hu0 : (0 : ℝ) ≤ u := u.2.1
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      have h1 : (u : ℝ) ^ 2 * (1 / 2) ≤ (u : ℝ) ^ 2 * normSq4 (chord t) :=
        mul_le_mul_of_nonneg_left (le_of_lt hcn) (sq_nonneg _)
      have h2 : (1 - (u : ℝ)) * (u : ℝ) * (1 / 2) ≤ (1 - (u : ℝ)) * (u : ℝ) * dot4 (γ t).val (chord t) :=
        mul_le_mul_of_nonneg_left (le_of_lt hcd) (mul_nonneg (sub_nonneg.mpr hu1) hu0)
      nlinarith [sq_nonneg (1 - 2 * (u : ℝ))]
    have hchord_zero : chord 0 = s0.val := by
      obtain ⟨k, α, hα0, hα1, hNt, hct⟩ := hseg 0
      have hk0 : k.val = 0 := by
        have h0 : (k.val : ℝ) + α = 0 := by simpa using hNt.symm
        have : (k.val : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
        exact_mod_cast this
      have hαz : α = 0 := by
        have h0 : (k.val : ℝ) + α = 0 := by simpa using hNt.symm
        rw [hk0] at h0; simpa using h0
      have hkc : k.castSucc = 0 := Fin.ext hk0
      rw [hct, hαz, hkc, hv0]
      ext i; ring
    have hchord_one : chord 1 = s0.val := by
      obtain ⟨k, α, hα0, hα1, hNt, hct⟩ := hseg 1
      have hN1 : (k.val : ℝ) + α = (N : ℝ) := by simpa using hNt.symm
      have hk_last : k.val = N - 1 := by
        have hle : k.val ≤ N - 1 := Nat.le_sub_one_of_lt k.isLt
        have hge : (N : ℝ) - 1 ≤ (k.val : ℝ) := by linarith
        have hgeN : N - 1 ≤ k.val := by
          have : ((N - 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by
            rwa [Nat.cast_sub hNpos, Nat.cast_one]
          exact_mod_cast this
        omega
      have hα_one : α = 1 := by
        rw [hk_last, Nat.cast_sub hNpos, Nat.cast_one] at hN1
        linarith
      have hks : k.succ = Fin.last N := Fin.ext (by simp [hk_last]; omega)
      rw [hct, hα_one, hks, hvN]
      ext i; ring
    let γ₁ : Path s0 s0 :=
      { toFun := fun t => normS3 (chord t) (by linarith [(hchord_pos t).1])
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          have hden : Continuous (fun t : I => Real.sqrt (normSq4 (chord t))) := by
            refine Real.continuous_sqrt.comp ?_
            unfold normSq4
            exact continuous_finsetSum Finset.univ fun j _ => ((continuous_apply j).comp hcont_chord).pow 2
          exact ((continuous_apply i).comp hcont_chord).div hden
            (fun t => ne_of_gt (Real.sqrt_pos.mpr (by linarith [(hchord_pos t).1])))
        source' := by
          ext i
          change chord 0 i / Real.sqrt (normSq4 (chord 0)) = s0.val i
          rw [hchord_zero]
          have hs0 : normSq4 s0.val = 1 := s0.property
          simp [hs0]
        target' := by
          ext i
          change chord 1 i / Real.sqrt (normSq4 (chord 1)) = s0.val i
          rw [hchord_one]
          have hs0 : normSq4 s0.val = 1 := s0.property
          simp [hs0] }
    have hhom1 : Path.Homotopic γ γ₁ := by
      refine ⟨{
        toFun := fun ut => normS3
          (fun i => (1 - (ut.1 : ℝ)) * (γ ut.2).val i + (ut.1 : ℝ) * chord ut.2 i)
          (hinterp_pos ut.1 ut.2)
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          have hnum : Continuous (fun ut : I × I =>
              (1 - (ut.1 : ℝ)) * (γ ut.2).val i + (ut.1 : ℝ) * chord ut.2 i) :=
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              ((continuous_apply i).comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).add
              ((continuous_subtype_val.comp continuous_fst).mul
                ((continuous_apply i).comp (hcont_chord.comp continuous_snd)))
          have hden : Continuous (fun ut : I × I => Real.sqrt (normSq4
              (fun j => (1 - (ut.1 : ℝ)) * (γ ut.2).val j + (ut.1 : ℝ) * chord ut.2 j))) := by
            refine Real.continuous_sqrt.comp ?_
            unfold normSq4
            refine continuous_finsetSum Finset.univ fun j _ => ?_
            have hj : Continuous (fun ut : I × I =>
                (1 - (ut.1 : ℝ)) * (γ ut.2).val j + (ut.1 : ℝ) * chord ut.2 j) :=
              ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                ((continuous_apply j).comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).add
                ((continuous_subtype_val.comp continuous_fst).mul
                  ((continuous_apply j).comp (hcont_chord.comp continuous_snd)))
            exact hj.pow 2
          exact hnum.div hden fun ut => ne_of_gt (Real.sqrt_pos.mpr (hinterp_pos ut.1 ut.2))
        map_zero_left := fun t => by
          ext i
          have hgt : normSq4 (γ t).val = 1 := (γ t).property
          simp [normS3, hgt]
        map_one_left := fun t => by
          ext i
          simp [normS3, γ₁]
        prop' := fun u t ht => by
          rcases ht with rfl | rfl
          · ext i
            have hs : (fun j => (1 - (u : ℝ)) * (γ 0).val j + (u : ℝ) * chord 0 j) = s0.val := by
              ext j; rw [γ.source, hchord_zero]; ring
            change ((1 - (u : ℝ)) * (γ 0).val i + (u : ℝ) * chord 0 i) /
              Real.sqrt (normSq4 (fun j => (1 - (u : ℝ)) * (γ 0).val j + (u : ℝ) * chord 0 j)) =
              (γ 0).val i
            rw [hs, γ.source, hchord_zero]
            have hs0 : normSq4 s0.val = 1 := s0.property
            simp [hs0]; ring
          · ext i
            have hs : (fun j => (1 - (u : ℝ)) * (γ 1).val j + (u : ℝ) * chord 1 j) = s0.val := by
              ext j; rw [γ.target, hchord_one]; ring
            change ((1 - (u : ℝ)) * (γ 1).val i + (u : ℝ) * chord 1 i) /
              Real.sqrt (normSq4 (fun j => (1 - (u : ℝ)) * (γ 1).val j + (u : ℝ) * chord 1 j)) =
              (γ 1).val i
            rw [hs, γ.target, hchord_one]
            have hs0 : normSq4 s0.val = 1 := s0.property
            simp [hs0]; ring
      }⟩
    choose a ha_ne ha_u ha_v using fun k : Fin N =>
      exists_orth_two (v k.castSucc).val (v k.succ).val
    obtain ⟨r, hr⟩ := exists_moment_avoid a ha_ne
    let w : E := ![1, r, r ^ 2, r ^ 3]
    have hw_pos : 0 < normSq4 w := by
      rw [normSq4_eq]
      simp [w]
      positivity
    let p : S3 := normS3 w hw_pos
    have hav : ∀ t : I, γ₁ t ≠ p := by
      intro t heq
      obtain ⟨k, α, _, _, _, hct⟩ := hseg t
      have hdot_c : dot4 (a k) (chord t) = 0 := by
        rw [hct]
        have hlin : dot4 (a k) (fun i => (1 - α) * (v k.castSucc).val i + α * (v k.succ).val i) =
            (1 - α) * dot4 (a k) (v k.castSucc).val + α * dot4 (a k) (v k.succ).val := by
          simp [dot4_eq]; ring
        rw [hlin, ha_u k, ha_v k]; ring
      have hdot_p : dot4 (a k) p.val = 0 := by
        have hval := congrArg Subtype.val heq
        rw [← hval]
        change dot4 (a k) (fun i => chord t i / Real.sqrt (normSq4 (chord t))) = 0
        have hlin : dot4 (a k) (fun i => chord t i / Real.sqrt (normSq4 (chord t))) =
            dot4 (a k) (chord t) / Real.sqrt (normSq4 (chord t)) := by
          simp [dot4_eq]; ring
        rw [hlin, hdot_c, zero_div]
      have hdot_w : dot4 (a k) w = 0 := by
        have hlin : dot4 (a k) p.val = dot4 (a k) w / Real.sqrt (normSq4 w) := by
          simp [p, normS3, dot4_eq]; ring
        rw [hlin] at hdot_p
        exact (div_eq_zero_iff.mp hdot_p).resolve_right (ne_of_gt (Real.sqrt_pos.mpr hw_pos))
      exact hr k hdot_w
    exact hhom1.trans (path_null_of_avoids γ₁ p hav)
  rw [htriv x, htriv y]

-- Homotopy fiber topology lemmas

private abbrev HFib {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (y0 : Y) :=
  {p : X × C(I, Y) // p.2 0 = g p.1 ∧ p.2 1 = y0}

private def hfibPt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x0 : X) (y0 : Y) (hg : g x0 = y0) : HFib g y0 :=
  ⟨(x0, ContinuousMap.const I y0), by simp [hg], rfl⟩

private lemma pathConnectedSpace_hfib {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x0 : X) (y0 : Y) (hg : g x0 = y0)
    (hX : PathConnectedSpace X) (hY1 : Subsingleton (HomotopyGroup.Pi 1 Y y0)) :
    PathConnectedSpace (HFib g y0) := by
  let f0 : HFib g y0 := hfibPt g x0 y0 hg
  refine pathConnectedSpace_iff_univ.mpr ⟨f0, Set.mem_univ _, fun z _ => ?_⟩
  rw [joinedIn_univ]
  rcases z with ⟨⟨a, γ⟩, hγ0, hγ1⟩
  have hjoined : Joined x0 a := hX.joined x0 a
  obtain ⟨α⟩ := hjoined
  let γPath : Path (g a) y0 := ⟨γ, hγ0, hγ1⟩
  let αg : Path y0 (g a) :=
    { toFun := fun t => g (α t)
      continuous_toFun := g.continuous.comp α.continuous
      source' := by rw [α.source, hg]
      target' := by rw [α.target] }
  let ω : Path y0 y0 := αg.trans γPath
  have hFG : Subsingleton (FundamentalGroup Y y0) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.mp hY1
  have hω_null : Path.Homotopic ω (Path.refl y0) :=
    Quotient.exact (@Subsingleton.elim _ hFG ⟦ω⟧ ⟦Path.refl y0⟧)
  obtain ⟨H⟩ := hω_null
  let zMid : HFib g y0 := ⟨(x0, ω.toContinuousMap), by simp [ω, αg, hg], by simp [ω]⟩
  have hpath1 : Joined f0 zMid := by
    let Φ : I × I → Y := fun tu => H (unitInterval.symm tu.1, tu.2)
    have hΦ : Continuous Φ := H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    refine ⟨{
      toFun := fun t => ⟨(x0, ⟨fun u => Φ (t, u), hΦ.comp (continuous_const.prodMk continuous_id)⟩),
        by simp [Φ, hg],
        by simp [Φ]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.prodMk ?_) _
        exact ContinuousMap.continuous_of_continuous_uncurry _ hΦ
      source' := by
        apply Subtype.ext; apply Prod.ext; · rfl
        ext u; simp [f0, hfibPt, Φ, H.apply_one]
      target' := by
        apply Subtype.ext; apply Prod.ext; · rfl
        ext u; simp [zMid, Φ, H.apply_zero]
    }⟩
  have hpath2 : Joined zMid ⟨(a, γ), hγ0, hγ1⟩ := by
    let idx : I × I → I := fun tu =>
      ⟨((tu.1 : ℝ) + (2 - (tu.1 : ℝ)) * (tu.2 : ℝ)) / 2,
        by nlinarith [tu.1.2.1, tu.1.2.2, tu.2.2.1, tu.2.2.2],
        by nlinarith [tu.1.2.1, tu.1.2.2, tu.2.2.1, tu.2.2.2]⟩
    have hidx : Continuous idx := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun tu : I × I => (tu.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      have h2 : Continuous (fun tu : I × I => (tu.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
      exact (h1.add ((continuous_const.sub h1).mul h2)).div_const 2
    have hΨ : Continuous (fun tu : I × I => ω (idx tu)) := ω.continuous.comp hidx
    refine ⟨{
      toFun := fun t => ⟨(α t, ⟨fun u => ω (idx (t, u)), hΨ.comp (continuous_const.prodMk continuous_id)⟩),
        by
          have hval : (idx (t, 0) : ℝ) = (t : ℝ) / 2 := by simp [idx]
          have hle : (idx (t, 0) : ℝ) ≤ 1 / 2 := by linarith [t.2.2]
          change ω (idx (t, 0)) = g (α t)
          simp only [ω, Path.trans_apply, dif_pos hle]
          have harg : (⟨2 * (idx (t, 0) : ℝ),
              mul_nonneg zero_le_two (idx (t, 0)).2.1, by linarith⟩ : I) = t :=
            Subtype.ext (show 2 * (idx (t, 0) : ℝ) = (t : ℝ) by rw [hval]; ring)
          exact congrArg αg harg,
        by
          have hval : idx (t, 1) = 1 := Subtype.ext (by simp [idx])
          change ω (idx (t, 1)) = y0
          rw [hval, ω.target]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (α.continuous.prodMk ?_) _
        exact ContinuousMap.continuous_of_continuous_uncurry _ hΨ
      source' := by
        apply Subtype.ext; apply Prod.ext
        · exact α.source
        · ext u
          have hval : idx (0, u) = u := Subtype.ext (by simp [idx])
          change ω (idx (0, u)) = ω u
          rw [hval]
      target' := by
        apply Subtype.ext; apply Prod.ext
        · exact α.target
        · ext u
          have hval : (idx (1, u) : ℝ) = (1 + (u : ℝ)) / 2 := by
            change ((1 : ℝ) + (2 - 1) * (u : ℝ)) / 2 = (1 + (u : ℝ)) / 2
            ring
          by_cases hu0 : (u : ℝ) = 0
          · have hu : u = 0 := Subtype.ext hu0
            subst hu
            have hhalf : (idx (1, 0) : ℝ) = 1 / 2 := by
              change ((1 : ℝ) + (2 - 1) * 0) / 2 = 1 / 2; ring
            change ω (idx (1, 0)) = γ 0
            simp only [ω, Path.trans_apply, dif_pos (le_of_eq hhalf)]
            have harg : (⟨2 * (idx (1, 0) : ℝ),
                mul_nonneg zero_le_two (idx (1, 0)).2.1, by linarith⟩ : I) = 1 :=
              Subtype.ext (show 2 * (idx (1, 0) : ℝ) = 1 by rw [hhalf]; ring)
            calc
              αg ⟨2 * (idx (1, 0) : ℝ), _⟩ = αg 1 := congrArg αg harg
              _ = g (α 1) := rfl
              _ = g a := congrArg g α.target
              _ = γ 0 := hγ0.symm
          · have hgt : ¬ (idx (1, u) : ℝ) ≤ 1 / 2 := by
              have : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
              linarith
            change ω (idx (1, u)) = γ u
            simp only [ω, Path.trans_apply, dif_neg hgt]
            have harg : (⟨2 * (idx (1, u) : ℝ) - 1, by linarith, by linarith [(idx (1, u)).2.2]⟩ : I) = u :=
              Subtype.ext (show 2 * (idx (1, u) : ℝ) - 1 = (u : ℝ) by rw [hval]; ring)
            exact congrArg γPath harg
    }⟩
  exact hpath1.trans hpath2

private lemma subsingleton_pi1_hfib {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x0 : X) (y0 : Y) (hg : g x0 = y0)
    (hX1 : Subsingleton (HomotopyGroup.Pi 1 X x0))
    (hY2 : Subsingleton (HomotopyGroup.Pi 2 Y y0)) :
    Subsingleton (HomotopyGroup.Pi 1 (HFib g y0) (hfibPt g x0 y0 hg)) := by
  let f0 : HFib g y0 := hfibPt g x0 y0 hg
  have heq : HomotopyGroup.Pi 1 (HFib g y0) f0 ≃ FundamentalGroup (HFib g y0) f0 :=
    homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)
  refine heq.subsingleton_congr.mpr ?_
  refine ⟨fun x y => ?_⟩
  have htriv : ∀ z : FundamentalGroup (HFib g y0) f0, z = ⟦Path.refl f0⟧ := by
    intro z
    refine Quotient.inductionOn z fun β => Quotient.sound ?_
    let α : Path x0 x0 :=
      { toFun := fun t => (β t).val.1
        continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp β.continuous)
        source' := congrArg (fun p : HFib g y0 => p.val.1) β.source
        target' := congrArg (fun p : HFib g y0 => p.val.1) β.target }
    have hFGX : Subsingleton (FundamentalGroup X x0) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.mp hX1
    have hα_null : Path.Homotopic α (Path.refl x0) :=
      Quotient.exact (@Subsingleton.elim _ hFGX ⟦α⟧ ⟦Path.refl x0⟧)
    obtain ⟨A⟩ := hα_null
    have hA_t0 : ∀ s : I, A (s, 0) = x0 := fun s =>
      (A.prop' s 0 (Or.inl rfl)).trans α.source
    have hA_t1 : ∀ s : I, A (s, 1) = x0 := fun s =>
      (A.prop' s 1 (Or.inr rfl)).trans α.target
    have hβ_cont : Continuous (fun tu : I × I => (β tu.1).val.2 tu.2) := by
      have hsnd : Continuous (fun t : I => (β t).val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp β.continuous)
      exact ContinuousMap.continuous_uncurry_of_continuous ⟨fun t => (β t).val.2, hsnd⟩
    let clampI : ℝ → I := fun r => ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hclamp : Continuous clampI :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    let δ : (I × I) × I → Y := fun stu =>
      let s := stu.1.1
      let t := stu.1.2
      let u := stu.2
      if (1 + (s : ℝ)) * (u : ℝ) ≤ (s : ℝ) then
        g (A (clampI ((s : ℝ) - (1 + (s : ℝ)) * (u : ℝ)), t))
      else
        (β t).val.2 (clampI ((1 + (s : ℝ)) * (u : ℝ) - (s : ℝ)))
    have hδ_cont : Continuous δ := by
      have hcond_cont : Continuous (fun stu : (I × I) × I =>
          (1 + (stu.1.1 : ℝ)) * (stu.2 : ℝ) - (stu.1.1 : ℝ)) := by
        have hs : Continuous (fun stu : (I × I) × I => (stu.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hu : Continuous (fun stu : (I × I) × I => (stu.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.add hs).mul hu).sub hs
      have hleft : Continuous (fun stu : (I × I) × I =>
          g (A (clampI ((stu.1.1 : ℝ) - (1 + (stu.1.1 : ℝ)) * (stu.2 : ℝ)), stu.1.2))) := by
        refine g.continuous.comp (A.continuous.comp ?_)
        refine (hclamp.comp ?_).prodMk (continuous_snd.comp continuous_fst)
        have hs : Continuous (fun stu : (I × I) × I => (stu.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hu : Continuous (fun stu : (I × I) × I => (stu.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact hs.sub ((continuous_const.add hs).mul hu)
      have hright : Continuous (fun stu : (I × I) × I =>
          (β stu.1.2).val.2 (clampI ((1 + (stu.1.1 : ℝ)) * (stu.2 : ℝ) - (stu.1.1 : ℝ)))) := by
        refine hβ_cont.comp ((continuous_snd.comp continuous_fst).prodMk (hclamp.comp hcond_cont))
      refine Continuous.if_le hleft hright
        (((continuous_const.add (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)))
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)) ?_
      intro stu heq
      have h0 : clampI ((stu.1.1 : ℝ) - (1 + (stu.1.1 : ℝ)) * (stu.2 : ℝ)) = 0 :=
        Subtype.ext (by simp [clampI, heq])
      have h0' : clampI ((1 + (stu.1.1 : ℝ)) * (stu.2 : ℝ) - (stu.1.1 : ℝ)) = 0 :=
        Subtype.ext (by simp [clampI, heq])
      rw [h0, h0', A.apply_zero, (β stu.1.2).property.1]
      rfl
    have hδ_u0 : ∀ s t : I, δ ((s, t), 0) = g (A (s, t)) := by
      intro s t
      have hle : (1 + (s : ℝ)) * ((0 : I) : ℝ) ≤ (s : ℝ) := by simp [s.2.1]
      have hcl : clampI ((s : ℝ) - (1 + (s : ℝ)) * ((0 : I) : ℝ)) = s :=
        Subtype.ext (by simp [clampI, min_eq_right s.2.2, max_eq_right s.2.1])
      change (if (1 + (s : ℝ)) * ((0 : I) : ℝ) ≤ (s : ℝ) then
        g (A (clampI ((s : ℝ) - (1 + (s : ℝ)) * ((0 : I) : ℝ)), t)) else _) = g (A (s, t))
      rw [if_pos hle, hcl]
    have hδ_u1 : ∀ s t : I, δ ((s, t), 1) = y0 := by
      intro s t
      have hgt : ¬ (1 + (s : ℝ)) * ((1 : I) : ℝ) ≤ (s : ℝ) := by simp
      have hcl : clampI ((1 + (s : ℝ)) * ((1 : I) : ℝ) - (s : ℝ)) = 1 :=
        Subtype.ext (by simp [clampI])
      change (if (1 + (s : ℝ)) * ((1 : I) : ℝ) ≤ (s : ℝ) then _ else
        (β t).val.2 (clampI ((1 + (s : ℝ)) * ((1 : I) : ℝ) - (s : ℝ)))) = y0
      rw [if_neg hgt, hcl, (β t).property.2]
    have hδ_s0 : ∀ t u : I, δ ((0, t), u) = (β t).val.2 u := by
      intro t u
      by_cases hu0 : (u : ℝ) = 0
      · have hu : u = 0 := Subtype.ext hu0
        subst hu
        rw [hδ_u0, A.apply_zero, (β t).property.1]
        rfl
      · have hgt : ¬ (1 + ((0 : I) : ℝ)) * (u : ℝ) ≤ ((0 : I) : ℝ) := by
          have : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
          simp only [Set.Icc.coe_zero, add_zero, one_mul]
          linarith
        have hcl : clampI ((1 + ((0 : I) : ℝ)) * (u : ℝ) - ((0 : I) : ℝ)) = u :=
          Subtype.ext (by simp [clampI, min_eq_right u.2.2, max_eq_right u.2.1])
        change (if (1 + ((0 : I) : ℝ)) * (u : ℝ) ≤ ((0 : I) : ℝ) then _ else
          (β t).val.2 (clampI ((1 + ((0 : I) : ℝ)) * (u : ℝ) - ((0 : I) : ℝ)))) = (β t).val.2 u
        rw [if_neg hgt, hcl]
    have hδ_t0 : ∀ s u : I, δ ((s, 0), u) = y0 := by
      intro s u
      change (if _ then g (A (_, 0)) else (β 0).val.2 _) = y0
      split_ifs
      · rw [hA_t0, hg]
      · have hβ0 : (β 0).val.2 = ContinuousMap.const I y0 :=
          congrArg (fun p : HFib g y0 => p.val.2) β.source
        rw [hβ0]; rfl
    have hδ_t1 : ∀ s u : I, δ ((s, 1), u) = y0 := by
      intro s u
      change (if _ then g (A (_, 1)) else (β 1).val.2 _) = y0
      split_ifs
      · rw [hA_t1, hg]
      · have hβ1 : (β 1).val.2 = ContinuousMap.const I y0 :=
          congrArg (fun p : HFib g y0 => p.val.2) β.target
        rw [hβ1]; rfl
    let δCur : (I × I) → C(I, Y) := fun st =>
      ⟨fun u => δ (st, u), hδ_cont.comp (continuous_const.prodMk continuous_id)⟩
    have hδCur_cont : Continuous δCur :=
      ContinuousMap.continuous_of_continuous_uncurry δCur hδ_cont
    let β₁ : Path f0 f0 :=
      { toFun := fun t => ⟨(x0, δCur (1, t)),
          (hδ_u0 1 t).trans (congrArg g (A.apply_one t)), hδ_u1 1 t⟩
        continuous_toFun :=
          Continuous.subtype_mk (continuous_const.prodMk
            (hδCur_cont.comp (continuous_const.prodMk continuous_id))) _
        source' := by
          apply Subtype.ext; apply Prod.ext; · rfl
          ext u; exact hδ_t0 1 u
        target' := by
          apply Subtype.ext; apply Prod.ext; · rfl
          ext u; exact hδ_t1 1 u }
    have hhom1 : Path.Homotopic β β₁ := by
      refine ⟨{
        toFun := fun st => ⟨(A st, δCur st), hδ_u0 st.1 st.2, hδ_u1 st.1 st.2⟩
        continuous_toFun := Continuous.subtype_mk (A.continuous.prodMk hδCur_cont) _
        map_zero_left := fun t => by
          apply Subtype.ext; apply Prod.ext
          · exact A.apply_zero t
          · ext u; exact hδ_s0 t u
        map_one_left := fun t => by
          apply Subtype.ext; apply Prod.ext
          · exact A.apply_one t
          · ext u; rfl
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · apply Subtype.ext; apply Prod.ext
            · change A (s, 0) = (β 0).val.1
              rw [hA_t0 s]
              exact (congrArg (fun p : HFib g y0 => p.val.1) β.source).symm
            · ext u
              change δ ((s, 0), u) = (β 0).val.2 u
              have hβ0 : (β 0).val.2 = ContinuousMap.const I y0 :=
                congrArg (fun p : HFib g y0 => p.val.2) β.source
              rw [hβ0, hδ_t0 s u]; rfl
          · apply Subtype.ext; apply Prod.ext
            · change A (s, 1) = (β 1).val.1
              rw [hA_t1 s]
              exact (congrArg (fun p : HFib g y0 => p.val.1) β.target).symm
            · ext u
              change δ ((s, 1), u) = (β 1).val.2 u
              have hβ1 : (β 1).val.2 = ContinuousMap.const I y0 :=
                congrArg (fun p : HFib g y0 => p.val.2) β.target
              rw [hβ1, hδ_t1 s u]; rfl
      }⟩
    let loop2 : GenLoop (Fin 2) Y y0 :=
      ⟨⟨fun c => δ ((1, c 0), c 1),
        hδ_cont.comp ((continuous_const.prodMk (continuous_apply 0)).prodMk (continuous_apply 1))⟩,
        fun c hc => by
          rcases hc with ⟨i, hi⟩
          fin_cases i
          · rcases hi with h0 | h1
            · change δ ((1, c 0), c 1) = y0
              have hc0 : c 0 = 0 := h0
              rw [hc0]; exact hδ_t0 1 (c 1)
            · change δ ((1, c 0), c 1) = y0
              have hc0 : c 0 = 1 := h1
              rw [hc0]; exact hδ_t1 1 (c 1)
          · rcases hi with h0 | h1
            · change δ ((1, c 0), c 1) = y0
              have hc1 : c 1 = 0 := h0
              simp [hc1, hδ_u0, A.apply_one, hg]
            · change δ ((1, c 0), c 1) = y0
              have hc1 : c 1 = 1 := h1
              rw [hc1]; exact hδ_u1 1 (c 0)⟩
    have hloop2_null : loop2.val.HomotopicRel (ContinuousMap.const _ y0) (Cube.boundary (Fin 2)) :=
      Quotient.exact (@Subsingleton.elim _ hY2 ⟦loop2⟧ ⟦GenLoop.const⟧)
    obtain ⟨G⟩ := hloop2_null
    let mk2 : I × I → I^Fin 2 := fun tu => ![tu.1, tu.2]
    have hmk2 : Continuous mk2 := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have hG_cont : Continuous (fun stu : (I × I) × I => G (stu.1.1, mk2 (stu.1.2, stu.2))) :=
      G.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (hmk2.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    let GCur : (I × I) → C(I, Y) := fun st =>
      ⟨fun u => G (st.1, mk2 (st.2, u)), hG_cont.comp (continuous_const.prodMk continuous_id)⟩
    have hGCur_cont : Continuous GCur :=
      ContinuousMap.continuous_of_continuous_uncurry GCur hG_cont
    have hG_prop : ∀ (s : I) (c : I^Fin 2), c ∈ Cube.boundary (Fin 2) → G (s, c) = loop2.val c :=
      fun s c hc => G.prop' s c hc
    have hhom2 : Path.Homotopic β₁ (Path.refl f0) := by
      refine ⟨{
        toFun := fun st => ⟨(x0, GCur st),
          by
            have hbd : mk2 (st.2, 0) ∈ Cube.boundary (Fin 2) := ⟨1, Or.inl rfl⟩
            change G (st.1, mk2 (st.2, 0)) = g x0
            exact (hG_prop st.1 _ hbd).trans ((loop2.property _ hbd).trans hg.symm),
          by
            have hbd : mk2 (st.2, 1) ∈ Cube.boundary (Fin 2) := ⟨1, Or.inr rfl⟩
            change G (st.1, mk2 (st.2, 1)) = y0
            exact (hG_prop st.1 _ hbd).trans (loop2.property _ hbd)⟩
        continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk hGCur_cont) _
        map_zero_left := fun t => by
          apply Subtype.ext; apply Prod.ext; · rfl
          ext u
          exact G.apply_zero (mk2 (t, u))
        map_one_left := fun t => by
          apply Subtype.ext; apply Prod.ext; · rfl
          ext u
          exact G.apply_one (mk2 (t, u))
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · apply Subtype.ext; apply Prod.ext; · rfl
            ext u
            have hbd : mk2 (0, u) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
            change G (s, mk2 (0, u)) = δ ((1, 0), u)
            exact hG_prop s _ hbd
          · apply Subtype.ext; apply Prod.ext; · rfl
            ext u
            have hbd : mk2 (1, u) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inr rfl⟩
            change G (s, mk2 (1, u)) = δ ((1, 1), u)
            exact hG_prop s _ hbd
      }⟩
    exact hhom1.trans hhom2
  rw [htriv x, htriv y]

private lemma finite_pi_of_hfib_finite {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x0 : X) (y0 : Y) (hg : g x0 = y0) (n : ℕ)
    (hYn : Subsingleton (HomotopyGroup.Pi n Y y0))
    (hFfin : Finite (HomotopyGroup.Pi n (HFib g y0) (hfibPt g x0 y0 hg))) :
    Finite (HomotopyGroup.Pi n X x0) := by
  let f0 : HFib g y0 := hfibPt g x0 y0 hg
  let p : C(HFib g y0, X) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let pLoop : GenLoop (Fin n) (HFib g y0) f0 → GenLoop (Fin n) X x0 := fun w =>
    ⟨p.comp w.val, fun t ht => congrArg p (GenLoop.boundary w t ht)⟩
  let pMap : HomotopyGroup.Pi n (HFib g y0) f0 → HomotopyGroup.Pi n X x0 :=
    Quotient.lift (fun w => ⟦pLoop w⟧) (fun _ _ hab => Quotient.sound (hab.comp_continuousMap p))
  have hsurj : Function.Surjective pMap := by
    intro y
    refine Quotient.inductionOn y fun α => ?_
    let gα : GenLoop (Fin n) Y y0 :=
      ⟨g.comp α.val, fun t ht => (congrArg g (GenLoop.boundary α t ht)).trans hg⟩
    have hnull : gα.val.HomotopicRel (ContinuousMap.const _ y0) (Cube.boundary (Fin n)) :=
      Quotient.exact (@Subsingleton.elim _ hYn ⟦gα⟧ ⟦GenLoop.const⟧)
    obtain ⟨H⟩ := hnull
    have hH_swap : Continuous (fun ts : (I^Fin n) × I => H (ts.2, ts.1)) :=
      H.continuous.comp (continuous_snd.prodMk continuous_fst)
    let HCur : (I^Fin n) → C(I, Y) := fun t =>
      ⟨fun s => H (s, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hHCur : Continuous HCur :=
      ContinuousMap.continuous_of_continuous_uncurry HCur hH_swap
    let liftLoop : GenLoop (Fin n) (HFib g y0) f0 :=
      ⟨⟨fun t => ⟨(α.val t, HCur t), H.apply_zero t, H.apply_one t⟩,
        Continuous.subtype_mk (α.val.continuous.prodMk hHCur) _⟩,
        fun t ht => by
          apply Subtype.ext; apply Prod.ext
          · exact GenLoop.boundary α t ht
          · ext s
            have hHp : H (s, t) = gα.val t := H.prop' s t ht
            exact hHp.trans (gα.property t ht)⟩
    refine ⟨⟦liftLoop⟧, ?_⟩
    change ⟦pLoop liftLoop⟧ = ⟦α⟧
    have heq : pLoop liftLoop = α := by ext t; rfl
    rw [heq]
  exact @Finite.of_surjective _ _ hFfin pMap hsurj

-- Degree 0 and degree 3 homology algebra helpers

private lemma sset_homology0_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (R : AddCommGrpCat.{0}) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  have hpi : Epi ((X.chainComplex R).homologyπ 0) := inferInstance
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  have hi : IsIso ((X.chainComplex R).iCycles 0) :=
    HomologicalComplex.isIso_iCycles (X.chainComplex R) 0 0 (by simp) (by simp)
  apply (cancel_epi (inv ((X.chainComplex R).iCycles 0))).mp
  apply X.chainComplex_hom_ext
  intro x
  have hcomp : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    rw [← cancel_mono ((X.chainComplex R).iCycles 0)]
    simp
  have hmap : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      (X.chainComplex R).homologyπ 0 ≫ SSet.homologyMap f R 0 =
      (Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) ≫
      (Y.chainComplex R).homologyπ 0 := by
    rw [HomologicalComplex.homologyπ_naturality]
    rw [← Category.assoc]
    rw [HomologicalComplex.liftCycles_comp_cyclesMap]
    simp [SSet.ι_chainComplexMap_f]
  calc
    X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫
        (X.chainComplex R).homologyπ 0 ≫ SSet.homologyMap f R 0 ≫ Y.homology₀ε R
        = ((X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
            (X.chainComplex R).homologyπ 0 ≫ SSet.homologyMap f R 0) ≫ Y.homology₀ε R := by
          simp only [← Category.assoc, hcomp]
    _ = ((Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) ≫
          (Y.chainComplex R).homologyπ 0) ≫ Y.homology₀ε R := by rw [hmap]
    _ = 𝟙 R := by
          simp only [Category.assoc]
          exact Y.liftCycles_ιChainComplex_homologyπ_homology₀ε R (f.app _ x)
    _ = (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          (X.chainComplex R).homologyπ 0 ≫ X.homology₀ε R :=
          (X.liftCycles_ιChainComplex_homologyπ_homology₀ε R x).symm
    _ = X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫
          (X.chainComplex R).homologyπ 0 ≫ X.homology₀ε R := by
          simp only [← Category.assoc, hcomp]

private lemma isIso_H0_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (g : C(X, Y)) :
    IsIso (((singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)) := by
  have hnat : (((singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)) ≫
      (TopCat.of Y).singularHomology₀ε (AddCommGrpCat.of ℤ) =
      (TopCat.of X).singularHomology₀ε (AddCommGrpCat.of ℤ) :=
    sset_homology0_naturality (TopCat.toSSet.map (TopCat.ofHom g)) (AddCommGrpCat.of ℤ)
  have hIsoX : IsIso ((TopCat.of X).singularHomology₀ε (AddCommGrpCat.of ℤ)) := inferInstance
  have hIsoY : IsIso ((TopCat.of Y).singularHomology₀ε (AddCommGrpCat.of ℤ)) := inferInstance
  have : IsIso ((((singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)) ≫
      (TopCat.of Y).singularHomology₀ε (AddCommGrpCat.of ℤ)) := hnat.symm ▸ hIsoX
  exact IsIso.of_isIso_comp_right _ ((TopCat.of Y).singularHomology₀ε (AddCommGrpCat.of ℤ))

private def addEquivOfIsIso {A B : AddCommGrpCat.{0}} (f : A ⟶ B) [IsIso f] : A ≃+ B :=
  { toFun := f.hom
    invFun := (inv f).hom
    left_inv := fun a => congrFun (congrArg (fun h : A ⟶ A => (h.hom : A → A)) (IsIso.hom_inv_id f)) a
    right_inv := fun b => congrFun (congrArg (fun h : B ⟶ B => (h.hom : B → B)) (IsIso.inv_hom_id f)) b
    map_add' := f.hom.map_add }

private lemma modFinite_of_isIso {A B : AddCommGrpCat.{0}} (f : A ⟶ B) [IsIso f] :
    Finite f.hom.ker ∧ Finite (B ⧸ f.hom.range) := by
  let e : A ≃+ B := addEquivOfIsIso f
  have he : ∀ a : A, f.hom a = e a := fun _ => rfl
  constructor
  · have hsub : Subsingleton f.hom.ker := ⟨fun a b => Subtype.ext (e.injective (by rw [← he, ← he, a.2, b.2]))⟩
    exact Finite.of_subsingleton
  · have hsub : Subsingleton (B ⧸ f.hom.range) := ⟨fun x y => by
      refine QuotientAddGroup.induction_on x fun a => QuotientAddGroup.induction_on y fun b => ?_
      rw [QuotientAddGroup.eq]
      exact ⟨e.symm (-a + b), by rw [he, e.apply_symm_apply]⟩⟩
    exact Finite.of_subsingleton

private lemma addGroup_fg_of_equiv_int {A : Type} [AddCommGroup A] (e : A ≃+ ℤ) :
    AddGroup.FG A := by
  refine ⟨{e.symm 1}, ?_⟩
  rw [eq_top_iff]
  intro a _
  have ha : a = (e a) • e.symm 1 := by
    apply e.injective
    simp
  rw [ha]
  exact zsmul_mem (AddSubgroup.subset_closure (Finset.mem_singleton_self _)) _

private lemma modFinite_of_equiv_int {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (eA : A ≃+ ℤ) (eB : B ≃+ ℤ) (φ : A →+ B) (hφ : φ ≠ 0) :
    Finite φ.ker ∧ Finite (B ⧸ φ.range) := by
  let ψ : ℤ →+ ℤ := eB.toAddMonoidHom.comp (φ.comp eA.symm.toAddMonoidHom)
  let d : ℤ := ψ 1
  have hψ_eq : ∀ n : ℤ, ψ n = n * d := by
    intro n
    have := map_zsmul ψ n 1
    simpa [d, zsmul_eq_mul] using this
  have hd : d ≠ 0 := by
    intro hd0
    apply hφ
    ext a
    apply eB.injective
    have h1 : eB (φ a) = ψ (eA a) := by simp [ψ]
    rw [h1, hψ_eq, hd0, mul_zero]
    exact (map_zero eB).symm
  constructor
  · have hinj : Function.Injective φ := by
      intro x y hxy
      apply eA.injective
      have h1 : ψ (eA x) = ψ (eA y) := by simp [ψ, hxy]
      rw [hψ_eq, hψ_eq] at h1
      exact mul_right_cancel₀ hd h1
    have hsub : Subsingleton φ.ker := ⟨fun a b => Subtype.ext (hinj (by rw [a.2, b.2]))⟩
    exact Finite.of_subsingleton
  · have hm_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    let m : ℤ := (d.natAbs : ℤ)
    have hm_gt : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
    let s : Fin d.natAbs → B ⧸ φ.range := fun r => QuotientAddGroup.mk (eB.symm (r.val : ℤ))
    have hsurj : Function.Surjective s := by
      intro q
      refine QuotientAddGroup.induction_on q fun b => ?_
      let n : ℤ := eB b
      let rZ : ℤ := n % m
      have hr0 : 0 ≤ rZ := Int.emod_nonneg n (ne_of_gt hm_gt)
      have hrm : rZ < m := Int.emod_lt_of_pos n hm_gt
      have hr_lt : rZ.toNat < d.natAbs := by omega
      refine ⟨⟨rZ.toNat, hr_lt⟩, ?_⟩
      change QuotientAddGroup.mk (eB.symm (rZ.toNat : ℤ)) = QuotientAddGroup.mk b
      rw [QuotientAddGroup.eq]
      have hcast : (rZ.toNat : ℤ) = rZ := Int.toNat_of_nonneg hr0
      have hdiv : rZ + m * (n / m) = n := by
        linarith [Int.mul_ediv_add_emod n m]
      rcases Int.natAbs_eq d with hpos | hneg
      · refine ⟨eA.symm (n / m), ?_⟩
        apply eB.injective
        have h1 : eB (φ (eA.symm (n / m))) = (n / m) * d := by
          simpa [ψ] using hψ_eq (n / m)
        rw [h1, map_add, map_neg, eB.apply_symm_apply, hcast]
        change (n / m) * d = -rZ + n
        have hdm : d = m := hpos
        rw [hdm]
        linarith
      · refine ⟨eA.symm (-(n / m)), ?_⟩
        apply eB.injective
        have h1 : eB (φ (eA.symm (-(n / m)))) = (-(n / m)) * d := by
          simpa [ψ] using hψ_eq (-(n / m))
        rw [h1, map_add, map_neg, eB.apply_symm_apply, hcast]
        change (-(n / m)) * d = -rZ + n
        have hdm : d = -m := hneg
        rw [hdm]
        linarith
    exact Finite.of_surjective s hsurj

/-- Integral singular homology of the Euclidean 3-sphere: Z in degree 3 and finite in all other positive degrees. -/
def H1 : Prop :=
  let S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}
  let Hℤ : ℕ → AddCommGrpCat.{0} := fun k =>
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of S3)
  Nonempty (Hℤ 3 ≃+ ℤ) ∧
  ∀ k : ℕ, 1 ≤ k → k ≠ 3 → Finite (Hℤ k)

/-- Existence of a K(Z, 3) space with finite homology outside degrees 0 and 3 and a map from S3 nontrivial on H_3. -/
def H2 : Prop :=
  let S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}
  let s0 : S3 := ⟨fun i => if i = 0 then 1 else 0, by simp⟩
  let Hℤ : ℕ → ∀ (X : Type) [TopologicalSpace X], AddCommGrpCat.{0} := fun k X _ =>
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of X)
  ∃ (K : Type) (_ : TopologicalSpace K) (k0 : K) (g : C(S3, K)),
    g s0 = k0 ∧
    PathConnectedSpace K ∧
    Subsingleton (HomotopyGroup.Pi 1 K k0) ∧
    Subsingleton (HomotopyGroup.Pi 2 K k0) ∧
    (∀ n : ℕ, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n K k0)) ∧
    Nonempty (Hℤ 3 K ≃+ ℤ) ∧
    (∀ k : ℕ, 1 ≤ k → k ≠ 3 → Finite (Hℤ k K)) ∧
    (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 3).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)).hom ≠ 0

/-- Homotopy fiber of a mod-finite singular homology equivalence into a simply connected space with finitely generated homology has finite positive homology. -/
def H3 : Prop :=
  let Hℤ : ℕ → ∀ (X : Type) [TopologicalSpace X], AddCommGrpCat.{0} := fun k X _ =>
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of X)
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (y0 : Y) (g : C(X, Y)),
    PathConnectedSpace X →
    PathConnectedSpace Y →
    Subsingleton (HomotopyGroup.Pi 1 Y y0) →
    (∀ k : ℕ, AddGroup.FG (Hℤ k Y)) →
    (∀ k : ℕ,
      let φ := (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)).hom
      Finite φ.ker ∧ Finite (Hℤ k Y ⧸ φ.range)) →
    ∀ k : ℕ, 1 ≤ k →
      Finite (Hℤ k {p : X × C(I, Y) // p.2 0 = g p.1 ∧ p.2 1 = y0})

/-- Serre mod-finite Hurewicz theorem: a simply connected space with finite positive integral singular homology has finite higher homotopy groups. -/
def H4 : Prop :=
  let Hℤ : ℕ → ∀ (X : Type) [TopologicalSpace X], AddCommGrpCat.{0} := fun k X _ =>
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of X)
  ∀ (X : Type) [TopologicalSpace X] (x0 : X),
    PathConnectedSpace X →
    Subsingleton (HomotopyGroup.Pi 1 X x0) →
    (∀ k : ℕ, 1 ≤ k → Finite (Hℤ k X)) →
    ∀ n : ℕ, 1 ≤ n → Finite (HomotopyGroup.Pi n X x0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_106971_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1.H3
  dsimp only at h1 h2 h3 h4 ⊢
  obtain ⟨⟨eS3⟩, hS3fin⟩ := h1
  obtain ⟨K, instK, k0, g, hg, hKpc, hK1, hK2, hK4, ⟨eK3⟩, hKfin, hg3ne⟩ := h2
  have hS3pc : PathConnectedSpace S3 := pathConnectedSpace_S3
  have hS3pi1 : Subsingleton (HomotopyGroup.Pi 1 S3 s0) := subsingleton_pi1_S3
  have hKfg : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of K)) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have : IsIso ((TopCat.of K).singularHomology₀ε (AddCommGrpCat.of ℤ)) := inferInstance
      let e0 := addEquivOfIsIso ((TopCat.of K).singularHomology₀ε (AddCommGrpCat.of ℤ))
      exact addGroup_fg_of_equiv_int e0
    · by_cases hk3 : k = 3
      · subst hk3
        exact addGroup_fg_of_equiv_int eK3
      · have : Finite (((singularHomologyFunctor AddCommGrpCat.{0} k).obj
            (AddCommGrpCat.of ℤ)).obj (TopCat.of K)) := hKfin k (Nat.pos_of_ne_zero hk0) hk3
        exact AddGroup.fg_of_finite
  have hmod : ∀ k : ℕ,
      let φ := (((singularHomologyFunctor AddCommGrpCat.{0} k).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)).hom
      Finite φ.ker ∧
      Finite ((((singularHomologyFunctor AddCommGrpCat.{0} k).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of K)) ⧸ φ.range) := by
    intro k
    dsimp only
    by_cases hk0 : k = 0
    · subst hk0
      have := isIso_H0_map g
      exact modFinite_of_isIso (((singularHomologyFunctor AddCommGrpCat.{0} 0).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g))
    · by_cases hk3 : k = 3
      · subst hk3
        exact modFinite_of_equiv_int eS3 eK3 _ hg3ne
      · have : Finite (((singularHomologyFunctor AddCommGrpCat.{0} k).obj
            (AddCommGrpCat.of ℤ)).obj (TopCat.of S3)) := hS3fin k (Nat.pos_of_ne_zero hk0) hk3
        have : Finite (((singularHomologyFunctor AddCommGrpCat.{0} k).obj
            (AddCommGrpCat.of ℤ)).obj (TopCat.of K)) := hKfin k (Nat.pos_of_ne_zero hk0) hk3
        exact ⟨inferInstance, inferInstance⟩
  have hFhom : ∀ k : ℕ, 1 ≤ k →
      Finite (((singularHomologyFunctor AddCommGrpCat.{0} k).obj
        (AddCommGrpCat.of ℤ)).obj (TopCat.of (HFib g k0))) :=
    h3 S3 K k0 g hS3pc hKpc hK1 hKfg hmod
  have hFpc : PathConnectedSpace (HFib g k0) :=
    pathConnectedSpace_hfib g s0 k0 hg hS3pc hK1
  have hFpi1 : Subsingleton (HomotopyGroup.Pi 1 (HFib g k0) (hfibPt g s0 k0 hg)) :=
    subsingleton_pi1_hfib g s0 k0 hg hS3pi1 hK2
  have hFpi : ∀ n : ℕ, 1 ≤ n → Finite (HomotopyGroup.Pi n (HFib g k0) (hfibPt g s0 k0 hg)) :=
    h4 (HFib g k0) (hfibPt g s0 k0 hg) hFpc hFpi1 hFhom
  intro n hn
  exact finite_pi_of_hfib_finite g s0 k0 hg n (hK4 n hn) (hFpi n (by omega))

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1
