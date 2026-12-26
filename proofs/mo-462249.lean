import OMAStatements.S_mo_462249
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Field.Periodic

open OMA.S_mo_462249
open Set Filter
open scoped Topology

namespace OMA.P_mo_462249

lemma spatial {f g : ℝ → ℝ} {x d : ℝ} (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : HasDerivAt g d x) (hm : ∀ y, f y ≤ f x) : g x = 0 ∧ d ≤ 0 := by
  have hmax : IsMaxOn f univ x := fun y _ => hm y
  have hz := (hmax.isLocalMax (univ_mem : univ ∈ 𝓝 x)).hasDerivAt_eq_zero (hf x)
  refine ⟨hz, le_of_not_gt fun hd => ?_⟩
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  obtain ⟨z, hxz, hpos⟩ := (nhdsGT_basis x).eventually_iff.mp
    (hlim.eventually_const_lt hd)
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope f g hxz
    (show Continuous f from continuous_iff_continuousAt.mpr fun w => (hf w).continuousAt).continuousOn
    (fun w _ => hf w)
  have hs := hpos hy
  rw [slope_def_field, hz, sub_zero] at hs
  have hypos : 0 < g y := by
    simpa using (lt_div_iff₀ (sub_pos.mpr hy.1)).mp hs
  rw [he] at hypos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm z))
    (sub_nonneg.mpr hxz.le))) hypos

lemma temporal {f : ℝ → ℝ} {s d : ℝ} (hs : 0 < s)
    (hf : HasDerivAt f d s) (hm : ∀ r ∈ Ioo 0 s, f r ≤ f s) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  apply (nhdsLT_basis s).eventually_iff.mpr
  refine ⟨0, hs, fun r hr => ?_⟩
  rw [slope_def_field]
  exact div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr (hm r hr), sub_nonpos.mpr hr.2.le⟩)

end OMA.P_mo_462249

open OMA.P_mo_462249

theorem OMA.solution : type_of% @OMA.S_mo_462249.main := by
  constructor
  · intro F u ux uxx uxxx vt x Fu Fq Fp hF hu hux huxx hvt
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq x hF (hu.prodMk (hux.prodMk huxx)) rfl
    have he := hvt.unique (show HasDerivAt (fun y => F (u y, ux y, uxx y)) _ x from hd)
    rw [he]
    simp
    ring
  · intro P T M K v vt vx vxx a b c hP hT hK hcont hper ht hx hxx ha hc hode hinit x t htime
    let E (s : ℝ) := Real.exp (-(M * s))
    have hE (s : ℝ) : 0 < E s := Real.exp_pos _
    have hEd (s : ℝ) : HasDerivAt E (E s * -M) s := by
      simpa [E] using (((hasDerivAt_id s).const_mul M).neg.exp)
    have bound (σ : ℝ) (hσ : ∀ y, σ * v y 0 ≤ K) : E t * (σ * v x t) ≤ K := by
      by_contra! hbad
      let δ := (E t * (σ * v x t) - K) / 2
      let ε := δ / (T + 1)
      have hd : 0 < δ := by dsimp [δ]; linarith
      have hT1 : 0 < T + 1 := by linarith
      have hε : 0 < ε := div_pos hd hT1
      have hpen : ε * t ≤ δ := by
        calc
          ε * t ≤ ε * (T + 1) := mul_le_mul_of_nonneg_left (by linarith [htime.2]) hε.le
          _ = δ := div_mul_cancel₀ _ hT1.ne'
      let w (p : ℝ × ℝ) := E p.2 * (σ * v p.1 p.2) - ε * p.2
      have hbadw : K < w (x, t) := by dsimp [w, δ] at *; linarith
      have hwcont : ContinuousOn w (Icc 0 P ×ˢ Icc 0 T) := by
        have hv := hcont.mono (prod_mono (subset_univ (Icc 0 P)) (Subset.rfl))
        have he : Continuous (fun p : ℝ × ℝ => E p.2) := by dsimp [E]; fun_prop
        exact (he.continuousOn.mul (continuousOn_const.mul hv)).sub
          (continuous_const.mul continuous_snd).continuousOn
      obtain ⟨⟨y, s⟩, hys, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
        ⟨(0, 0), ⟨⟨le_rfl, hP.le⟩, ⟨le_rfl, hT⟩⟩⟩ hwcont
      have hs : s ∈ Icc 0 T := hys.2
      have hall (z r : ℝ) (hr : r ∈ Icc 0 T) : w (z, r) ≤ w (y, s) := by
        have hp : Function.Periodic (fun q => w (q, r)) P := by
          intro q
          dsimp [w]
          rw [hper]
        obtain ⟨q, hq, heq⟩ := hp.exists_mem_Ico₀ hP z
        exact heq.trans_le (hmax (show (q, r) ∈ Icc 0 P ×ˢ Icc 0 T from
          ⟨⟨hq.1, hq.2.le⟩, hr⟩))
      have hwK : K < w (y, s) := hbadw.trans_le (hall x t htime)
      have hspos : 0 < s := by
        by_contra! hn
        have hs0 : s = 0 := le_antisymm hn hs.1
        rw [hs0] at hwK
        exact (not_lt_of_ge (hσ y)) (by simpa [w, E] using hwK)
      have hvpos : 0 < σ * v y s := by
        have hmul : 0 < E s * (σ * v y s) := by
          dsimp [w] at hwK
          linarith [mul_nonneg hε.le hs.1]
        exact pos_of_mul_pos_right hmul (hE s).le
      have hspace (z : ℝ) : σ * v z s ≤ σ * v y s := by
        have hm := hall z s hs
        dsimp [w] at hm
        exact le_of_mul_le_mul_left (by linarith [hm]) (hE s)
      have ⟨hzero, hnonpos⟩ := spatial
        (fun z => (hx z s hs).const_mul σ) ((hxx y s hs).const_mul σ) hspace
      have htimeD : HasDerivAt (fun r => w (y, r))
          (E s * -M * (σ * v y s) + E s * (σ * vt y s) - ε) s := by
        simpa [w] using ((hEd s).fun_mul ((ht y s hs).const_mul σ)).fun_sub
          (hasDerivAt_const_mul ε)
      have hdt := temporal hspos htimeD (fun r hr => hall y r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
      have hPDE : σ * vt y s - M * (σ * v y s) =
          a y s * (σ * vxx y s) + (c y s - M) * (σ * v y s) := by
        rw [hode y s hs]
        linear_combination b y s * hzero
      have hnon : σ * vt y s - M * (σ * v y s) ≤ 0 := by
        rw [hPDE]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ha y s hs) hnonpos)
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc y s hs)) hvpos.le)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hE s).le hnon]
    have unweight (σ : ℝ) (hσ : ∀ y, σ * v y 0 ≤ K) : σ * v x t ≤ K * Real.exp (M * t) := by
      have h := bound σ hσ
      simp only [E, Real.exp_neg, ← div_eq_inv_mul] at h
      exact (div_le_iff₀ (Real.exp_pos _)).mp h
    exact abs_le.mpr ⟨by simpa using neg_le_neg (unweight (-1) (fun y => by
        simpa using neg_le_neg (abs_le.mp (hinit y)).1)),
      by simpa using unweight 1 (fun y => by simpa using (abs_le.mp (hinit y)).2)⟩
