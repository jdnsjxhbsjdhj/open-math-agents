import OMAReductions.R_mo_500007_R1_H2_R1

-- Step mo-500007.R1.H2.R1.H2: hypothesis H2 of reduction mo-500007.R1.H2.R1
-- Credit: @xmx-114514
-- H2 := ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ x ∈ Set.Ioo (1 : ℝ) (1 + d),     (x - 1) * (∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ x) ≤ B

open ArithmeticFunction ArithmeticFunction.vonMangoldt

theorem OMA.solution : OMA.R_mo_500007_R1_H2_R1.H2 := by
  let a : ZMod 1 := 1
  have ha : IsUnit a := isUnit_one
  let g : ℝ → ℝ := fun x => (LFunctionResidueClassAux a x).re
  have hg : ContinuousOn g (Set.Icc 1 2) := by
    apply Complex.continuous_re.comp_continuousOn
    apply (continuousOn_LFunctionResidueClassAux a).comp Complex.continuous_ofReal.continuousOn
    intro x hx
    exact hx.1
  let F : ℝ → ℝ := fun x => (x - 1) * g x + 1
  have hF : ContinuousOn F (Set.Icc 1 2) :=
    ((continuousOn_id.sub continuousOn_const).mul hg).add continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hF
  refine ⟨max C 1, 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), zero_lt_one, ?_⟩
  intro x hx
  have hx1 := hx.1
  have hsum : (↑(∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ x) : ℂ) =
      LSeries (fun n => (residueClass a n : ℂ)) x := by
    rw [Complex.ofReal_tsum, LSeries]
    refine tsum_congr fun n => ?_
    have hr : residueClass a n = vonMangoldt n := by
      simp [residueClass, Subsingleton.elim (n : ZMod 1) a]
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, hr, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have he : g x = (∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ x) - 1 / (x - 1) := by
    unfold g
    rw [eqOn_LFunctionResidueClassAux ha (show (x : ℂ) ∈ {s : ℂ | 1 < s.re} from hx1)]
    dsimp only
    rw [← hsum, Nat.totient_one, Nat.cast_one, inv_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hxI : x ∈ Set.Icc (1 : ℝ) 2 := ⟨hx1.le, by linarith [hx.2]⟩
  refine le_trans (le_of_eq ?_) ((hC (Set.mem_image_of_mem F hxI)).trans (le_max_left _ _))
  unfold F
  rw [he, mul_sub, mul_one_div, div_self (sub_ne_zero.mpr hx1.ne'), sub_add_cancel]
