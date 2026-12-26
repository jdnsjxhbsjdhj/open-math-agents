import OMAReductions.R_opg_torsion_for_subsets_of_mathbb_r_3_R1

/-!
# Nontrivial torsion survives a homeomorphism

The induced equivalence of fundamental groupoids is faithful on loops at
the chosen basepoint. Its map on endomorphisms also preserves powers.
-/
-- Step opg-torsion-for-subsets-of-mathbb-r-3.R1.H2
-- Credit: @MonMothma1ABY
-- Original formulation by @lzvxck and reduction by @zxcipo753.

theorem OMA.solution : OMA.R_opg_torsion_for_subsets_of_mathbb_r_3_R1.H2 := by
  rintro Y _ X e y ⟨g, n, hn, hg, hpow⟩
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  let F : FundamentalGroup Y y →* FundamentalGroup X (e y) :=
    E.functor.mapEnd (FundamentalGroupoid.mk y)
  have hF : Function.Injective F := by
    intro u v huv
    exact E.functor.map_injective huv
  refine ⟨F g, n, hn, ?_, ?_⟩
  · intro h
    exact hg (hF (h.trans (map_one F).symm))
  · rw [← map_pow, hpow, map_one]
