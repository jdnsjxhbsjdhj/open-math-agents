import OMAStatements.S_mo_257848
import Mathlib

open OMA.S_mo_257848

theorem OMA.solution : type_of% @OMA.S_mo_257848.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X domY r
    refine ⟨Relation.EqvGen.is_equivalence _, ?_⟩
    intro a b hab
    induction hab with
    | rel x y h => exact Relation.EqvGen.rel x y h.2.2
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm x y ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2
  · refine ⟨?_, ?_⟩
    · exact Relation.EqvGen.trans 0 2 1
        (Relation.EqvGen.rel 0 2 trivial)
        (Relation.EqvGen.symm 1 2 (Relation.EqvGen.rel 1 2 trivial))
    · intro h
      have heq : ∀ a b : Fin 3, Relation.EqvGen (relOver exDomY exRel) a b → a = b := by
        intro a b hab
        induction hab with
        | rel x y hrel =>
          fin_cases x <;> fin_cases y <;> simp [relOver, exDomY, exRel] at hrel
        | refl x => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have := heq 0 1 h
      exact absurd this (by decide)
  · intro k _
    have hc1 : chart1 k (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3) = 0 := by
      simp [chart1, map_sub, map_mul]; ring
    have hc2 : chart2 k (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3) = 0 := by
      simp [chart2, map_sub, map_mul]; ring
    have hcomm : (ZtoX1 k).comp (chart1 k) = (ZtoX2 k).comp (chart2 k) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [chart1, chart2, ZtoX1, ZtoX2] <;> ring
    have hvals : ∀ i : Fin 4, (ZtoX1 k).comp (chart1 k) (MvPolynomial.X i) =
        ![MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 0,
          MvPolynomial.X 2 * MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 0] i := by
      intro i; fin_cases i <;> simp [chart1, ZtoX1] <;> ring
    exact ⟨hc1, hc2, hcomm, hvals⟩
