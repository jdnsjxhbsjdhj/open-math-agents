import OMAStatements.S_mo_383902
open Ideal in
theorem OMA.solution : type_of% @OMA.S_mo_383902.main := by
  refine ⟨fun R _ I f h n => pow_sup_eq_top h, fun R _ I f h n => span_singleton_eq_top.1 (by simpa [Ideal.map_sup, map_span, Ideal.map_top] using congrArg (map (Ideal.Quotient.mk (I ^ n))) (pow_sup_eq_top (n := n) h)), fun R _ I J h n => ?_, fun R _ a n => ?_⟩
  · have hc := isCoprime_iff_sup_eq.2 (pow_sup_eq_top (n := n) h)
    refine ⟨pow_sup_eq_top h, inf_eq_mul_of_isCoprime hc, ?_⟩
    convert (quotientInfEquivQuotientProd _ _ hc).bijective using 1
    funext x
    apply Prod.ext <;> simp
  · refine ⟨quotientEquiv _ _ (Polynomial.algEquivAevalXAddC (-a)).toRingEquiv ?_⟩
    rw [map_span, Set.image_singleton]
    congr 1
    simp [sub_eq_add_neg]
