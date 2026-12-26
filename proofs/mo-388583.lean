import OMAStatements.S_mo_388583
open Complex Finset
-- Each finite product is Gamma (z + m) / Gamma z (induction via the functional equation),
-- after which both sides are the same rational expression.
theorem OMA.solution : type_of% @OMA.S_mo_388583.main := by
  intro a b c γ m h g
  have k (z : ℂ) (h : ∀ k : ℕ, z ≠ -k) : ∏ k ∈ range m, (z + k) = Gamma (z+m) / Gamma z := by
    induction m <;> simp [prod_range_succ, Gamma_ne_zero h, *]
    rw [← add_assoc, Gamma_add_one _ (by grind)]
    ring
  rw [k _ h, k _ g, div_div_div_eq]
  ring_nf
