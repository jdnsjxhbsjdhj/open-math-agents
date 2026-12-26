import OMAStatements.S_mo_427873
open Set Topology

-- X is the star of points of rational slope; along a path off the y-axis the slope is continuous with
-- countable range, hence constant.
theorem OMA.solution : type_of% @OMA.S_mo_427873.main := by
  intro P hp hi
  let S := {p : ℝ × ℝ | p.2 / p.1 ∈ range Rat.cast}
  have := StarConvex.contractibleSpace (s := S) (x := 0) (fun y h a b _ _ _ => by by_cases b = 0 <;> simp_all [S, mul_div_mul_left]) ⟨0, 0, by simp⟩
  refine ⟨.of S, inferInstance, inferInstance, this, hi _ _ (ContractibleSpace.hequiv_unit S).some.symm hp, ⟨(1, 0), 0, by simp⟩, {p | p.1.1 ≠ 0}, isOpen_ne_fun (by fun_prop) (by fun_prop), by simp, fun V h => ?_⟩
  obtain ⟨q, n, m⟩ := (dense_compl_singleton 0).inter_nhds_nonempty ((by fun_prop : Continuous fun q : ℚ => (⟨(1, q), q, by simp⟩ : S)).tendsto' 0 _ (by simp) h)
  exact ⟨_, m, fun ⟨p, k⟩ => n (by simpa using (countable_range Rat.cast).isTotallyDisconnected _ (range_subset_iff.2 fun t => (p t).2) (isPreconnected_range (.div (by fun_prop) (by fun_prop) k)) ⟨1, rfl⟩ ⟨0, rfl⟩)⟩
