import OMAStatements.S_mo_469932

theorem OMA.solution : type_of% @OMA.S_mo_469932.main := by
  intro K H I _ _ _ L _ _ loc Sf Sg h A B q
  have eq : B = LinearMap.ker q := by
    apply SetLike.ext
    intro x
    rw [LinearMap.mem_ker, funext_iff]
    simp [B,Submodule.mem_iInf, q,Submodule.Quotient.mk_eq_zero]
  refine ⟨iInf_mono fun i => Submodule.comap_mono (h i), ?_, eq, ?_⟩
  · intro e
    unfold A B
    rw [funext e]
  · intro _ _ _
    have a := q.finrank_range_add_finrank_ker
    rw [eq]
    have b := Submodule.finrank_le (LinearMap.range q)
    rw [Module.finrank_pi_fintype] at b
    have e (i : I) : Module.finrank K (L i ⧸ Sg i) = Module.finrank K (L i) - Module.finrank K (Sg i) := by
      have := Submodule.finrank_quotient_add_finrank (Sg i)
      omega
    simp_rw [e] at b
    constructor <;> omega
