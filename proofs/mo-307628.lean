import OMAStatements.S_mo_307628
/-!
Source: https://mathoverflow.net/questions/307628
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Local one-dimensional model of the duality. For the length n thickening at a smooth point, coefficients indexed by Fin n represent the quotient by t^n, also the cokernel computing Ext¹ via the two-term free resolution. The coefficient of t^(n-1) in a product is the residue pairing. Prove it represents every linear functional uniquely. The resolution and representation-theoretic equivalence are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307628.main := fun K _ n L =>
  ⟨fun i => L fun j => if i.rev = j then 1 else 0,
    fun b => by simpa using L.pi_apply_eq_sum_univ b,
    fun a h => funext fun i => by simpa using (h fun j => if i.rev = j then 1 else 0).symm⟩
