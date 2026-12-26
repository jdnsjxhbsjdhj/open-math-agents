import OMAStatements.S_mo_121765

theorem OMA.solution : type_of% @OMA.S_mo_121765.main := by
  intro k K _ _ _ A _ _ N _ hN
  let act (σ : K ≃ₐ[k] K) : A →+ A := DistribSMul.toAddMonoidHom A σ
  let descend (σ : K ≃ₐ[k] K) : A ⧸ N →+ A ⧸ N :=
    QuotientAddGroup.map N N (act σ) (fun x hx => hN σ x hx)
  letI : SMul (K ≃ₐ[k] K) (A ⧸ N) := ⟨fun σ q => descend σ q⟩
  have equivariant (σ : K ≃ₐ[k] K) (x : A) :
      QuotientAddGroup.mk' N (σ • x) = σ • QuotientAddGroup.mk' N x := by
    change QuotientAddGroup.mk' N (act σ x) =
      descend σ (QuotientAddGroup.mk' N x)
    exact (QuotientAddGroup.map_mk' N N (act σ) _ x).symm
  letI : DistribMulAction (K ≃ₐ[k] K) (A ⧸ N) :=
    Function.Surjective.distribMulAction (QuotientAddGroup.mk' N)
      (QuotientAddGroup.mk'_surjective N) equivariant
  exact ⟨A ⧸ N, inferInstance, inferInstance, QuotientAddGroup.mk' N,
    QuotientAddGroup.mk'_surjective N, QuotientAddGroup.ker_mk' N, equivariant⟩
