import OMAStatements.S_mo_227495

namespace OMA.S_mo_227495.Sol8

open IsLocalRing

theorem key (P : Type) [CommRing P] [IsNoetherianRing P] [IsLocalRing P]
    (J : Ideal P) (V : Type) [AddCommGroup V] [Module (ResidueField P) V]
    [Module.Finite (ResidueField P) V]
    (ob : J →ₛₗ[residue P] V)
    (hob : ∀ x : J, ob x = 0 → (x : P) ∈ maximalIdeal P * J) :
    Submodule.spanFinrank J ≤ Module.finrank (ResidueField P) V := by
  have hfg : J.FG := IsNoetherian.noetherian J
  rw [IsLocalRing.spanFinrank_eq_finrank_quotient J hfg]
  have hle : maximalIdeal P • (⊤ : Submodule P J) ≤ LinearMap.ker ob := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr n _
      rw [LinearMap.mem_ker, ob.map_smulₛₗ, (IsLocalRing.residue_eq_zero_iff r).mpr hr, zero_smul]
    · intro a b ha hb
      exact add_mem ha hb
  let g := (maximalIdeal P • (⊤ : Submodule P J)).liftQ ob hle
  let _ : Module (P ⧸ maximalIdeal P) V := ‹Module (ResidueField P) V›
  let f : (J ⧸ maximalIdeal P • (⊤ : Submodule P J)) →ₗ[P ⧸ maximalIdeal P] V :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro c q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change g (Submodule.Quotient.mk (r • x)) = _
          simp only [g, Submodule.liftQ_apply, ob.map_smulₛₗ]
          rfl }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff]
      exact hob x hq
  haveI : Module.Finite (P ⧸ maximalIdeal P) V := ‹Module.Finite (ResidueField P) V›
  exact LinearMap.finrank_le_finrank_of_injective hinj

end OMA.S_mo_227495.Sol8

open OMA.S_mo_227495.Sol8 IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_227495.main := by
  refine ⟨?_, ?_⟩
  · intro P _ _ _ J hJ V _ _ _ ob hob
    have h1 := key P J V ob hob
    have h2 : ringKrullDim P ≤ ringKrullDim (P ⧸ J) + Module.finrank (ResidueField P) V := by
      refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J ?_).trans ?_
      · simpa [ringJacobson_eq_maximalIdeal P] using hJ
      · gcongr
    refine ⟨h1, h2, ?_, ?_⟩
    · intro h0 dS h
      rw [← h]; exact h2
    · intro h
      have hfg : J.FG := IsNoetherian.noetherian J
      rw [h, Nat.le_zero] at h1
      exact (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp h1
  · intro P _ _ _ x hx hm
    exact ringKrullDim_quotSMulTop_succ_eq_ringKrullDim hx hm
