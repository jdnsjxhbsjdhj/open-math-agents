import OMAStatements.S_mo_243014
open OMA.S_mo_243014 NumberField

-- Extend each embedding of F to M, push the units of F into M, and pull linear independence back along restriction.
theorem OMA.solution : type_of% @OMA.S_mo_243014.main := fun p _ F M _ _ _ _ _ _ _ hdeg ⟨u, hu⟩ => by
  classical
  have := hdeg ▸ Module.finrank_mul_finrank ℚ F M
  have (s : E p F) : ∃ t : E p M, ∀ x : 𝓞 F, t (algebraMap (𝓞 F) (𝓞 M) x) = s x :=
    letI := s.toAlgebra
    let t := IsAlgClosed.lift (M := AlgebraicClosure (Padic p)) (S := M) (R := F)
    ⟨t.toRingHom.toRatAlgHom, fun x => t.commutes x⟩
  choose e he using this
  have := Nat.le_findGreatest (P := IndepUnits p M) (n := Module.finrank ℚ M - 1) (by omega) ⟨fun i => Units.map (algebraMap (𝓞 F) (𝓞 M)) (u i), .of_comp ({ toFun a s := a (e s), map_add' _ _ := rfl, map_smul' _ _ := rfl } : (E p M → C p) →ₗ[Padic p] (E p F → C p)) (by simpa [Function.comp_def, he] using hu)⟩
  unfold logRank
  grind
