import OMAStatements.S_mo_67165

open OMA.S_mo_67165 MonoidAlgebra

private theorem points {G : Type} [TopologicalSpace G] [DiscreteTopology G]
    {n : ℕ} (s : C(Delta n, G)) (x : Delta n) : ContinuousMap.const _ (s x) = s := by
  ext y
  exact PreconnectedSpace.constant inferInstance s.continuous

theorem OMA.solution : type_of% @OMA.S_mo_67165.main := by
  intro G _ _ _ _
  constructor
  · intro n B _ q kill
    obtain ⟨x⟩ := (inferInstance : Nonempty (Delta (n+1)))
    apply AddMonoidHom.ext
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single s k =>
      have h := kill (s x)
      rw [points s x] at h
      change q (single s k) = 0
      have hs : k • (single s 1 : MonoidAlgebra ℤ C(Delta (n+1), G)) = single s k := by
        rw [smul_single', mul_one]
      rw [← hs, map_zsmul, h, smul_zero]
  · intro A _ j free
    obtain ⟨x⟩ := (inferInstance : Nonempty (Delta 0))
    let ev : C(Delta 0, G) →* A :=
      { toFun := fun s => j (s x)
        map_one' := j.map_one
        map_mul' := fun a b => j.map_mul (a x) (b x) }
    let F := MonoidAlgebra.lift ℤ A _ ev
    let c : G → MonoidAlgebra ℤ C(Delta 0, G) := fun g => single (ContinuousMap.const _ g) 1
    obtain ⟨u, hu, _⟩ := free _ c
    have fc (g : G) : F (c g) = j g := by
      simp only [F, c, lift_single, one_smul]
      rfl
    have left : Function.LeftInverse u F := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single s k =>
        change u (MonoidAlgebra.lift ℤ A _ ev (single s k)) = _
        rw [lift_single, map_zsmul]
        change k • u (j (s x)) = _
        rw [hu]
        simp [c, points s x]
    have right : F.toRingHom.toAddMonoidHom.comp u = AddMonoidHom.id A := by
      apply (free A j).unique
      · intro g
        change F (u (j g)) = j g
        rw [hu, fc]
      · intro g; rfl
    refine ⟨RingEquiv.ofBijective F.toRingHom ⟨left.injective, ?_⟩, fc⟩
    exact fun a => ⟨u a, DFunLike.congr_fun right a⟩
