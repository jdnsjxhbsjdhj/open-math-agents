import OMAStatements.S_mo_439383

open OMA.S_mo_439383

namespace OMA.P439383

variable {K V0 V1 W0 W1 : Type} [Field K] [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1]
  [AddCommGroup W0] [Module K W0] [AddCommGroup W1] [Module K W1]

/-- The dimension of the homology plus the rank of the incoming map is the dimension of the cycles. -/
theorem dimH [FiniteDimensional K V0] [FiniteDimensional K V1] (C : TwoPer K V0 V1) :
    Module.finrank K C.H0 + Module.finrank K (LinearMap.range C.d1) =
      Module.finrank K (LinearMap.ker C.d0) := by
  have h1 : LinearMap.range C.d1 ≤ LinearMap.ker C.d0 := LinearMap.range_le_ker_iff.2 C.d01
  have h2 : Module.finrank K C.B0 = Module.finrank K (LinearMap.range C.d1) :=
    (Submodule.comapSubtypeEquivOfLe h1).finrank_eq
  have h3 := Submodule.finrank_quotient_add_finrank C.B0
  rw [h2] at h3
  exact h3

/-- A complex with zero differentials has homology of the dimension of its term. -/
theorem dimH_zero [FiniteDimensional K V0] [FiniteDimensional K V1] (C : TwoPer K V0 V1)
    (h0 : C.d0 = 0) (h1 : C.d1 = 0) : Module.finrank K C.H0 = Module.finrank K V0 := by
  have h := dimH C
  have e1 : Module.finrank K (LinearMap.range C.d1) = 0 := by
    rw [h1, LinearMap.range_zero, finrank_bot]
  have e2 : Module.finrank K (LinearMap.ker C.d0) = Module.finrank K V0 := by
    rw [h0, LinearMap.ker_zero, finrank_top]
  rw [e1, e2] at h
  exact h

/-- One half of a quasi-isomorphism, built from an isomorphism of the homologies at V0. -/
theorem exists_half [FiniteDimensional K V0] [FiniteDimensional K V1] [FiniteDimensional K W0]
    [FiniteDimensional K W1] (C : TwoPer K V0 V1) (D : TwoPer K W0 W1)
    (h : Module.finrank K C.H0 = Module.finrank K D.H0) :
    ∃ g : V0 →ₗ[K] W0, (∀ y, g (C.d1 y) = 0) ∧ (∀ x, D.d0 (g x) = 0) ∧
      ∃ φ : C.H0 ≃ₗ[K] D.H0, ∀ (x : LinearMap.ker C.d0) (hx : g x ∈ LinearMap.ker D.d0),
        (Submodule.Quotient.mk (⟨g x, hx⟩ : LinearMap.ker D.d0) : D.H0) = φ (Submodule.Quotient.mk x) := by
  obtain ⟨φ⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective D.B0.mkQ
    (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective D.B0))
  obtain ⟨p, hp⟩ := LinearMap.exists_extend C.B0.mkQ
  have hp1 : ∀ x : LinearMap.ker C.d0, p (x : V0) = Submodule.Quotient.mk x := fun x =>
    LinearMap.congr_fun hp x
  have hσ1 : ∀ w : D.H0, (Submodule.Quotient.mk (σ w) : D.H0) = w := fun w =>
    LinearMap.congr_fun hσ w
  refine ⟨(LinearMap.ker D.d0).subtype ∘ₗ σ ∘ₗ φ.toLinearMap ∘ₗ p, ?_, ?_, φ, ?_⟩
  · intro y
    have mem : C.d1 y ∈ LinearMap.ker C.d0 := LinearMap.mem_ker.2 (LinearMap.congr_fun C.d01 y)
    have hB : (⟨C.d1 y, mem⟩ : LinearMap.ker C.d0) ∈ C.B0 :=
      Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨y, rfl⟩)
    have e : p (C.d1 y) = 0 := by
      have e1 := hp1 ⟨C.d1 y, mem⟩
      have e2 : (Submodule.Quotient.mk (⟨C.d1 y, mem⟩ : LinearMap.ker C.d0) : C.H0) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hB
      exact e1.trans e2
    have e3 : σ (φ (p (C.d1 y))) = 0 := by
      rw [e, map_zero, map_zero]
    exact congrArg (fun z : LinearMap.ker D.d0 => (z : W0)) e3
  · intro x
    exact LinearMap.mem_ker.1 (σ (φ (p x))).2
  · intro x hx
    have e2 : (⟨_, hx⟩ : LinearMap.ker D.d0) = σ (φ (p (x : V0))) := Subtype.ext rfl
    rw [e2, hp1 x]
    exact hσ1 _

theorem classify [FiniteDimensional K V0] [FiniteDimensional K V1] [FiniteDimensional K W0]
    [FiniteDimensional K W1] (C : TwoPer K V0 V1) (D : TwoPer K W0 W1) :
    (∃ f : Hom C D, f.IsQuasiIso) ↔
      (Module.finrank K C.H0 = Module.finrank K D.H0 ∧
        Module.finrank K C.swap.H0 = Module.finrank K D.swap.H0) := by
  constructor
  · rintro ⟨f, hf0, hf1⟩
    exact ⟨(LinearEquiv.ofBijective f.H0map hf0).finrank_eq,
      (LinearEquiv.ofBijective f.swap.H0map hf1).finrank_eq⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨g0, a0, b0, φ0, k0⟩ := exists_half C D h0
    obtain ⟨g1, a1, b1, φ1, k1⟩ := exists_half C.swap D.swap h1
    have c0 : g1 ∘ₗ C.d0 = D.d0 ∘ₗ g0 := by
      apply LinearMap.ext
      intro x
      exact (a1 x).trans (b0 x).symm
    have c1 : g0 ∘ₗ C.d1 = D.d1 ∘ₗ g1 := by
      apply LinearMap.ext
      intro y
      exact (a0 y).trans (b1 y).symm
    refine ⟨⟨g0, g1, c0, c1⟩, ?_, ?_⟩
    · have key : ∀ z : C.H0, (Hom.H0map (⟨g0, g1, c0, c1⟩ : Hom C D)) z = φ0 z := by
        intro z
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        exact k0 x _
      exact ⟨fun z w hzw => φ0.injective (by rw [← key z, ← key w]; exact hzw),
        fun w => ⟨φ0.symm w, by rw [key]; exact φ0.apply_symm_apply w⟩⟩
    · have key : ∀ z : C.swap.H0, (Hom.H0map (Hom.swap (⟨g0, g1, c0, c1⟩ : Hom C D))) z = φ1 z := by
        intro z
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        exact k1 x _
      exact ⟨fun z w hzw => φ1.injective (by rw [← key z, ← key w]; exact hzw),
        fun w => ⟨φ1.symm w, by rw [key]; exact φ1.apply_symm_apply w⟩⟩

/-- The complex with zero differentials. -/
def zeroC (K : Type) [Field K] (a b : ℕ) : TwoPer K (Fin a → K) (Fin b → K) :=
  ⟨0, 0, LinearMap.zero_comp 0, LinearMap.zero_comp 0⟩

theorem realize (K : Type) [Field K] (a b : ℕ) : ∃ C : TwoPer K (Fin a → K) (Fin b → K),
    Module.finrank K C.H0 = a ∧ Module.finrank K C.swap.H0 = b := by
  refine ⟨zeroC K a b, ?_, ?_⟩
  · have h := dimH_zero (zeroC K a b) rfl rfl
    rw [h]
    exact Module.finrank_fin_fun K
  · have h := dimH_zero (zeroC K a b).swap rfl rfl
    rw [h]
    exact Module.finrank_fin_fun K

theorem euler [FiniteDimensional K V0] [FiniteDimensional K V1] (C : TwoPer K V0 V1) :
    (Module.finrank K C.H0 : ℤ) - (Module.finrank K C.swap.H0 : ℤ) =
      (Module.finrank K V0 : ℤ) - (Module.finrank K V1 : ℤ) := by
  have e1 := dimH C
  have e2 : Module.finrank K C.swap.H0 + Module.finrank K (LinearMap.range C.d0) =
      Module.finrank K (LinearMap.ker C.d1) := dimH C.swap
  have e3 := LinearMap.finrank_range_add_finrank_ker C.d0
  have e4 := LinearMap.finrank_range_add_finrank_ker C.d1
  omega

end OMA.P439383

theorem OMA.solution : type_of% @OMA.S_mo_439383.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V0 V1 W0 W1 _ _ _ _ _ _ _ _ _ _ _ _ _ C D
    exact OMA.P439383.classify C D
  · intro K _ a b
    exact OMA.P439383.realize K a b
  · intro K V0 V1 _ _ _ _ _ _ _ C
    exact OMA.P439383.euler C
