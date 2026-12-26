import OMAStatements.S_mo_394605

open OMA.S_mo_394605

private lemma card_mul_of_exact_pair {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Finite B]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hfg : Function.Exact f g) :
    Nat.card B = Nat.card (LinearMap.range f) * Nat.card (LinearMap.range g) := by
  have hker : LinearMap.ker g = LinearMap.range f := by
    ext x
    exact hfg x
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker g).toAddSubgroup
  rw [show (LinearMap.ker g).toAddSubgroup = (LinearMap.range f).toAddSubgroup by
        rw [hker]] at h
  have hquot : Nat.card (B ⧸ (LinearMap.ker g).toAddSubgroup) = Nat.card (LinearMap.range g) := by
    have e := LinearMap.quotKerEquivRange g
    exact Nat.card_eq_of_bijective e e.bijective
  rw [h, ← hker, hquot, mul_comm]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_394605.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ H0 H0t F0 H1 H1t _ _ _ _ _ _ _ _ _ _ i0 q0 δ0 i1 hi0 hex1 hex2 hex3 hi1
    refine ⟨?_, ?_, ?_⟩
    · intro hsurj0
      have hq0 : ∀ y, q0 y = 0 := by
        intro y
        obtain ⟨x, rfl⟩ := hsurj0 y
        exact (hex1 (i0 x)).2 ⟨x, rfl⟩
      have hδ0 : Function.Injective δ0 := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨y, rfl⟩ := (hex2 z).1 hz
        exact hq0 y
      refine ⟨hδ0, hex3, hi1, ?_⟩
      intro _ _ _
      have hcard := card_mul_of_exact_pair δ0 i1 hex3
      have hrg1 : Nat.card (LinearMap.range δ0) = Nat.card F0 :=
        Nat.card_eq_of_bijective (LinearEquiv.ofInjective δ0 hδ0).symm
          (LinearEquiv.ofInjective δ0 hδ0).symm.bijective
      have hrg2 : Nat.card (LinearMap.range i1) = Nat.card H1t := by
        rw [LinearMap.range_eq_top.mpr hi1]
        exact Nat.card_eq_of_bijective (Submodule.topEquiv (R := R) (M := H1t))
          (Submodule.topEquiv (R := R) (M := H1t)).bijective
      rw [hrg1, hrg2] at hcard
      exact hcard
    · intro _ _ _ _ _
      have h0t : Nat.card H0t = Nat.card (LinearMap.range i0) * Nat.card (LinearMap.range q0) :=
        card_mul_of_exact_pair i0 q0 hex1
      have hf0 : Nat.card F0 = Nat.card (LinearMap.range q0) * Nat.card (LinearMap.range δ0) :=
        card_mul_of_exact_pair q0 δ0 hex2
      have h1 : Nat.card H1 = Nat.card (LinearMap.range δ0) * Nat.card (LinearMap.range i1) :=
        card_mul_of_exact_pair δ0 i1 hex3
      have hr_i0 : Nat.card (LinearMap.range i0) = Nat.card H0 :=
        Nat.card_eq_of_bijective (LinearEquiv.ofInjective i0 hi0).symm
          (LinearEquiv.ofInjective i0 hi0).symm.bijective
      have hr_i1 : Nat.card (LinearMap.range i1) = Nat.card H1t := by
        rw [LinearMap.range_eq_top.mpr hi1]
        exact Nat.card_eq_of_bijective (Submodule.topEquiv (R := R) (M := H1t))
          (Submodule.topEquiv (R := R) (M := H1t)).bijective
      rw [hr_i0] at h0t
      rw [hr_i1] at h1
      calc Nat.card H0 * Nat.card F0 * Nat.card H1t
          = Nat.card H0 * (Nat.card (LinearMap.range q0) * Nat.card (LinearMap.range δ0)) *
              Nat.card H1t := by rw [hf0]
        _ = (Nat.card H0 * Nat.card (LinearMap.range q0)) *
              (Nat.card (LinearMap.range δ0) * Nat.card H1t) := by ring
        _ = Nat.card H0t * Nat.card H1 := by rw [h0t, h1]
    · intro hsub
      have hsurj0 : Function.Surjective i0 := by
        intro y
        have : q0 y = 0 := Subsingleton.elim _ _
        exact (hex1 y).1 this
      have hinj1 : Function.Injective i1 := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        obtain ⟨z, rfl⟩ := (hex3 w).1 hw
        rw [Subsingleton.elim z 0, map_zero]
      exact ⟨⟨LinearEquiv.ofBijective i0 ⟨hi0, hsurj0⟩⟩,
             ⟨LinearEquiv.ofBijective i1 ⟨hinj1, hi1⟩⟩⟩
  · intro k _ H0 H0t F0 H1 H1t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i0 q0 δ0 i1 hi0 hex1 hex2 hex3 hi1
    have h0t : Module.finrank k H0t =
        Module.finrank k (LinearMap.range i0) + Module.finrank k (LinearMap.range q0) := by
      have hker : LinearMap.ker q0 = LinearMap.range i0 := by ext x; exact hex1 x
      have hrn := LinearMap.finrank_range_add_finrank_ker q0
      rw [hker] at hrn
      omega
    have hf0 : Module.finrank k F0 =
        Module.finrank k (LinearMap.range q0) + Module.finrank k (LinearMap.range δ0) := by
      have hker : LinearMap.ker δ0 = LinearMap.range q0 := by ext x; exact hex2 x
      have hrn := LinearMap.finrank_range_add_finrank_ker δ0
      rw [hker] at hrn
      omega
    have h1 : Module.finrank k H1 =
        Module.finrank k (LinearMap.range δ0) + Module.finrank k (LinearMap.range i1) := by
      have hker : LinearMap.ker i1 = LinearMap.range δ0 := by ext x; exact hex3 x
      have hrn := LinearMap.finrank_range_add_finrank_ker i1
      rw [hker] at hrn
      omega
    have hr_i0 : Module.finrank k (LinearMap.range i0) = Module.finrank k H0 :=
      (LinearEquiv.ofInjective i0 hi0).symm.finrank_eq
    have hr_i1 : Module.finrank k (LinearMap.range i1) = Module.finrank k H1t := by
      rw [LinearMap.range_eq_top.mpr hi1]
      exact (Submodule.topEquiv (R := k) (M := H1t)).finrank_eq
    omega
  · intro R _ A B _ _ _ _ f hinj hsurj
    exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩⟩
