import OMAStatements.S_mo_18765

open OMA.S_mo_18765

private def unipotentAct : DistribMulAction (Multiplicative ℤ) (ℤ × ℤ × ℤ) where
  smul σ m := (m.1 + Multiplicative.toAdd σ * m.2.2, m.2.1, m.2.2)
  one_smul m := by
    change (m.1 + Multiplicative.toAdd (1 : Multiplicative ℤ) * m.2.2, m.2.1, m.2.2) = m
    ext <;> simp
  mul_smul a b m := by
    change (m.1 + Multiplicative.toAdd (a * b) * m.2.2, m.2.1, m.2.2) =
      ((m.1 + Multiplicative.toAdd b * m.2.2) + Multiplicative.toAdd a * m.2.2, m.2.1, m.2.2)
    ext <;> simp [toAdd_mul, add_mul] <;> ring
  smul_zero σ := by
    change (0 + Multiplicative.toAdd σ * 0, 0, 0) = (0, 0, 0)
    simp
  smul_add σ a b := by
    change ((a.1 + b.1) + Multiplicative.toAdd σ * (a.2.2 + b.2.2), a.2.1 + b.2.1, a.2.2 + b.2.2) =
      ((a.1 + Multiplicative.toAdd σ * a.2.2) + (b.1 + Multiplicative.toAdd σ * b.2.2),
       a.2.1 + b.2.1, a.2.2 + b.2.2)
    ext <;> dsimp <;> ring

private def phiMap : (ℤ × ℤ × ℤ) →+ ℤ where
  toFun m := 2 * m.2.1 + m.2.2
  map_zero' := by simp
  map_add' a b := by
    change 2 * (a.2.1 + b.2.1) + (a.2.2 + b.2.2) = (2 * a.2.1 + a.2.2) + (2 * b.2.1 + b.2.2)
    ring

private def mulTwoMap : ℤ →+ ℤ where
  toFun p := 2 * p
  map_zero' := by simp
  map_add' a b := by
    change 2 * (a + b) = 2 * a + 2 * b
    ring

theorem OMA.solution : type_of% @OMA.S_mo_18765.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Factorization through an injective homomorphism <-> vanishing in cokernel
    intro M N P _ _ _ φ f hf
    constructor
    · rintro ⟨ψ, hψ⟩
      ext m
      have hm : φ m = f (ψ m) := by
        rw [← hψ]
        rfl
      change (QuotientAddGroup.mk (φ m) : N ⧸ f.range) = 0
      rw [QuotientAddGroup.eq_zero_iff, hm]
      exact ⟨ψ m, rfl⟩
    · intro hzero
      have hmem : ∀ m : M, φ m ∈ f.range := by
        intro m
        have hm : QuotientAddGroup.mk' f.range (φ m) = 0 := by
          have := DFunLike.congr_fun hzero m
          simpa using this
        exact (QuotientAddGroup.eq_zero_iff (φ m)).mp hm
      let ψfun : M → P := fun m => (hmem m).choose
      have hspec : ∀ m, f (ψfun m) = φ m := fun m => (hmem m).choose_spec
      refine ⟨{ toFun := ψfun
                map_zero' := hf (by rw [hspec, map_zero, map_zero])
                map_add' := fun a b => hf (by rw [hspec, map_add, map_add, hspec, hspec]) }, ?_⟩
      ext m
      exact hspec m
  · -- Part 2: Trivial inertia action implies automatic lifting
    intro I M N P _ _ _ _ _ φ f htriv ⟨ψk, hψk⟩
    have hmem : ∀ m : M, m ∈ inertiaInv I M := by
      intro m σ
      exact htriv σ m
    let ι : M →+ inertiaInv I M :=
      { toFun := fun m => ⟨m, hmem m⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨ψk.comp ι, ?_⟩
    ext m
    have := DFunLike.congr_fun hψk ⟨m, hmem m⟩
    simpa [ι] using this
  · -- Part 3: Explicit semistable counterexample
    let invSub := @inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ unipotentAct
    have hinv : ∀ m : ℤ × ℤ × ℤ, m ∈ invSub ↔ m.2.2 = 0 := by
      intro m
      constructor
      · intro hm
        have h1 := congr_arg Prod.fst (hm (Multiplicative.ofAdd 1))
        change m.1 + Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) * m.2.2 = m.1 at h1
        simp only [toAdd_ofAdd, one_mul] at h1
        omega
      · intro hz σ
        change (m.1 + Multiplicative.toAdd σ * m.2.2, m.2.1, m.2.2) = m
        ext <;> simp [hz]
    have hrange : mulTwoMap.range = AddSubgroup.zmultiples ((2 : ℕ) : ℤ) := by
      ext n
      simp only [AddMonoidHom.mem_range, mulTwoMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddSubgroup.mem_zmultiples_iff, smul_eq_mul, Nat.cast_ofNat]
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p, by ring⟩
      · rintro ⟨p, rfl⟩
        exact ⟨p, by ring⟩
    have hfin : Finite (ℤ ⧸ mulTwoMap.range) := by
      rw [hrange]
      exact Finite.of_equiv (ZMod 2) (Int.quotientZMultiplesNatEquivZMod 2).symm.toEquiv
    have hcard : Nat.card (ℤ ⧸ mulTwoMap.range) = 2 := by
      rw [hrange, Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 2).toEquiv, Nat.card_zmod]
    have hf_inj : Function.Injective mulTwoMap := by
      intro a b hab
      dsimp [mulTwoMap] at hab
      omega
    have hno_lift : ¬ ∃ ψ : (ℤ × ℤ × ℤ) →+ ℤ, mulTwoMap.comp ψ = phiMap := by
      rintro ⟨ψ, hψ⟩
      have h1 := DFunLike.congr_fun hψ (0, 0, 1)
      dsimp [mulTwoMap, phiMap] at h1
      omega
    have hobs_ne : (QuotientAddGroup.mk' mulTwoMap.range).comp phiMap ≠ 0 := by
      intro hzero
      have h1 := DFunLike.congr_fun hzero (0, 0, 1)
      have hmem : phiMap (0, 0, 1) ∈ mulTwoMap.range :=
        (QuotientAddGroup.eq_zero_iff _).mp (by simpa using h1)
      rcases hmem with ⟨p, hp⟩
      dsimp [mulTwoMap, phiMap] at hp
      omega
    let ψk : invSub →+ ℤ :=
      { toFun := fun m => m.1.2.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨unipotentAct, phiMap, mulTwoMap, ?_, hf_inj, hfin, hcard, hinv, ?_, hno_lift, hobs_ne⟩
    · intro σ m
      change 2 * m.2.1 + m.2.2 = 2 * m.2.1 + m.2.2
      rfl
    · refine ⟨ψk, ?_, ?_, ?_⟩
      · intro p
        refine ⟨⟨(0, p, 0), (hinv (0, p, 0)).mpr rfl⟩, rfl⟩
      · ext ⟨m, hm⟩
        have hz : m.2.2 = 0 := (hinv m).mp hm
        simp [mulTwoMap, phiMap, ψk, hz]
      · intro ψk' hψk'
        ext m
        apply hf_inj
        have h1 := DFunLike.congr_fun hψk' m
        have hz : m.1.2.2 = 0 := (hinv m.1).mp m.2
        simpa [mulTwoMap, phiMap, ψk, hz] using h1
