import OMAStatements.S_mo_231969

open OMA.S_mo_231969 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231969.main := by
  constructor
  · intro K V G _ _ _ _ _ _ B d halt hnd hiso Z hZ
    refine ⟨fun g => (hZ _).2 fun h => hiso h g, ?_⟩
    have hrefl : B.IsRefl := halt.isRefl
    set N := (LinearMap.range d).comap Z.subtype with hN
    have hleft : ∀ u : Z, u ∈ N → ∀ v : Z, B u v = 0 := by
      intro u hu v
      obtain ⟨g, hg⟩ := hu
      have hg' : d g = (u : V) := hg
      rw [← hg']
      exact (hZ _).1 v.2 g
    have hright : ∀ v : Z, v ∈ N → ∀ u : Z, B u v = 0 :=
      fun v hv u => hrefl _ _ (hleft v hv u)
    let B₀ : Z →ₗ[K] Z →ₗ[K] K := B.compl₁₂ Z.subtype Z.subtype
    have h1 : ∀ u : Z, N ≤ LinearMap.ker (B₀ u) := fun u v hv => hright v hv u
    let B₁ : Z →ₗ[K] (Z ⧸ N) →ₗ[K] K :=
      { toFun := fun u => N.liftQ (B₀ u) (h1 u)
        map_add' := fun u v => by
          apply Submodule.linearMap_qext
          apply LinearMap.ext
          intro w
          simp
        map_smul' := fun c u => by
          apply Submodule.linearMap_qext
          apply LinearMap.ext
          intro w
          simp }
    have h2 : N ≤ LinearMap.ker B₁ := by
      intro u hu
      rw [LinearMap.mem_ker]
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro w
      exact hleft u hu w
    let ω : LinearMap.BilinForm K (Z ⧸ N) := N.liftQ B₁ h2
    have hω : ∀ u v : Z, ω (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v :=
      fun u v => rfl
    have hZo : Z = B.orthogonal (LinearMap.range d) := by
      ext v
      rw [hZ, LinearMap.BilinForm.mem_orthogonal_iff]
      constructor
      · rintro h _ ⟨g, rfl⟩
        exact h g
      · intro h g
        exact h _ ⟨g, rfl⟩
    have key : ∀ u : Z, (∀ v : Z, B u v = 0) → u ∈ N := by
      intro u hu
      have h3 : (u : V) ∈ B.orthogonal Z := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro v hv
        exact hrefl _ _ (hu ⟨v, hv⟩)
      have h4 : B.orthogonal Z = LinearMap.range d := by
        conv_lhs => rw [hZo]
        exact LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl _
      rw [h4] at h3
      exact h3
    have halt' : ω.IsAlt := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ u => rw [hω]; exact halt _
    refine ⟨ω, hω, halt', ?_⟩
    have sep : ∀ x, (∀ y, ω x y = 0) → x = 0 := by
      intro x hx
      induction x using Submodule.Quotient.induction_on with
      | _ u =>
        rw [Submodule.Quotient.mk_eq_zero]
        apply key
        intro v
        rw [← hω]
        exact hx _
    exact ⟨sep, fun y hy => sep y fun x => halt'.isRefl _ _ (hy x)⟩
  · intro K _ m r s hskew hdiag hdet
    constructor
    · intro α
      unfold tracePairing
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
        (fun p _ => p.swap_swap)
      · rintro ⟨i, j⟩ _
        simp only [Prod.swap_prod_mk]
        rw [hskew i j, trace_mul_comm (α j)]
        ring
      · rintro ⟨i, j⟩ _ hne heq
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        apply hne
        dsimp only
        rw [heq.1, hdiag, zero_mul]
    · intro α h
      have main : ∀ a b : Fin r, (fun i => α i b a) = 0 := by
        intro a b
        apply eq_zero_of_vecMul_eq_zero hdet
        funext j0
        have h0 := h (Pi.single j0 (Matrix.single a b 1))
        unfold tracePairing at h0
        have e : ∀ i, (∑ j, s i j * (α i * (Pi.single j0 (Matrix.single a b (1:K)) :
            Fin m → Matrix (Fin r) (Fin r) K) j).trace) = α i b a * s i j0 := by
          intro i
          rw [Finset.sum_eq_single j0]
          · rw [Pi.single_eq_same, trace_mul_single]
            simp [mul_comm]
          · intro j _ hj
            rw [Pi.single_eq_of_ne hj]
            simp
          · simp
        rw [Finset.sum_congr rfl (fun i _ => e i)] at h0
        simpa [vecMul, dotProduct] using h0
      funext i
      ext b a
      exact congrFun (main a b) i
