import OMAStatements.S_mo_432678

open OMA.S_mo_432678

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_432678.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P₁ H₁ B₁ P₂ H₂ B₂ _ _ _ _ _ _ i₁ p₁ i₂ p₂ fP fH fB
      hi₁ hex₁ hp₁ hi₂ hex₂ hp₂ hcomm1 hcomm2
    have hinj : Function.Injective fH → Function.Injective fP := by
      intro hfH x₁ x₂ hx
      apply hi₁
      apply hfH
      rw [hcomm1 x₁, hcomm1 x₂, hx]
    refine ⟨hinj, ?_⟩
    intro hfH
    constructor
    · intro hfP
      rw [injective_iff_map_eq_zero]
      intro b hb
      obtain ⟨h, rfl⟩ := hp₁ b
      have hp₂h : p₂ (fH h) = 0 := by rw [← hcomm2 h, hb]
      obtain ⟨x₂, hx₂⟩ := (hex₂ (fH h)).1 hp₂h
      obtain ⟨x₁, rfl⟩ := hfP.2 x₂
      have heq : fH h = fH (i₁ x₁) := by rw [hcomm1 x₁, hx₂]
      have hh : h = i₁ x₁ := hfH.1 heq
      rw [hh]
      exact (hex₁ (i₁ x₁)).2 ⟨x₁, rfl⟩
    · intro hfB
      refine ⟨hinj hfH.1, ?_⟩
      intro x₂
      obtain ⟨h, hh⟩ := hfH.2 (i₂ x₂)
      have hbp : fB (p₁ h) = 0 := by
        rw [hcomm2 h, hh]
        exact (hex₂ (i₂ x₂)).2 ⟨x₂, rfl⟩
      have hp1h : p₁ h = 0 := hfB (by simpa using hbp)
      obtain ⟨x₁, hx₁⟩ := (hex₁ h).1 hp1h
      refine ⟨x₁, ?_⟩
      apply hi₂
      rw [← hcomm1 x₁, hx₁, hh]
  · intro B₁ B₂ _ _ γ
    constructor
    · intro h ℓ hℓ n hn x hxn hγx
      have hfin : IsOfFinAddOrder x := by
        rw [isOfFinAddOrder_iff_nsmul_eq_zero]
        exact ⟨ℓ ^ n, pow_pos hℓ.pos n, hxn⟩
      exact h x hfin hγx
    · intro h x hfin hγx
      rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
      obtain ⟨m, hm, hmx⟩ := hfin
      -- Strong induction on m: decompose m = ℓ^n * m' or prime factor
      induction m using Nat.strong_induction_on generalizing x with
      | h m ih =>
        by_cases hm1 : m = 1
        · simpa [hm1] using hmx
        · obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hm1
          let n := padicValNat ℓ m
          have hn : 1 ≤ n := by
            haveI : Fact ℓ.Prime := ⟨hℓ⟩
            exact one_le_padicValNat_of_dvd hm.ne' hdvd
          let k := m / ℓ ^ n
          have hpow_dvd : ℓ ^ n ∣ m := pow_padicValNat_dvd
          have hmul : ℓ ^ n * k = m := Nat.mul_div_cancel' hpow_dvd
          have hk_pos : 0 < k := by
            by_contra hk0
            have : k = 0 := Nat.eq_zero_of_not_pos hk0
            rw [this, mul_zero] at hmul
            exact hm.ne' hmul.symm
          have hk_lt : k < m := by
            have h1 : 1 < ℓ := hℓ.one_lt
            have h2 : ℓ ≤ ℓ ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) ℓ
            have hpow_gt : 1 < ℓ ^ n := lt_of_lt_of_le h1 h2
            nlinarith
          -- Since (ℓ^n) • (k • x) = 0 and γ (k • x) = 0, get k • x = 0!
          have hkx_pow : (ℓ ^ n) • (k • x) = 0 := by
            rw [smul_smul, hmul, hmx]
          have hγkx : γ (k • x) = 0 := by
            rw [map_nsmul, hγx, smul_zero]
          have hkx : k • x = 0 := h ℓ hℓ n hn (k • x) hkx_pow hγkx
          exact ih k hk_lt x hγx hk_pos hkx
  · intro R S M _ _ _ _ _ _
    let f : M →ₗ[R] S ⊗[R] M :=
      { toFun := fun m => (1 : S) ⊗ₜ[R] m
        map_add' := fun m₁ m₂ => TensorProduct.tmul_add (1 : S) m₁ m₂
        map_smul' := fun r m => by
          simp only [RingHom.id_apply, TensorProduct.tmul_smul] }
    let r : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
      TensorProduct.lift
        { toFun := fun s =>
            TensorProduct.lift
              { toFun := fun t =>
                  { toFun := fun m => (s * t) ⊗ₜ[R] m
                    map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
                    map_smul' := fun c m => by simp [TensorProduct.tmul_smul] }
                map_add' := fun t₁ t₂ => by
                  ext m; simp [mul_add, TensorProduct.add_tmul]
                map_smul' := fun c t => by
                  ext m; simp [TensorProduct.smul_tmul'] }
          map_add' := fun s₁ s₂ => by
            ext t m; simp [add_mul, TensorProduct.add_tmul]
          map_smul' := fun c s => by
            ext t m; simp [TensorProduct.smul_tmul'] }
    have hcomp : r.comp (f.lTensor S) = LinearMap.id := by
      ext s m
      simp [r, f, mul_one]
    have hl_inj : Function.Injective (f.lTensor S) :=
      Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)
    exact (Module.FaithfullyFlat.lTensor_injective_iff_injective R S f).mp hl_inj
