import OMAStatements.S_mo_43781

theorem OMA.solution : type_of% @OMA.S_mo_43781.main := by
  intro G H _ _ _ _ _ Γ K hK cover f h cf ch agree escape
  let D : G → H := fun g => f g * (h g)⁻¹
  have hc : IsCompact (D '' K) := hK.image (cf.mul ch.inv)
  have mem : ∀ g, D g ∈ D '' K := by
    intro g
    obtain ⟨k,hk,γ,hγ,rfl⟩ := cover g
    refine ⟨k,hk,?_⟩
    dsimp [D]
    rw [map_mul, map_mul, agree γ hγ, mul_inv_rev]
    group
  apply MonoidHom.ext
  intro g
  by_contra ne
  have hd : D g ≠ 1 := fun e => ne (mul_inv_eq_one.mp e)
  obtain ⟨γ,hγ,out⟩ := escape (D g) hd _ hc
  apply out
  have e : f γ * D g * (f γ)⁻¹ = D (γ*g) := by
    dsimp [D]
    rw [map_mul, map_mul, agree γ hγ, mul_inv_rev]
    group
  rw [e]
  exact mem _
