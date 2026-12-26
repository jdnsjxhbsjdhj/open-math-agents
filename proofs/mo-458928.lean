import OMAStatements.S_mo_458928

open OMA.S_mo_458928

theorem OMA.solution : type_of% @OMA.S_mo_458928.main := by
  constructor
  · intro K V G H _ _ _ _ _ I normal ρ
    have act (a b : G × H) (v : V) : ρ (a * b) v = ρ a (ρ b v) := by
      rw [map_mul]
      rfl
    constructor
    · intro g h v hv i hi
      change ∀ j : G, j ∈ I → ρ (j, 1) v = v at hv
      change ρ (i, 1) (ρ (g, h) v) = ρ (g, h) v
      have hj : g⁻¹ * i * g ∈ I := by
        simpa using normal.conj_mem i hi g⁻¹
      have hp : ((i, 1) : G × H) * (g, h) = (g, h) * (g⁻¹ * i * g, 1) := by
        ext <;> simp [mul_assoc]
      rw [← act, hp, act, hv _ hj]
    · intro g₁ g₂ h v he hv
      change ∀ j : G, j ∈ I → ρ (j, 1) v = v at hv
      have hj : g₂⁻¹ * g₁ ∈ I := QuotientGroup.eq.mp he.symm
      have hp : (g₂, h) * (g₂⁻¹ * g₁, 1) = (g₁, h) := by
        ext <;> simp
      rw [← hp, act, hv _ hj]
  · intro K U V W G _ _ _ _ _ _ _ _ I ρU ρV ρW f g hf hex hfg _
    refine ⟨fun _ _ h ↦ hf h, ?_⟩
    intro v hv
    constructor
    · intro hz
      have hm : v ∈ LinearMap.range f := by
        rw [hex]
        exact LinearMap.mem_ker.mpr hz
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hm
      refine ⟨u, ?_, hu⟩
      intro i hi
      apply hf
      rw [hfg i hi, hu, hv i hi]
    · rintro ⟨u, _, rfl⟩
      have hm : f u ∈ LinearMap.range f := LinearMap.mem_range.mpr ⟨u, rfl⟩
      rw [hex] at hm
      exact LinearMap.mem_ker.mp hm
