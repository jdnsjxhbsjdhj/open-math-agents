import OMAStatements.S_mo_470667

open OMA.S_mo_470667

theorem OMA.solution : type_of% @OMA.S_mo_470667.main := by
  intro G H A _ _ _ q ρ onto
  constructor
  · intro trivialOnKer
    have ontoCopy := onto
    choose s hs using ontoCopy
    have lift (g : G) : ρ (s (q g)) = ρ g := by
      have h := trivialOnKer (s (q g) * g⁻¹) (by rw [map_mul, hs, map_inv, mul_inv_cancel])
      rwa [map_mul, map_inv, mul_inv_eq_one] at h
    let τ : H →* A := {
      toFun := fun h => ρ (s h)
      map_one' := trivialOnKer _ (hs 1)
      map_mul' := by
        intro a b
        have h := lift (s a * s b)
        rwa [map_mul, hs, hs, map_mul] at h }
    refine ⟨τ, lift, ?_⟩
    intro f hf
    ext x
    obtain ⟨g, rfl⟩ := onto x
    exact (hf g).trans (lift g).symm
  · rintro ⟨τ, h, _⟩ g hg
    rw [← h, hg, map_one]
