import OMAStatements.S_mo_250592

open OMA.S_mo_250592

namespace OMA.P250592

theorem no_retraction (G K M : Type) [Group G] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (ρ : G →* (M →ₗ[K] M)) (ψ : Additive G →+ K) (hψ : ψ ≠ 0)
    (r : M × M →ₗ[K] M) (hr : ∀ x, r (x, 0) = x)
    (heq : ∀ (g : G) (x y : M), r (ρ g x + ψ (Additive.ofMul g) • ρ g y, ρ g y) = ρ g (r (x, y))) :
    Subsingleton M := by
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hψ (AddMonoidHom.ext h)
  set g : G := Additive.toMul a with hgdef
  have hg : ψ (Additive.ofMul g) ≠ 0 := ha
  let φ : M →ₗ[K] M := r ∘ₗ LinearMap.inr K M M
  have hsplit : ∀ x y, r (x, y) = x + φ y := by
    intro x y
    have hxy : ((x, y) : M × M) = (x, 0) + (0, y) := by simp
    rw [hxy, map_add, hr]
    rfl
  have key : φ * ρ g + ψ (Additive.ofMul g) • ρ g = ρ g * φ := by
    apply LinearMap.ext
    intro y
    have h1 := heq g 0 y
    rw [hsplit, hsplit] at h1
    simp only [map_zero, zero_add] at h1
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply]
    rw [add_comm]
    exact h1
  have hinv : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have key2 : φ + ψ (Additive.ofMul g) • (1 : M →ₗ[K] M) = ρ g * φ * ρ g⁻¹ := by
    rw [← key, add_mul, mul_assoc, hinv, mul_one, smul_mul_assoc, hinv]
  have htr := congrArg (LinearMap.trace K M) key2
  rw [map_add, map_smul, LinearMap.trace_one, mul_assoc,
    LinearMap.trace_mul_comm K (ρ g) (φ * ρ g⁻¹), mul_assoc, hinv', mul_one] at htr
  have h0 : ψ (Additive.ofMul g) * (Module.finrank K M : K) = 0 := by
    rw [smul_eq_mul] at htr
    linear_combination htr
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hg
  · exact Module.finrank_zero_iff.mp (by exact_mod_cast h)

def twist (G K M : Type) [Group G] [Field K] [AddCommGroup M] [Module K M]
    (ρ : G →* (M →ₗ[K] M)) (ψ : Additive G →+ K) : G →* (M × M →ₗ[K] M × M) where
  toFun g := LinearMap.prod
    (ρ g ∘ₗ LinearMap.fst K M M + ψ (Additive.ofMul g) • (ρ g ∘ₗ LinearMap.snd K M M))
    (ρ g ∘ₗ LinearMap.snd K M M)
  map_one' := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · simp [Module.End.mul_apply, add_smul, map_add, map_smul] <;> abel
    · simp [Module.End.mul_apply]

theorem twist_apply (G K M : Type) [Group G] [Field K] [AddCommGroup M] [Module K M]
    (ρ : G →* (M →ₗ[K] M)) (ψ : Additive G →+ K) (g : G) (x y : M) :
    twist G K M ρ ψ g (x, y) = (ρ g x + ψ (Additive.ofMul g) • ρ g y, ρ g y) := rfl

end OMA.P250592

open OMA.P250592

theorem OMA.solution : type_of% @OMA.S_mo_250592.main := by
  refine ⟨no_retraction, ?_⟩
  intro G K M _ _ _ _ _ _ ρ ψ hψ hinj
  obtain ⟨h, hh, hfa⟩ := hinj M (M × M) ρ (twist G K M ρ ψ) (LinearMap.inl K M M)
    LinearMap.inl_injective (fun g a => by rw [twist_apply]; simp) LinearMap.id (fun g a => rfl)
  refine no_retraction G K M ρ ψ hψ h (fun x => hfa x) (fun g x y => ?_)
  rw [← twist_apply G K M ρ ψ g x y]
  exact hh g (x, y)
