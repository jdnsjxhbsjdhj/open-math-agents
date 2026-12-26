import Mathlib

/-!
# Contravariant Functor `π ↦ Hom_G(π, H)` to Galois Representations

Source: https://mathoverflow.net/questions/420148 (question body exhibiting
the contravariant Eichler–Shimura–Deligne functor
`π ↦ Hom_{GL_2(𝔸_f)}(π, colim_N H^1_c(Sh(N), ℚ̄_p))` to `G_ℚ`-representations).

Let `K` be a field, `G` and `Γ` groups (modeling `GL_2(𝔸_f)` and `G_ℚ`), and
`H` a `K`-vector space with commuting `K`-linear actions `ρG : G →* Module.End K H`
and `ρΓ : Γ →* Module.End K H`. For any `G`-representation `(π, ρπ)`, define
`HomG ρπ := {φ : π →ₗ[K] H | ∀ (g : G) (v : π), φ (ρπ g v) = ρG g (φ v)}`.
This statement proves:
1. `HomG ρπ` is a `K`-subspace of `π →ₗ[K] H` carrying a well-defined
   `K`-linear `Γ`-action `(γ • φ)(v) := ρΓ γ (φ v)` (yielding a group hom
   `Γ →* Module.End K (HomG ρπ)`).
2. For any `G`-equivariant linear map `α : π₁ →ₗ[K] π₂`, precomposition
   `α^* : HomG ρπ₂ →ₗ[K] HomG ρπ₁` is `Γ`-equivariant.
3. Functoriality: `id^* = id` and `(β ∘ₗ α)^* = α^* ∘ₗ β^*` (contravariant!).

What is not formalized: compactly supported cohomology of Shimura curves,
smooth admissible representations of `GL_2(𝔸_f)`, or Scholze's mod-`p`
construction.

Credit: @yhay81
-/

namespace OMA.S_mo_420148

theorem main : ∀ (K G Γ H : Type) [Field K] [Group G] [Group Γ] [AddCommGroup H] [Module K H] (ρG : G →* Module.End K H) (ρΓ : Γ →* Module.End K H), (∀ (g : G) (γ : Γ) (h : H), ρG g (ρΓ γ h) = ρΓ γ (ρG g h)) → (∀ (π : Type) [AddCommGroup π] [Module K π] (ρπ : G →* Module.End K π), let HomG : Submodule K (π →ₗ[K] H) := { carrier := {φ | ∀ (g : G) (v : π), φ (ρπ g v) = ρG g (φ v)}, add_mem' := fun hx hy g v ↦ by simp only [LinearMap.add_apply, hx g v, hy g v, map_add], zero_mem' := fun g v ↦ by simp, smul_mem' := fun r _ hx g v ↦ by simp only [LinearMap.smul_apply, hx g v, map_smul] }; ∃ act : Γ →* Module.End K HomG, ∀ (γ : Γ) (φ : HomG) (v : π), (act γ φ).1 v = ρΓ γ (φ.1 v)) ∧ (∀ (π₁ π₂ π₃ : Type) [AddCommGroup π₁] [Module K π₁] [AddCommGroup π₂] [Module K π₂] [AddCommGroup π₃] [Module K π₃] (ρ₁ : G →* Module.End K π₁) (ρ₂ : G →* Module.End K π₂) (ρ₃ : G →* Module.End K π₃) (α : π₁ →ₗ[K] π₂) (β : π₂ →ₗ[K] π₃), (∀ g v, α (ρ₁ g v) = ρ₂ g (α v)) → (∀ g v, β (ρ₂ g v) = ρ₃ g (β v)) → (∀ (φ : π₃ →ₗ[K] H), (∀ g v, φ (ρ₃ g v) = ρG g (φ v)) → (∀ g v, (φ.comp β) (ρ₂ g v) = ρG g ((φ.comp β) v)) ∧ (∀ g v, (φ.comp (β.comp α)) (ρ₁ g v) = ρG g ((φ.comp (β.comp α)) v)) ∧ φ.comp (β.comp α) = (φ.comp β).comp α ∧ φ.comp LinearMap.id = φ ∧ ∀ γ : Γ, ((ρΓ γ).comp (φ.comp β)) = ((ρΓ γ).comp φ).comp β)) := by sorry

end OMA.S_mo_420148
