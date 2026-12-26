import Mathlib

/-!
# Schur's Lemma, `Hom_H(V, W)` Subspace, and Weights of `Sym^k`

Source: https://mathoverflow.net/questions/56620 (question body on Deligne's
letter to Piatetski-Shapiro and `H^0 = ⊕_χ Hom_{H(ℝ) × H(ℚ_p)}(Sym^k(V) ⊗ ..., L_0)`).

This statement formalizes three exact representation-theoretic pillars:
1. **`H`-equivariant `Hom` subspace and direct-sum splitting:** for any field
   `K`, group `H`, and `K`-linear `H`-representations `(V, ρV)`, `(W, ρW)`, the
   set `Hom_H(V, W) = {f : V →ₗ[K] W | ∀ h v, f (ρV h v) = ρW h (f v)}` is a
   `K`-submodule of `V →ₗ[K] W`; and for any family `(W₁, ρ₁)`, `(W₂, ρ₂)`,
   `Hom_H(V, W₁ × W₂)` is `K`-linearly equivalent to `Hom_H(V, W₁) × Hom_H(V, W₂)`.
2. **Schur's lemma:** if `V` is irreducible (nonzero, and every `H`-invariant
   subspace is `⊥` or `⊤`), then every nonzero `f ∈ Hom_H(V, W)` is injective;
   if `W` is also irreducible, every nonzero `f ∈ Hom_H(V, W)` is bijective.
3. **Weights of `Sym^k(K^2)`:** the `k + 1` weights `w_j = k - 2 * j`
   (`j : Fin (k + 1)`) of `diag(t, t⁻¹)` on `Sym^k(K^2)` sum to `0`.

What is not formalized: automorphic forms on quaternion algebras,
supercuspidal representations, or the proof on the last page of Deligne's letter.

Credit: @yhay81
-/

namespace OMA.S_mo_56620

theorem main : (∀ (K H V W₁ W₂ : Type) [Field K] [Group H] [AddCommGroup V] [Module K V] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂] (ρV : H →* (V →ₗ[K] V)) (ρ₁ : H →* (W₁ →ₗ[K] W₁)) (ρ₂ : H →* (W₂ →ₗ[K] W₂)), let eqv {W : Type} [AddCommGroup W] [Module K W] (ρW : H →* (W →ₗ[K] W)) : Submodule K (V →ₗ[K] W) := { carrier := {f | ∀ h v, f (ρV h v) = ρW h (f v)}, add_mem' := fun ha hb h v ↦ by simp [ha h v, hb h v], zero_mem' := fun _ _ ↦ by simp, smul_mem' := fun c _ ha h v ↦ by simp [ha h v] }; let ρ12 : H →* ((W₁ × W₂) →ₗ[K] (W₁ × W₂)) := { toFun := fun h ↦ LinearMap.prodMap (ρ₁ h) (ρ₂ h), map_one' := LinearMap.ext fun p ↦ Prod.ext (by simp [map_one]) (by simp [map_one]), map_mul' := fun g h ↦ LinearMap.ext fun p ↦ Prod.ext (by simp [map_mul]) (by simp [map_mul]) }; Nonempty (eqv ρ12 ≃ₗ[K] eqv ρ₁ × eqv ρ₂)) ∧ (∀ (K H V W : Type) [Field K] [Group H] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (ρV : H →* (V →ₗ[K] V)) (ρW : H →* (W →ₗ[K] W)) (f : V →ₗ[K] W), f ≠ 0 → (∀ h v, f (ρV h v) = ρW h (f v)) → ((∀ S : Submodule K V, (∀ h, ∀ v ∈ S, ρV h v ∈ S) → S = ⊥ ∨ S = ⊤) → Function.Injective f) ∧ ((∀ S : Submodule K V, (∀ h, ∀ v ∈ S, ρV h v ∈ S) → S = ⊥ ∨ S = ⊤) → (∀ T : Submodule K W, (∀ h, ∀ w ∈ T, ρW h w ∈ T) → T = ⊥ ∨ T = ⊤) → Function.Bijective f)) ∧ (∀ k : ℕ, (∑ j : Fin (k + 1), ((k : ℤ) - 2 * (j.val : ℤ))) = 0) := by sorry

end OMA.S_mo_56620
