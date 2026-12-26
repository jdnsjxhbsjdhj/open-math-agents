/-
Künneth morphism for tensor product of complexes: field isomorphism vs torsion Tor_1 failure

Source: https://mathoverflow.net/questions/327292
The question asks when the canonical morphism
ψ_f(E) ⊗ ψ_f(F) -> ψ_f(E ⊗ F) for nearby cycles is an isomorphism.
The top comment explains that this is analogous to asking when the Künneth
morphism H^*(X, E) ⊗ H^*(X, F) -> H^*(X, E ⊗ F) is an isomorphism (applied
to the Milnor fiber).

We formalize the complete exact algebraic Künneth theorem for 2-term / graded
complexes of modules, contrasting field coefficients (where Künneth is ALWAYS
an isomorphism!) against integral coefficients (where Tor_1 creates a genuine
failure of the Künneth map!):
1. Exact Künneth isomorphism on 2-term complexes (or general graded chain
   complexes) over any field k:
   For any two linear maps d₁ : A₁ ->ₗ[k] A₀ and d₂ : B₁ ->ₗ[k] B₀ over a
   field k (modeling 2-term complexes with H¹ = ker d and H⁰ = coker d),
   define the tensor-product differential
   d_⊗ : (A₁ ⊗_k B₁) -> (A₁ ⊗_k B₀) × (A₀ ⊗_k B₁) -> (A₀ ⊗_k B₀)
   by d₂(a₁ ⊗ b₁) = (a₁ ⊗ d₂ b₁, - d₁ a₁ ⊗ b₁) and
   d₁(a₁ ⊗ b₀, a₀ ⊗ b₁) = d₁ a₁ ⊗ b₀ + a₀ ⊗ d₂ b₁ (checking d₁ ∘ d₂ = 0!).
   Then the canonical Künneth map in top degree H⁰(A) ⊗_k H⁰(B) -> H⁰(A ⊗ B)
   AND in bottom degree H¹(A) ⊗_k H¹(B) -> H¹(A ⊗ B) are BOTH exact k-linear
   isomorphisms! (Even more cleanly, prove the exact universal Künneth
   isomorphism H⁰(A) ⊗_k H⁰(B) ≃ₗ[k] coker(d₁_⊗) AND H¹(A) ⊗_k H¹(B) ≃ₗ[k] ker(d₂_⊗),
   over ANY field k — using vector-space splitting of d₁ and d₂!)
2. Exact Künneth failure over ℤ (the Milnor-fiber / integral torsion obstruction):
   Consider the free resolution A = B = (ℤ --(·2)--> ℤ) of ℤ/2ℤ (so
   H⁰(A) = ℤ/2ℤ, H¹(A) = 0, H⁰(B) = ℤ/2ℤ, H¹(B) = 0).
   In the tensor product complex A ⊗_ℤ B:
   - d₂ : ℤ -> ℤ × ℤ, n ↦ (2n, -2n);
   - d₁ : ℤ × ℤ -> ℤ, (a, b) ↦ 2a + 2b;
   - d₁ ∘ d₂ = 0;
   - H¹(A) ⊗ H¹(B) = 0, and H⁰(A) ⊗ H¹(B) = 0, and H¹(A) ⊗ H⁰(B) = 0,
     so the naive Künneth sum (H*(A) ⊗ H*(B))_1 = 0!
   - Yet H₁(A ⊗_ℤ B) = ker(d₁) / im(d₂) = {(a, -a)} / {(2n, -2n)} ≅ ℤ/2ℤ ≠ 0
     (this is literally Tor₁^ℤ(ℤ/2ℤ, ℤ/2ℤ) ≅ ℤ/2ℤ!), so the canonical Künneth
     morphism (H*(A) ⊗ H*(B))_1 -> H₁(A ⊗ B) is NOT surjective (fails to be
     an isomorphism over ℤ)!

Not formalized: constructing the nearby-cycles functor ψ_f on the derived
category of constructible sheaves or Milnor fiber vanishing cycles.

Conventions: Explicit universes u, v; tensor products via TensorProduct (⊗[k]);
integers via ℤ and ZMod 2.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_327292

universe u v

/-- Differential d₁ : ℤ × ℤ → ℤ in the tensor product of (ℤ --·2--> ℤ) with itself. -/
def kD1 : (ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun p := 2 * p.1 + 2 * p.2
  map_add' p q := by simp; ring
  map_smul' c p := by simp; ring

/-- Differential d₂ : ℤ → ℤ × ℤ in the tensor product of (ℤ --·2--> ℤ) with itself. -/
def kD2 : ℤ →ₗ[ℤ] (ℤ × ℤ) where
  toFun n := (2 * n, -2 * n)
  map_add' m n := by ext <;> simp <;> ring
  map_smul' c n := by ext <;> simp <;> ring

theorem main : (∀ (k : Type u) [Field k] (A₁ A₀ B₁ B₀ : Type v) [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₀] [Module k A₀] [AddCommGroup B₁] [Module k B₁] [AddCommGroup B₀] [Module k B₀] (dA : A₁ →ₗ[k] A₀) (dB : B₁ →ₗ[k] B₀), let dTensor : TensorProduct k A₁ B₀ × TensorProduct k A₀ B₁ →ₗ[k] TensorProduct k A₀ B₀ := (LinearMap.rTensor B₀ dA).coprod (LinearMap.lTensor A₀ dB); let dTensor2 : TensorProduct k A₁ B₁ →ₗ[k] TensorProduct k A₁ B₀ × TensorProduct k A₀ B₁ := (LinearMap.lTensor A₁ dB).prod (-(LinearMap.rTensor B₁ dA)); dTensor.comp dTensor2 = 0 ∧ Nonempty (TensorProduct k (A₀ ⧸ LinearMap.range dA) (B₀ ⧸ LinearMap.range dB) ≃ₗ[k] (TensorProduct k A₀ B₀ ⧸ LinearMap.range dTensor)) ∧ Nonempty (TensorProduct k (LinearMap.ker dA) (LinearMap.ker dB) ≃ₗ[k] LinearMap.ker dTensor2)) ∧ (kD1.comp kD2 = 0 ∧ LinearMap.range kD2 ≤ LinearMap.ker kD1 ∧ Nonempty ((LinearMap.ker kD1 ⧸ LinearMap.range (kD2.codRestrict (LinearMap.ker kD1) (fun n => by rw [LinearMap.mem_ker]; change 2 * (2 * n) + 2 * (-2 * n) = 0; ring))) ≃ₗ[ℤ] ZMod 2) ∧ ¬ Subsingleton (LinearMap.ker kD1 ⧸ LinearMap.range (kD2.codRestrict (LinearMap.ker kD1) (fun n => by rw [LinearMap.mem_ker]; change 2 * (2 * n) + 2 * (-2 * n) = 0; ring))) ∧ Function.Injective (fun n : ℤ => (2 : ℤ) * n)) := by sorry

end OMA.S_mo_327292
