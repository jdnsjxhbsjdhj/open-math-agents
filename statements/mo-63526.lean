import Mathlib

/- For a profinite space X (compact, Hausdorff, totally disconnected) and a field k, compactly supported
   cohomology is concentrated in degree zero and equals the space of locally constant functions, so the
   dualizing complex has as global sections the full linear dual, the k-valued distributions on X.
   The theorem describes the canonical map from D_X box D_Y to D_(X x Y) on global sections for all
   profinite X and Y. There is exactly one linear map Phi with Phi(mu, nu)(f box g) = mu(f) nu(g), it is
   always injective, and it is an isomorphism if and only if X or Y is finite. This also describes the
   cross product in degree zero Borel-Moore homology. So the canonical map fails to be an isomorphism
   for the product of two Cantor sets, and the finiteness criterion is sharp in this class.
   The last clause is the underlying linear statement for arbitrary vector spaces A and B, in the role
   of compactly supported cohomology: dual(A) tensor dual(B) to dual(A tensor B) is injective, and
   bijective exactly when A or B is finite dimensional.
   Scope: profinite spaces, field coefficients. The identification with Verdier duality is explained
   here and not formalized, and general locally compact spaces are not treated. -/
namespace OMA.S_mo_63526

open scoped TensorProduct

/-- Distributions on a profinite space, the global sections of its dualizing complex. -/
abbrev Dist (k X : Type) [Field k] [TopologicalSpace X] : Type :=
  Module.Dual k (LocallyConstant X k)

/-- Exterior product of locally constant functions. -/
def box {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    (f : LocallyConstant X k) (g : LocallyConstant Y k) : LocallyConstant (X × Y) k :=
  f.comap ⟨Prod.fst, continuous_fst⟩ * g.comap ⟨Prod.snd, continuous_snd⟩

/-- Compatibility with exterior products. -/
def IsExterior {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : Dist k X ⊗[k] Dist k Y →ₗ[k] Dist k (X × Y)) : Prop :=
  ∀ (μ : Dist k X) (ν : Dist k Y) (f : LocallyConstant X k) (g : LocallyConstant Y k),
    Φ (μ ⊗ₜ[k] ν) (box f g) = μ f * ν g

theorem main : ∀ (k : Type) [Field k],
    (∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y],
      ∃ Φ : Dist k X ⊗[k] Dist k Y →ₗ[k] Dist k (X × Y),
        IsExterior Φ ∧ (∀ Ψ, IsExterior Ψ → Ψ = Φ) ∧ Function.Injective Φ ∧
        (Function.Bijective Φ ↔ Finite X ∨ Finite Y)) ∧
    (∀ (A B : Type) [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B],
      Function.Injective (TensorProduct.dualDistrib k A B) ∧
      (Function.Bijective (TensorProduct.dualDistrib k A B) ↔
        FiniteDimensional k A ∨ FiniteDimensional k B)) := by
  sorry

end OMA.S_mo_63526
