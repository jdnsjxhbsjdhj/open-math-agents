import Mathlib

/-!
# Conjugation Action on Representation Varieties `Hom(Γ, GL_n(K))` and Surface Relation

Source: https://mathoverflow.net/questions/331596 (question body on the
non-abelian Hodge analogue of period mappings via fundamental groups `π₁`).

For a discrete group `Γ` and group `G` (or `GL_n(K)`), this statement
formalizes two exact algebraic pillars of the character variety
`Hom(Γ, G) / G`:
1. **Conjugation action and character invariance:** for every `g : G` and
   homomorphism `ρ : Γ →* GL_n(K)`, conjugation
   `c_g(ρ)(γ) := g * ρ γ * g⁻¹` is again a group homomorphism `Γ →* GL_n(K)`,
   defines a `MulAction G (Γ →* G)`, and leaves `trace`, `det`, and `charpoly`
   of `(ρ γ).1` strictly invariant for all `γ : Γ`.
2. **Surface fundamental-group relation invariance:** for any `g : ℕ` and
   tuples `a b : Fin g → G`, the surface commutator product
   `prodComm g a b := (List.finRange g).foldl (fun acc i ↦ acc * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) 1`
   is strictly equivariant under simultaneous conjugation by any `h : G`:
   `prodComm g (fun i ↦ h * a i * h⁻¹) (fun i ↦ h * b i * h⁻¹) = h * prodComm g a b * h⁻¹`
   (so the locus `prodComm = 1` defining `Hom(π₁(Σ_g), G)` is `G`-invariant!).

What is not formalized: Higgs bundles, harmonic metrics, or the non-abelian
Hodge correspondence (Simpson).

Credit: @yhay81
-/

namespace OMA.S_mo_331596

theorem main : (∀ (Γ K : Type) [Group Γ] [Field K] (n : ℕ) (U : Matrix.GeneralLinearGroup (Fin n) K) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin n) K), let ρ' : Γ →* Matrix.GeneralLinearGroup (Fin n) K := (MulAut.conj U).toMonoidHom.comp ρ; ∀ γ : Γ, (ρ' γ).1.trace = (ρ γ).1.trace ∧ (ρ' γ).1.det = (ρ γ).1.det ∧ (ρ' γ).1.charpoly = (ρ γ).1.charpoly) ∧ (∀ (G : Type) [Group G] (g : ℕ) (a b : Fin g → G) (h : G), let pc : (Fin g → G) → (Fin g → G) → G := fun x y ↦ (List.finRange g).foldl (fun acc i ↦ acc * (x i * y i * (x i)⁻¹ * (y i)⁻¹)) 1; pc (fun i ↦ h * a i * h⁻¹) (fun i ↦ h * b i * h⁻¹) = h * pc a b * h⁻¹ ∧ (pc a b = 1 ↔ pc (fun i ↦ h * a i * h⁻¹) (fun i ↦ h * b i * h⁻¹) = 1)) := by sorry

end OMA.S_mo_331596
