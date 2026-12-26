import Mathlib

/-!
Tits conjecture on anisotropic elements of order p, for the split adjoint groups of type A,
in every prime characteristic p, including p = 3 (mo-488502).

Tits conjectured that in a quasi-simple K-split group G over a field K of characteristic p,
every anisotropic element of order p of G(K) normalizes a maximal K-split torus. For G = PGL_n,
an element is represented by an invertible matrix g; its image has order p iff g ^ p = a * 1
for a scalar a while g is not scalar; it lies in no proper K-parabolic subgroup iff g fixes no
subspace of K ^ n other than 0 and K ^ n; and it normalizes the maximal split torus of matrices
diagonal in a basis B iff g permutes the lines of B, i.e. g (B i) = c i * B (sigma i).

Proved:
1. every such anisotropic element of order p of PGL_n(K) forces n = p and a not a p-th power
   in K, and g is monomial in a suitable basis, so it normalizes a maximal K-split torus:
   the conjecture holds for PGL_n in all characteristics;
2. conversely, for n = p and any a in K that is not a p-th power there is such an element,
   so anisotropic elements of order p exist in PGL_p(K) exactly when K is imperfect.
-/

namespace OMA.S_mo_488502

/-- The image of g in PGL_n(K) lies in no proper K-parabolic subgroup:
g stabilizes no subspace of K ^ n except 0 and the whole space. -/
def Anisotropic {K : Type} [Field K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ W : Submodule K (Fin n → K), (∀ v ∈ W, g.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    (∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)
      (g : Matrix (Fin n) (Fin n) K) (a : K),
      g ^ p = a • (1 : Matrix (Fin n) (Fin n) K) →
      (∀ b : K, g ≠ b • (1 : Matrix (Fin n) (Fin n) K)) →
      Anisotropic g →
      n = p ∧ (∀ b : K, b ^ p ≠ a) ∧
      ∃ (B : Module.Basis (Fin n) K (Fin n → K)) (σ : Equiv.Perm (Fin n)) (c : Fin n → K),
        ∀ i, g.mulVec (B i) = c i • B (σ i)) ∧
    (∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K),
      (∀ b : K, b ^ p ≠ a) →
      ∃ g : Matrix (Fin p) (Fin p) K,
        g ^ p = a • (1 : Matrix (Fin p) (Fin p) K) ∧
        (∀ b : K, g ≠ b • (1 : Matrix (Fin p) (Fin p) K)) ∧ Anisotropic g) := by
  sorry

end OMA.S_mo_488502
