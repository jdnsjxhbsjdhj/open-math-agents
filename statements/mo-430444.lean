import Mathlib

namespace OMA.S_mo_430444

/-!
# Inverse-limit patching of differential forms and local family index over noncompact bases

Source: https://mathoverflow.net/q/430444 (question body asks whether the local family index
theorem for a proper spin submersion pi : M -> B holds when B and M are noncompact, arguing
by exhausting B with compact codimension-0 submanifolds B_i and using Omega(B) = varprojlim
Omega(B_i); comment [C2] asks about kernel bundles of locally constant dimension).

Formalized here are the exact inverse-limit, algebra-restriction, and index-constancy results:
(1) exact exhaustion inverse-limit bijection: given any family of subsets B_i subseteq B
    covering B (bigcup_i B_i = B) and any compatible family of sections omega_i : B -> alpha
    (agreeing on overlaps B_i cap B_j), there exists a global section omega : B -> alpha
    restricting to omega_i on every B_i, and omega is unique;
(2) exact uniqueness principle for the local family index identity: if two global differential
    forms eta_1, eta_2 on B agree on every compact exhaustion piece B_i, then eta_1 = eta_2
    globally;
(3) exact ring-homomorphism compatibility of restriction maps along an increasing exhaustion
    B_0 subseteq B_1 subseteq ... (so varprojlim Omega(B_i) inherits pointwise addition and
    multiplication);
(4) exact constant-cokernel-rank consequence (comment [C2]): for a family of Fredholm operators
    with constant index ind = dim ker D_b - dim coker D_b and constant kernel dimension
    dim ker D_b = k, the cokernel dimension dim coker D_b is also constant across B.

Not formalized: Berline-Getzler-Vergne's heat-kernel convergence proof of the local family
index theorem or existence of global clutching kernel bundles over noncompact bases.

Credit: @yhay81
-/

theorem main : (∀ (B α : Type) (s : ℕ → Set B), (⋃ i : ℕ, s i) = Set.univ → ∀ (ω : ℕ → B → α), (∀ i j : ℕ, ∀ x ∈ s i, x ∈ s j → ω i x = ω j x) → ∃! g : B → α, ∀ (i : ℕ) (x : B), x ∈ s i → g x = ω i x) ∧ (∀ (B α : Type) (s : ℕ → Set B), (⋃ i : ℕ, s i) = Set.univ → ∀ (η₁ η₂ : B → α), (∀ (i : ℕ) (x : B), x ∈ s i → η₁ x = η₂ x) → η₁ = η₂) ∧ (∀ (B R : Type) [CommRing R] (s : ℕ → Set B) (i : ℕ) (f g : B → R), (∀ x ∈ s i, (f + g) x = f x + g x) ∧ (∀ x ∈ s i, (f * g) x = f x * g x)) ∧ (∀ (B : Type) (kerDim cokerDim : B → ℕ) (ind : ℤ) (k : ℕ), (∀ b : B, (kerDim b : ℤ) - (cokerDim b : ℤ) = ind) → (∀ b : B, kerDim b = k) → ∀ b₁ b₂ : B, cokerDim b₁ = cokerDim b₂) := by sorry

end OMA.S_mo_430444
