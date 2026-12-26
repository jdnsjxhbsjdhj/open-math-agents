import Mathlib

namespace OMA.S_mo_463671

/-!
Homological splitting of de Rham cohomology for singular analytic spaces
(Bloom & Herrera, Theorem 3.11):

Theorem 3.11 gives a canonical splitting
  H^p_{DR, φ}(X, ℂ) ≅ H^p_φ(X, ℂ) ⊕ A^p_φ(ℂ)
induced by an integration morphism r : H^p_{DR, φ}(X, ℂ) → H^p_φ(X, ℂ) that retracts
the canonical comparison map j : H^p_φ(X, ℂ) → H^p_{DR, φ}(X, ℂ) (i.e. r ∘ j = id).

We formalize:
1. Canonical splitting lemma: any linear retraction r : H_DR →ₗ[k] H with r ∘ j = id
   induces a canonical k-linear isomorphism H_DR ≃ₗ[k] H × (LinearMap.ker r), with
   inverse (h, a) ↦ j h + a.
2. Vanishing classical cohomology consequence: when H = 0 (Subsingleton H), the
   obstruction summand A = ker r equals all of H_DR.
3. Torsion-form decomposition test: in a cochain model where H_DR = Z / B
   (closed p-forms modulo exact p-forms B ⊆ Z) and T ⊆ Z is the submodule of closed
   torsion p-forms:
   - The image of B + T in Z / B is precisely the submodule of classes representable
     as α = dβ + γ with γ ∈ T.
   - Hence every closed p-form decomposes as α = dβ + γ (β exact part, γ torsion)
     if and only if Z = B + T (equivalently, the induced map T → Z / B is surjective).
4. Exactness criterion for the non-torsion obstruction: if there exists a non-exact,
   non-torsion closed form (i.e. Z ≠ B + T), then the splitting H_DR ≅ 0 ⊕ A does NOT
   force every closed form to be exact plus torsion.
-/

/-- Canonical direct-sum splitting induced by a linear retraction r ∘ j = id. -/
def splittingEquiv {k H H_DR : Type*} [CommRing k]
    [AddCommGroup H] [Module k H]
    [AddCommGroup H_DR] [Module k H_DR]
    (j : H →ₗ[k] H_DR) (r : H_DR →ₗ[k] H)
    (hret : r.comp j = LinearMap.id) :
    H_DR ≃ₗ[k] H × LinearMap.ker r where
  toFun x := (r x, ⟨x - j (r x), by
    have h := LinearMap.congr_fun hret (r x)
    dsimp at h
    rw [LinearMap.mem_ker, map_sub, h, sub_self]⟩)
  invFun p := j p.1 + p.2.1
  left_inv x := by
    dsimp
    abel
  right_inv p := by
    rcases p with ⟨h, ⟨a, ha⟩⟩
    have hrh : r (j h) = h := LinearMap.congr_fun hret h
    have hra : r a = 0 := LinearMap.mem_ker.mp ha
    ext
    · dsimp; rw [map_add, hrh, hra, add_zero]
    · dsimp; rw [map_add, hrh, hra, add_zero]; abel
  map_add' x y := by
    ext
    · dsimp; rw [map_add]
    · dsimp; rw [map_add, map_add]; abel
  map_smul' c x := by
    ext
    · dsimp; rw [map_smul]
    · dsimp; rw [map_smul, map_smul]; rw [smul_sub]

/-- Core splitting and torsion-form decomposition theorem for singular de Rham cohomology. -/
theorem main :
    -- (1) Bloom-Herrera splitting isomorphism: r ∘ j = id yields H_DR ≃ₗ[k] H × ker r,
    -- mapping j(h) to (h, 0) and a ∈ ker r to (0, a).
    (∀ {k H H_DR : Type*} [CommRing k]
      [AddCommGroup H] [Module k H] [AddCommGroup H_DR] [Module k H_DR]
      (j : H →ₗ[k] H_DR) (r : H_DR →ₗ[k] H) (hret : r.comp j = LinearMap.id),
      (∀ h : H, splittingEquiv j r hret (j h) = (h, 0)) ∧
      (∀ a : LinearMap.ker r, splittingEquiv j r hret a.1 = (0, a)) ∧
      (∀ x : H_DR, ∃ h : H, ∃ a : LinearMap.ker r, x = j h + a.1)) ∧
    -- (2) When classical cohomology H vanishes, ker r = ⊤ (every class lies in A).
    (∀ {k H H_DR : Type*} [CommRing k]
      [AddCommGroup H] [Module k H] [AddCommGroup H_DR] [Module k H_DR]
      (r : H_DR →ₗ[k] H),
      Subsingleton H → LinearMap.ker r = ⊤) ∧
    -- (3) Cochain-level exact-plus-torsion criterion:
    -- given closed forms Z, exact forms B ≤ Z, and torsion forms T ≤ Z,
    -- every closed form decomposes as α = β + γ (β ∈ B, γ ∈ T) iff Z = B ⊔ T.
    (∀ {k Ω : Type*} [CommRing k] [AddCommGroup Ω] [Module k Ω]
      (Z B T : Submodule k Ω),
      B ≤ Z → T ≤ Z →
      ((∀ α ∈ Z, ∃ β ∈ B, ∃ γ ∈ T, α = β + γ) ↔ B ⊔ T = Z)) ∧
    -- (4) Concrete counterexample to the naive converse:
    -- in ℂ^1 with Z = ⊤, B = ⊥, T = ⊥ (representing a non-torsion closed form generating A),
    -- H_DR ≅ 0 ⊕ ℂ yet not every closed form is exact plus torsion.
    (∃ (Z B T : Submodule ℂ ℂ),
      B ≤ Z ∧ T ≤ Z ∧ ¬ (∀ α ∈ Z, ∃ β ∈ B, ∃ γ ∈ T, α = β + γ)) := by
  sorry

end OMA.S_mo_463671
