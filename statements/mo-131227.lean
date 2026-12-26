import Mathlib

/- Which finite groups are automorphism groups of polarized K3 surfaces, and does the answer change if
   "polarized" is removed?

   Three statements of the lattice theory behind the answer.
   1. (Removing "polarized" changes nothing for a finite group.) If a finite group G acts additively on a group N
      (the Neron-Severi group) preserving a nonempty set A closed under addition (the ample cone), then some element
      of A is fixed by all of G: the sum of the orbit of any ample class. So every finite group of automorphisms
      of a projective K3 surface preserves a polarization.
   2. (Polarized automorphisms act through a finite group.) For an integral lattice Z^n with a symmetric form B of
      hyperbolic type at h (h.h > 0 and B negative definite on the orthogonal complement of h, the Hodge index
      theorem), only finitely many integer isometries fix h.
   3. (Shape of the finite groups.) Let G be a finite group acting on a rank 22 lattice (H^2 of a K3 surface) and
      chi : G -> C^* a character such that chi(g) is an eigenvalue of g (the action on H^{2,0}). Then ker chi (the
      symplectic part) is normal, G / ker chi is cyclic, and its order m satisfies totient(m) <= 22.

   Scope: the geometric inputs are hypotheses. The classification of the symplectic part (Mukai: subgroups of M23
   with at least five orbits) and the determination of which extensions occur are not proved here. -/
namespace OMA.S_mo_131227

open Matrix

theorem main :
    (∀ (N : Type) [AddCommGroup N] (G : Type) [Group G] [Finite G] [DistribMulAction G N] (A : Set N),
        (∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) → (∀ (g : G), ∀ x ∈ A, g • x ∈ A) → A.Nonempty →
        ∃ h ∈ A, ∀ g : G, g • h = h) ∧
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (h : Fin n → ℤ), B.IsSymm →
        0 < h ⬝ᵥ B *ᵥ h →
        (∀ x : Fin n → ℤ, x ⬝ᵥ B *ᵥ h = 0 → x ≠ 0 → x ⬝ᵥ B *ᵥ x < 0) →
        {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ * B * M = B ∧ M *ᵥ h = h}.Finite) ∧
    (∀ (G : Type) [Group G] [Finite G] (ρ : G →* Matrix (Fin 22) (Fin 22) ℤ) (χ : G →* ℂˣ),
        (∀ g, (((ρ g).charpoly).map (Int.castRingHom ℂ)).IsRoot (χ g : ℂ)) →
        χ.ker.Normal ∧ IsCyclic (G ⧸ χ.ker) ∧ Nat.totient (Nat.card (G ⧸ χ.ker)) ≤ 22) := by
  sorry

end OMA.S_mo_131227
