/-
Equivariant stratification and spectral-sequence Euler characteristic invariance (BGS 3.4)

Source: https://mathoverflow.net/questions/92316
Recalling Beilinson–Ginzburg–Soergel (comment 3.4), for a filtered complex
algebraic variety X = X₀ ⊇ X₁ ⊇ ⋯ ⊇ X_r = ∅ and F ∈ D(X), the hypercohomology
H^•(F) is the abutment of a spectral sequence with E₁^{p,q} = H_{X_p \ X_{p+1}}^{p+q}(F);
the question asks about the T-equivariant analogue (comments note it follows
from the equivariant gluing/adjunction triangles).

We formalize the exact geometric and homological-algebra core:
1. Filtration-to-strata decomposition and equivariance:
   For ANY type X with a group G acting on X and ANY finite decreasing
   filtration X₀ = univ ⊇ X₁ ⊇ ⋯ ⊇ X_r = ∅ of subsets of X:
   - The locally closed strata S_p = X_p \ X_{p+1} (p : Fin r) are pairwise
     disjoint and cover X (⋃ p, S_p = Set.univ)!
   - If every X_p is G-invariant, then EVERY stratum S_p is G-invariant
     (so the stratification passes to the G-equivariant derived category)!
2. Gluing-triangle telescoping additivity:
   For ANY function χ : Fin (r + 1) → ℤ with χ (Fin.last r) = 0,
   χ 0 = ∑ p : Fin r, (χ p.castSucc - χ p.succ)
   (yielding χ(X, F) = ∑_p χ(X_p \ X_{p+1}, F) from the gluing triangles!).
3. Spectral-sequence page invariance of Euler characteristic (E_s ⇒ E_{s+1}):
   For ANY field k, ANY bounded graded family of finite-dimensional k-vector
   spaces V : ℕ → Type v (supported on i < N), ANY odd total degree shift s
   (e.g. s = 1 for d_r : E_r^{p,q} → E_r^{p+r, q-r+1}, total shift p+q ↦ p+q+1!),
   and differentials d i : V i →ₗ[k] V (i + s) with d² = 0:
   Let H i = ker(d i) ⧸ im(d_{i-s}) (with im = ⊥ for i < s).
   Then ∑_{i=0}^{N-1} (-1)^i finrank H^i = ∑_{i=0}^{N-1} (-1)^i finrank V^i!
   (Thus χ(E_1) = χ(E_2) = ⋯ = χ(E_∞) = χ(H^•(X, F)) on EVERY page!)

Not formalized: constructing the Bernstein–Lunts equivariant derived category
D_G^b(X) or the full derived gluing spectral sequence.

Conventions: Explicit universes u, v; cohomology via LinearMap.ker quotient
LinearMap.range.comap; group action via MulAction.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_92316

universe u v

/-- Stratum X_p \ X_{p+1} of a decreasing filtration of length r. -/
def stratum {X : Type u} {r : ℕ} (F : Fin (r + 1) → Set X) (p : Fin r) : Set X :=
  F p.castSucc \ F p.succ

/-- Transport linear equivalence along an equality of grading degrees. -/
def idxEquiv {k : Type u} [Field k] (V : ℕ → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {a b : ℕ} (h : a = b) :
    V a ≃ₗ[k] V b := by
  subst h
  exact LinearEquiv.refl k (V a)

/-- Incoming differential range in degree i for a degree-shift-s differential. -/
def incomingRange {k : Type u} [Field k] {V : ℕ → Type v}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {s : ℕ}
    (d : ∀ i, V i →ₗ[k] V (i + s)) (i : ℕ) : Submodule k (V i) :=
  if h : s ≤ i then
    (LinearMap.range (d (i - s))).map (idxEquiv V (Nat.sub_add_cancel h)).toLinearMap
  else ⊥

theorem main : (∀ (X : Type u) (r : ℕ) (F : Fin (r + 1) → Set X), F 0 = Set.univ → F (Fin.last r) = ∅ → (∀ p : Fin r, F p.succ ⊆ F p.castSucc) → (∀ p q : Fin r, p ≠ q → Disjoint (stratum F p) (stratum F q)) ∧ (⋃ p : Fin r, stratum F p) = Set.univ) ∧ (∀ (G : Type u) [Group G] (X : Type u) [MulAction G X] (r : ℕ) (F : Fin (r + 1) → Set X), (∀ p (g : G) (x : X), x ∈ F p → g • x ∈ F p) → ∀ (p : Fin r) (g : G) (x : X), x ∈ stratum F p → g • x ∈ stratum F p) ∧ (∀ (r : ℕ) (χ : Fin (r + 1) → ℤ), χ (Fin.last r) = 0 → χ 0 = ∑ p : Fin r, (χ p.castSucc - χ p.succ)) ∧ (∀ (k : Type u) [Field k] (N s : ℕ) (V : ℕ → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)] (d : ∀ i, V i →ₗ[k] V (i + s)), Odd s → (∀ i, N ≤ i → Subsingleton (V i)) → (∀ i, incomingRange d i ≤ LinearMap.ker (d i)) → ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (LinearMap.ker (d i) ⧸ (incomingRange d i).comap (LinearMap.ker (d i)).subtype) : ℤ) = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (V i) : ℤ)) := by sorry

end OMA.S_mo_92316
