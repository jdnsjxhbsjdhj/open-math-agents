import OMAReductions.R_mo_320069_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.R_mo_320069_R1_H3_R1_H3_R1

/-- For any finite simple graph `G` on `Fin n` and any centered, injective, `Aut(G)`-equivariant
Euclidean realization `v : Fin n → E d`, the Gram matrix `M i j = ⟪v i, v j⟫` is `Aut(G)`-invariant,
has zero column sums, has injective rows, and its rows realize the exact same 1-skeleton as `v`. -/
def H1 : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n → E d),
    ∑ i : Fin n, v i = 0 →
    Function.Injective v →
    (∀ σ : G ≃g G, ∃ g : E d ≃ₗᵢ[ℝ] E d, ∀ i : Fin n, g (v i) = v (σ i)) →
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j => ⟪v i, v j⟫
    (∀ (σ : G ≃g G) (i j : Fin n), M (σ i) (σ j) = M i j) ∧
    (∀ j : Fin n, ∑ i : Fin n, M i j = 0) ∧
    Function.Injective (fun i => WithLp.toLp 2 (fun j => M i j)) ∧
    (∀ i j : Fin n,
      IsEdge (Finset.univ.image (fun k => WithLp.toLp 2 (fun l => M k l)))
        (WithLp.toLp 2 (fun l => M i l)) (WithLp.toLp 2 (fun l => M j l)) ↔
      IsEdge (Finset.univ.image v) (v i) (v j))

/-- For a vertex-transitive and base-edge-transitive simple graph `G` on `Fin n` with an
injective `Aut(G)`-equivariant realization `v : Fin n → E d`, the 1-skeleton of `v` equals `G`
as soon as `(v a, v b)` is an edge and every non-adjacent `c ≠ a` admits an affine-convex
obstruction supported outside `{a, c}`. -/
def H2 : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n → E d) (a b : Fin n),
    Function.Injective v →
    (∀ σ : G ≃g G, ∃ g : E d ≃ₗᵢ[ℝ] E d, ∀ i : Fin n, g (v i) = v (σ i)) →
    G.Adj a b →
    (∀ i j : Fin n, ∃ σ : G ≃g G, σ i = j) →
    (∀ c : Fin n, G.Adj a c →
      ∃ σ : G ≃g G, (σ a = a ∧ σ b = c) ∨ (σ a = c ∧ σ b = a)) →
    IsEdge (Finset.univ.image v) (v a) (v b) →
    (∀ c : Fin n, c ≠ a → ¬ G.Adj a c →
      ∃ (w : Fin n → ℝ) (t : ℝ),
        (∀ k, 0 ≤ w k) ∧ w a = 0 ∧ w c = 0 ∧ ∑ k : Fin n, w k = 1 ∧
        ∑ k : Fin n, w k • v k = t • v a + (1 - t) • v c) →
    ∀ i j : Fin n, IsEdge (Finset.univ.image v) (v i) (v j) ↔ G.Adj i j

/-- Existence of a half-transitive finite simple graph `G` on `Fin n` with a centered, injective,
`Aut(G)`-equivariant Euclidean realization `v : Fin n → E d` such that `(v a, v b)` is an edge
and every non-neighbor `c ≠ a` of `a` admits an affine-convex obstruction supported outside
`{a, c}`. -/
def H3 : Prop :=
  ∃ (d n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n → E d) (a b : Fin n),
    ∑ i : Fin n, v i = 0 ∧
    Function.Injective v ∧
    (∀ σ : G ≃g G, ∃ g : E d ≃ₗᵢ[ℝ] E d, ∀ i : Fin n, g (v i) = v (σ i)) ∧
    G.Adj a b ∧
    (∀ i j : Fin n, ∃ σ : G ≃g G, σ i = j) ∧
    (∀ c : Fin n, G.Adj a c →
      ∃ σ : G ≃g G, (σ a = a ∧ σ b = c) ∨ (σ a = c ∧ σ b = a)) ∧
    (∀ σ : G ≃g G, ¬ (σ a = b ∧ σ b = a)) ∧
    IsEdge (Finset.univ.image v) (v a) (v b) ∧
    (∀ c : Fin n, c ≠ a → ¬ G.Adj a c →
      ∃ (w : Fin n → ℝ) (t : ℝ),
        (∀ k, 0 ≤ w k) ∧ w a = 0 ∧ w c = 0 ∧ ∑ k : Fin n, w k = 1 ∧
        ∑ k : Fin n, w k • v k = t • v a + (1 - t) • v c)

theorem main : H1 → H2 → H3 → OMA.R_mo_320069_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨d, n, G, v, a, b, hsum, hinj, heq, hab, hvtrans, hbase, hirrev, hedge, hobs⟩
  obtain ⟨hMinv, hMsum, hMinj, hMedge⟩ := h1 d n G v hsum hinj heq
  have hvedge := h2 d n G v a b hinj heq hab hvtrans hbase hedge hobs
  refine ⟨n, G, fun i j => ⟪v i, v j⟫, a, b, hab, hvtrans, hbase, hirrev, hMinv, hMsum, hMinj, ?_⟩
  intro i j
  exact (hMedge i j).trans (hvedge i j)

end OMA.R_mo_320069_R1_H3_R1_H3_R1
