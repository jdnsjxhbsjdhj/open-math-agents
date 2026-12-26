import OMAReductions.R_mo_320069_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.R_mo_320069_R1_H3_R1_H3_R1_H3_R1

/-- Nearest-neighbor sphere edge criterion: if an injective finite configuration lies on a sphere
around the origin and `(v a, v b)` maximizes the inner product among all distinct pairs, then
`(v a, v b)` spans an edge of the convex hull. -/
def H1 : Prop :=
  ∀ (d n : ℕ) (v : Fin n → E d) (a b : Fin n),
    Function.Injective v →
    a ≠ b →
    (∀ i j : Fin n, ‖v i‖ = ‖v j‖) →
    (∀ i j : Fin n, i ≠ j → ⟪v i, v j⟫ ≤ ⟪v a, v b⟫) →
    IsEdge (Finset.univ.image v) (v a) (v b)

/-- Spectral polynomial realization theorem: for any `k`-regular simple graph `G` on `Fin n` and
any real polynomial `p` with `p(k) = 0`, the matrix `M = p(A)` (where `A` is the real adjacency
matrix of `G`) is `Aut(G)`-invariant, and mapping each vertex to its row in `E n` gives a centered,
`Aut(G)`-equivariant realization whose Gram matrix is `M * M`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℝ) (k : ℝ),
    let A : Matrix (Fin n) (Fin n) ℝ := open Classical in fun i j => if G.Adj i j then 1 else 0
    (∀ i : Fin n, ∑ j : Fin n, A i j = k) →
    p.eval k = 0 →
    let M : Matrix (Fin n) (Fin n) ℝ := Polynomial.aeval A p
    let v : Fin n → E n := fun i => WithLp.toLp 2 (fun j => M i j)
    (∀ (σ : G ≃g G) (i j : Fin n), M (σ i) (σ j) = M i j) ∧
    (∀ σ : G ≃g G, ∃ g : E n ≃ₗᵢ[ℝ] E n, ∀ i : Fin n, g (v i) = v (σ i)) ∧
    (∑ i : Fin n, v i = 0) ∧
    (∀ i j : Fin n, ⟪v i, v j⟫ = (M * M) i j)

/-- Existence of a half-transitive `k`-regular simple graph `G` on `Fin n` and a real polynomial
`p` with `p(k) = 0` whose spectral matrix `M = p(A)` has injective rows, realizes edges as nearest
neighbors under `M * M`, and admits affine-convex obstructions for all non-neighbors of the base
vertex `a`. -/
def H3 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℝ) (k : ℝ) (a b : Fin n),
    let A : Matrix (Fin n) (Fin n) ℝ := open Classical in fun i j => if G.Adj i j then 1 else 0
    let M : Matrix (Fin n) (Fin n) ℝ := Polynomial.aeval A p
    (∀ i : Fin n, ∑ j : Fin n, A i j = k) ∧
    p.eval k = 0 ∧
    Function.Injective (fun i j => M i j) ∧
    G.Adj a b ∧
    (∀ i j : Fin n, ∃ σ : G ≃g G, σ i = j) ∧
    (∀ c : Fin n, G.Adj a c →
      ∃ σ : G ≃g G, (σ a = a ∧ σ b = c) ∨ (σ a = c ∧ σ b = a)) ∧
    (∀ σ : G ≃g G, ¬ (σ a = b ∧ σ b = a)) ∧
    (∀ c : Fin n, c ≠ a → ¬ G.Adj a c → (M * M) a c ≤ (M * M) a b) ∧
    (∀ c : Fin n, c ≠ a → ¬ G.Adj a c →
      ∃ (w : Fin n → ℝ) (t : ℝ),
        (∀ i, 0 ≤ w i) ∧ w a = 0 ∧ w c = 0 ∧ ∑ i : Fin n, w i = 1 ∧
        ∀ j : Fin n, ∑ i : Fin n, w i * M i j = t * M a j + (1 - t) * M c j)

theorem main : H1 → H2 → H3 → OMA.R_mo_320069_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨n, G, p, k, a, b, hreg, hpk, hMinj, hab, hvtrans, hbase, hirrev, hnn, hobs⟩
  let A : Matrix (Fin n) (Fin n) ℝ := open Classical in fun i j => if G.Adj i j then 1 else 0
  let M : Matrix (Fin n) (Fin n) ℝ := Polynomial.aeval A p
  let v : Fin n → E n := fun i => WithLp.toLp 2 (fun j => M i j)
  obtain ⟨_hMinv, heq, hsum, hgram⟩ := h2 n G p k hreg hpk
  have hvinj : Function.Injective v := by
    intro i j hij
    exact hMinj (congrArg WithLp.ofLp hij)
  have hsphere : ∀ i j : Fin n, ‖v i‖ = ‖v j‖ := by
    intro i j
    obtain ⟨σ, hσ⟩ := hvtrans i j
    obtain ⟨g, hg⟩ := heq σ
    calc
      ‖v i‖ = ‖g (v i)‖ := (g.norm_map (v i)).symm
      _ = ‖v (σ i)‖ := by rw [hg i]
      _ = ‖v j‖ := by rw [hσ]
  have hinner_inv : ∀ (σ : G ≃g G) (i j : Fin n), ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫ := by
    intro σ i j
    obtain ⟨g, hg⟩ := heq σ
    change ∀ t : Fin n, g (v t) = v (σ t) at hg
    rw [← hg i, ← hg j, g.inner_map_map]
  have hmax : ∀ i j : Fin n, i ≠ j → ⟪v i, v j⟫ ≤ ⟪v a, v b⟫ := by
    intro i j hij
    obtain ⟨σ, hσ⟩ := hvtrans i a
    let c : Fin n := σ j
    have hca : c ≠ a := by
      intro hc
      exact hij (σ.injective (hσ.trans hc.symm))
    have hstep : ⟪v i, v j⟫ = ⟪v a, v c⟫ := by
      rw [← hσ]
      exact (hinner_inv σ i j).symm
    rw [hstep]
    by_cases hac : G.Adj a c
    · obtain ⟨τ, hτ⟩ := hbase c hac
      rcases hτ with ⟨hτa, hτb⟩ | ⟨hτa, hτb⟩
      · have h := hinner_inv τ a b
        rw [hτa, hτb] at h
        exact le_of_eq h
      · have h := hinner_inv τ a b
        rw [hτa, hτb, real_inner_comm] at h
        exact le_of_eq h
    · rw [hgram a c, hgram a b]
      exact hnn c hca hac
  have hedge : IsEdge (Finset.univ.image v) (v a) (v b) :=
    h1 n n v a b hvinj hab.ne hsphere hmax
  refine ⟨n, n, G, v, a, b, hsum, hvinj, heq, hab, hvtrans, hbase, hirrev, hedge, ?_⟩
  intro c hca hnac
  obtain ⟨w, t, hw0, hwa, hwc, hwsum, hweq⟩ := hobs c hca hnac
  refine ⟨w, t, hw0, hwa, hwc, hwsum, ?_⟩
  ext j
  have hlhs : (∑ i : Fin n, w i • v i) j = ∑ i : Fin n, w i * M i j := by
    simp [v, smul_eq_mul]
  have hrhs : (t • v a + (1 - t) • v c) j = t * M a j + (1 - t) * M c j := by
    simp [v, smul_eq_mul]
  rw [hlhs, hrhs]
  exact hweq j

end OMA.R_mo_320069_R1_H3_R1_H3_R1_H3_R1
