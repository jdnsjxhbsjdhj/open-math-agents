import OMAReductions.R_mo_320069_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.R_mo_320069_R1_H3_R1

/-- Every linear isometry preserving a finite vertex set `V` induces a graph automorphism of any
simple graph realized as the 1-skeleton of `V`. -/
def H1 : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n → E d),
    Function.Injective v →
    (∀ i j : Fin n, IsEdge (Finset.univ.image v) (v i) (v j) ↔ G.Adj i j) →
    ∀ g : E d ≃ₗᵢ[ℝ] E d, IsSym (Finset.univ.image v) g →
      ∃ σ : G ≃g G, ∀ i : Fin n, g (v i) = v (σ i)

/-- For any simple graph `G` on `Fin n` and any `Aut(G)`-invariant matrix `M`, mapping each vertex
to its row in `E n` realizes every automorphism of `G` as a linear isometry preserving the vertex
set, and zero column sums yield centroid zero when the row map is injective. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
    (∀ (σ : G ≃g G) (i j : Fin n), M (σ i) (σ j) = M i j) →
    (∀ σ : G ≃g G, ∃ g : E n ≃ₗᵢ[ℝ] E n,
      IsSym (Finset.univ.image (fun i => WithLp.toLp 2 (fun j => M i j))) g ∧
      ∀ i : Fin n, g (WithLp.toLp 2 (fun j => M i j)) = WithLp.toLp 2 (fun j => M (σ i) j)) ∧
    (Function.Injective (fun i => WithLp.toLp 2 (fun j => M i j)) →
      (∀ j : Fin n, ∑ i : Fin n, M i j = 0) →
      ∑ x ∈ Finset.univ.image (fun i => WithLp.toLp 2 (fun j => M i j)), x = 0)

/-- Existence of a half-transitive finite simple graph `G` on `Fin n` admitting a centered,
injective, `Aut(G)`-invariant matrix `M` whose rows realize `G` as the 1-skeleton of their
convex hull. -/
def H3 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
    G.Adj a b ∧
    (∀ i j : Fin n, ∃ σ : G ≃g G, σ i = j) ∧
    (∀ c : Fin n, G.Adj a c →
      ∃ σ : G ≃g G, (σ a = a ∧ σ b = c) ∨ (σ a = c ∧ σ b = a)) ∧
    (∀ σ : G ≃g G, ¬ (σ a = b ∧ σ b = a)) ∧
    (∀ (σ : G ≃g G) (i j : Fin n), M (σ i) (σ j) = M i j) ∧
    (∀ j : Fin n, ∑ i : Fin n, M i j = 0) ∧
    Function.Injective (fun i => WithLp.toLp 2 (fun j => M i j)) ∧
    (∀ i j : Fin n,
      IsEdge (Finset.univ.image (fun k => WithLp.toLp 2 (fun l => M k l)))
        (WithLp.toLp 2 (fun l => M i l)) (WithLp.toLp 2 (fun l => M j l)) ↔ G.Adj i j)

theorem main : H1 → H2 → H3 → OMA.R_mo_320069_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨n, G, M, a, b, hab, hvtrans, hbase, hirrev, hMinv, hMsum, hMinj, hMedge⟩
  let v : Fin n → E n := fun i => WithLp.toLp 2 (fun j => M i j)
  let V : Finset (E n) := Finset.univ.image v
  obtain ⟨hreal, hcent⟩ := h2 n G M hMinv
  refine ⟨n, V, v a, v b, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcent hMinj hMsum
  · intro u hu w hw
    rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨j, -, rfl⟩
    obtain ⟨σ, hσ⟩ := hvtrans i j
    obtain ⟨g, hgSym, hgAct⟩ := hreal σ
    exact ⟨g, hgSym, by rw [hgAct i, hσ]⟩
  · exact (hMedge a b).mpr hab
  · intro w hw
    rcases Finset.mem_image.mp hw.2.1 with ⟨c, -, rfl⟩
    have hac : G.Adj a c := (hMedge a c).mp hw
    obtain ⟨σ, hσ⟩ := hbase c hac
    obtain ⟨g, hgSym, hgAct⟩ := hreal σ
    refine ⟨g, hgSym, ?_⟩
    rcases hσ with ⟨hσa, hσb⟩ | ⟨hσa, hσb⟩
    · left
      exact ⟨by rw [hgAct a, hσa], by rw [hgAct b, hσb]⟩
    · right
      exact ⟨by rw [hgAct a, hσa], by rw [hgAct b, hσb]⟩
  · intro g hgSym hswap
    obtain ⟨σ, hσ⟩ := h1 n n G v hMinj hMedge g hgSym
    exact hirrev σ ⟨hMinj ((hσ a).symm.trans hswap.1), hMinj ((hσ b).symm.trans hswap.2)⟩

end OMA.R_mo_320069_R1_H3_R1
