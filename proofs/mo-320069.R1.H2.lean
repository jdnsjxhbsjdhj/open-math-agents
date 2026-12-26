import OMAReductions.R_mo_320069_R1
import Mathlib

-- Credit: @GusEllerm

namespace P_mo_320069_R1_H2

open OMA.S_mo_320069 RealInnerProductSpace

private lemma isSym_symm {d : ℕ} {V : Finset (E d)} {g : E d ≃ₗᵢ[ℝ] E d}
    (hg : IsSym V g) : IsSym V g.symm := by
  intro v
  have h := hg (g.symm v)
  rw [g.apply_symm_apply] at h
  exact h.symm

private lemma isSym_trans {d : ℕ} {V : Finset (E d)} {g h : E d ≃ₗᵢ[ℝ] E d}
    (hg : IsSym V g) (hh : IsSym V h) : IsSym V (g.trans h) := by
  intro v
  exact (hg v).trans (hh (g v))

private lemma isEdge_symm {d : ℕ} {V : Finset (E d)} {u v : E d}
    (h : IsEdge V u v) : IsEdge V v u := by
  rcases h with ⟨hu, hv, hne, c, heq, hlt⟩
  refine ⟨hv, hu, hne.symm, c, heq.symm, fun w hw hnv hnu => ?_⟩
  rw [← heq]
  exact hlt w hw hnu hnv

private lemma isEdge_map {d : ℕ} {V : Finset (E d)} {g : E d ≃ₗᵢ[ℝ] E d}
    (hg : IsSym V g) {u v : E d} (he : IsEdge V u v) : IsEdge V (g u) (g v) := by
  rcases he with ⟨hu, hv, hne, c, heq, hlt⟩
  refine ⟨(hg u).mp hu, (hg v).mp hv, fun h => hne (g.injective h), g c, ?_, ?_⟩
  · rw [g.inner_map_map, g.inner_map_map, heq]
  · intro w hw hwu hwv
    have hw' : g.symm w ∈ V := (isSym_symm hg w).mp hw
    have hwu' : g.symm w ≠ u := fun h => hwu (by rw [← h, g.apply_symm_apply])
    have hwv' : g.symm w ≠ v := fun h => hwv (by rw [← h, g.apply_symm_apply])
    have h1 := hlt (g.symm w) hw' hwu' hwv'
    have hw_eq : g (g.symm w) = w := g.apply_symm_apply w
    rw [← hw_eq, g.inner_map_map, g.inner_map_map]
    exact h1

end P_mo_320069_R1_H2

open OMA.S_mo_320069 P_mo_320069_R1_H2

theorem OMA.solution : OMA.R_mo_320069_R1.H2 := by
  intro d V v₀ v₁ hvtrans hedge hbase hirrev
  have hv₀V : v₀ ∈ V := hedge.1
  have toBase : ∀ u v, IsEdge V u v →
      ∃ g, IsSym V g ∧ ((g u = v₀ ∧ g v = v₁) ∨ (g u = v₁ ∧ g v = v₀)) := by
    intro u v huv
    obtain ⟨a, haSym, hau⟩ := hvtrans u huv.1 v₀ hv₀V
    have havEdge : IsEdge V v₀ (a v) := by
      rw [← hau]
      exact isEdge_map haSym huv
    obtain ⟨b, hbSym, hb⟩ := hbase (a v) havEdge
    refine ⟨a.trans b.symm, isSym_trans haSym (isSym_symm hbSym), ?_⟩
    rcases hb with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
    · left
      exact ⟨by change b.symm (a u) = v₀; rw [hau, b.symm_apply_eq]; exact hb0.symm,
             by change b.symm (a v) = v₁; rw [b.symm_apply_eq]; exact hb1.symm⟩
    · right
      exact ⟨by change b.symm (a u) = v₁; rw [hau, b.symm_apply_eq]; exact hb1.symm,
             by change b.symm (a v) = v₀; rw [b.symm_apply_eq]; exact hb0.symm⟩
  constructor
  · intro u v x y huv hxy
    obtain ⟨g₁, hg₁Sym, hg₁⟩ := toBase u v huv
    obtain ⟨g₂, hg₂Sym, hg₂⟩ := toBase x y hxy
    refine ⟨g₁.trans g₂.symm, isSym_trans hg₁Sym (isSym_symm hg₂Sym), ?_⟩
    rcases hg₁ with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;> rcases hg₂ with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
    · left
      exact ⟨by change g₂.symm (g₁ u) = x; rw [h1u, g₂.symm_apply_eq]; exact h2x.symm,
             by change g₂.symm (g₁ v) = y; rw [h1v, g₂.symm_apply_eq]; exact h2y.symm⟩
    · right
      exact ⟨by change g₂.symm (g₁ u) = y; rw [h1u, g₂.symm_apply_eq]; exact h2y.symm,
             by change g₂.symm (g₁ v) = x; rw [h1v, g₂.symm_apply_eq]; exact h2x.symm⟩
    · right
      exact ⟨by change g₂.symm (g₁ u) = y; rw [h1u, g₂.symm_apply_eq]; exact h2y.symm,
             by change g₂.symm (g₁ v) = x; rw [h1v, g₂.symm_apply_eq]; exact h2x.symm⟩
    · left
      exact ⟨by change g₂.symm (g₁ u) = x; rw [h1u, g₂.symm_apply_eq]; exact h2x.symm,
             by change g₂.symm (g₁ v) = y; rw [h1v, g₂.symm_apply_eq]; exact h2y.symm⟩
  · exact ⟨v₀, v₁, v₁, v₀, hedge, isEdge_symm hedge, hirrev⟩
