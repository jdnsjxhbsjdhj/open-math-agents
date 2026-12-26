import OMAReductions.R_mo_320069_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.P_mo_320069_R1_H3_R1_H3_R1_H2

private lemma isEdge_symm {d : ℕ} {V : Finset (E d)} {x y : E d}
    (h : IsEdge V x y) : IsEdge V y x := by
  rcases h with ⟨hx, hy, hne, c, heq, hlt⟩
  refine ⟨hy, hx, hne.symm, c, heq.symm, ?_⟩
  intro w hw hwy hwx
  rw [← heq]
  exact hlt w hw hwx hwy

private lemma isEdge_map_aut {d n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n → E d}
    {σ : G ≃g G} {g : E d ≃ₗᵢ[ℝ] E d} (hg : ∀ k : Fin n, g (v k) = v (σ k))
    {x y : Fin n} (h : IsEdge (Finset.univ.image v) (v x) (v y)) :
    IsEdge (Finset.univ.image v) (v (σ x)) (v (σ y)) := by
  rcases h with ⟨_, _, hne, c, heq, hlt⟩
  refine ⟨Finset.mem_image_of_mem v (Finset.mem_univ (σ x)),
    Finset.mem_image_of_mem v (Finset.mem_univ (σ y)), ?_, g c, ?_, ?_⟩
  · rw [← hg x, ← hg y]
    exact fun hxy => hne (g.injective hxy)
  · rw [← hg x, ← hg y, g.inner_map_map, g.inner_map_map]
    exact heq
  · intro w hw hwx hwy
    rcases Finset.mem_image.mp hw with ⟨k, -, rfl⟩
    have hk : v k = g (v (σ.symm k)) := by
      rw [hg (σ.symm k), σ.apply_symm_apply]
    rw [hk, ← hg x, g.inner_map_map, g.inner_map_map]
    refine hlt (v (σ.symm k)) (Finset.mem_image_of_mem v (Finset.mem_univ (σ.symm k))) ?_ ?_
    · intro h1
      apply hwx
      rw [hk, h1, hg x]
    · intro h2
      apply hwy
      rw [hk, h2, hg y]

end OMA.P_mo_320069_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1_H3_R1.H2 := by
  intro d n G v a b hinj heq hab hvtrans hbase hbaseEdge hobs i j
  constructor
  · intro hedge
    by_contra hnot
    have hij : i ≠ j := fun h => hedge.2.2.1 (congrArg v h)
    obtain ⟨σ, hσ⟩ := hvtrans i a
    obtain ⟨g, hg⟩ := heq σ
    have hEdge' : IsEdge (Finset.univ.image v) (v a) (v (σ j)) := by
      rw [← hσ]
      exact OMA.P_mo_320069_R1_H3_R1_H3_R1_H2.isEdge_map_aut hg hedge
    have hcne : σ j ≠ a := by
      intro h
      exact hij (σ.injective (h.trans hσ.symm)).symm
    have hcnot : ¬ G.Adj a (σ j) := by
      rw [← hσ]
      exact fun h => hnot (σ.map_rel_iff.mp h)
    obtain ⟨w, t, hw0, hwa, hwc, hw1, hcomb⟩ := hobs (σ j) hcne hcnot
    rcases hEdge' with ⟨_, _, _, u, hueq, hult⟩
    have hlhs : ⟪u, ∑ k : Fin n, w k • v k⟫ = ∑ k : Fin n, w k * ⟪u, v k⟫ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [real_inner_smul_right]
    have hrhs : ⟪u, t • v a + (1 - t) • v (σ j)⟫ = ⟪u, v a⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hueq]
      ring
    have heq_sum : ∑ k : Fin n, w k * ⟪u, v k⟫ = ⟪u, v a⟫ := by
      rw [← hlhs, hcomb, hrhs]
    have hsum_ne : ∑ k : Fin n, w k ≠ 0 := by
      rw [hw1]
      exact one_ne_zero
    obtain ⟨k₀, -, hk₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hk₀_pos : 0 < w k₀ := lt_of_le_of_ne (hw0 k₀) (Ne.symm hk₀_ne)
    have hk₀_nea : k₀ ≠ a := fun h => hk₀_ne (h ▸ hwa)
    have hk₀_nec : k₀ ≠ σ j := fun h => hk₀_ne (h ▸ hwc)
    have hlt_sum : ∑ k : Fin n, w k * ⟪u, v k⟫ < ∑ k : Fin n, w k * ⟪u, v a⟫ := by
      refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · intro k _
        by_cases hka : k = a
        · simp [hka, hwa]
        · by_cases hkc : k = σ j
          · simp [hkc, hwc]
          · exact mul_le_mul_of_nonneg_left
              (le_of_lt (hult (v k) (Finset.mem_image_of_mem v (Finset.mem_univ k))
                (fun h => hka (hinj h)) (fun h => hkc (hinj h))))
              (hw0 k)
      · exact mul_lt_mul_of_pos_left
          (hult (v k₀) (Finset.mem_image_of_mem v (Finset.mem_univ k₀))
            (fun h => hk₀_nea (hinj h)) (fun h => hk₀_nec (hinj h)))
          hk₀_pos
    have hsum_rhs : ∑ k : Fin n, w k * ⟪u, v a⟫ = ⟪u, v a⟫ := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [heq_sum, hsum_rhs] at hlt_sum
    exact lt_irrefl _ hlt_sum
  · intro hij
    obtain ⟨σ₁, hσ₁⟩ := hvtrans i a
    have hadj1 : G.Adj a (σ₁ j) := by
      rw [← hσ₁]
      exact σ₁.map_rel_iff.mpr hij
    obtain ⟨σ₂, hσ₂⟩ := hbase (σ₁ j) hadj1
    let σ : G ≃g G := σ₂.trans σ₁.symm
    obtain ⟨g, hg⟩ := heq σ
    have hmap := OMA.P_mo_320069_R1_H3_R1_H3_R1_H2.isEdge_map_aut hg hbaseEdge
    rcases hσ₂ with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · have hσa : σ a = i := by
        change σ₁.symm (σ₂ a) = i
        rw [ha2, ← hσ₁, σ₁.symm_apply_apply]
      have hσb : σ b = j := by
        change σ₁.symm (σ₂ b) = j
        rw [hb2, σ₁.symm_apply_apply]
      rwa [hσa, hσb] at hmap
    · have hσa : σ a = j := by
        change σ₁.symm (σ₂ a) = j
        rw [ha2, σ₁.symm_apply_apply]
      have hσb : σ b = i := by
        change σ₁.symm (σ₂ b) = i
        rw [hb2, ← hσ₁, σ₁.symm_apply_apply]
      rw [hσa, hσb] at hmap
      exact OMA.P_mo_320069_R1_H3_R1_H3_R1_H2.isEdge_symm hmap
