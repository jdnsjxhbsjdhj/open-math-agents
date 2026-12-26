import OMAReductions.R_mo_320069_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.P_mo_320069_R1_H3_R1_H3_R1_H1

private lemma inner_toLp_gram {d n : ℕ} (v : Fin n → E d) (c : E n) (k : Fin n) :
    ⟪c, WithLp.toLp 2 (fun l => ⟪v k, v l⟫)⟫ = ⟪∑ l : Fin n, c.ofLp l • v l, v k⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_inner]
  refine Finset.sum_congr rfl ?_
  intro l _
  simp only [star_trivial, real_inner_smul_left, real_inner_comm (v l) (v k)]
  ring

private lemma gram_row_injective {d n : ℕ} {v : Fin n → E d} (hinj : Function.Injective v) :
    Function.Injective (fun i : Fin n => WithLp.toLp 2 (fun j : Fin n => ⟪v i, v j⟫)) := by
  intro i j hij
  have hcoord : ∀ k : Fin n, ⟪v i, v k⟫ = ⟪v j, v k⟫ := by
    intro k
    have h := congrArg (fun x : E n => x.ofLp k) hij
    simpa using h
  have hsub : ∀ k : Fin n, ⟪v i - v j, v k⟫ = 0 := by
    intro k
    rw [inner_sub_left, hcoord k, sub_self]
  have hzero : ⟪v i - v j, v i - v j⟫ = 0 := by
    rw [inner_sub_right, hsub i, hsub j, sub_self]
  have heq : v i - v j = 0 := inner_self_eq_zero.mp hzero
  exact hinj (sub_eq_zero.mp heq)

end OMA.P_mo_320069_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1_H3_R1.H1 := by
  intro d n G v hsum hinj heq
  let row : Fin n → E n := fun i => WithLp.toLp 2 (fun l => ⟪v i, v l⟫)
  have hrow_inj : Function.Injective row :=
    OMA.P_mo_320069_R1_H3_R1_H3_R1_H1.gram_row_injective hinj
  refine ⟨?_, ?_, hrow_inj, ?_⟩
  · intro σ i j
    obtain ⟨g, hg⟩ := heq σ
    dsimp only
    rw [← hg i, ← hg j]
    exact g.inner_map_map (v i) (v j)
  · intro j
    rw [← sum_inner, hsum, inner_zero_left]
  · intro i j
    constructor
    · rintro ⟨_, _, hne, c, hceq, hclt⟩
      refine ⟨Finset.mem_image_of_mem v (Finset.mem_univ i),
        Finset.mem_image_of_mem v (Finset.mem_univ j), ?_,
        ∑ l : Fin n, c.ofLp l • v l, ?_, ?_⟩
      · intro hv
        exact hne (congrArg row (hinj hv))
      · rw [← OMA.P_mo_320069_R1_H3_R1_H3_R1_H1.inner_toLp_gram,
          ← OMA.P_mo_320069_R1_H3_R1_H3_R1_H1.inner_toLp_gram]
        exact hceq
      · intro w hw hwi hwj
        rcases Finset.mem_image.mp hw with ⟨k, -, rfl⟩
        rw [← OMA.P_mo_320069_R1_H3_R1_H3_R1_H1.inner_toLp_gram,
          ← OMA.P_mo_320069_R1_H3_R1_H3_R1_H1.inner_toLp_gram]
        exact hclt (row k) (Finset.mem_image_of_mem row (Finset.mem_univ k))
          (fun h => hwi (congrArg v (hrow_inj h)))
          (fun h => hwj (congrArg v (hrow_inj h)))
    · rintro ⟨_, _, hne, c', hceq, hclt⟩
      let K : Submodule ℝ (E d) := Submodule.span ℝ (Set.range v)
      let p : K := K.orthogonalProjectionOnto c'
      have hp_mem : (p : E d) ∈ K := p.property
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_mem
      have hinner_eq : ∀ k : Fin n, ⟪WithLp.toLp 2 α, row k⟫ = ⟪c', v k⟫ := by
        intro k
        rw [OMA.P_mo_320069_R1_H3_R1_H3_R1_H1.inner_toLp_gram]
        simp only [WithLp.ofLp_toLp]
        rw [hα]
        have hvk : v k ∈ K := Submodule.subset_span ⟨k, rfl⟩
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v k, hvk⟩ c'
      refine ⟨Finset.mem_image_of_mem row (Finset.mem_univ i),
        Finset.mem_image_of_mem row (Finset.mem_univ j), ?_,
        WithLp.toLp 2 α, ?_, ?_⟩
      · intro hr
        exact hne (congrArg v (hrow_inj hr))
      · rw [hinner_eq i, hinner_eq j]
        exact hceq
      · intro w hw hwi hwj
        rcases Finset.mem_image.mp hw with ⟨k, -, rfl⟩
        rw [hinner_eq k, hinner_eq i]
        exact hclt (v k) (Finset.mem_image_of_mem v (Finset.mem_univ k))
          (fun h => hwi (congrArg row (hinj h)))
          (fun h => hwj (congrArg row (hinj h)))
