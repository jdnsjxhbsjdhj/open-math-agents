import OMAReductions.R_mo_320069_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.P_mo_320069_R1_H3_R1_H2

private lemma piLpCongrLeft_row {n : ℕ} (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hMinv : ∀ (σ : G ≃g G) (i j : Fin n), M (σ i) (σ j) = M i j)
    (σ : G ≃g G) (i : Fin n) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.toEquiv (WithLp.toLp 2 (fun j => M i j)) =
      WithLp.toLp 2 (fun j => M (σ i) j) := by
  ext j
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change M i (σ.symm j) = M (σ i) j
  have h := hMinv σ i (σ.symm j)
  simpa using h.symm

end OMA.P_mo_320069_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1.H2 := by
  intro n G M hMinv
  let v : Fin n → E n := fun i => WithLp.toLp 2 (fun j => M i j)
  constructor
  · intro σ
    let g : E n ≃ₗᵢ[ℝ] E n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.toEquiv
    have hact : ∀ i : Fin n, g (v i) = v (σ i) :=
      OMA.P_mo_320069_R1_H3_R1_H2.piLpCongrLeft_row G M hMinv σ
    refine ⟨g, ?_, hact⟩
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      rw [hact i]
      exact Finset.mem_image_of_mem v (Finset.mem_univ (σ i))
    · intro hgx
      rcases Finset.mem_image.mp hgx with ⟨j, -, hj⟩
      have hx : x = v (σ.symm j) := by
        apply g.injective
        rw [hact (σ.symm j)]
        simpa using hj.symm
      rw [hx]
      exact Finset.mem_image_of_mem v (Finset.mem_univ (σ.symm j))
  · intro hinj hsum
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum, WithLp.ofLp_zero]
    ext j
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact hsum j
