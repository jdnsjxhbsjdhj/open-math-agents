import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @longvvy

-- Credit: @bigdegenenergy

namespace OMA.P_mo_485683_R1_H1

open OMA.S_mo_485683

private lemma isClosed_centralizer {A : Type*} [TopologicalSpace A] [T2Space A]
    [Mul A] [ContinuousMul A] (S : Set A) : IsClosed (Set.centralizer S) := by
  have h : Set.centralizer S = ⋂ y ∈ S, {x : A | y * x = x * y} := by
    ext x
    simp [Set.mem_centralizer_iff]
  rw [h]
  exact isClosed_biInter fun y _ =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private lemma isClosed_vna {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) :
    IsClosed (N.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have h : (N.toStarSubalgebra : Set (H →L[ℂ] H)) =
      Set.centralizer (Set.centralizer (N : Set (H →L[ℂ] H))) := by
    simp [N.centralizer_centralizer]
  rw [h]
  exact isClosed_centralizer _

theorem main : OMA.R_mo_485683_R1.H1 := by
  intro G N a T
  have : IsClosed (N.toStarSubalgebra : Set (Op G ℕ)) := isClosed_vna N
  let : CStarAlgebra N.toStarSubalgebra := StarSubalgebra.cstarAlgebra N.toStarSubalgebra
  constructor
  · intro hT
    have hT_sa_op : IsSelfAdjoint (T : Op G ℕ) := hT.isSelfAdjoint
    have hT_sa : IsSelfAdjoint T := Subtype.ext hT_sa_op
    have haT_sa : IsSelfAdjoint (a T) := hT_sa.map a
    have hspec_T : spectrum ℝ (T : Op G ℕ) = spectrum ℝ T :=
      hT_sa.map_spectrum_real N.toStarSubalgebra.subtype Subtype.coe_injective
    have hspec_map : spectrum ℝ (a T) = spectrum ℝ T :=
      hT_sa.map_spectrum_real a a.injective
    have hrest_T : ∀ x ∈ spectrum ℝ (T : Op G ℕ), 0 ≤ x :=
      SpectrumRestricts.nnreal_iff.mp hT.spectrumRestricts
    have hrest_aT : ∀ x ∈ spectrum ℝ (a T), 0 ≤ x := by
      intro x hx
      rw [hspec_map, ← hspec_T] at hx
      exact hrest_T x hx
    let X : N.toStarSubalgebra := cfc (fun x : ℝ => Real.sqrt x) (a T)
    have hX_sa : IsSelfAdjoint X := cfc_predicate (fun x : ℝ => Real.sqrt x) (a T)
    have hX_sq : X * X = a T := by
      change cfc (fun x : ℝ => Real.sqrt x) (a T) *
        cfc (fun x : ℝ => Real.sqrt x) (a T) = a T
      rw [← cfc_mul (R := ℝ) (fun x : ℝ => Real.sqrt x) (fun x : ℝ => Real.sqrt x) (a T)]
      nth_rw 2 [← cfc_id ℝ (a T)]
      exact cfc_congr fun x hx => Real.mul_self_sqrt (hrest_aT x hx)
    have hX_sa_op : IsSelfAdjoint (X : Op G ℕ) := by
      simpa using hX_sa.map N.toStarSubalgebra.subtype
    have hX_sq_op : (X : Op G ℕ) * (X : Op G ℕ) = (a T : Op G ℕ) := by
      simpa using congrArg Subtype.val hX_sq
    have hpos_sq : (star (X : Op G ℕ) * (X : Op G ℕ)).IsPositive := by
      have hconj :=
        ContinuousLinearMap.IsPositive.adjoint_conj ContinuousLinearMap.isPositive_one (X : Op G ℕ)
      have heq : ContinuousLinearMap.adjoint (X : Op G ℕ) ∘SL (1 : Op G ℕ) ∘SL (X : Op G ℕ) =
          star (X : Op G ℕ) * (X : Op G ℕ) := by
        ext v
        rfl
      rwa [heq] at hconj
    rwa [hX_sa_op.star_eq, hX_sq_op] at hpos_sq
  · exact (StarAlgEquiv.norm_map a T).le

end OMA.P_mo_485683_R1_H1

theorem OMA.solution : OMA.R_mo_485683_R1.H1 := OMA.P_mo_485683_R1_H1.main
