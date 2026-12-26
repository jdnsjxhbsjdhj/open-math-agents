import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace RestrictEigen

theorem restrict (G K : Type) [Group G] [Field K] (n : ℕ)
    (T : ℕ → Matrix (Fin n) (Fin n) K) (a : ℕ → K) (S : Set ℕ)
    (x : Fin n → K) (hx : x ≠ 0) (he : ∀ q ∈ S, (T q).mulVec x = a q • x)
    (ρ : G →* Matrix (Fin n) (Fin n) K) (hc : ∀ q ∈ S, ∀ g, Commute (T q) (ρ g)) :
    ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (_ : Algebra K A) (τ : G →* A),
      (∀ i, ρ i = 1 → τ i = 1) ∧
      ∀ q ∈ S, ∀ g, ρ g + (q : K) • ρ (g⁻¹) = T q →
        τ g + (q : K) • τ (g⁻¹) = algebraMap K A (a q) := by
  let W : Submodule K (Fin n → K) :=
    { carrier := {y | ∀ q ∈ S, (T q).mulVec y = a q • y}
      zero_mem' := by
        intro q _
        rw [Matrix.mulVec_zero, smul_zero]
      add_mem' := by
        intro y z hy hz q hq
        rw [Matrix.mulVec_add, hy q hq, hz q hq, smul_add]
      smul_mem' := by
        intro b y hy q hq
        rw [Matrix.mulVec_smul, hy q hq, smul_comm] }
  letI : Nontrivial W := ⟨⟨⟨x, he⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  have stable (g : G) (y : Fin n → K) (hy : y ∈ W) : (ρ g).mulVec y ∈ W := by
    intro q hq
    rw [Matrix.mulVec_mulVec, (hc q hq g).eq, ← Matrix.mulVec_mulVec,
      hy q hq, Matrix.mulVec_smul]
  let τ : G →* Module.End K W :=
    { toFun := fun g => (Matrix.toLin' (ρ g)).restrict (stable g)
      map_one' := by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        change (ρ 1).mulVec y.val = y.val
        rw [map_one, Matrix.one_mulVec]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        change (ρ (g * h)).mulVec y.val = (ρ g).mulVec ((ρ h).mulVec y.val)
        rw [map_mul, Matrix.mulVec_mulVec] }
  refine ⟨Module.End K W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro i hi
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (ρ i).mulVec y.val = y.val
    rw [hi, Matrix.one_mulVec]
  · intro q hq g hg
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (ρ g).mulVec y.val + (q : K) • (ρ (g⁻¹)).mulVec y.val = a q • y.val
    rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec, hg]
    exact y.property q hq

end RestrictEigen

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 :=
  RestrictEigen.restrict
