import OMAStatements.S_mo_499275
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_499275

theorem od_le {Γ X : Type*} [Fintype Γ] [Nonempty Γ] [Group Γ]
    [MulAction Γ X] [PseudoMetricSpace X] (x y : X) (g : Γ) :
    orbitDist (Γ := Γ) x y ≤ dist (g • x) y :=
  Finset.inf'_le (fun g : Γ => dist (g • x) y) (Finset.mem_univ g)

theorem od_att {Γ X : Type*} [Fintype Γ] [Nonempty Γ] [Group Γ]
    [MulAction Γ X] [PseudoMetricSpace X] (x y : X) :
    ∃ g : Γ, orbitDist (Γ := Γ) x y = dist (g • x) y := by
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Γ))
    (fun g : Γ => dist (g • x) y)
  exact ⟨g, hg⟩

end OMA_Helpers

open OMA.S_mo_499275 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_499275.main := by
  intro Γ E _ _ _ _ _ hact
  have nn : ∀ x y : E, 0 ≤ orbitDist (Γ := Γ) x y := by
    intro x y
    obtain ⟨g, hg⟩ := od_att (Γ := Γ) x y
    rw [hg]; exact dist_nonneg
  have symle : ∀ x y : E, orbitDist (Γ := Γ) x y ≤ orbitDist (Γ := Γ) y x := by
    intro x y
    obtain ⟨g, hg⟩ := od_att (Γ := Γ) y x
    rw [hg]
    refine (od_le x y g⁻¹).trans (le_of_eq ?_)
    rw [← hact.dist_smul g, smul_inv_smul, dist_comm]
  refine ⟨nn, fun x y => le_antisymm (symle x y) (symle y x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨g, hg⟩ := od_att (Γ := Γ) x y
    obtain ⟨h, hh⟩ := od_att (Γ := Γ) y z
    rw [hg, hh]
    refine (od_le x z (h * g)).trans ?_
    rw [← hact.dist_smul h (g • x) y, mul_smul]
    exact dist_triangle _ _ _
  · intro x y
    constructor
    · intro h0
      obtain ⟨g, hg⟩ := od_att (Γ := Γ) x y
      exact ⟨g, dist_eq_zero.mp (hg.symm.trans h0)⟩
    · rintro ⟨g, hg⟩
      refine le_antisymm ((od_le x y g).trans (le_of_eq ?_)) (nn x y)
      rw [hg, dist_self]
  · intro x
    obtain ⟨g, hg⟩ := od_att (Γ := Γ) x (0 : E)
    rw [hg, ← hact.smul_zero g, hact.dist_smul, dist_zero_right]
  · intro t ht x y
    have key : ∀ g : Γ, dist (g • (t • x)) (t • y) = t * dist (g • x) y := by
      intro g
      rw [hact.smul_real_comm, dist_smul₀, Real.norm_of_nonneg ht]
    apply le_antisymm
    · obtain ⟨g, hg⟩ := od_att (Γ := Γ) x y
      rw [hg, ← key]
      exact od_le _ _ g
    · obtain ⟨g, hg⟩ := od_att (Γ := Γ) (t • x) (t • y)
      rw [hg, key]
      exact mul_le_mul_of_nonneg_left (od_le x y g) ht
  · intro _ x y
    obtain ⟨g, hg⟩ := od_att (Γ := Γ) x y
    rw [hg, Subsingleton.elim g 1, one_smul]
