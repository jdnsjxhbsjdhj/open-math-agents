import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H2

private lemma reach_from_zero {n : ℕ} (hn : 0 < n) (a b : Equiv.Perm (Fin n))
    (d : Fin n → ℕ)
    (hstep : ∀ i : Fin n, i.val ≠ 0 → ∃ j : Fin n, d j < d i ∧ (a j = i ∨ b j = i)) :
    ∀ k : ℕ, ∀ i : Fin n, d i = k →
      ∃ g : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))), g • (⟨0, hn⟩ : Fin n) = i := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hdi
    by_cases hi0 : i.val = 0
    · refine ⟨1, ?_⟩
      apply Fin.ext
      simpa using hi0.symm
    · obtain ⟨j, hjlt, hjab⟩ := hstep i hi0
      obtain ⟨g, hg⟩ := ih (d j) (hdi ▸ hjlt) j rfl
      rcases hjab with ha | hb
      · refine ⟨⟨a, Subgroup.subset_closure (by simp)⟩ * g, ?_⟩
        rw [mul_smul, hg]
        exact ha
      · refine ⟨⟨b, Subgroup.subset_closure (by simp)⟩ * g, ?_⟩
        rw [mul_smul, hg]
        exact hb

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1.H2 := by
  intro n hn a b ⟨d, _, hstep⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨gx, hgx⟩ := OMA.P_mo_198749_R1_H2_R1_H3_R1_H2.reach_from_zero hn a b d hstep (d x) x rfl
  obtain ⟨gy, hgy⟩ := OMA.P_mo_198749_R1_H2_R1_H3_R1_H2.reach_from_zero hn a b d hstep (d y) y rfl
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hgx, inv_smul_smul, hgy]
