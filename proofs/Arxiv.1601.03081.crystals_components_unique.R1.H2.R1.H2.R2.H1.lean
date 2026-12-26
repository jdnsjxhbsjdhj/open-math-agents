import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R2.H1 := by
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  change ∀ w a b : ℕ, 4 ≤ w → 1 ≤ a → a ≤ b →
    (a+b)^2 = w*(a+1)*(b+1) →
    ∃ k : ℕ, component w k = a ∧ component w (k+1) = b
  intro w a b hw ha hab h
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases haone : a = 1
    · subst a
      have he : (b+1)*(b+1) = (b+1)*(2*w) := by
        calc
          _ = (1+b)^2 := by ring
          _ = w*(1+1)*(b+1) := h
          _ = _ := by ring
      have hb := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b) he
      refine ⟨0, rfl, ?_⟩
      change 1 + (2*w - 2) = b
      omega
    · obtain ⟨c, hc, hca, hj, he, _⟩ := jump (a := a) (by omega) hab h
      obtain ⟨k, hk, hk1⟩ := ih c hca a hc hca.le hj
      refine ⟨k+1, hk1, ?_⟩
      change component w (k+2) = b
      have hr : component w (k+2)+component w k = (w-2)*component w (k+1)+w :=
        recurrence hw k
      rw [hk, hk1] at hr
      have hs : (w-2)*a + 2*a = w*a := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have hw' : w*(a+1) = w*a+w := by ring
      rw [hw'] at he
      omega
