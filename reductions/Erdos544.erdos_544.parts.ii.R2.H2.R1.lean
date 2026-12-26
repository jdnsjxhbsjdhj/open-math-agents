import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2

namespace OMA.R_Erdos544_erdos_544_parts_ii_R2_H2_R1

open SimpleGraph

/-- Enlarging the required independent set cannot decrease the Ramsey number. -/
def H1 : Prop :=
  Monotone (classicalRamsey 3)

/-- Subquadratic growth, a weaker form of the classical logarithmic upper bound. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ n ≥ N, A * classicalRamsey 3 n ≤ n * n

/-- Persistence problem. If a jump has size at least h, the next h steps
(starting with this jump) should gain at least a constant times h² in total.
Restricting h to at most k keeps the entire interval inside [k, 2k]. -/
def H3 : Prop :=
  ∃ C N : ℕ, ∀ k ≥ N, ∀ h : ℕ, h ≤ k →
    classicalRamsey 3 k + h ≤ classicalRamsey 3 (k + 1) →
    h * h ≤ C * (classicalRamsey 3 (k + h) - classicalRamsey 3 k)

theorem main : H1 → H2 → H3 → OMA.R_Erdos544_erdos_544_parts_ii_R2.H2 := by
  intro mono growth persist M
  obtain ⟨C, N, hp⟩ := persist
  obtain ⟨L, hg⟩ := growth (4 * ((M + 1) * (M + 1)) * C)
  refine ⟨max (max N L) 1, ?_⟩
  intro k hk
  have hmono := mono (show k ≤ k + 1 by omega)
  let d := classicalRamsey 3 (k + 1) - classicalRamsey 3 k
  let h := min d k
  have hle : h ≤ k := min_le_right _ _
  have hd : h ≤ d := min_le_left _ _
  have block := hp k (by omega) h hle (by unfold d at hd; omega)
  have bound : h * h ≤ C * classicalRamsey 3 (2 * k) :=
    block.trans (Nat.mul_le_mul_left C ((Nat.sub_le _ _).trans
      (mono (show k + h ≤ 2 * k by omega))))
  have small := hg (2 * k) (by omega)
  have sq : 4 * ((M + 1) * h) ^ 2 ≤ 4 * k ^ 2 := by
    calc
      _ = 4 * ((M + 1) * (M + 1)) * (h * h) := by ring
      _ ≤ 4 * ((M + 1) * (M + 1)) * (C * classicalRamsey 3 (2 * k)) :=
        Nat.mul_le_mul_left _ bound
      _ = 4 * ((M + 1) * (M + 1)) * C * classicalRamsey 3 (2 * k) := by ring
      _ ≤ (2 * k) * (2 * k) := small
      _ = _ := by ring
  have lin : (M + 1) * h ≤ k := by
    by_contra! bad
    nlinarith
  rw [Nat.add_mul, one_mul] at lin
  have goal : M * d ≤ k := by
    by_cases hm : M = 0
    · simp [hm]
    have pos : 0 < M * k := Nat.mul_pos (by omega) (by omega)
    have eq : h = d := by
      by_contra ne
      have he : h = k := by unfold h at *; omega
      rw [he] at lin
      omega
    rw [← eq]
    omega
  rw [abs_of_nonneg (show (0 : ℤ) ≤ (classicalRamsey 3 (k + 1) : ℤ) -
    (classicalRamsey 3 k : ℤ) by omega), ← Nat.cast_sub hmono]
  exact_mod_cast goal

end OMA.R_Erdos544_erdos_544_parts_ii_R2_H2_R1
