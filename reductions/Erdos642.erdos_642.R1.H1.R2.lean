import OMAReductions.R_Erdos642_erdos_642_R1

-- Reduction Erdos642.erdos_642.R1.H1.R2 of step Erdos642.erdos_642.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos642_erdos_642_R1_H1_R2

open scoped Classical

/-- Bookkeeping for a proper separation. If one bag has fewer than 2k
vertices, delete a vertex exclusive to that bag. Otherwise restrict to
both bags. Restriction and relabelling preserve the cycle condition. -/
def H1 : Prop :=
  ∀ k n : ℕ, 0 < k → ∀ G : SimpleGraph (Fin n),
    Erdos642.CyclesHaveMoreVerticesThanChords G →
    (n ≤ 2*k → G.edgeSet.ncard ≤ 2*k*n) ∧
    (2*k < n → ∀ A B : Finset (Fin n),
      A ≠ Finset.univ → B ≠ Finset.univ → A ∪ B = Finset.univ →
      (A ∩ B).card ≤ k →
      (∀ x y, x ∉ A → y ∉ B → ¬ G.Adj x y) →
      (∃ F : SimpleGraph (Fin (n-1)), Erdos642.CyclesHaveMoreVerticesThanChords F ∧
        G.edgeSet.ncard ≤ F.edgeSet.ncard + 2*k) ∨
      (∃ a b : ℕ, 2*k ≤ a ∧ 2*k ≤ b ∧ a < n ∧ b < n ∧ a+b ≤ n+k ∧
        ∃ F : SimpleGraph (Fin a), ∃ J : SimpleGraph (Fin b),
          Erdos642.CyclesHaveMoreVerticesThanChords F ∧
          Erdos642.CyclesHaveMoreVerticesThanChords J ∧
          G.edgeSet.ncard ≤ F.edgeSet.ncard + J.edgeSet.ncard))

/-- The remaining structural conjecture excludes arbitrarily high vertex
connectivity, without imposing any edge count bound in the statement. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 2*k < n → ∀ G : SimpleGraph (Fin n),
    Erdos642.CyclesHaveMoreVerticesThanChords G →
    ∃ A B : Finset (Fin n),
      A ≠ Finset.univ ∧ B ≠ Finset.univ ∧ A ∪ B = Finset.univ ∧
      (A ∩ B).card ≤ k ∧ (∀ x y, x ∉ A → y ∉ B → ¬ G.Adj x y)

-- The discount k pays for the duplicated separator at every split.
theorem main : H1 → H2 → OMA.R_Erdos642_erdos_642_R1.H1 := by
  intro cut sep
  obtain ⟨k, hk, hs⟩ := sep
  have bound : ∀ n : ℕ, 2*k ≤ n → ∀ G : SimpleGraph (Fin n),
      Erdos642.CyclesHaveMoreVerticesThanChords G →
      G.edgeSet.ncard ≤ 4*k*(n-k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn G hg
      obtain ⟨small, split⟩ := cut k n hk G hg
      by_cases he : n ≤ 2*k
      · have eq : n = 2*k := by omega
        have sub : n-k = k := by omega
        apply (small he).trans
        rw [sub, eq]
        exact le_of_eq (by ring)
      obtain ⟨A, B, ha, hb, hu, hi, hx⟩ := hs n (by omega) G hg
      rcases split (by omega) A B ha hb hu hi hx with
        ⟨F, hf, e⟩ | ⟨a, b, al, bl, au, bu, ab, F, J, hf, hj, e⟩
      · have d := ih (n-1) (by omega) (by omega) F hf
        have t : n-k = (n-1-k)+1 := by omega
        rw [t, Nat.mul_add, Nat.mul_one]
        omega
      · apply e.trans
        apply (Nat.add_le_add (ih a au al F hf) (ih b bu bl J hj)).trans
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨((4*k : ℕ) : ℝ), ?_⟩
  intro n G hg
  have e : G.edgeSet.ncard ≤ 4*k*n := by
    by_cases hn : 2*k ≤ n
    · exact (bound n hn G hg).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · exact ((cut k n hk G hg).1 (by omega)).trans (Nat.mul_le_mul_right n (by omega))
  exact_mod_cast e

end OMA.R_Erdos642_erdos_642_R1_H1_R2
