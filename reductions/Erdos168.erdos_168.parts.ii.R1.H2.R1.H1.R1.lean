import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → 0 < q → p.Coprime q → q % 2 = 0 →
    (p : ℝ) / (q : ℝ) ≠
      Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → 0 < q → p.Coprime q → q % 2 = 0 →
    (p : ℝ) / (q : ℝ) ≠
      Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1_H1_R1
