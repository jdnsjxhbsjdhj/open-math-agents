import OMAReductions.R_oeis_a269361_R1_H1_R1

/-!
Split tail 8191 < p at p = 9191.
-/

namespace OMA.R_oeis_a269361_R1_H1_R1_H2_R1

open OMA.S_oeis_a269361

def H1 : Prop :=
  ∀ p : ℕ, 8191 < p → p ≤ 9191 → p.Prime → p%4 = 3 →
    (¬ ∃ m : ℕ, Odd m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧ IsFibbinary ((3*p)*m)) →
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 (3*p)

def H2 : Prop :=
  ∀ p : ℕ, 9191 < p → p.Prime → p%4 = 3 →
    (¬ ∃ m : ℕ, Odd m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧ IsFibbinary ((3*p)*m)) →
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 (3*p)

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 9191
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a269361_R1_H1_R1_H2_R1
