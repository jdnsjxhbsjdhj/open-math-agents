import OMAReductions.R_oeis_a237839_R1

/-!
Split H3 interval 104 < n at n = 404.
-/

namespace OMA.R_oeis_a237839_R1_H3_R1

open OMA.S_oeis_a237839

def H1 : Prop :=
  ∀ n : ℕ, 104 < n → n ≤ 404 → ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card ≤
      (4 * n) * ((Finset.Icc n (n ^ 2)).filter
        (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card

def H2 : Prop :=
  ∀ n : ℕ, 404 < n → ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card ≤
      (4 * n) * ((Finset.Icc n (n ^ 2)).filter
        (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card

theorem main : H1 → H2 → OMA.R_oeis_a237839_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 404
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237839_R1_H3_R1
