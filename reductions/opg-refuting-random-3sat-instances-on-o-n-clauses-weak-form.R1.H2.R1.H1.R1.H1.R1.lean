import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1_H1_R1

open Finset
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → d = 6 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → d = 6 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

theorem main : H1 → H2 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1_H1_R1
