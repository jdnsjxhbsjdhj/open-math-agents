import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1

/-!
Split H4 interval 7 ≤ d at d = 307.
-/

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H4_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

def H1 : Prop :=
  ∀ d : ℕ, 7 ≤ d → d ≤ 307 → ¬ ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      (∀ (n : ℕ) (I : Fin (d*n) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) → g (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (1/2:ℚ)*(Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool):ℚ)
        ≤ ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          g (encInst I) = true)).card:ℚ))

def H2 : Prop :=
  ∀ d : ℕ, 307 < d → ¬ ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      (∀ (n : ℕ) (I : Fin (d*n) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) → g (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (1/2:ℚ)*(Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool):ℚ)
        ≤ ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          g (encInst I) = true)).card:ℚ))

theorem main : H1 → H2 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1.H4 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 307
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H4_R1
