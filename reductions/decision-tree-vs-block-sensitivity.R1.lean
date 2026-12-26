import OMAStatements.S_decision_tree_vs_block_sensitivity

/-
Reduction of `decision-tree-vs-block-sensitivity` (`D(f) ≤ C * bs(f)^2`) to normalized,
all-influential Boolean functions (eliminating dummy variables and normalizing `f(0^m) = false`):
- `H1`: Every Boolean function `f : (Fin n → Bool) → Bool` reduces to an all-influential,
  zero-preserving function `g : (Fin m → Bool) → Bool` with `D f ≤ D g` and `bs g ≤ bs f`.
- `H2`: The quadratic bound `D g ≤ C * bs g ^ 2` restricted to zero-preserving,
  all-influential Boolean functions.
-/

namespace OMA.R_decision_tree_vs_block_sensitivity_R1

open OMA.S_decision_tree_vs_block_sensitivity

def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
      g (fun _ => false) = false ∧
      (∀ i : Fin m, ∃ x : Fin m → Bool, g (flip x {i}) ≠ g x) ∧
      D f ≤ D g ∧ bs g ≤ bs f

def H2 : Prop :=
  ∃ C : ℕ, ∀ (m : ℕ) (g : (Fin m → Bool) → Bool),
    g (fun _ => false) = false →
    (∀ i : Fin m, ∃ x : Fin m → Bool, g (flip x {i}) ≠ g x) →
    D g ≤ C * bs g ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_decision_tree_vs_block_sensitivity.main := by
  intro h1 h2
  rcases h2 with ⟨C, hC⟩
  refine ⟨C, fun n f => ?_⟩
  rcases h1 n f with ⟨m, g, hg0, hinf, hD, hbs⟩
  have h1g : D g ≤ C * bs g ^ 2 := hC m g hg0 hinf
  have h2g : C * bs g ^ 2 ≤ C * bs f ^ 2 :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbs 2)
  exact Nat.le_trans hD (Nat.le_trans h1g h2g)

end OMA.R_decision_tree_vs_block_sensitivity_R1
