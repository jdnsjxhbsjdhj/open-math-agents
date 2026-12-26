import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1
import Mathlib

-- Reduction wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2.R2 of step wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2

open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

/-- The arithmetic input, in the form of Corollary 1.2 of Alpöge, Bhargava,
Ho and Shnidman (doi 10.1007/s00222-025-01392-3). The distinguished
variable is indexed by none. No algorithm for finding the polynomial
uniformly in the field is needed. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (r : ℕ) (P : MvPolynomial (Option (Fin r)) (𝓞 K)),
      ∀ a : 𝓞 K, (∃ z : ℤ, (z : 𝓞 K) = a) ↔
        ∃ y : Fin r → 𝓞 K, MvPolynomial.eval (fun j : Option (Fin r) => Option.elim j a y) P = 0

/-- Compile a polynomial with an arbitrary fixed existential restriction
on each variable. The compiler need not know what set the restriction
defines. Invalid exponent lists must still be rejected. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ)
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K))
    (r : ℕ) (P : MvPolynomial (Option (Fin r)) (𝓞 K)),
    ∃ φ : PolynomialInput 1 → PolynomialInput degree,
      Computable φ ∧ ∀ input : PolynomialInput 1,
        ((∀ m ∈ input.2, m.1.length = input.1) ∧
          ∃ x : Fin input.1 → 𝓞 K,
            (∀ i, ∃ y : Fin r → 𝓞 K,
              MvPolynomial.eval (fun j : Option (Fin r) => Option.elim j (x i) y) P = 0) ∧
            (input.2.map (fun m =>
              (m.2 0 : 𝓞 K) * ∏ i : Fin input.1, x i ^ m.1.getD i.val 0)).sum = 0) ↔
        HasIntegralSolution basis (φ input)

lemma eval_cast (K : Type) [Field K] [NumberField K] {n : ℕ}
    (z : Fin n → ℤ) (l : List (List ℕ × (Fin 1 → ℤ))) :
    (l.map (fun m =>
      (m.2 0 : 𝓞 K) * ∏ i : Fin n, (z i : 𝓞 K) ^ m.1.getD i.val 0)).sum =
    (((l.map (fun m =>
      m.2 0 * ∏ i : Fin n, z i ^ m.1.getD i.val 0)).sum : ℤ) : 𝓞 K) := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    <;> rfl

theorem main : H1 → H2 → OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1.H2 := by
  intro arithmetic compile K _ _ degree basis
  obtain ⟨r, P, hP⟩ := arithmetic K
  obtain ⟨φ, hφ, spec⟩ := compile K degree basis r P
  refine ⟨φ, hφ, ?_⟩
  intro input
  rw [← spec input]
  constructor
  · rintro ⟨hlen, z, hz⟩
    refine ⟨hlen, fun i => (z i : 𝓞 K), fun i => (hP _).mp ⟨z i, rfl⟩, ?_⟩
    rw [eval_cast K z input.2, hz, Int.cast_zero]
  · rintro ⟨hlen, x, hx, he⟩
    have lifts : ∀ i, ∃ z : ℤ, (z : 𝓞 K) = x i :=
      fun i => (hP (x i)).mpr (hx i)
    choose z hz using lifts
    have eqx : (fun i => (z i : 𝓞 K)) = x := funext hz
    rw [← eqx] at he
    rw [eval_cast K z input.2, Int.cast_eq_zero] at he
    exact ⟨hlen, z, he⟩

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2
