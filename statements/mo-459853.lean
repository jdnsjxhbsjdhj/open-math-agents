import Mathlib

namespace OMA.S_mo_459853

open Polynomial Filter Topology

/- n points moving on the affine line, depending polynomially on the parameter t, pairwise
   distinct as functions of t. Points i and j are close to order k if their difference is
   divisible by t^k. -/
def Close {n : ℕ} (x : Fin n → ℂ[X]) (k : ℕ) (i j : Fin n) : Prop := X ^ k ∣ x i - x j

/- The position of point i on the screen of order k centred at point b. -/
noncomputable def screen {n : ℕ} (x : Fin n → ℂ[X]) (k : ℕ) (b i : Fin n) : ℂ :=
  (x i - x b).coeff k

theorem main :
    ∀ (n : ℕ) (x : Fin n → ℂ[X]), Function.Injective x →
      ((∀ k, Equivalence (Close x k)) ∧ (∀ i j, Close x 0 i j) ∧
        (∀ k i j, Close x (k + 1) i j → Close x k i j) ∧
        (∃ N, ∀ i j, Close x N i j → i = j)) ∧
      (∀ k b i j, Close x k b i → Close x k b j →
        (screen x k b i = screen x k b j ↔ Close x (k + 1) i j)) ∧
      (∀ k b c i, screen x k c i = screen x k b i - screen x k b c) ∧
      (∀ k b i, Close x k b i →
        Tendsto (fun t : ℂ => (x i - x b).eval t / t ^ k) (𝓝[≠] 0) (𝓝 (screen x k b i))) ∧
      (∀ S : Finset (Fin n), 1 < S.card →
        ∃! k, (∀ i ∈ S, ∀ j ∈ S, Close x k i j) ∧ ∃ i ∈ S, ∃ j ∈ S, ¬ Close x (k + 1) i j) := by
  sorry

end OMA.S_mo_459853
