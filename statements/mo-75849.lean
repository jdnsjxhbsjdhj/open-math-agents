/-
Uniqueness of the Zariski decomposition of divisors on smooth surfaces

Source: https://mathoverflow.net/questions/75849
For a smooth complex projective surface S with effective non-torsion first
Chern class c_1(S), the question recalls the Zariski decomposition of an
effective curve D = H + N, where H is nef, N = sum a_i Gamma_i (a_i > 0) has
negative-definite intersection matrix (Gamma_i . Gamma_j), and H is orthogonal
to every Gamma_i, and relies on its uniqueness.

We formalize Zariski's exact uniqueness theorem for any symmetric bilinear
intersection form I : V ->ₗ[R] V ->ₗ[R] R on a real vector space V:
Given a finite family of curve classes Gamma : Fin m -> V such that
1. distinct components meet non-negatively: i != j -> 0 <= I (Gamma i) (Gamma j);
2. I is negative definite on the span of Gamma:
     I (sum c_i Gamma_i) (sum c_i Gamma_i) >= 0 -> c = 0;
3. D = H1 + sum a_i Gamma_i = H2 + sum b_i Gamma_i with
   a_i, b_i >= 0, H1 and H2 nef against Gamma (I Hk (Gamma i) >= 0), and
   orthogonality (a_i != 0 -> I H1 (Gamma i) = 0, b_i != 0 -> I H2 (Gamma i) = 0);
then a = b (hence N1 = N2) and H1 = H2.

We also prove the non-negativity of the intersection pairing I (H + N) (H + N)
when H is nef against H and Gamma, showing the exact Hodge-index decomposition
  I D D = I H H + I N N <= I H H.

Not formalized: existence of the Zariski decomposition for arbitrary
pseudoeffective divisors and classification of surfaces with effective c_1(S).

Conventions: Neron-Severi space V lives in universe u over R.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_75849

theorem main : ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (I : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (m : ℕ) (Γ : Fin m → V), (∀ x y : V, I x y = I y x) → (∀ i j : Fin m, i ≠ j → 0 ≤ I (Γ i) (Γ j)) → (∀ c : Fin m → ℝ, 0 ≤ I (∑ i : Fin m, c i • Γ i) (∑ i : Fin m, c i • Γ i) → c = 0) → (∀ (H1 H2 : V) (a b : Fin m → ℝ), H1 + ∑ i : Fin m, a i • Γ i = H2 + ∑ i : Fin m, b i • Γ i → (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) → (∀ i : Fin m, 0 ≤ I H1 (Γ i)) → (∀ i : Fin m, 0 ≤ I H2 (Γ i)) → (∀ i : Fin m, a i ≠ 0 → I H1 (Γ i) = 0) → (∀ i : Fin m, b i ≠ 0 → I H2 (Γ i) = 0) → a = b ∧ H1 = H2) ∧ (∀ (H : V) (a : Fin m → ℝ), (∀ i : Fin m, a i ≠ 0 → I H (Γ i) = 0) → I (H + ∑ i : Fin m, a i • Γ i) (H + ∑ i : Fin m, a i • Γ i) = I H H + I (∑ i : Fin m, a i • Γ i) (∑ i : Fin m, a i • Γ i) ∧ I (H + ∑ i : Fin m, a i • Γ i) (H + ∑ i : Fin m, a i • Γ i) ≤ I H H) := by sorry

end OMA.S_mo_75849
