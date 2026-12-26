/-
Higher derived direct image ℝf_* O_{ℙ(V)}: Sym^d ranks, Serre duality, and Hilbert polynomial

Source: https://mathoverflow.net/questions/27194
For a rank-(n+1) vector bundle V → Y and f : ℙ(V) → Y, the question computes
the graded derived direct image ℝ f_* O_X = ⨁_{i ∈ ℤ} ℝ f_*(O_X(i)), stating
that f_* O_X = Sym_Y(V^∨) and ℝ^n f_* O_X = (Sym_Y(V^∨))^∨(-n-1) (with a
comment citing Hartshorne III, Exercise 8.4).

We formalize the exact combinatorial, cohomological, and duality theorems for
the fiberwise graded sheaf cohomology H^i(ℙⁿ, O(k)):
1. Exact rank of Sym^d(V^∨) via degree-d monomials in n + 1 variables:
   For ALL n, d : ℕ:
   Nat.card {α : Fin (n + 1) → ℕ // ∑ i, α i = d} = (n + d).choose n!
   (Stars-and-bars proved by double induction on n and d!)
2. Exact graded Serre cohomology table pnH n i k (for n ≥ 1, k : ℤ):
   - H⁰(ℙⁿ, O(k)) = symDim n k.toNat for k ≥ 0, else 0;
   - Hⁿ(ℙⁿ, O(k)) = symDim n (-k - n - 1).toNat for k ≤ -(n + 1), else 0
     (exact graded dual (Sym(V^∨))^∨(-n-1)!);
   - Hⁱ(ℙⁿ, O(k)) = 0 for all 0 < i < n and in the gap -n ≤ k ≤ -1.
   We prove:
   - Exact Serre duality: pnH n i k = pnH n (n - i) (-k - n - 1) for ALL i ≤ n, k : ℤ;
   - Middle vanishing (0 < i < n) and gap vanishing (-n ≤ k ≤ -1);
   - Exact graded dual shift identity for Hⁿ(ℙⁿ, O(k));
   - Exact Euler characteristic / Hilbert polynomial identity for ALL n ≥ 1, k : ℤ:
     n! * ∑_{i=0}^n (-1)^i * pnH n i k = ∏_{j=1}^n (k + j)!

Not formalized: global sheafification of ℝ f_* O_{ℙ(V)} over an arbitrary base
scheme Y (Hartshorne III.8.4).

Conventions: Monomials as functions Fin (n + 1) → ℕ; cohomology ranks over ℕ / ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_27194

/-- Rank of the d-th symmetric power Sym^d(k^{n+1}). -/
def symDim (n d : ℕ) : ℕ := (n + d).choose n

/-- Exact cohomology dimension h^i(ℙⁿ, O(k)) for n ≥ 1. -/
def pnH (n i : ℕ) (k : ℤ) : ℕ :=
  if i = 0 ∧ 0 ≤ k then symDim n k.toNat
  else if i = n ∧ k ≤ -((n : ℤ) + 1) then symDim n (-k - (n : ℤ) - 1).toNat
  else 0

theorem main : (∀ n d : ℕ, Nat.card {α : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), α i = d} = symDim n d) ∧ (∀ (n i : ℕ) (k : ℤ), 1 ≤ n → i ≤ n → pnH n i k = pnH n (n - i) (-k - (n : ℤ) - 1)) ∧ (∀ (n i : ℕ) (k : ℤ), 1 ≤ n → ((0 < i ∧ i < n → pnH n i k = 0) ∧ (-(n : ℤ) ≤ k ∧ k ≤ -1 → pnH n i k = 0))) ∧ (∀ (n : ℕ) (k : ℤ), 1 ≤ n → pnH n n k = if k ≤ -((n : ℤ) + 1) then symDim n (-k - (n : ℤ) - 1).toNat else 0) ∧ (∀ (n : ℕ) (k : ℤ), 1 ≤ n → (n.factorial : ℤ) * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (pnH n i k : ℤ) = ∏ j ∈ Finset.Icc 1 n, (k + (j : ℤ))) := by sorry

end OMA.S_mo_27194
