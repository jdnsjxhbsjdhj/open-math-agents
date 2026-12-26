/-
Hassett weighted-curve stability and Witten's string equation for psi-classes

Source: https://mathoverflow.net/questions/239639
For Hassett's moduli stack Mbar_{g, A[n]} of weighted stable genus-g curves
with weight vector A = (a_1, ..., a_n) (0 < a_i <= 1, 2g - 2 + sum a_i > 0),
the question asks whether psi_i = c_1(sigma_i^* omega_pi) is nef and big
for every weight vector A (as holds for A = (1, ..., 1)).

We formalize the exact Hassett weight-stability monotonicity and Witten's
string equation (multinomial evaluation) for genus-0 psi-class intersections:
1. Hassett stability monotonicity: given g : Nat and weight vectors
   a b : Fin n -> Q satisfying 0 < b_i <= a_i <= 1 for all i, if
   2 * g - 2 + sum b_i > 0 then 2 * g - 2 + sum a_i > 0; in particular,
   every Hassett-admissible weight vector has an admissible reduction map from
   the unweighted space A = (1, ..., 1) (2 * g - 2 + n > 0).
   Moreover, the weight sum satisfies sum a_i <= n, and for g = 0 the
   existence of an admissible weight vector implies n >= 3.
2. Exact genus-0 psi-class intersection numbers and Witten's string equation:
   for d : List Nat, define
     psiInt d = d.sum.factorial / (d.map Nat.factorial).prod
   (the exact multinomial coefficient int_{Mbar_{0, n}} psi_1^{d_1} ... psi_n^{d_n}
   when sum d_i = n - 3).
   Prove:
   - exactness of division: (d.map Nat.factorial).prod ∣ d.sum.factorial;
   - Witten's string equation: for any d : List Nat,
       psiInt (0 :: d) = (List.range d.length).map (fun i =>
         match d[i]? with
         | some 0 => 0
         | some (m + 1) => psiInt (d.set i m)
         | none => 0) |>.sum
     (Wait: check cleanly on a Fin-indexed vector d : Fin n -> Nat with
     sum d = s + 1:
       psiIntFun (Fin.cons 0 d) = sum_{i : Fin n} if d i = 0 then 0
                                  else psiIntFun (Function.update d i (d i - 1))!)
   - check explicit values: for (0, 0, 0) on Mbar_{0,3}, psiInt = 1;
     for (1, 0, 0, 0) on Mbar_{0,4}, psiInt = 1;
     for (2, 0, 0, 0, 0) on Mbar_{0,5}, psiInt = 1;
     for (1, 1, 0, 0, 0) on Mbar_{0,5}, psiInt = 2.

Not formalized: nefness and bigness of psi_i on Mbar_{g, A[n]} for general
weights A[n] and genus g.

Conventions: Weight vectors take values in Q; psi-class integrals use Nat.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_239639

/-- Multinomial intersection number (sum d_i)! / prod (d_i!) on Mbar_{0, n}. -/
def psiInt {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  (∑ i : Fin n, d i).factorial / ∏ i : Fin n, (d i).factorial

/-- Decrement the i-th exponent by 1 (used in Witten's string equation). -/
def decAt {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update d i (d i - 1)

theorem main : (∀ (g n : ℕ) (a b : Fin n → ℚ), (∀ i, b i ≤ a i) → (∀ i, a i ≤ 1) → (0 < 2 * (g : ℚ) - 2 + ∑ i : Fin n, b i → 0 < 2 * (g : ℚ) - 2 + ∑ i : Fin n, a i ∧ 0 < 2 * (g : ℚ) - 2 + (n : ℚ)) ∧ (g = 0 → 0 < 2 * (g : ℚ) - 2 + ∑ i : Fin n, a i → 3 ≤ n)) ∧ (∀ (n : ℕ) (d : Fin n → ℕ), (∏ i : Fin n, (d i).factorial) ∣ (∑ i : Fin n, d i).factorial) ∧ (∀ (n : ℕ) (d : Fin n → ℕ), 1 ≤ ∑ i : Fin n, d i → psiInt (Fin.cons 0 d) = ∑ i : Fin n, if d i = 0 then 0 else psiInt (decAt d i)) ∧ (psiInt (![0, 0, 0] : Fin 3 → ℕ) = 1 ∧ psiInt (![1, 0, 0, 0] : Fin 4 → ℕ) = 1 ∧ psiInt (![2, 0, 0, 0, 0] : Fin 5 → ℕ) = 1 ∧ psiInt (![1, 1, 0, 0, 0] : Fin 5 → ℕ) = 2) := by sorry

end OMA.S_mo_239639
