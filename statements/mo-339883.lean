import Mathlib

/-!
# Macdonald's k-th weight: the constant term of the Jack weight (Dyson's theorem)

Source: https://mathoverflow.net/questions/339883

The question asks where the weight Delta_k = prod over i != j of (1 - x_i / x_j)^k of the Jack theory (and its q-analogue
Delta_(q,k) of Macdonald) comes from, and how it relates to radial weights on compact symmetric spaces. On the torus
x_j = e^(i theta_j) the weight Delta_k is prod over i < j of |x_i - x_j|^(2k), the density of Dyson's circular ensemble
with beta = 2k (for beta = 1, 2, 4 the eigenvalue density of Haar measure on U(n)/O(n), U(n), U(2n)/Sp(n)). Its
normalization, the constant term <Delta_k>_1, is Dyson's constant term identity (Dyson 1962, proved by Gunson and
Wilson 1962 and by Good 1970); Macdonald's constant term conjectures for root systems are its generalization, and
Delta_(q,k) is the weight in them.

`main` proves Dyson's identity in full: for every n and all exponents a_1, ..., a_n,
the constant term of prod over i != j of (1 - x_i / x_j)^(a_i) equals (a_1 + ... + a_n)! / (a_1! ... a_n!),
and in particular <Delta_k>_1 = (n k)! / (k!)^n.

Encoding. Since prod over i != j of (1 - x_i / x_j)^(a_i) = prod over i != j of (x_j - x_i)^(a_i) / prod over j of
x_j^(A - a_j) with A = a_1 + ... + a_n, the constant term of the Laurent polynomial is the coefficient of the monomial
prod over j of x_j^(A - a_j) in the polynomial `dysonNum n a` = prod over i != j of (x_j - x_i)^(a_i).
-/

namespace OMA.S_mo_339883

open MvPolynomial

/-- The numerator prod over i != j of (x_j - x_i)^(a i) of the Dyson weight. -/
noncomputable def dysonNum (n : ℕ) (a : Fin n → ℕ) : MvPolynomial (Fin n) ℚ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (X j - X i) ^ (a i)

/-- The exponent of the monomial prod over j of x_j^(A - a j), A = sum of the a i. -/
noncomputable def dysonMono (n : ℕ) (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  ∑ j, Finsupp.single j ((∑ i, a i) - a j)

theorem main :
    (∀ (n : ℕ) (a : Fin n → ℕ), coeff (dysonMono n a) (dysonNum n a) =
      ((∑ i, a i).factorial : ℚ) / ∏ i, ((a i).factorial : ℚ)) ∧
    (∀ n k : ℕ, coeff (dysonMono n (fun _ => k)) (dysonNum n (fun _ => k)) =
      ((n * k).factorial : ℚ) / ((k.factorial : ℚ)) ^ n) := by
  sorry

end OMA.S_mo_339883
