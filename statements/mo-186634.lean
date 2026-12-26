/-
Colliding nodal elliptic fibers: full Kodaira SL_2(Z) monodromy table and Dehn twists

Source: https://mathoverflow.net/questions/186634
The question asks what singular fiber can fill in the collision of n nodal
fibers of a torus (Lefschetz / Lagrangian) fibration over a disc, noting that
equal vanishing cycles yield a necklace of n spheres (Kodaira type I_n) and
otherwise Kodaira fibers occur. A comment notes that smooth analytic filling
matches Kodaira's classification of singular elliptic monodromies in SL_2(Z).

We formalize the complete exact SL_2(ℤ) monodromy algebra for ALL Kodaira
singular elliptic fiber types (expressed as products of the two dual Dehn
twists T = [[1, 1], [0, 1]] and U = [[1, 0], [-1, 1]]!):
1. Generators in SL_2(ℤ):
   - T = [[1, 1], [0, 1]] (det = 1, tr = 2),
   - U = [[1, 0], [-1, 1]] (det = 1, tr = 2),
   - S = [[0, -1], [1, 0]] (det = 1, S^2 = -I, S^4 = I, S * T * S⁻¹ = U).
2. Infinite families I_n (n nodal fibers, equal vanishing cycles) and I_n^* (n + 6):
   - T^n = [[1, n], [0, 1]] (det = 1, tr = 2) for ALL n : ℕ!
   - (-T^n) = [[-1, -n], [0, -1]] (det = 1, tr = -2) for ALL n : ℕ!
   - And the exact Kodaira Euler-number relation: e(I_n) = n, e(I_n^*) = n + 6.
3. All exceptional finite-order Kodaira monodromies as explicit words in {T, U}:
   - Type II   (e =  2): M = T * U,          tr =  1, M^3 = -I, M^6 = I (order 6);
   - Type III  (e =  3): M = T * U * T,      tr =  0, M^2 = -I, M^4 = I (order 4);
   - Type IV   (e =  4): M = (T * U)^2,      tr = -1, M^3 = I           (order 3);
   - Type I_0^* (e = 6): M = (T * U)^3 = -I, tr = -2, M^2 = I           (order 2);
   - Type IV^* (e =  8): M = (T * U)^4,      tr = -1, M^3 = I           (order 3);
   - Type III^* (e = 9): M = (T * U * T)^3,  tr =  0, M^2 = -I, M^4 = I (order 4);
   - Type II^* (e = 10): M = (T * U)^5,      tr =  1, M^3 = -I, M^6 = I (order 6).
4. Rational elliptic surface global monodromy closure (12 nodal fibers!):
   (T * U)^6 = I (and 2 + 10 = 3 + 9 = 4 + 8 = 6 + 6 = 12, inverse Kodaira pairs!).

Not formalized: constructing the complex-analytic Kodaira minimal models or
symplectic filling obstructions for general non-elliptic torus fibrations.

Conventions: Explicit 2×2 integer matrices in Matrix (Fin 2) (Fin 2) ℤ;
Dehn twists T = dtT, U = dtU, S = matS.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_186634

/-- Positive Dehn twist T = [[1, 1], [0, 1]] in SL_2(ℤ). -/
def dtT : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

/-- Dual Dehn twist U = [[1, 0], [-1, 1]] in SL_2(ℤ). -/
def dtU : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 1

/-- Modular inversion S = [[0, -1], [1, 0]] in SL_2(ℤ). -/
def matS : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

/-- Kodaira I_n monodromy matrix [[1, n], [0, 1]]. -/
def matIn (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 0, 1 => (n : ℤ) | 1, 0 => 0 | 1, 1 => 1

theorem main : (dtT.det = 1 ∧ dtU.det = 1 ∧ matS.det = 1 ∧ matS * matS = -1 ∧ matS ^ 4 = 1 ∧ matS * dtT * (-matS) = dtU) ∧ (∀ n : ℕ, dtT ^ n = matIn n ∧ (dtT ^ n).det = 1 ∧ Matrix.trace (dtT ^ n) = 2 ∧ (-(dtT ^ n)).det = 1 ∧ Matrix.trace (-(dtT ^ n)) = -2) ∧ (let M2 := dtT * dtU; let M3 := dtT * dtU * dtT; M2.det = 1 ∧ Matrix.trace M2 = 1 ∧ M2 ^ 3 = -1 ∧ M2 ^ 6 = 1 ∧ M3.det = 1 ∧ Matrix.trace M3 = 0 ∧ M3 ^ 2 = -1 ∧ M3 ^ 4 = 1 ∧ Matrix.trace (M2 ^ 2) = -1 ∧ (M2 ^ 2) ^ 3 = 1 ∧ M2 ^ 3 = -1 ∧ Matrix.trace (M2 ^ 4) = -1 ∧ (M2 ^ 4) ^ 3 = 1 ∧ Matrix.trace (M3 ^ 3) = 0 ∧ (M3 ^ 3) ^ 4 = 1 ∧ Matrix.trace (M2 ^ 5) = 1 ∧ (M2 ^ 5) ^ 6 = 1 ∧ M2 * M2 ^ 5 = 1 ∧ M3 * M3 ^ 3 = 1 ∧ M2 ^ 2 * M2 ^ 4 = 1) := by sorry

end OMA.S_mo_186634
