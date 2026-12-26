import Mathlib

/-
MathOverflow 486036: determine MU_* Q as an MU_* MU comodule for the question mark complex Q, with
cells in dimensions 2, 4, 8 attached by eta and by a lift of nu; the post reports a small
indeterminacy that it cannot resolve.

The statement computes this indeterminacy in the 2-typical model.  Take A = Z[v1, v2] and
G = A[t1, t2] with |v1| = |t1| = 2, |v2| = |t2| = 6 and the Hazewinkel structure maps of BP at 2
  etaR v1 = v1 + 2 t1,   etaR v2 = v2 + 2 t2 - 4 t1^3 - 5 v1 t1^2 - 3 v1^2 t1,
  cop t1 = t1 x 1 + 1 x t1,   cop t2 = t2 x 1 + 1 x t2 + t1 x t1^2 - v1 t1 x t1.
Integer polynomials are treated as functions on integers, which loses nothing.  Elements of
G tensor_A G are functions of (v1, v2, t1, t2, s1, s2), the right factor being evaluated at
(etaR v1, etaR v2, s1, s2).
A coaction on the free A-module with basis a, b, c in degrees 2, 4, 8 is a 3 x 3 matrix over G.
For Q the entries under the diagonal are t1 (detecting eta), v1 t1 + t1^2 (a generator of
Ext^(1,4) = Z/4 at 2, detecting nu) and an unknown s of degree 6.
(1) The structure maps are consistent: etaR and cop satisfy the groupoid identities.
(2) s defines a comodule if and only if s = s0 + m a3 + n d(v2), where s0 = 3 t2 - t1^3 - v1^2 t1,
    a3 = 3 v1^2 t1 + 6 v1 t1^2 + 4 t1^3 = d(v1^3)/2, d = etaR - etaL.
(3) Two of these comodules are isomorphic by a graded A-linear isomorphism over Z (with any signs
    on the diagonal and any lower terms) if and only if m and m' have the same parity.  So the
    indeterminacy is exactly one bit, the class of a3 in Ext^(1,6) = Z/2.
(4) If the diagonal entries may be arbitrary odd integers (units at the prime 2), all of these
    comodules are isomorphic: rescaling the top class by 5 and correcting by v1^2 b changes the bit.

Caveats: this is the integral form of the BP model at 2 in degrees up to 6, not MU_* MU itself.
That Q realizes such a coaction is quoted, not proved, and the value of the bit for the
topological complex Q with its preferred integral generators is not determined here.
-/

namespace OMA.S_mo_486036

/-- Polynomials in v1, v2. -/
abbrev A := ℤ → ℤ → ℤ
/-- Polynomials in v1, v2, t1, t2. -/
abbrev G := ℤ → ℤ → ℤ → ℤ → ℤ
/-- Polynomials in v1, v2, t1, t2, s1, s2: the tensor square of G over A. -/
abbrev GG := ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ

/-- Right unit on v1. -/
def r1 (v1 t1 : ℤ) : ℤ := v1 + 2 * t1
/-- Right unit on v2. -/
def r2 (v1 v2 t1 t2 : ℤ) : ℤ := v2 + 2 * t2 - 4 * t1 ^ 3 - 5 * v1 * t1 ^ 2 - 3 * v1 ^ 2 * t1
/-- Coproduct of t2. -/
def c2 (v1 t1 t2 s1 s2 : ℤ) : ℤ := t2 + s2 + t1 * s1 ^ 2 - v1 * t1 * s1

def etaL (f : A) : G := fun v1 v2 _ _ => f v1 v2
def etaR (f : A) : G := fun v1 v2 t1 t2 => f (r1 v1 t1) (r2 v1 v2 t1 t2)
def cop (x : G) : GG := fun v1 v2 t1 t2 s1 s2 => x v1 v2 (t1 + s1) (c2 v1 t1 t2 s1 s2)
def tens (x y : G) : GG := fun v1 v2 t1 t2 s1 s2 =>
  x v1 v2 t1 t2 * y (r1 v1 t1) (r2 v1 v2 t1 t2) s1 s2

/-- Counital and coassociative coaction, x_i mapping to the sum of g i j tensor x_j. -/
def IsCoaction (g : Fin 3 → Fin 3 → G) : Prop :=
  (∀ i j v1 v2, g i j v1 v2 0 0 = if i = j then 1 else 0) ∧
  (∀ i j, cop (g i j) = ∑ k, tens (g i k) (g k j))

/-- The A-linear map x_i to the sum of f i j x_j commutes with the coactions g and g'. -/
def IsMap (g g' : Fin 3 → Fin 3 → G) (f : Fin 3 → Fin 3 → A) : Prop :=
  ∀ i k, ∑ j, g i j * etaR (f j k) = ∑ j, etaL (f i j) * g' j k

/-- Coaction matrix with entries t1 for eta, v1 t1 + t1^2 for nu, and s. -/
def Q (s : G) : Fin 3 → Fin 3 → G :=
  ![![1, 0, 0], ![fun _ _ t1 _ => t1, 1, 0], ![s, fun v1 _ t1 _ => v1 * t1 + t1 ^ 2, 1]]

/-- The general element of degree 6 in G. -/
def G6 (a b c d e f : ℤ) : G := fun v1 v2 t1 t2 =>
  a * v1 ^ 3 + b * v2 + c * (v1 ^ 2 * t1) + d * (v1 * t1 ^ 2) + e * t1 ^ 3 + f * t2

def s0 : G := fun v1 _ t1 t2 => 3 * t2 - t1 ^ 3 - v1 ^ 2 * t1
def a3 : G := fun v1 _ t1 _ => 3 * v1 ^ 2 * t1 + 6 * v1 * t1 ^ 2 + 4 * t1 ^ 3
def dv2 : G := fun v1 v2 t1 t2 => r2 v1 v2 t1 t2 - v2
/-- The solutions, indexed by two integers. -/
def sol (m n : ℤ) : G := fun v1 v2 t1 t2 =>
  s0 v1 v2 t1 t2 + m * a3 v1 v2 t1 t2 + n * dv2 v1 v2 t1 t2

/-- The general degree preserving A-linear endomorphism matrix which preserves the cell filtration:
diagonal x, y, z and lower entries of degrees 2, 6, 4. -/
def F (x y z k l p q : ℤ) : Fin 3 → Fin 3 → A :=
  ![![fun _ _ => x, 0, 0], ![fun v1 _ => k * v1, fun _ _ => y, 0],
    ![fun v1 v2 => p * v1 ^ 3 + q * v2, fun v1 _ => l * v1 ^ 2, fun _ _ => z]]

theorem main :
    ((∀ v1 v2 t1 t2 s1 s2 : ℤ, r1 (r1 v1 t1) s1 = r1 v1 (t1 + s1) ∧
        r2 (r1 v1 t1) (r2 v1 v2 t1 t2) s1 s2 = r2 v1 v2 (t1 + s1) (c2 v1 t1 t2 s1 s2)) ∧
      (∀ v1 t1 t2 s1 s2 u1 u2 : ℤ,
        c2 v1 (t1 + s1) (c2 v1 t1 t2 s1 s2) u1 u2 =
          c2 v1 t1 t2 (s1 + u1) (c2 (r1 v1 t1) s1 s2 u1 u2)) ∧
      (∀ v1 v2 t1 t2 : ℤ, 2 * a3 v1 v2 t1 t2 = r1 v1 t1 ^ 3 - v1 ^ 3)) ∧
    (∀ a b c d e f : ℤ, IsCoaction (Q (G6 a b c d e f)) ↔ ∃ m n, G6 a b c d e f = sol m n) ∧
    (∀ m n m' n' : ℤ, (∃ x y z k l p q : ℤ, IsUnit x ∧ IsUnit y ∧ IsUnit z ∧
        IsMap (Q (sol m n)) (Q (sol m' n')) (F x y z k l p q)) ↔ m ≡ m' [ZMOD 2]) ∧
    (∀ m n m' n' : ℤ, ∃ x y z k l p q : ℤ, Odd x ∧ Odd y ∧ Odd z ∧
        IsMap (Q (sol m n)) (Q (sol m' n')) (F x y z k l p q)) := by
  sorry

end OMA.S_mo_486036
