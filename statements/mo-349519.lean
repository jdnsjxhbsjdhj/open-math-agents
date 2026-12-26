import Mathlib

/-!
# Strong exceptional collections of line bundles on products of projective spaces

Source: https://mathoverflow.net/questions/349519

The post asks which varieties are known to have strong full exceptional collections, and stresses the difference between
exceptional and strong exceptional collections. This file treats line bundles on products of projective spaces.

Setting. X is the product of projective spaces of dimensions n i, for i in a finite type ι, over a field. A line bundle on X
is given by its multidegree D. Its cohomology in degree q has a basis of Laurent monomials (Serre, and the Kuenneth
formula): the exponents have sum D i in the i-th group of n i + 1 variables, in each group they are all nonnegative or all
negative, and q is the sum of the n i over the groups with negative exponents. `H n D q` is this set of exponents.
The space Ext^q(O(D), O(E)) is the cohomology of O(E - D) in degree q, so it vanishes if and only if `H n (E - D) q` is
empty.

`main` states:
1. Ext^q(O(D), O(D)) is one dimensional for q = 0 and zero for q > 0, so each line bundle is exceptional.
2. On the projective space of dimension N, every exceptional collection of line bundles is strong, has at most N + 1
   members, and if it has N + 1 members it is O(c), O(c+1), ..., O(c+N). These collections are strong exceptional.
3. On the product, the line bundles with 0 ≤ D i ≤ n i, in any order in which the total degree does not decrease, are a strong
   exceptional collection. Their number is the product of the n i + 1, which is the rank of the Grothendieck group of X.
4. On the product of two projective lines, O, O(0,1), O(1,k), O(1,k+1) is an exceptional collection for every integer k. It
   is strong if and only if k ≥ 0.
-/

namespace OMA.S_mo_349519

/-- Exponents of the monomial basis of the cohomology in degree `q` of the line bundle of multidegree `D`. -/
def H {ι : Type} [Fintype ι] (n : ι → ℕ) (D : ι → ℤ) (q : ℕ) : Set ((i : ι) → Fin (n i + 1) → ℤ) :=
  {e | (∀ i, ∑ j, e i j = D i) ∧ (∀ i, (∀ j, 0 ≤ e i j) ∨ (∀ j, e i j < 0)) ∧ ∑ i, (if e i 0 < 0 then n i else 0) = q}

/-- The line bundles of multidegrees `a 0`, `a 1`, ... form an exceptional collection: no Ext from right to left. -/
def Exceptional {ι : Type} [Fintype ι] (n : ι → ℕ) {m : ℕ} (a : Fin m → ι → ℤ) : Prop :=
  ∀ i j, i < j → ∀ q, H n (a i - a j) q = ∅

/-- The collection is strong exceptional: moreover there are no Ext groups of positive degree. -/
def Strong {ι : Type} [Fintype ι] (n : ι → ℕ) {m : ℕ} (a : Fin m → ι → ℤ) : Prop :=
  Exceptional n a ∧ ∀ i j q, 0 < q → H n (a j - a i) q = ∅

theorem main :
    -- 1. line bundles are exceptional objects
    (∀ (ι : Type) [Fintype ι] (n : ι → ℕ), H n 0 0 = {0} ∧ ∀ q, 0 < q → H n 0 q = ∅) ∧
    -- 2. projective space
    (∀ N : ℕ, (∀ (m : ℕ) (a : Fin m → Unit → ℤ), Exceptional (fun _ => N) a →
        Strong (fun _ => N) a ∧ m ≤ N + 1 ∧ (m = N + 1 → ∃ c : ℤ, ∀ j, a j () = c + (j : ℕ))) ∧
      ∀ c : ℤ, Strong (fun _ => N) (fun (j : Fin (N + 1)) (_ : Unit) => c + ((j : ℕ) : ℤ))) ∧
    -- 3. products of projective spaces
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ι → ℕ),
      (∀ D ∈ Fintype.piFinset (fun i => Finset.Icc (0 : ℤ) (n i)), ∀ E ∈ Fintype.piFinset (fun i => Finset.Icc (0 : ℤ) (n i)),
        (D ≠ E → ∑ i, D i ≤ ∑ i, E i → ∀ q, H n (D - E) q = ∅) ∧ ∀ q, 0 < q → H n (E - D) q = ∅) ∧
      (Fintype.piFinset (fun i => Finset.Icc (0 : ℤ) (n i))).card = ∏ i, (n i + 1)) ∧
    -- 4. exceptional collections on the product of two lines that are not strong
    (∀ k : ℤ, Exceptional (fun _ : Fin 2 => 1) ![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] ∧
      (Strong (fun _ : Fin 2 => 1) ![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] ↔ 0 ≤ k)) := by
  sorry

end OMA.S_mo_349519
