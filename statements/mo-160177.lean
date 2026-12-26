import Mathlib

/-!
# Geometric engineering of SU(n + 1) from a chain of n spheres

Source: https://mathoverflow.net/questions/160177
Credit: @Kay0k1

The post asks what geometric engineering is: what is done, and which mathematics is used.  main proves the mathematical core of the
basic example.  Type IIA string theory on a surface with an A_n singularity gives a gauge theory with gauge group SU(n + 1).

* The resolved surface contains n spheres C_0, ..., C_{n-1} in a chain.  Each has self-intersection -2, and neighbours meet once.
  inter is the intersection form on their integer combinations.
* A D2-brane can be wrapped on a class of self-intersection -2, which is the class of a sphere.  It gives a charged vector particle,
  a W-boson, whose mass is proportional to the absolute value of the area of the class.
* chain i j is C_i + ... + C_{j-1} if i < j, and minus the class chain j i if j < i.
* The sizes of the spheres are written as differences of n + 1 real numbers a_0, ..., a_n: the area of C_k is a_k - a_{k+1}.
-/

namespace OMA.S_mo_160177

/-- The intersection form of a chain of n spheres of self-intersection -2. -/
def inter {n : ℕ} (v w : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, v i * w j * (if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0)

/-- The class C_i + ... + C_{j-1} for i < j, and its negative for the pair (j, i). -/
def chain {n : ℕ} (i j : Fin (n + 1)) : Fin n → ℤ := fun k =>
  if i.val ≤ k.val ∧ k.val < j.val then 1 else if j.val ≤ k.val ∧ k.val < i.val then -1 else 0

/-- The area of a class, if the area of C_k is a_k - a_{k+1}. -/
def area {n : ℕ} (a : Fin (n + 1) → ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ k : Fin n, (v k : ℝ) * (a k.castSucc - a k.succ)

theorem main :
    ∀ n : ℕ,
    -- the intersection form is even and negative definite, so the spheres can be shrunk together to a point
    (∀ v : Fin n → ℤ, v ≠ 0 → inter v v < 0 ∧ Even (inter v v)) ∧
    -- the classes of self-intersection -2 are the chains and their negatives
    (∀ v : Fin n → ℤ, inter v v = -2 ↔ ∃ i j, i ≠ j ∧ v = chain i j) ∧
    -- there are n (n + 1) of them, and with the n fields from the spheres themselves they fill the Lie algebra of SU(n + 1)
    {v : Fin n → ℤ | inter v v = -2}.ncard = n * (n + 1) ∧
    n + {v : Fin n → ℤ | inter v v = -2}.ncard =
      Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ) ∧
    -- the mass formula: the particle for (i, j) has the mass of the W-boson of SU(n + 1) broken by the eigenvalues a
    (∀ (a : Fin (n + 1) → ℝ) (i j : Fin (n + 1)), area a (chain i j) = a i - a j) ∧
    -- if all spheres have positive area, all these particles are massive and only n photons remain massless
    (∀ a : Fin (n + 1) → ℝ, (∀ k : Fin n, 0 < a k.castSucc - a k.succ) →
      ∀ v : Fin n → ℤ, inter v v = -2 → area a v ≠ 0) := by
  sorry

end OMA.S_mo_160177
