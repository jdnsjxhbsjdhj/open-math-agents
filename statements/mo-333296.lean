import Mathlib

/-!
# The Vogan variety of GL_n: nilpotent, linear, stable under the centralizer; two orbits for GL_2

Source: https://mathoverflow.net/questions/333296

The post recalls the conjectures of Adams-Barbasch-Vogan and Soergel for real groups, which describe
representations through equivariant perverse sheaves on a variety with the same orbit structure as the
space of Langlands parameters, and asks what the analogues are in the non-Archimedean setting.

The analogue proposed by Vogan replaces that variety, for a fixed infinitesimal parameter, by the
prehomogeneous space V = { x : Ad(s) x = q x } inside the dual Lie algebra, acted on by the centralizer
H of s; here s is the image of Frobenius and q is the cardinality of the residue field. Irreducible
representations with this infinitesimal parameter correspond to H-equivariant simple perverse sheaves
on V. main proves the basic structure of this space for the dual group GL_n, over any field K.

InVogan s q x is the condition s * x = q • (x * s), that is, s x s⁻¹ = q x written without inverses.

(1) If s is invertible, q is not zero and q ^ k is not 1 for 1 ≤ k ≤ n, every x in V is nilpotent:
    x ^ n = 0. So V lies in the nilpotent cone, and its points are the monodromy operators of the
    Weil-Deligne parameters with Frobenius image s.
(2) V is a linear subspace, and it is stable under conjugation by every invertible g commuting with s.
(3) The first example: n = 2 and s = diag(q, 1), with q, q - 1 and q ^ 2 - 1 not zero. Then V is the
    line of matrices with only the upper right entry, and any two nonzero points of V are conjugate
    under the centralizer of s. So there are exactly two orbits, the origin and its complement, in
    agreement with the two irreducible representations of GL_2 of a local field with this infinitesimal
    parameter (a character and a twist of the Steinberg representation).

Scope: perverse sheaves, representations of p-adic groups, the Langlands correspondence and the
conjectural equivalences of categories are NOT formalized. Only the linear algebra of the space V for
GL_n is stated.
-/

namespace OMA.S_mo_333296

/-- x lies in the Vogan variety of (s, q): conjugation by s multiplies x by q. -/
def InVogan {n : ℕ} {K : Type} [Field K] (s : Matrix (Fin n) (Fin n) K) (q : K)
    (x : Matrix (Fin n) (Fin n) K) : Prop :=
  s * x = q • (x * s)

theorem main :
    ∀ (K : Type) [Field K],
      -- (1) the points of the Vogan variety are nilpotent
      (∀ (n : ℕ) (s x : Matrix (Fin n) (Fin n) K) (q : K), IsUnit s → q ≠ 0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ n → q ^ k ≠ 1) → InVogan s q x → x ^ n = 0) ∧
      -- (2) it is a linear subspace, stable under the centralizer of s
      (∀ (n : ℕ) (s : Matrix (Fin n) (Fin n) K) (q : K),
        InVogan s q 0 ∧
        (∀ x y : Matrix (Fin n) (Fin n) K, InVogan s q x → InVogan s q y → InVogan s q (x + y)) ∧
        (∀ (c : K) (x : Matrix (Fin n) (Fin n) K), InVogan s q x → InVogan s q (c • x)) ∧
        (∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (x : Matrix (Fin n) (Fin n) K),
          Commute (g : Matrix (Fin n) (Fin n) K) s → InVogan s q x →
          InVogan s q ((g : Matrix (Fin n) (Fin n) K) * x *
            ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)))) ∧
      -- (3) GL_2 with s = diag(q, 1): a line with two orbits
      (∀ q : K, q ≠ 0 → q ≠ 1 → q ^ 2 ≠ 1 →
        (∀ x : Matrix (Fin 2) (Fin 2) K,
          InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q x ↔
            (x 0 0 = 0 ∧ x 1 0 = 0 ∧ x 1 1 = 0)) ∧
        (∀ x y : Matrix (Fin 2) (Fin 2) K,
          InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q x →
          InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q y →
          x ≠ 0 → y ≠ 0 →
          ∃ g : (Matrix (Fin 2) (Fin 2) K)ˣ,
            Commute (g : Matrix (Fin 2) (Fin 2) K) (Matrix.diagonal ![q, 1]) ∧
            (g : Matrix (Fin 2) (Fin 2) K) * x *
              ((g⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) = y)) := by
  sorry

end OMA.S_mo_333296
