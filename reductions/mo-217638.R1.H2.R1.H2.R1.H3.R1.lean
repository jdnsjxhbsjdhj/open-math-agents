import OMAReductions.R_mo_217638_R1_H2_R1_H2_R1
import Mathlib

/-!
Ultraproduct and countable-subfield embedding collapse for `mo-217638.R1.H2.R1.H2.R1.H3`.

- `H1`: For any prime `p`, pair `(d0, n0)` with `1 ≤ d0 < n0`, and degree cutoff `D`,
  the existence of a single (not necessarily countable) prime-to-`p` closed field `M`
  satisfying `C_{3/2}` on `p`-multiple degrees `2 ≤ d ≤ D` in `Nat.sqrt (d ^ 3) + 1` variables
  and admitting an anisotropic degree-`d0` form in `n0` variables produces a countable-field
  chain-continuous invariant `Good` satisfying all five axioms of `mo-217638.R1.H2.R1.H2.R1.H3`.
- `H2`: Existence of a prime `p` and pair `1 ≤ d0 < n0` admitting such a prime-to-`p` closed
  finite-degree `C_{3/2}` model `M` for every degree cutoff `D`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_217638_R1_H2_R1_H2_R1_H3_R1

open MvPolynomial
open scoped Polynomial

/-- Ultraproduct and countable-subfield embedding collapse: a prime-to-`p` closed finite-degree
`C_{3/2}` model with an anisotropic `(d0, n0)` form induces a five-axiom countable-field
invariant `Good`. -/
def H1 : Prop :=
  ∀ p d0 n0 D : ℕ, Nat.Prime p → 1 ≤ d0 → d0 < n0 →
    (∃ (M : Type) (_ : Field M),
      (∀ g : M[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : M, g.eval r = 0) ∧
      (∀ d, 2 ≤ d → d ≤ D → p ∣ d →
        ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) M, f.IsHomogeneous d →
          ∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → M, x ≠ 0 ∧ eval x f = 0) ∧
      (∃ F : MvPolynomial (Fin n0) M, F.IsHomogeneous d0 ∧
        ∀ x : Fin n0 → M, x ≠ 0 → eval x F ≠ 0)) →
    ∃ Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop,
      (∃ (K0 : Type) (_ : Field K0) (_ : Countable K0) (F0 : MvPolynomial (Fin n0) K0),
        F0.IsHomogeneous d0 ∧ Good K0 F0) ∧
      (∀ (K : Type) [Field K] F, Good K F → ∀ x ≠ 0, eval x F ≠ 0) ∧
      (∀ (K : Type) [Field K] [Countable K] F, F.IsHomogeneous d0 → Good K F →
        ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
          ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
            (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F)) ∧
      (∀ (L : Type) [Field L] [Countable L]
        (G : ℕ → Type) [∀ m, Field (G m)] [∀ m, Countable (G m)]
        (s : ∀ m, G m →+* G (m + 1)) (ι : ∀ m, G m →+* L),
        (∀ m, (ι (m + 1)).comp (s m) = ι m) → (∀ x : L, ∃ m y, ι m y = x) →
        ∀ F : ∀ m, MvPolynomial (Fin n0) (G m), (F 0).IsHomogeneous d0 →
        (∀ m, map (s m) (F m) = F (m + 1)) → (∀ m, Good (G m) (F m)) →
        Good L (map (ι 0) (F 0))) ∧
      (∀ (K : Type) [Field K] [Countable K] F, F.IsHomogeneous d0 →
        (∀ g : K[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : K, g.eval r = 0) →
        Good K F → ∀ d, 2 ≤ d → d ≤ D → p ∣ d → let N := Nat.sqrt (d ^ 3) + 1
        ∀ f : MvPolynomial (Fin N) K, f.IsHomogeneous d → Irreducible f →
          (∀ x ≠ 0, eval x f ≠ 0) →
          ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
            (∃ x : Fin N → L, x ≠ 0 ∧ eval x (map φ f) = 0) ∧ Good L (map φ F))

/-- Existence of a prime `p` and fixed non-`C_1` pair `(d0, n0)` admitting a prime-to-`p` closed
field satisfying `C_{3/2}` on `p`-multiple degrees up to `D` with an anisotropic `(d0, n0)` form
for every cutoff `D`. -/
def H2 : Prop :=
  ∃ p d0 n0 : ℕ, Nat.Prime p ∧ 1 ≤ d0 ∧ d0 < n0 ∧
    ∀ D : ℕ, ∃ (M : Type) (_ : Field M),
      (∀ g : M[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : M, g.eval r = 0) ∧
      (∀ d, 2 ≤ d → d ≤ D → p ∣ d →
        ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) M, f.IsHomogeneous d →
          ∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → M, x ≠ 0 ∧ eval x f = 0) ∧
      (∃ F : MvPolynomial (Fin n0) M, F.IsHomogeneous d0 ∧
        ∀ x : Fin n0 → M, x ≠ 0 → eval x F ≠ 0)

theorem main : H1 → H2 → OMA.R_mo_217638_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  rcases h2 with ⟨p, d0, n0, hp, hd0, hlt, hfam⟩
  exact ⟨p, d0, n0, hp, hd0, hlt, fun D => h1 p d0 n0 D hp hd0 hlt (hfam D)⟩

end OMA.R_mo_217638_R1_H2_R1_H2_R1_H3_R1
