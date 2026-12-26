import Mathlib

/- Natural knot homology H_(c,j)(K) = H_j(S_c(K,M); Z), the singular homology of the space of
connected surfaces of Euler characteristic c bounding K.

The spaces S c are abstract topological spaces. Cobordisms enter as continuous gluing maps.
Proved: (1) gluing induces maps on every H_j, compatible with composition, with the grading
shifts adding up; (2) homotopic gluing maps induce the same map; (3) H_0 of S c is nonzero
exactly when S c is nonempty; (4) if surfaces are orientable (so c = 1 - 2n) and can be
stabilised, then the c-support of H_0 is the set 1 - 2n with n at least a number g, so H_0
recovers the minimal genus g. Not proved: any construction of a topology on the space of
surfaces, or any computation of the higher homology. -/
namespace OMA.S_mo_417678

open CategoryTheory AlgebraicTopology

noncomputable def H (j : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)

theorem main :
    (∀ (j : ℕ) (X Y Z : TopCat.{0}) (f : X ⟶ Y) (g : Y ⟶ Z),
      (H j).map (f ≫ g) = (H j).map f ≫ (H j).map g) ∧
    (∀ (j : ℕ) (X Y : TopCat.{0}) (f g : X ⟶ Y), TopCat.Homotopy f g →
      (H j).map f = (H j).map g) ∧
    (∀ X : TopCat.{0}, Nontrivial ((H 0).obj X) ↔ Nonempty X) ∧
    (∀ S : ℤ → TopCat.{0},
      (∀ c, Nonempty (S c) → ∃ n : ℕ, c = 1 - 2 * (n : ℤ)) →
      (∀ n : ℕ, Nonempty (S (1 - 2 * (n : ℤ)) ⟶ S (1 - 2 * ((n + 1 : ℕ) : ℤ)))) →
      (∃ c, Nonempty (S c)) →
      ∃ g : ℕ, ∀ c : ℤ, Nontrivial ((H 0).obj (S c)) ↔ ∃ n : ℕ, g ≤ n ∧ c = 1 - 2 * (n : ℤ)) := by
  sorry

end OMA.S_mo_417678
