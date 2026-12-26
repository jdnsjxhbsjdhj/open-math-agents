import Mathlib

/-!
# The decomposition theorem over a general base, from relative hard Lefschetz

Source: https://mathoverflow.net/questions/405037

The question asks whether, for a projective morphism f : X → Y over a more general base Y, the complex
Rf_* Q_l[d] is the direct sum of its shifted perverse cohomology sheaves (semisimplicity of the summands is
known to fail, for instance over Spec C[[T]]). main isolates the part of the theorem that is independent of
the base: this is Deligne's splitting criterion, proved here in an arbitrary triangulated category C with an
arbitrary t-structure t. If K has cohomology only in degrees -n, ..., n and for every i ≥ 0 there is a map
K ⟶ K[2i] inducing an isomorphism H^(-i)(K) ≅ H^i(K), then K ≅ ⨁ H^i(K)[-i].

For C the constructible derived category of any base Y with its perverse t-structure, K = Rf_* Q_l[d] and the
map K ⟶ K[2i] the i-th power of the Chern class of a relatively ample line bundle, the hypothesis is the
relative hard Lefschetz theorem and the conclusion is the asked decomposition. The object H^i(K)[-i] is written
as the truncation of K to the single degree i, and H^(-i) of a map is its truncation to degree -i.
-/

namespace OMA.S_mo_405037

open CategoryTheory Limits Triangulated Pretriangulated

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (t : TStructure C) (K : C) (n : ℕ), t.IsGE K (-n) → t.IsLE K n →
    (∀ i : ℕ, ∃ ℓ : K ⟶ K⟦(2 * i : ℤ)⟧, IsIso ((t.truncGELE (-i) (-i)).map ℓ)) →
    Nonempty (K ≅ ⨁ fun i : Finset.Icc (-n : ℤ) n => (t.truncGELE i i).obj K) := by
  sorry

end OMA.S_mo_405037
