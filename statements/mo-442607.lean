import Mathlib

/-!
# Two structural facts on the motivic vision of Grothendieck

Source: https://mathoverflow.net/questions/442607
Credit: @Kay0k1

The post asks whether motivic stable homotopy theory does everything that Grothendieck hoped for.  Grothendieck asked
for a semisimple abelian category of pure motives, built from algebraic cycles, and for an abelian category of mixed
motives with non-trivial extensions.  The theorem isolates two formal parts of the answer.

(1) In a (pre)triangulated category, such as the motivic stable homotopy category or a triangulated category of
    motives, every monomorphism splits.
(2) So if an abelian category is equivalent to a triangulated one, all its short exact sequences split.
(3) For example the category of abelian groups is not equivalent to a triangulated category.
    So a triangulated category of motives is not itself the abelian category of mixed motives: some further structure
    (a motivic t-structure) is necessary.
(4) The pure part is unconditional for numerical equivalence (theorem of Jannsen), in the following algebraic form.
    `A` is the ring of correspondences of degree zero of a smooth projective variety with coefficients in `k`.
    `H₀` and `H₁` are its even and odd cohomology for a Weil cohomology with coefficients in `L`.
    `t a` is the intersection number of `a` with the transposed diagonal, so `t (a * b)` is the intersection number of `a`
    with the transpose of `b`.  The hypothesis `ht` is the Lefschetz trace formula.
    The conclusion is that the correspondences modulo numerical equivalence form a semisimple `k`-algebra of finite
    dimension.  No standard conjecture is used.

Varieties, cycles and Weil cohomologies are not formalized.  Part (4) is about the algebraic data listed above.
-/

namespace OMA.S_mo_442607

open CategoryTheory

theorem main :
    -- (1)
    (∀ (T : Type 1) [Category.{0} T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
      [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] (X Y : T) (f : X ⟶ Y), Mono f →
        ∃ r : Y ⟶ X, f ≫ r = 𝟙 X) ∧
    -- (2)
    (∀ (T : Type 1) [Category.{0} T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
      [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] (𝒜 : Type 1) [Category.{0} 𝒜] [Abelian 𝒜],
        Nonempty (𝒜 ≌ T) → ∀ S : ShortComplex 𝒜, S.ShortExact → Nonempty S.Splitting) ∧
    -- (3)
    (∀ (T : Type 1) [Category.{0} T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
      [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T], IsEmpty (ModuleCat.{0} ℤ ≌ T)) ∧
    -- (4)
    (∀ (k L A H₀ H₁ : Type) [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]
      [AddCommGroup H₀] [Module L H₀] [FiniteDimensional L H₀] [AddCommGroup H₁] [Module L H₁] [FiniteDimensional L H₁]
      (ρ₀ : A →+* Module.End L H₀) (ρ₁ : A →+* Module.End L H₁) (t : A →ₗ[k] k)
      (_ht : ∀ a, algebraMap k L (t a) = LinearMap.trace L H₀ (ρ₀ a) - LinearMap.trace L H₁ (ρ₁ a)),
        ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (π : A →ₐ[k] B), Function.Surjective π ∧
          (∀ a, π a = 0 ↔ ∀ b, t (a * b) = 0) ∧ Module.Finite k B ∧ IsSemisimpleRing B) := by
  sorry

end OMA.S_mo_442607
