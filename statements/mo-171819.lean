import Mathlib

/-!
# Vanishing of H^2 with torsion coefficients on open affine surfaces

Source: https://mathoverflow.net/questions/171819
Credit: @Kay0k1

For a smooth projective surface S over an algebraically closed field and an open affine U in S, the post
asks when H^2(U, F) vanishes for F = the dual of A[l^n] twisted by 2, A an abelian scheme, and proposes to
remove from S curves generating Pic(S)/l^n and Br(S)[l^n], in view of the Kummer sequence.  The first
three parts below are proved for cohomology of abelian sheaves on an arbitrary site, so for the small
etale site; the fourth is about function fields.

1. Kummer criterion.  If 0 -> M -> G -> G -> 0 is exact with the map G -> G multiplication by m, then
   H^2(M) = 0 iff H^1(G)/m = 0 and H^2(G)[m] = 0.  With M = mu_m and G = G_m, this is
   Pic(U)/m = 0 and Br(U)[m] = 0.
2. Obstruction.  If in addition H^2(S, G) -> H^2(U, G) is injective, as for G_m and a dense open U of a
   regular S, and H^2(S, G) has a nonzero element killed by m, then H^2(U, M) is not zero.  So classes in
   Br(S)[l^n] can not be removed by shrinking U: Br(S)[l] = 0 is necessary.
3. Passage from l to l^n.  If F_1, F_2, ... are linked by exact sequences 0 -> F_1 -> F_(n+1) -> F_n -> 0,
   as for F_n = A[l^n] and its twisted duals, and H^3(F_1) = 0, as on affine surfaces, then
   H^2(F_n) = 0 iff H^2(F_1) = 0, for each n >= 1.
4. Removing more curves can create classes.  H^2(A^2, mu_l) = 0, but after removing the two axes the
   units x and y define the cyclic algebra (x, y) of degree l.  It does not split, even over the function
   field: y is not a norm from k(x, y)(x^(1/l)), for every field k and every l >= 2.
-/

namespace OMA.S_mo_171819

open CategoryTheory Polynomial

universe w' w v u

/-- The function field k(x, y), as rational functions in y over k(x). -/
abbrev K (k : Type) [Field k] : Type := RatFunc (RatFunc k)

/-- The unit x of k(x, y). -/
noncomputable def x (k : Type) [Field k] : K k := RatFunc.C RatFunc.X

/-- The unit y of k(x, y). -/
noncomputable def y (k : Type) [Field k] : K k := RatFunc.X

theorem main :
    -- (1) and (2)
    (∀ (C : Type u) [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{w}]
      [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] (M G : Sheaf J AddCommGrpCat.{w}) (m : ℕ)
      (i : M ⟶ G) (h : i ≫ (m • 𝟙 G) = 0), (ShortComplex.mk i (m • 𝟙 G) h).ShortExact →
      (Subsingleton (Sheaf.H M 2) ↔
        (∀ a : Sheaf.H G 1, ∃ b, m • b = a) ∧ ∀ a : Sheaf.H G 2, m • a = 0 → a = 0) ∧
      ∀ (C' : Type u) [Category.{v} C'] (J' : GrothendieckTopology C')
        [HasSheafify J' AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J' AddCommGrpCat.{w})]
        (G' : Sheaf J' AddCommGrpCat.{w}) (res : Sheaf.H G' 2 →+ Sheaf.H G 2),
        Function.Injective res → (∃ a : Sheaf.H G' 2, a ≠ 0 ∧ m • a = 0) →
          ¬ Subsingleton (Sheaf.H M 2)) ∧
    -- (3)
    (∀ (C : Type u) [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{w}]
      [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] (F : ℕ → Sheaf J AddCommGrpCat.{w}),
      (∀ n, 1 ≤ n → ∃ (f : F 1 ⟶ F (n + 1)) (g : F (n + 1) ⟶ F n) (h : f ≫ g = 0),
        (ShortComplex.mk f g h).ShortExact) →
      Subsingleton (Sheaf.H (F 1) 3) →
      ∀ n, 1 ≤ n → (Subsingleton (Sheaf.H (F n) 2) ↔ Subsingleton (Sheaf.H (F 1) 2))) ∧
    -- (4)
    (∀ (k : Type) [Field k] (l : ℕ), 2 ≤ l →
      ∀ a : AdjoinRoot (X ^ l - C (x k)), Algebra.norm (K k) a ≠ y k) := by
  sorry

end OMA.S_mo_171819
