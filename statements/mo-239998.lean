import Mathlib

/-!
# A field theory with `Z(S¹ × Σ) = Map(Σ, BG)` is not a sigma model

Source: https://mathoverflow.net/questions/239998
Credit: @Kay0k1

In search of the classical limit of categorified quantum groups, the post asks for a natural way to attach
a geometric object `Z(M)` to a 3-manifold `M` so that `Z(S¹ × Σ) = Map(Σ, BG)` for each surface `Σ`.

The first candidates are the sigma models `Z(M) = Map(M, Y)` with a target `Y`. The theorem excludes them
and describes the locus which has the required value. The topological part uses groupoids: for a connected
`M` with fundamental group `Γ`, the maps from `M` to a groupoid `Y` are the functors from `Γ` to `Y`. For
`Σ = S²` the fundamental groups of `Σ` and `S¹ × Σ` are trivial and infinite cyclic.
1. A groupoid `Y` with `Map(S¹ × S², Y)` equivalent to `Map(S², BG)` exists iff `G` is trivial.
2. The same holds for tangent complexes. At a constant map the tangent complex of `Map(M, Y)` is the
   cohomology of `M` tensored with the tangent complex of `Y`, and for `Y = BG` the latter is the Lie
   algebra in degree `-1`. For a surface of any genus `h` a finite-dimensional graded `y` with the
   required Poincaré polynomial exists iff the dimension `d` of the Lie algebra is zero.
3. For a surface with fundamental group `Γ`, pullback along the projection of `S¹ × Σ` to `Σ` identifies
   `Map(Σ, BG)` with the full subgroupoid of those `G`-local systems on `S¹ × Σ` which have trivial
   holonomy along the circle.
-/

namespace OMA.S_mo_239998

open CategoryTheory LaurentPolynomial

/-- The groupoid of maps from a connected space with fundamental group `Γ` to a groupoid `Y`. -/
abbrev Maps (Γ : Type) [Group Γ] (Y : Type) [Groupoid.{0} Y] : Type := SingleObj Γ ⥤ Y

/-- The fundamental group of the circle. -/
abbrev Circle₁ : Type := Multiplicative ℤ

/-- The Poincaré polynomial of a closed oriented surface of genus `h`. -/
noncomputable def surface (h : ℕ) : ℤ[T;T⁻¹] := 1 + C (2 * h : ℤ) * T 1 + T 2

/-- Pullback of local systems along the projection of `S¹ × Σ` to `Σ`. -/
def pullback (Γ G : Type) [Group Γ] [Group G] :
    Maps Γ (SingleObj G) ⥤ Maps (Circle₁ × Γ) (SingleObj G) :=
  (Functor.whiskeringLeft _ _ _).obj (SingleObj.mapHom _ _ (MonoidHom.snd Circle₁ Γ))

/-- The holonomy of a local system on `S¹ × Σ` along the loop that winds `t` times around the circle. -/
def circleHolonomy {Γ G : Type} [Group Γ] [Group G] (F : Maps (Circle₁ × Γ) (SingleObj G))
    (t : Circle₁) : G :=
  F.map (X := SingleObj.star _) (Y := SingleObj.star _) ((t, 1) : Circle₁ × Γ)

theorem main : (∀ (G : Type) [Group G],
      (∃ (Y : Type) (_ : Groupoid.{0} Y),
        Nonempty (Maps Circle₁ Y ≌ Maps PUnit (SingleObj G))) ↔ Subsingleton G) ∧
    (∀ h d : ℕ, (∃ y : ℤ[T;T⁻¹], (1 + T 1) * surface h * y = surface h * (C (d : ℤ) * T (-1))) ↔
      d = 0) ∧
    ∀ (Γ G : Type) [Group Γ] [Group G],
      (pullback Γ G).Full ∧ (pullback Γ G).Faithful ∧
      ∀ F, (pullback Γ G).essImage F ↔ ∀ t, circleHolonomy F t = 1 := by
  sorry

end OMA.S_mo_239998
