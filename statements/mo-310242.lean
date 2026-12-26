import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Relative amplitude of the exceptional divisor

Source: https://mathoverflow.net/questions/310242

Let `f : X' ⟶ X` be a projective birational morphism between complete algebraic varieties. Assume
that the exceptional locus `Exc(f)` is the support of an effective Cartier divisor. Can we always
choose this effective Cartier divisor to be `f`-anti-ample?
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_310242

/-- Structure morphism `ℙⁿ_k ⟶ Spec k` of projective `n`-space over a field `k`. -/
noncomputable def projSpaceToSpec (k : Type) [Field k] (n : ℕ) :
    @Proj _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      MvPolynomial.gradedAlgebra ⟶ Spec (.of k) :=
  @Proj.toSpecZero _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      MvPolynomial.gradedAlgebra ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

/-- A morphism `f : X' ⟶ X` of `k`-schemes is projective if it factors as a closed immersion into
`ℙⁿ_X = ℙⁿ_k ×_{Spec k} X` followed by the second projection to `X`. -/
def IsProjectiveOver {k : Type} [Field k] {X' X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) (f : X' ⟶ X) : Prop :=
  ∃ (n : ℕ) (ι : X' ⟶ Limits.pullback (projSpaceToSpec k n) sX),
    IsClosedImmersion ι ∧ ι ≫ Limits.pullback.snd (projSpaceToSpec k n) sX = f

/-- A morphism `f : X' ⟶ X` of integral schemes is birational if it restricts to an isomorphism
between nonempty open subschemes of `X'` and `X`. -/
def IsBirationalMorphism {X' X : Scheme.{0}} (f : X' ⟶ X) : Prop :=
  ∃ (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U),
    (U' : Set X').Nonempty ∧ (U : Set X).Nonempty ∧ IsIso (f.resLE U U' h)

/-- The exceptional locus `Exc(f)` of a birational morphism `f : X' ⟶ X`: the set of points of `X'`
at which `f` does not restrict to an isomorphism from an open neighborhood onto an open subscheme
of `X`. -/
def exceptionalLocus {X' X : Scheme.{0}} (f : X' ⟶ X) : Set X' :=
  {x : X' | ¬ ∃ (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U),
    x ∈ U' ∧ IsIso (f.resLE U U' h)}

/-- An effective Cartier divisor on a scheme `X`: an open cover `{U i}` together with local regular
sections `f i ∈ Γ(X, U i)` that differ by multiplicative units on overlaps. -/
structure EffectiveCartierDivisor (X : Scheme.{0}) where
  ι : Type
  U : ι → X.Opens
  hcov : iSup U = ⊤
  f : (i : ι) → Γ(X, U i)
  reg : ∀ (i : ι) (V : X.Opens) (hV : V ≤ U i),
    Function.Injective
      (fun s : Γ(X, V) => X.presheaf.map (homOfLE hV).op (f i) * s)
  compat : ∀ i j : ι, ∃ u : Γ(X, U i ⊓ U j)ˣ,
    X.presheaf.map (homOfLE inf_le_right).op (f j) =
      (u : Γ(X, U i ⊓ U j)) * X.presheaf.map (homOfLE inf_le_left).op (f i)

/-- The support `Supp(D)` of an effective Cartier divisor `D`: the set of points where a local
defining equation of `D` fails to be a unit in the stalk. -/
def EffectiveCartierDivisor.support {X : Scheme.{0}} (D : EffectiveCartierDivisor X) : Set X :=
  {x : X | ∃ (i : D.ι) (hx : x ∈ D.U i), ¬ IsUnit (X.presheaf.germ (D.U i) x hx (D.f i))}

/-- Membership of `s ∈ Γ(X, W)` in the `m`-th power `Γ(W, 𝒪_X(-m D))` of the invertible ideal sheaf
`𝒪_X(-D)` of an effective Cartier divisor `D`: locally on each `W ⊓ D.U i`, `s` is a multiple of
`(D.f i)^m`. -/
def IsSectionOfNegMul {X : Scheme.{0}} (D : EffectiveCartierDivisor X) (m : ℕ)
    (W : X.Opens) (s : Γ(X, W)) : Prop :=
  ∀ i : D.ι, ∃ t : Γ(X, W ⊓ D.U i),
    X.presheaf.map (homOfLE inf_le_left).op s =
      X.presheaf.map (homOfLE inf_le_right).op (D.f i) ^ m * t

/-- The non-vanishing locus `W_s` of a section `s ∈ Γ(W, 𝒪_X(-m D))` viewed as a section of the
invertible sheaf `𝒪_X(-m D)` (where the local quotient `s / (D.f i)^m` is a stalk unit). -/
def negMulNonvanishing {X : Scheme.{0}} (D : EffectiveCartierDivisor X) (m : ℕ)
    (W : X.Opens) (s : Γ(X, W)) : Set X :=
  {x : X | ∃ (hxW : x ∈ W) (i : D.ι) (hxi : x ∈ D.U i) (t : Γ(X, W ⊓ D.U i)),
    X.presheaf.map (homOfLE inf_le_left).op s =
      X.presheaf.map (homOfLE inf_le_right).op (D.f i) ^ m * t ∧
    IsUnit (X.presheaf.germ (W ⊓ D.U i) x ⟨hxW, hxi⟩ t)}

/-- An effective Cartier divisor `D` on `X'` is `f`-anti-ample (that is, `𝒪_{X'}(-D)` is `f`-ample)
if `X` admits an affine open cover `{V a}` such that each `f ⁻¹ᵁ V a` is covered by affine open
non-vanishing loci of sections of `𝒪_{X'}(-m D)` with `m ≥ 1`. -/
def IsRelativelyAntiAmple {X' X : Scheme.{0}} (f : X' ⟶ X)
    (D : EffectiveCartierDivisor X') : Prop :=
  ∃ (α : Type) (V : α → X.Opens),
    iSup V = ⊤ ∧ (∀ a : α, IsAffineOpen (V a)) ∧
    ∀ (a : α) (x : X'), x ∈ f ⁻¹ᵁ V a →
      ∃ (m : ℕ) (s : Γ(X', f ⁻¹ᵁ V a)) (Ws : X'.Opens),
        1 ≤ m ∧
        IsSectionOfNegMul D m (f ⁻¹ᵁ V a) s ∧
        (Ws : Set X') = negMulNonvanishing D m (f ⁻¹ᵁ V a) s ∧
        x ∈ Ws ∧
        IsAffineOpen Ws

/-- For every projective birational morphism `f : X' ⟶ X` between complete algebraic varieties over
an algebraically closed field whose exceptional locus `Exc(f)` is the support of an effective
Cartier divisor, can one choose an effective Cartier divisor with support `Exc(f)` that is
`f`-anti-ample? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (X' X : Scheme.{0}) (sX' : X' ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
      (f : X' ⟶ X),
      f ≫ sX = sX' →
      IsIntegral X' →
      IsIntegral X →
      IsProper sX' →
      IsProper sX →
      IsProjectiveOver sX f →
      IsBirationalMorphism f →
      (∃ D : EffectiveCartierDivisor X', D.support = exceptionalLocus f) →
      ∃ D : EffectiveCartierDivisor X',
        D.support = exceptionalLocus f ∧ IsRelativelyAntiAmple f D := by
  sorry

end OMA.S_mo_310242
