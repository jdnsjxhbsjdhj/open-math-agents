import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # MathOverflow 347699: Relative rank two group: structure of parabolic subgroup

Source: https://mathoverflow.net/questions/347699

Let `G` be a connected reductive algebraic group over a `p`-adic local field `F` (a finite
extension of `ℚ_[p]`, per the author's comment clarification), and let `P = M N` be a
parabolic subgroup of `G` whose reduced roots relative to `M` form an irreducible root
system of rank two (excluding `A₁ × A₁`, per the author's comment clarification), so that
the relative Weyl group `W_M` is generated from the two simple reflections `S_α` and `S_β`
corresponding to the simple relative roots `α` and `β`, with `S_α · M = M` and `S_β · M = M`.
Let `M_α` and `M_β` denote the Levi subgroups of the two associated maximal parabolic
subgroups containing `P`, with derived groups `M'_α` and `M'_β`.

The question asks whether at least one of `M'_α` and `M'_β` must be `F`-isogenous to
`SL(n, D)` for some `n ≥ 1` and some finite-dimensional division algebra `D` over `F`
(including `Res_{E/F} SL(n, D)` for any finite extension `E / F`, viewing `D` as an
`F`-algebra). Since `F` has characteristic zero, reductive groups, split centers, Levi
subgroups, derived subgroups, relative root systems, relative Weyl actions, and `F`-isogeny
to `SL(n, D)` are faithfully encoded via the Lie algebra `g = Lie(G)`, the `ad`-split toral
center `a = Lie(A_M)` of `m = z_g(a) = Lie(M)`, the maximal parabolic Levi subalgebras
`m_γ = z_g(ker γ)`, their derived Lie algebras `[m_γ, m_γ]`, and `F`-Lie-algebra isomorphism
with the commutator subalgebra `[M_n(D), M_n(D)] = Lie(SL(n, D))`. -/

namespace OMA.S_mo_347699

def IsReductiveLieAlgebra (F : Type) [Field F]
    (g : Type) [LieRing g] [LieAlgebra F g] : Prop :=
  FiniteDimensional F g ∧
  IsCompl (LieAlgebra.center F g).toSubmodule
    (LieAlgebra.derivedSeries F g 1).toSubmodule ∧
  LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F g 1)

def centralizerSubalgebra (F : Type) [Field F]
    (g : Type) [LieRing g] [LieAlgebra F g] (S : Set g) : LieSubalgebra F g where
  carrier := {x | ∀ s ∈ S, ⁅s, x⁆ = 0}
  add_mem' {x y} hx hy s hs :=
    (lie_add s x y).trans ((congrArg₂ (· + ·) (hx s hs) (hy s hs)).trans (add_zero 0))
  zero_mem' s _ := lie_zero s
  smul_mem' c {x} hx s hs :=
    (lie_smul c s x).trans ((congrArg (c • ·) (hx s hs)).trans (smul_zero c))
  lie_mem' {x y} hx hy s hs :=
    (leibniz_lie s x y).trans
      ((congrArg₂ (· + ·)
        ((congrArg (⁅·, y⁆) (hx s hs)).trans (zero_lie y))
        ((congrArg (⁅x, ·⁆) (hy s hs)).trans (lie_zero x))).trans (add_zero 0))

def weightSubspace (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) (γ : Module.Dual F a) : Submodule F g where
  carrier := {x | ∀ h : a, ⁅(h : g), x⁆ = γ h • x}
  add_mem' {x y} hx hy h :=
    (lie_add (h : g) x y).trans
      ((congrArg₂ (· + ·) (hx h) (hy h)).trans (smul_add (γ h) x y).symm)
  zero_mem' h := (lie_zero (h : g)).trans (smul_zero (γ h)).symm
  smul_mem' c {x} hx h :=
    (lie_smul c (h : g) x).trans
      ((congrArg (c • ·) (hx h)).trans (smul_comm c (γ h) x))

def IsAdSplitToral (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) : Prop :=
  (∀ h₁ h₂ : a, ⁅(h₁ : g), (h₂ : g)⁆ = 0) ∧
  (⨆ γ : Module.Dual F a, weightSubspace F g a γ) = ⊤

def leviSubalgebra (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) : LieSubalgebra F g :=
  centralizerSubalgebra F g (a : Set g)

def IsFullSplitCenter (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) : Prop :=
  ∀ z : g, z ∈ leviSubalgebra F g a →
    (∀ m ∈ leviSubalgebra F g a, ⁅z, m⁆ = 0) →
    (⨆ c : F, Module.End.eigenspace (LieAlgebra.ad F g z) c) = ⊤ →
    z ∈ a

def relRoots (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) : Set (Module.Dual F a) :=
  {γ | γ ≠ 0 ∧ weightSubspace F g a γ ≠ ⊥}

def reducedRelRoots (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) : Set (Module.Dual F a) :=
  {γ ∈ relRoots F g a | ∀ q : ℚ, 0 < q → q < 1 → (q : F) • γ ∉ relRoots F g a}

def IsSimpleRelRootPair (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) (α β : Module.Dual F a) : Prop :=
  α ∈ reducedRelRoots F g a ∧
  β ∈ reducedRelRoots F g a ∧
  LinearIndependent F ![α, β] ∧
  ∀ γ ∈ relRoots F g a,
    (∃ c₁ c₂ : ℕ, γ = (c₁ : F) • α + (c₂ : F) • β) ∨
    (∃ c₁ c₂ : ℕ, γ = -((c₁ : F) • α + (c₂ : F) • β))

def innerAutGroup (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g] :
    Subgroup (g ≃ₗ[F] g) :=
  Subgroup.closure {φ | (∀ y z : g, φ ⁅y, z⁆ = ⁅φ y, φ z⁆) ∧
    ∃ (x : g) (N : ℕ),
      LieAlgebra.ad F g x ^ N = 0 ∧
      ∀ y : g, φ y =
        ∑ k ∈ Finset.range N, ((k.factorial : F)⁻¹) • ((LieAlgebra.ad F g x ^ k) y)}

def relWeylSet (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) : Set (Module.Dual F a ≃ₗ[F] Module.Dual F a) :=
  {w | ∃ (φ : g ≃ₗ[F] g),
    φ ∈ innerAutGroup F g ∧
    (leviSubalgebra F g a).toSubmodule.map (φ : g →ₗ[F] g) =
      (leviSubalgebra F g a).toSubmodule ∧
    ∃ ha : ∀ h : a, φ.symm (h : g) ∈ a,
      a.toSubmodule.map (φ : g →ₗ[F] g) = a.toSubmodule ∧
      ∀ (γ : Module.Dual F a) (h : a), w γ h = γ ⟨φ.symm (h : g), ha h⟩}

def IsRootReflection (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    (r : V) (s : V ≃ₗ[F] V) : Prop :=
  s r = -r ∧ s * s = 1 ∧ ∃ μ : Module.Dual F V, ∀ v : V, s v = v - μ v • r

structure IsRelativeRankTwoParabolic (F : Type) [Field F]
    (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) (α β : Module.Dual F a)
    (Sα Sβ : Module.Dual F a ≃ₗ[F] Module.Dual F a) : Prop where
  reductive : IsReductiveLieAlgebra F g
  splitToral : IsAdSplitToral F g a
  fullSplitCenter : IsFullSplitCenter F g a
  simplePair : IsSimpleRelRootPair F g a α β
  refl_alpha : IsRootReflection F (Module.Dual F a) α Sα
  refl_beta : IsRootReflection F (Module.Dual F a) β Sβ
  preserves_reduced : ∀ γ ∈ reducedRelRoots F g a,
    Sα γ ∈ reducedRelRoots F g a ∧ Sβ γ ∈ reducedRelRoots F g a
  irreducible : Sβ α ≠ α
  alpha_mem_weyl : Sα ∈ relWeylSet F g a
  beta_mem_weyl : Sβ ∈ relWeylSet F g a
  weyl_generated :
    ((Subgroup.closure ({Sα, Sβ} : Set (Module.Dual F a ≃ₗ[F] Module.Dual F a)) :
      Subgroup (Module.Dual F a ≃ₗ[F] Module.Dual F a)) : Set _) = relWeylSet F g a

def maxParabolicLevi (F : Type) [Field F] (g : Type) [LieRing g] [LieAlgebra F g]
    (a : LieSubalgebra F g) (γ : Module.Dual F a) : LieSubalgebra F g :=
  centralizerSubalgebra F g {x : g | ∃ h : a, γ h = 0 ∧ (h : g) = x}

def slnDSubmodule (F : Type) [Field F] (n : ℕ)
    (D : Type) [DivisionRing D] [Algebra F D] :
    Submodule F (Matrix (Fin n) (Fin n) D) :=
  Submodule.span F {M | ∃ X Y : Matrix (Fin n) (Fin n) D, M = X * Y - Y * X}

def IsIsogenousToSLnD (F : Type) [Field F]
    (L : Type) [LieRing L] [LieAlgebra F L] : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (D : Type),
    ∃ (hD : DivisionRing D) (hA : Algebra F D),
      @Module.Finite F D _ _ hA.toModule ∧
      ∃ e : L ≃ₗ[F] @slnDSubmodule F _ n D hD hA,
        ∀ x y : L, (e ⁅x, y⁆).1 = (e x).1 * (e y).1 - (e y).1 * (e x).1

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
      (g : Type) [LieRing g] [LieAlgebra F g]
      (a : LieSubalgebra F g) (α β : Module.Dual F a)
      (Sα Sβ : Module.Dual F a ≃ₗ[F] Module.Dual F a),
      IsRelativeRankTwoParabolic F g a α β Sα Sβ →
      IsIsogenousToSLnD F
        (LieAlgebra.derivedSeries F (maxParabolicLevi F g a α) 1) ∨
      IsIsogenousToSLnD F
        (LieAlgebra.derivedSeries F (maxParabolicLevi F g a β) 1) := by
  sorry

end OMA.S_mo_347699
