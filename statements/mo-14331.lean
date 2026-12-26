import Mathlib

/-!
# MO 14331: Making a differential operator Hermitian via a choice of volume form

Source: https://mathoverflow.net/questions/14331

Formalizes MathOverflow 14331 (Theo Johnson-Freyd): given a linear differential operator `D` of
arbitrary order (including third- and higher-order operators) on `C^∞(M, ℂ)` over a closed
finite-dimensional smooth manifold `M`, how does one determine whether there exists a smooth
positive volume form `μ` making `D` `μ`-Hermitian, how does one construct `μ`, and how many
such volume forms exist?

Conventions and contents of `main`:
1. **Arbitrary closed smooth manifolds `M` of any finite dimension `d` and any order `n + 1 ≥ 1`**:
   - Linear differential operators are defined intrinsically via Grothendieck's iterated commutator
     filtration `IsDiffOp d n D`, with coordinate-free principal symbol `principalSymbol n D`.
   - Relative to any finite Borel full-support reference volume measure `μ₀` and formal adjoint
     `Dstar`, a smooth positive density `ρ` makes `D` `(ρ μ₀)`-Hermitian if and only if
     `Dstar (ρ · f) = ρ · D f` for all smooth `f`.
   - This forces the order-`(n + 1)` principal-symbol symmetry `star (Σ_{n+1}(D)) = (-1)^(n+1) Σ`
     and the exact order-`n` subprincipal linear equation determining `dρ` from `D - Dstar`.
   - For every elliptic operator of every order `n + 1 ≥ 1` on a connected closed manifold `M`,
     the Hermitian volume form is unique up to a positive constant factor (generalizing the
     author's Proposition from the Laplace-Beltrami operator to all elliptic operators of all
     orders).
2. **Complete constructive criterion on the circle `S¹ = ℝ / 2πℤ` for every order `n + 1 ≥ 1`**:
   - For `D = ∑_{k=0}^{n+1} a_k ∂^k` with smooth `2π`-periodic coefficients and `a_{n+1} ≠ 0`,
     a smooth positive `2π`-periodic density `ρ` making `D` Hermitian exists if and only if:
     (i) `star (a_{n+1}) = (-1)^(n+1) a_{n+1}`,
     (ii) the global period integral `∫_0^{2π} circleLogDeriv n a = 0`, and
     (iii) the explicit closed-form candidate density
           `ρ_*(x) = |a_{n+1}(x)|⁻¹ exp(∫_0^x circleLogDeriv n a)`
           satisfies the `n + 2` explicit Leibniz adjoint coefficient equations.
   - Whenever such a density exists, every Hermitian density has the form `c · ρ_*` for `c > 0`.
3. **Concrete third-order and non-elliptic global obstructions & multiplicity phenomena**:
   - On `S¹`, `i ∂³ + ∂` has symmetric principal symbol and zero period yet no Hermitian volume
     form; `i ∂³ + i ∂²` fails solely by its nonzero period `4π / 3`; and an explicit third-order
     operator with `a₃ = i` is Hermitian for the non-constant density `(2 + cos x)²` but not `1`.
   - On `𝕋²`, the nowhere-vanishing first-order vector field operator `i (∂_θ + sin(ψ) ∂_ψ)`
     admits no smooth positive Hermitian volume form (global obstruction for Comment #1), while
     the non-elliptic operator `i ∂_θ` admits non-proportional densities `1` and `2 + cos ψ`.
-/

namespace OMA.S_mo_14331

open MeasureTheory Manifold
open scoped Manifold ContDiff BigOperators

/-! ### Part 1: General closed smooth manifolds of arbitrary finite dimension and order -/

/-- Smoothness of a complex-valued function on a `d`-dimensional smooth manifold. -/
def IsSmooth (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (f : M → ℂ) : Prop :=
  ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ f

/-- Smoothness of a real-valued function on a `d`-dimensional smooth manifold. -/
def IsSmoothReal (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f

/-- Smooth strictly positive density relative to a reference volume measure. -/
def IsSmoothPos (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (ρ : M → ℝ) : Prop :=
  IsSmoothReal d ρ ∧ ∀ x : M, 0 < ρ x

/-- The volume measure obtained by scaling `μ₀` by a positive density `ρ`. -/
noncomputable def withDensitySmooth {M : Type} [MeasurableSpace M]
    (μ₀ : Measure M) (ρ : M → ℝ) : Measure M :=
  μ₀.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- Commutator `[D, M_f]` of an operator `D` with multiplication by `f`. -/
def commOp {M : Type} (D : (M → ℂ) → (M → ℂ)) (f : M → ℂ) : (M → ℂ) → (M → ℂ) :=
  fun g x => D (fun y => f y * g y) x - f x * D g x

/-- Complex linearity of an operator restricted to smooth functions. -/
def IsComplexLinearOnSmooth (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (D : (M → ℂ) → (M → ℂ)) : Prop :=
  (∀ f, IsSmooth d f → IsSmooth d (D f)) ∧
  (∀ f g, IsSmooth d f → IsSmooth d g →
    D (fun x => f x + g x) = fun x => D f x + D g x) ∧
  (∀ (c : ℂ) f, IsSmooth d f →
    D (fun x => c * f x) = fun x => c * D f x)

/-- Grothendieck's intrinsic definition of linear differential operators of order at most `n`. -/
def IsDiffOp (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] :
    ℕ → ((M → ℂ) → (M → ℂ)) → Prop
  | 0, D =>
      IsComplexLinearOnSmooth d D ∧
        ∀ f g, IsSmooth d f → IsSmooth d g → commOp D f g = 0
  | n + 1, D =>
      IsComplexLinearOnSmooth d D ∧
        ∀ f, IsSmooth d f → IsDiffOp d n (commOp D f)

/-- `k`-fold iterated commutator `[[...[D, M_{fs 0}], ...], M_{fs (k-1)}]`. -/
def iterComm {M : Type} :
    (k : ℕ) → ((M → ℂ) → (M → ℂ)) → (Fin k → M → ℂ) → ((M → ℂ) → (M → ℂ))
  | 0, D, _ => D
  | k + 1, D, fs =>
      commOp (iterComm k D (fun i => fs i.castSucc)) (fs (Fin.last k))

/-- Coordinate-free principal symbol (`n!` times the symmetric `n`-tensor symbol). -/
def principalSymbol {M : Type} (n : ℕ) (D : (M → ℂ) → (M → ℂ))
    (fs : Fin n → M → ℂ) : M → ℂ :=
  iterComm n D fs (fun _ => 1)

/-- Ellipticity of an order-`n` differential operator: the principal symbol vanishes on
`(df_x, ..., df_x)` only when `df_x = 0`. -/
def IsElliptic (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (n : ℕ) (D : (M → ℂ) → (M → ℂ)) : Prop :=
  IsDiffOp d n D ∧
    ∀ (f : M → ℝ), IsSmoothReal d f → ∀ x : M,
      principalSymbol n D (fun _ y => (f y : ℂ)) x = 0 →
        mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x = 0

/-- `Dstar` is the formal adjoint of `D` with respect to the measure `μ₀`. -/
def IsFormalAdjoint (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [MeasurableSpace M] (μ₀ : Measure M)
    (D Dstar : (M → ℂ) → (M → ℂ)) : Prop :=
  ∀ f₁ f₂, IsSmooth d f₁ → IsSmooth d f₂ →
    ∫ x, star (f₁ x) * D f₂ x ∂μ₀ = ∫ x, star (Dstar f₁ x) * f₂ x ∂μ₀

/-- `D` is `μ`-Hermitian on `C^∞(M, ℂ)`. -/
def IsHermitian (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [MeasurableSpace M] (μ : Measure M) (D : (M → ℂ) → (M → ℂ)) : Prop :=
  IsFormalAdjoint d μ D D

/-! ### Part 2: Complete constructive criterion on the circle `S¹ = ℝ / 2πℤ` -/

/-- Smooth `2π`-periodic complex-valued function on `ℝ` (i.e. `C^∞(S¹, ℂ)`). -/
def IsSmoothPeriodic (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi)

/-- Smooth `2π`-periodic strictly positive real density on `S¹`. -/
def IsSmoothPeriodicPos (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Function.Periodic ρ (2 * Real.pi) ∧ ∀ x : ℝ, 0 < ρ x

/-- Linear differential operator `∑_{k=0}^m a_k(x) ∂^k` on `S¹`. -/
noncomputable def circleDiffOp (m : ℕ) (a : Fin (m + 1) → ℝ → ℂ)
    (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k : Fin (m + 1), a k x * iteratedDeriv k.1 f x

/-- `ρ dx`-Hermiticity on `S¹`. -/
def IsCircleHermitian (ρ : ℝ → ℝ) (D : (ℝ → ℂ) → (ℝ → ℂ)) : Prop :=
  ∀ f₁ f₂, IsSmoothPeriodic f₁ → IsSmoothPeriodic f₂ →
    ∫ x in (0 : ℝ)..(2 * Real.pi), star (f₁ x) * D f₂ x * (ρ x : ℂ) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), star (D f₁ x) * f₂ x * (ρ x : ℂ)

/-- Explicit logarithmic-derivative weight `w(x)` determined by the top two coefficients
of an order-`(n + 1)` operator on `S¹`. -/
noncomputable def circleLogDeriv (n : ℕ) (a : Fin (n + 2) → ℝ → ℂ) (x : ℝ) : ℝ :=
  ((a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x +
      (-1 : ℂ) ^ (n + 1) *
        star (a ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ x)) /
    (((n + 1 : ℕ) : ℂ) * a (Fin.last (n + 1)) x)).re

/-- Explicit candidate positive density `ρ_*(x) = |a_{n+1}(x)|⁻¹ exp(∫_0^x w(t) dt)` on `S¹`. -/
noncomputable def circleCandidateDensity (n : ℕ) (a : Fin (n + 2) → ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖a (Fin.last (n + 1)) x‖⁻¹ * Real.exp (∫ t in (0 : ℝ)..x, circleLogDeriv n a t)

/-- The `j`-th coefficient of the `dx`-formal adjoint applied to `ρ · f`. -/
noncomputable def circleAdjointCoeff (m : ℕ) (a : Fin (m + 1) → ℝ → ℂ) (ρ : ℝ → ℝ)
    (j : Fin (m + 1)) (x : ℝ) : ℂ :=
  ∑ k : Fin (m + 1),
    if j.1 ≤ k.1 then
      (-1 : ℂ) ^ k.1 * (Nat.choose k.1 j.1 : ℂ) *
        iteratedDeriv (k.1 - j.1) (fun y => star (a k y) * (ρ y : ℂ)) x
    else 0

/-! ### Part 3: Concrete third-order circle operators and first-order 2-torus operators -/

/-- Third-order operator `i ∂³ + ∂` on `S¹`. -/
def thirdOrderBadCoeff : Fin 4 → ℝ → ℂ
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun _ => 1
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun _ => Complex.I

/-- Third-order operator `i ∂³ + i ∂²` on `S¹` (nonzero global period obstruction). -/
def thirdOrderPeriodCoeff : Fin 4 → ℝ → ℂ
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun _ => Complex.I
  | ⟨3, _⟩ => fun _ => Complex.I

/-- Smooth `(2π, 2π)`-biperiodic complex function on `ℝ × ℝ` (i.e. `C^∞(𝕋², ℂ)`). -/
def IsSmoothBiperiodic (f : ℝ × ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧
    (∀ θ ψ, f (θ + 2 * Real.pi, ψ) = f (θ, ψ)) ∧
    (∀ θ ψ, f (θ, ψ + 2 * Real.pi) = f (θ, ψ))

/-- Smooth `(2π, 2π)`-biperiodic strictly positive density on `𝕋²`. -/
def IsSmoothBiperiodicPos (ρ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧
    (∀ θ ψ, ρ (θ + 2 * Real.pi, ψ) = ρ (θ, ψ)) ∧
    (∀ θ ψ, ρ (θ, ψ + 2 * Real.pi) = ρ (θ, ψ)) ∧
    ∀ p, 0 < ρ p

/-- `ρ dθ dψ`-Hermiticity on `𝕋²`. -/
def IsTorusHermitian (ρ : ℝ × ℝ → ℝ) (D : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) : Prop :=
  ∀ f₁ f₂, IsSmoothBiperiodic f₁ → IsSmoothBiperiodic f₂ →
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      star (f₁ (θ, ψ)) * D f₂ (θ, ψ) * (ρ (θ, ψ) : ℂ)) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      star (D f₁ (θ, ψ)) * f₂ (θ, ψ) * (ρ (θ, ψ) : ℂ))

/-- Nowhere-vanishing first-order vector-field operator `i (∂_θ + sin(ψ) ∂_ψ)` on `𝕋²`. -/
noncomputable def torusAttractorOp (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.I * (deriv (fun t => f (t, p.2)) p.1 +
    (Real.sin p.2 : ℂ) * deriv (fun s => f (p.1, s)) p.2)

/-- Non-elliptic first-order vector-field operator `i ∂_θ` on `𝕋²`. -/
noncomputable def torusShiftOp (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.I * deriv (fun t => f (t, p.2)) p.1

/-- Complete resolution of MO 14331 across arbitrary closed smooth manifolds and orders,
constructive `S¹` decision procedure and density formula, and concrete third-order and
non-elliptic global obstructions and multiplicity phenomena. -/
theorem main :
    (∀ (d n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ₀ : Measure M) [IsFiniteMeasure μ₀] [Measure.IsOpenPosMeasure μ₀]
        (D Dstar : (M → ℂ) → (M → ℂ)),
        IsDiffOp d (n + 1) D → IsDiffOp d (n + 1) Dstar →
        IsFormalAdjoint d μ₀ D Dstar →
        (∀ ρ, IsSmoothPos d ρ →
          (IsHermitian d (withDensitySmooth μ₀ ρ) D ↔
            ∀ f, IsSmooth d f →
              Dstar (fun x => (ρ x : ℂ) * f x) = fun x => (ρ x : ℂ) * D f x)) ∧
        (∀ ρ, IsSmoothPos d ρ → IsHermitian d (withDensitySmooth μ₀ ρ) D →
          (∀ (fs : Fin (n + 1) → M → ℝ), (∀ i, IsSmoothReal d (fs i)) → ∀ x,
            star (principalSymbol (n + 1) D (fun i y => (fs i y : ℂ)) x) =
              (-1 : ℂ) ^ (n + 1) *
                principalSymbol (n + 1) D (fun i y => (fs i y : ℂ)) x) ∧
          (∀ (fs : Fin n → M → ℝ), (∀ i, IsSmoothReal d (fs i)) → ∀ x,
            principalSymbol (n + 1) D
              (Fin.snoc (fun i y => (fs i y : ℂ)) (fun y => (ρ y : ℂ))) x =
            (ρ x : ℂ) *
              (iterComm n D (fun i y => (fs i y : ℂ)) (fun _ => 1) x -
                iterComm n Dstar (fun i y => (fs i y : ℂ)) (fun _ => 1) x)))) ∧
    (∀ (d n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ₀ : Measure M) [IsFiniteMeasure μ₀] [Measure.IsOpenPosMeasure μ₀]
        (D : (M → ℂ) → (M → ℂ)) (ρ₁ ρ₂ : M → ℝ),
        IsElliptic d (n + 1) D →
        IsSmoothPos d ρ₁ → IsSmoothPos d ρ₂ →
        IsHermitian d (withDensitySmooth μ₀ ρ₁) D →
        IsHermitian d (withDensitySmooth μ₀ ρ₂) D →
        ∃ c : ℝ, 0 < c ∧ ∀ x : M, ρ₂ x = c * ρ₁ x) ∧
    (∀ (n : ℕ) (a : Fin (n + 2) → ℝ → ℂ),
        (∀ k, IsSmoothPeriodic (a k)) →
        (∀ x, a (Fin.last (n + 1)) x ≠ 0) →
        ((∃ ρ, IsSmoothPeriodicPos ρ ∧ IsCircleHermitian ρ (circleDiffOp (n + 1) a)) ↔
          (∀ x, star (a (Fin.last (n + 1)) x) =
            (-1 : ℂ) ^ (n + 1) * a (Fin.last (n + 1)) x) ∧
          (∫ t in (0 : ℝ)..(2 * Real.pi), circleLogDeriv n a t = 0) ∧
          (∀ (j : Fin (n + 2)) (x : ℝ),
            circleAdjointCoeff (n + 1) a (circleCandidateDensity n a) j x =
              (circleCandidateDensity n a x : ℂ) * a j x)) ∧
        (∀ ρ, IsSmoothPeriodicPos ρ → IsCircleHermitian ρ (circleDiffOp (n + 1) a) →
          ∃ c : ℝ, 0 < c ∧ ∀ x, ρ x = c * circleCandidateDensity n a x)) ∧
    (¬ ∃ ρ, IsSmoothPeriodicPos ρ ∧ IsCircleHermitian ρ (circleDiffOp 3 thirdOrderBadCoeff)) ∧
    (¬ ∃ ρ, IsSmoothPeriodicPos ρ ∧ IsCircleHermitian ρ (circleDiffOp 3 thirdOrderPeriodCoeff)) ∧
    (∃ a : Fin 4 → ℝ → ℂ, (∀ k, IsSmoothPeriodic (a k)) ∧ (∀ x, a (Fin.last 3) x = Complex.I) ∧
        IsCircleHermitian (fun x => (2 + Real.cos x) ^ 2) (circleDiffOp 3 a) ∧
        ¬ IsCircleHermitian (fun _ => 1) (circleDiffOp 3 a)) ∧
    (¬ ∃ ρ, IsSmoothBiperiodicPos ρ ∧ IsTorusHermitian ρ torusAttractorOp) ∧
    (IsTorusHermitian (fun _ => 1) torusShiftOp ∧
      IsTorusHermitian (fun p => 2 + Real.cos p.2) torusShiftOp) := by
  sorry

end OMA.S_mo_14331
