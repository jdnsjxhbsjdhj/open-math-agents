import Mathlib

/- Differential inclusions for k-dimensional distributions.

   For a set valued field F with F(x) contained in (R^n)^k, a leaf of the inclusion is an immersed
   k-dimensional surface whose tangent space at each of its points x is the span of an element of F(x).
   For k = 1 this is a differential inclusion, solvable when F is continuous with compact convex
   values. The theorem compares this with the case k >= 2.

   1. Openness suffices. If the graph of F is open and F(x0) contains a linearly independent frame, then
      a neighbourhood of x0 has a smooth foliation all of whose leaves are tangent to F.
   2. Compactness, convexity and continuity do not suffice, and there is a sharp quantitative obstruction.
      Let F_e be the closed e-neighbourhood of the standard contact structure on R^3: the frames
      (1, 0, a), (0, 1, x + b) with |a| <= e, |b| <= e. This is continuous in the point, with compact
      convex values. Over the square of side R centred at the origin the inclusion has a leaf which is
      the graph of a function if and only if R <= 4 e. In that case the whole box (square) x R
      is foliated by such leaves; otherwise there is not a single one. For e = 0 this is the
      non-integrability of the contact structure.

   So a foliation solving the inclusion exists locally but not globally, and the obstruction is a
   holonomy (Frobenius curvature) integral over the square compared with the size of F.
   Scope: Euclidean space; in 2 the leaves are graphs over the square, which is the only possibility for
   leaves that are sections of the projection along z. The question also asks for literature; that part
   is not a mathematical statement. -/
namespace OMA.S_mo_37524

/-- A set valued field of `k`-frames on `ℝⁿ`. -/
abbrev FrameField (n k : ℕ) : Type := (Fin n → ℝ) → Set (Fin k → Fin n → ℝ)

/-- The parametrized surface `φ` is immersed at `s` and tangent there to the span of an element
of `F (φ s)`. -/
def TangentAt {n k : ℕ} (F : FrameField n k) (φ : (Fin k → ℝ) → Fin n → ℝ) (s : Fin k → ℝ) : Prop :=
  DifferentiableAt ℝ φ s ∧ Function.Injective (fderiv ℝ φ s) ∧
    ∃ v ∈ F (φ s), LinearMap.range (fderiv ℝ φ s).toLinearMap = Submodule.span ℝ (Set.range v)

/-- The closed `e`-neighbourhood of the contact structure `dz = x dy`. -/
def thick (e : ℝ) : FrameField 3 2 := fun p =>
  {v | ∃ a b : ℝ, |a| ≤ e ∧ |b| ≤ e ∧ v = ![![1, 0, a], ![0, 1, p 0 + b]]}

/-- The parametrized graph of `h`. -/
def graph (h : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 3 → ℝ := fun s => ![s 0, s 1, h s]

/-- The open square of side `R` centred at the origin. -/
def square (R : ℝ) : Set (Fin 2 → ℝ) := {s | |s 0| < R / 2 ∧ |s 1| < R / 2}

theorem main :
    (∀ (k m : ℕ) (F : FrameField (k + m) k), IsOpen {q : (Fin (k + m) → ℝ) × (Fin k → Fin (k + m) → ℝ) |
        q.2 ∈ F q.1} → ∀ (x₀ : Fin (k + m) → ℝ) (v : Fin k → Fin (k + m) → ℝ), v ∈ F x₀ →
      LinearIndependent ℝ v →
      ∃ U ∈ nhds x₀, ∃ Φ : (Fin k → ℝ) × (Fin m → ℝ) ≃ₜ (Fin (k + m) → ℝ),
        ContDiff ℝ ⊤ Φ ∧ ContDiff ℝ ⊤ Φ.symm ∧
        ∀ s t, Φ (s, t) ∈ U → TangentAt F (fun s' => Φ (s', t)) s) ∧
    (∀ e : ℝ, 0 ≤ e → (∀ p, IsCompact (thick e p) ∧ Convex ℝ (thick e p)) ∧ ∀ R : ℝ, 0 < R →
      ((∃ h : (Fin 2 → ℝ) → ℝ, ∀ s ∈ square R, TangentAt (thick e) (graph h) s) ↔ R ≤ 4 * e) ∧
      (R ≤ 4 * e → ∃ h : ℝ → (Fin 2 → ℝ) → ℝ, (∀ c, ContDiff ℝ ⊤ (h c)) ∧
        (∀ p : Fin 3 → ℝ, ∃! c, graph (h c) ![p 0, p 1] = p) ∧
        ∀ c, ∀ s ∈ square R, TangentAt (thick e) (graph (h c)) s)) := by
  sorry

end OMA.S_mo_37524
