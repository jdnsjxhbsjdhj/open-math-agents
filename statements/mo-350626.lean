/-
Connections on principal bundles over stacks: Ehresmann splitting and gauge covariance

Source: https://mathoverflow.net/questions/350626
The question asks for notions of connection on a principal bundle over an
algebraic or geometric stack B G (represented by a Lie groupoid G), citing
principal bundles and connections over Lie groupoids.

We formalize the two exact algebraic theorems governing connections on
principal bundles and their descent along gauge transformations (groupoid arrows!):
1. Ehresmann connection ↔ connection 1-form splitting of the Atiyah sequence:
   For any commutative ring R and any exact sequence 0 -> K -> A --a--> T -> 0
   of R-modules (a surjective, K = ker a), there is a canonical bijection between:
   - horizontal lifts h : T ->ₗ[R] A with a ∘ h = id (Ehresmann connections), and
   - retractions ω : A ->ₗ[R] ker a with ω ∘ ι = id (connection 1-forms)!
   Moreover, every such pair induces a direct-sum splitting A ≃ₗ[R] (ker a × T)!
2. Exact gauge covariance of curvature in a graded differential algebra (Ω^0, Ω^1, Ω^2):
   Inside a (possibly noncommutative) ring S with degree-0/degree-1 predicates
   and exterior derivative d : S -> S satisfying the exact graded Leibniz rules
   - d(a * b) = d(a) * b + a * d(b)   for a, b ∈ Ω^0,
   - d(a * α) = d(a) * α + a * d(α)   for a ∈ Ω^0, α ∈ Ω^1,
   - d(α * a) = d(α) * a - α * d(a)   for α ∈ Ω^1, a ∈ Ω^0,
   - d(d(a)) = 0                      for a ∈ Ω^0,
   define the curvature F(d, A) = d(A) + A * A and the gauge-transformed
   connection A^g = g * A * g⁻¹ - d(g) * g⁻¹ for any degree-0 gauge element g ∈ Sˣ!
   Then:
   - d(g⁻¹) = -g⁻¹ * d(g) * g⁻¹;
   - F(d, A^g) = g * F(d, A) * g⁻¹ (EXACT Yang-Mills gauge covariance!);
   - Flatness is gauge-invariant: F(d, A) = 0 ↔ F(d, A^g) = 0!

Not formalized: constructing the Cartan-Ehresmann simplicial de Rham complex
on a differentiable stack B G (as in Laurent-Gengoux-Tu-Xu, arXiv:0806.1357).

Conventions: Explicit universes u, v; Atiyah sequence via LinearMap;
noncommutative differential graded algebra via GradDeriv S.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_350626

universe u v

/-- A differential graded structure (Ω^0, Ω^1) inside a ring S with exterior derivative d. -/
structure GradDeriv (S : Type u) [Ring S] where
  isDeg0 : S → Prop
  isDeg1 : S → Prop
  d : S → S
  one_deg0 : isDeg0 1
  mul_deg01 : ∀ {a α}, isDeg0 a → isDeg1 α → isDeg1 (a * α)
  mul_deg10 : ∀ {α a}, isDeg1 α → isDeg0 a → isDeg1 (α * a)
  d_deg0 : ∀ {a}, isDeg0 a → isDeg1 (d a)
  d_add : ∀ x y, d (x + y) = d x + d y
  d_one : d 1 = 0
  d_sq_zero : ∀ {a}, isDeg0 a → d (d a) = 0
  leibniz00 : ∀ {a b}, isDeg0 a → isDeg0 b → d (a * b) = d a * b + a * d b
  leibniz01 : ∀ {a α}, isDeg0 a → isDeg1 α → d (a * α) = d a * α + a * d α
  leibniz10 : ∀ {α a}, isDeg1 α → isDeg0 a → d (α * a) = d α * a - α * d a

/-- Curvature F(A) = d(A) + A * A of a connection 1-form A ∈ Ω^1. -/
def curv {S : Type u} [Ring S] (D : GradDeriv S) (A : S) : S :=
  D.d A + A * A

/-- Gauge transformation A^g = g * A * g⁻¹ - d(g) * g⁻¹ by a degree-0 gauge element g ∈ Sˣ. -/
def gaugeAct {S : Type u} [Ring S] (D : GradDeriv S) (g : Sˣ) (A : S) : S :=
  g.val * A * g.inv - D.d g.val * g.inv

theorem main : (∀ (R : Type u) [CommRing R] (A T : Type v) [AddCommGroup A] [Module R A] [AddCommGroup T] [Module R T] (a : A →ₗ[R] T), Function.Surjective a → Nonempty ({h : T →ₗ[R] A // a.comp h = LinearMap.id} ≃ {ω : A →ₗ[R] LinearMap.ker a // ω.comp (LinearMap.ker a).subtype = LinearMap.id}) ∧ (∀ h : {h : T →ₗ[R] A // a.comp h = LinearMap.id}, Nonempty (A ≃ₗ[R] (LinearMap.ker a × T)))) ∧ (∀ (S : Type u) [Ring S] (D : GradDeriv S) (g : Sˣ) (A : S), D.isDeg0 g.val → D.isDeg0 g.inv → D.isDeg1 A → D.d g.inv = -(g.inv * D.d g.val * g.inv) ∧ curv D (gaugeAct D g A) = g.val * curv D A * g.inv ∧ (curv D A = 0 ↔ curv D (gaugeAct D g A) = 0)) := by sorry

end OMA.S_mo_350626
