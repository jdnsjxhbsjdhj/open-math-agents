import Mathlib

/-!
# Lattice Yang-Mills: the quantum expectation of the plaquettes is the mean speed of the gradient flow

Source: https://mathoverflow.net/questions/381343
Credit: @Kay0k1

The post asks for examples of what the Yang-Mills quantum field theory tells about solutions of the Yang-Mills heat equation, and more generally
what the quantum theory of an action tells about its gradient flow.  The theorem gives an exact example for the
lattice regularization with the Wilson action, for non-abelian gauge groups.

`E` is the finite set of links and `P` the finite set of plaquettes.  The boundary `bd p` is a word of `ℓ` letters (`ℓ = 4` on a
cubic lattice).  A letter is a link with an orientation, and no link occurs twice in the same word.  A field `U` gives a matrix for each link,
`hol U w` is the ordered product along `w`, and the Wilson action is `β ∑_p (N - Re tr hol U (bd p))`.

The gauge group is a compact subgroup `H` of `U(N)`.  The matrices `X a` generate one parameter subgroups of `H` and satisfy the
Casimir relation `∑ X_a² = - C`.  For `SU(N)` this is an orthogonal basis of the Lie algebra.  `grad S X U e a` is the derivative of `S` when
`U e` moves in the direction `X a (U e)`.  The gradient flow is `dU_e/dt = - (∑_a grad S X U e a X_a) U_e`.  This is the lattice Yang-Mills heat
equation (Wilson flow).  The lattice quantum theory is the measure `exp (- S) dμ`, where `μ` is the normalized Haar measure on the fields.

(1) Along each solution of the flow the action has the derivative `- |grad S|²`.
(2) The quantum theory computes the mean of this rate: the integral of `|grad S|²` is `C ℓ` times the integral of
    `β N |P| - S = β ∑_p Re tr hol U (bd p)`, both with the weight `exp (- S)`.
(3) So if each lattice field is the initial value of a solution of the flow, then the mean initial speed of the action along these
    solutions is `- C ℓ` times the expectation of `β ∑_p Re tr hol U (bd p)`.
-/

namespace OMA.S_mo_381343

open MeasureTheory Matrix

/-- A letter: the matrix of a link, or its adjoint for the opposite orientation. -/
def letter {N : ℕ} {E : Type} (U : E → Matrix (Fin N) (Fin N) ℂ) (l : E × Bool) : Matrix (Fin N) (Fin N) ℂ :=
  if l.2 then U l.1 else (U l.1)ᴴ

/-- The ordered product along a word. -/
def hol {N : ℕ} {E : Type} (U : E → Matrix (Fin N) (Fin N) ℂ) : List (E × Bool) → Matrix (Fin N) (Fin N) ℂ
  | [] => 1
  | l :: w => letter U l * hol U w

/-- The Wilson action. -/
noncomputable def wilson {N : ℕ} {E P : Type} [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    (U : E → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  β * ∑ p, ((N : ℝ) - (trace (hol U (bd p))).re)

/-- Multiply the matrix of the link `e` by `K` from the left. -/
def move {N : ℕ} {E : Type} [DecidableEq E] (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K : Matrix (Fin N) (Fin N) ℂ) :
    E → Matrix (Fin N) (Fin N) ℂ := Function.update U e (K * U e)

/-- The derivative of `S` at `U` for the link `e` and the direction `X a`. -/
noncomputable def grad {N : ℕ} {E A : Type} [DecidableEq E] (S : (E → Matrix (Fin N) (Fin N) ℂ) → ℝ)
    (X : A → Matrix (Fin N) (Fin N) ℂ) (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (a : A) : ℝ :=
  deriv (fun s : ℝ => S (move U e (NormedSpace.exp (s • X a)))) 0

/-- `U` solves the gradient flow of `S` (the equation is stated for the matrix entries). -/
def IsFlow {N : ℕ} {E A : Type} [DecidableEq E] [Fintype A] (S : (E → Matrix (Fin N) (Fin N) ℂ) → ℝ)
    (X : A → Matrix (Fin N) (Fin N) ℂ) (U : ℝ → E → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ t e i j, HasDerivAt (fun t => U t e i j) ((-(∑ a, grad S X (U t) e a • X a) * U t e) i j) t

/-- The matrices of a field with values in the gauge group. -/
def link {N : ℕ} {E : Type} {H : Subgroup (unitaryGroup (Fin N) ℂ)} (g : E → H) : E → Matrix (Fin N) (Fin N) ℂ :=
  fun e => ((g e : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)

theorem main :
    ∀ (N : ℕ) (E P A : Type) [Fintype E] [DecidableEq E] [Fintype P] [Fintype A] (β C : ℝ) (ℓ : ℕ) (bd : P → List (E × Bool))
      (H : Subgroup (unitaryGroup (Fin N) ℂ)) [CompactSpace H] (X : A → Matrix (Fin N) (Fin N) ℂ),
      (∀ p, ((bd p).map Prod.fst).Nodup ∧ (bd p).length = ℓ) →
      (∀ a (s : ℝ), ∃ h : H, ((h : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (s • X a)) →
      ∑ a, X a * X a = (-C) • (1 : Matrix (Fin N) (Fin N) ℂ) →
      -- (1)
      (∀ U : ℝ → E → Matrix (Fin N) (Fin N) ℂ, IsFlow (wilson β bd) X U →
        ∀ t, HasDerivAt (fun t => wilson β bd (U t)) (-∑ e, ∑ a, grad (wilson β bd) X (U t) e a ^ 2) t) ∧
      (∀ [MeasurableSpace (E → H)] [BorelSpace (E → H)] (μ : Measure (E → H)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
        -- (2)
        ∫ g, (∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2) * Real.exp (-wilson β bd (link g)) ∂μ =
          C * ℓ * ∫ g, (β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g)) ∂μ ∧
        -- (3)
        (∀ Φ : (E → H) → ℝ → E → Matrix (Fin N) (Fin N) ℂ, (∀ g, IsFlow (wilson β bd) X (Φ g) ∧ Φ g 0 = link g) →
          ∫ g, deriv (fun t => wilson β bd (Φ g t)) 0 * Real.exp (-wilson β bd (link g)) ∂μ =
            -(C * ℓ) * ∫ g, (β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g)) ∂μ)) := by
  sorry

end OMA.S_mo_381343
