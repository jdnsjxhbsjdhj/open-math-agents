import Mathlib

/-!
# No multiplication on Steenbrink's double complex

Source: https://mathoverflow.net/questions/370953

Let f : X -> Delta be a semistable degeneration, Y the central fibre. Steenbrink's double complex is
A^(p,q) = C u_(p+1) (x) Omega_X^(p+q+1)(log Y) / W_p with d'(u_p w) = u_(p+1) (dt/t) w and d''(u_p w) = u_p dw, and there is a quasi-isomorphism
mu from Omega_(X/Delta)(log Y) (x) O_Y to Tot(A), w -> u_1 (dt/t) w up to sign. The question: is there a multiplication on Tot(A) compatible with
the multiplication of Omega_(X/Delta)(log Y) (x) O_Y under mu?

The theorem: no O_X-bilinear one exists, already at a double point t = x y of a surface. It is enough to look at the total degrees 0 and 1. There are
no O_X-bilinear products Tot^0 x Tot^0 -> Tot^0, Tot^1 x Tot^0 -> Tot^1, Tot^0 x Tot^1 -> Tot^1 satisfying the Leibniz rule for elements of degree 0 and
mu(1) mu(1) = mu(1). Neither associativity nor commutativity nor a unit nor compatibility with the weight filtration is assumed.

Local description. O is the local ring of functions, with coordinates x, y (convergent, formal or polynomial functions, see LogChart). With
w = dx/x dy/y, the log 1-forms are a dx/x + b dy/y = (a, b) in O x O and the log 2-forms are c w = c in O. The weight filtration is by the number of
poles: W_0 of 1-forms is {(a, b) : x | a, y | b}, W_0 of 2-forms is the ideal (x y), W_1 of 2-forms is the ideal (x, y). The form dt/t is (1, 1).
Hence Tot^0 = A^(0,0) = O^2 / W_0 and Tot^1 = A^(0,1) + A^(1,0) = O/(x y) + O/(x, y). The differential sends (a, b) to
(x db/dx - y da/dy, b - a).
-/

namespace OMA.S_mo_370953

/-- A ring O of functions in two coordinates x, y with its partial derivatives, such that x, y is a regular sequence in either order
and generates a proper ideal. -/
structure LogChart (O : Type) [CommRing O] [Algebra ℂ O] where
  x : O
  y : O
  dx : Derivation ℂ O O
  dy : Derivation ℂ O O
  dx_x : dx x = 1
  dx_y : dx y = 0
  dy_x : dy x = 0
  dy_y : dy y = 1
  reg_x : ∀ a, x * a = 0 → a = 0
  reg_y : ∀ a, y * a = 0 → a = 0
  reg_xy : ∀ a, y ∣ x * a → y ∣ a
  reg_yx : ∀ a, x ∣ y * a → x ∣ a
  proper : (1 : O) ∉ Ideal.span {x, y}

variable {O : Type} [CommRing O] [Algebra ℂ O] (T : LogChart O)

/-- W_0 of the log 1-forms a dx/x + b dy/y: the forms without poles. -/
def LogChart.W0 : Submodule O (O × O) := Submodule.prod (Ideal.span {T.x}) (Ideal.span {T.y})

/-- Tot^0 = A^(0,0): log 1-forms modulo W_0. -/
abbrev LogChart.Tot0 : Type := (O × O) ⧸ T.W0

/-- Tot^1 = A^(0,1) + A^(1,0): log 2-forms modulo W_0, and log 2-forms modulo W_1. -/
abbrev LogChart.Tot1 : Type := (O ⧸ Ideal.span {T.x * T.y}) × (O ⧸ Ideal.span {T.x, T.y})

/-- The total differential on log 1-forms: a dx/x + b dy/y goes to its exterior derivative (x db/dx - y da/dy) w in A^(0,1), and to
dt/t (a dx/x + b dy/y) = (b - a) w in A^(1,0). -/
noncomputable def LogChart.preD : O × O →ₗ[ℂ] T.Tot1 :=
  LinearMap.prod
    ((Submodule.mkQ (Ideal.span {T.x * T.y})).restrictScalars ℂ ∘ₗ
      (LinearMap.mulLeft ℂ T.x ∘ₗ T.dx.toLinearMap ∘ₗ LinearMap.snd ℂ O O -
        LinearMap.mulLeft ℂ T.y ∘ₗ T.dy.toLinearMap ∘ₗ LinearMap.fst ℂ O O))
    ((Submodule.mkQ (Ideal.span {T.x, T.y})).restrictScalars ℂ ∘ₗ (LinearMap.snd ℂ O O - LinearMap.fst ℂ O O))

/-- The total differential Tot^0 -> Tot^1. -/
noncomputable def LogChart.D : T.Tot0 →ₗ[ℂ] T.Tot1 :=
  ((T.W0.restrictScalars ℂ).liftQ T.preD (by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.1 ha
    obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton.1 hb
    refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_) ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    · refine Ideal.mem_span_singleton.2 ⟨T.dx b' - T.dy a', ?_⟩
      show T.x * T.dx (T.y * b') - T.y * T.dy (T.x * a') = _
      simp only [Derivation.leibniz, T.dx_y, T.dy_x, smul_eq_mul]; ring
    · exact Ideal.mem_span_pair.2 ⟨-a', b', show -a' * T.x + b' * T.y = T.y * b' - T.x * a' by ring⟩)) ∘ₗ
  (Submodule.Quotient.restrictScalarsEquiv ℂ T.W0).symm.toLinearMap

/-- The class of dt/t = dx/x + dy/y in Tot^0, that is, mu(1). -/
def LogChart.muOne : T.Tot0 := Submodule.Quotient.mk (1, 1)

theorem main :
    Nonempty (LogChart (MvPolynomial (Fin 2) ℂ)) ∧
    ∀ (O : Type) [CommRing O] [Algebra ℂ O] (T : LogChart O) (e : ℂ), e ≠ 0 →
      ¬ ∃ (m00 : T.Tot0 →ₗ[O] T.Tot0 →ₗ[O] T.Tot0) (m10 : T.Tot1 →ₗ[O] T.Tot0 →ₗ[O] T.Tot1)
          (m01 : T.Tot0 →ₗ[O] T.Tot1 →ₗ[O] T.Tot1),
        (∀ a b, T.D (m00 a b) = m10 (T.D a) b + m01 a (T.D b)) ∧
        m00 (e • T.muOne) (e • T.muOne) = e • T.muOne := by
  sorry

end OMA.S_mo_370953
