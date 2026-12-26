import Mathlib

namespace OMA.S_mo_406364

/-!
Absolutely indecomposable quiver representations and moduli spaces (MathOverflow 406364).

For a quiver Q = (V, E, src, tgt) and a dimension vector alpha : V -> N:
- The representation space R(Q, alpha) has dimension sum_e alpha(src e) * alpha(tgt e).
- The gauge group GL(alpha) has dimension sum_v alpha(v)^2.
- The Euler form is <alpha, beta> = sum_v alpha(v)*beta(v) - sum_e alpha(src e)*beta(tgt e),
  and the Tits quadratic form is q_Q(alpha) = <alpha, alpha>.
- The doubled quiver representation space R(Q_bar, alpha) = T* R(Q, alpha) has
  dimension 2 * dim R(Q, alpha), and the expected dimension of the Nakajima
  quiver variety M(alpha) (symplectic reduction by PGL(alpha)) is
    dim R(Q_bar, alpha) - 2 * (dim GL(alpha) - 1) = 2 - 2 * q_Q(alpha).
- Over a finite field F_q, Kac's polynomial a_{Q, alpha}(q) counts absolutely
  indecomposable representations of Q of dimension vector alpha. For the A_2
  quiver (1 -> 2) and alpha = (1, 1), R(A_2, (1, 1))(F_q) = F_q splits into
  1 decomposable representation (the zero map) and q - 1 nonzero maps which
  all lie in a single GL((1, 1))-orbit, giving a_{A_2, (1, 1)}(q) = 1.
-/

/-- A finite quiver with vertex set Fin nv and arrow set Fin ne. -/
structure FinQuiver where
  nv : ℕ
  ne : ℕ
  src : Fin ne → Fin nv
  tgt : Fin ne → Fin nv

/-- Dimension of the representation space R(Q, alpha) over a field. -/
def repDim (Q : FinQuiver) (α : Fin Q.nv → ℕ) : ℕ :=
  ∑ e : Fin Q.ne, α (Q.src e) * α (Q.tgt e)

/-- Dimension of the gauge group GL(alpha) = prod_v GL(alpha(v)). -/
def glDim (Q : FinQuiver) (α : Fin Q.nv → ℕ) : ℕ :=
  ∑ v : Fin Q.nv, α v * α v

/-- Dimension of the doubled quiver representation space R(Q_bar, alpha) = T* R(Q, alpha). -/
def doubledRepDim (Q : FinQuiver) (α : Fin Q.nv → ℕ) : ℕ :=
  2 * repDim Q α

/-- The integer-valued Euler form <alpha, beta> of a finite quiver Q. -/
def eulerForm (Q : FinQuiver) (α β : Fin Q.nv → ℕ) : ℤ :=
  (∑ v : Fin Q.nv, (α v : ℤ) * (β v : ℤ)) -
  (∑ e : Fin Q.ne, (α (Q.src e) : ℤ) * (β (Q.tgt e) : ℤ))

/-- The Tits quadratic form q_Q(alpha) = <alpha, alpha>. -/
def titsForm (Q : FinQuiver) (α : Fin Q.nv → ℕ) : ℤ :=
  eulerForm Q α α

/-- The A_2 quiver: two vertices (0, 1) and one arrow 0 -> 1. -/
def quiverA2 : FinQuiver where
  nv := 2
  ne := 1
  src _ := 0
  tgt _ := 1

/-- The dimension vector alpha = (1, 1) for A_2. -/
def alpha11 : Fin 2 → ℕ := fun _ => 1

/-- The m-Kronecker quiver: two vertices (0, 1) and m parallel arrows 0 -> 1. -/
def kronecker (m : ℕ) : FinQuiver where
  nv := 2
  ne := m
  src _ := 0
  tgt _ := 1

/-- Main theorem linking quiver Euler/Tits forms, Nakajima quiver variety
    dimensions, and Kac's indecomposable count for A_2:
    (1) Stack dimension identity:
        (repDim Q α : ℤ) - (glDim Q α : ℤ) = -titsForm Q α.
    (2) Symplectic reduction / Nakajima quiver variety dimension identity:
        (doubledRepDim Q α : ℤ) - 2 * ((glDim Q α : ℤ) - 1) = 2 - 2 * titsForm Q α.
    (3) For A_2 and α = (1, 1): repDim = 1, glDim = 2, titsForm = 1, and
        the expected Nakajima variety dimension is 0.
    (4) For the m-Kronecker quiver and α = (1, 1): titsForm = 2 - m, and
        the expected Nakajima variety dimension is 2*m - 2.
    (5) Over any finite field F of cardinality q, the representation space
        R(A_2, (1, 1))(F) ≃ F partitions into 1 zero (decomposable) element
        and q - 1 nonzero elements, all of which lie in a single
        (F^* x F^*)-orbit under (g_0, g_1) · x = g_1 * x * g_0⁻¹. -/
theorem main :
    (∀ (Q : FinQuiver) (α : Fin Q.nv → ℕ),
       (repDim Q α : ℤ) - (glDim Q α : ℤ) = -titsForm Q α) ∧
    (∀ (Q : FinQuiver) (α : Fin Q.nv → ℕ),
       (doubledRepDim Q α : ℤ) - 2 * ((glDim Q α : ℤ) - 1) =
       2 - 2 * titsForm Q α) ∧
    (repDim quiverA2 alpha11 = 1 ∧
     glDim quiverA2 alpha11 = 2 ∧
     titsForm quiverA2 alpha11 = 1 ∧
     (doubledRepDim quiverA2 alpha11 : ℤ) - 2 * ((glDim quiverA2 alpha11 : ℤ) - 1) = 0) ∧
    (∀ m : ℕ,
       titsForm (kronecker m) alpha11 = 2 - (m : ℤ) ∧
       (doubledRepDim (kronecker m) alpha11 : ℤ) -
         2 * ((glDim (kronecker m) alpha11 : ℤ) - 1) = 2 * (m : ℤ) - 2) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
       (Finset.univ.filter (fun x : F => x ≠ 0)).card = Fintype.card F - 1 ∧
       (∀ x y : F, x ≠ 0 → y ≠ 0 → ∃ g0 g1 : Fˣ, (g1 : F) * x * ((g0 : F)⁻¹) = y)) := by
  sorry

end OMA.S_mo_406364
