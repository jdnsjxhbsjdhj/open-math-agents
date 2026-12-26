import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Quadratic Z/2 splitting of the D_4-Galois descent leaf.

For the sign involution tau(q1) = q1, tau(p1) = p1, tau(q2) = -q2, tau(p2) = -p2 of the
Weyl skew field W = F(q1, p1, q2, p2), the fixed skew field W^tau is generated over F by
q1, p1, x = q2^2 and y = q2^-1 * p2 (indeed W = W^tau + W^tau * q2, and conjugation by q2
preserves W^tau since q2 * y * q2^-1 = y - x^-1).

H1: this fixed-ring generation statement (rank one Z/2 invariants of a Weyl pair).
H2: the D_4 x Z/2 descent core: two commuting Weyl pairs fixed by tau, Gamma1, Gamma2,
    Gamma3 whose generated skew field over F contains q1, p1, q2^2 and q2^-1 * p2.
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- The tau-fixed skew field of W is generated over F by q1, p1, q2^2 and q2^-1 * p2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let F := FractionRing (MvPolynomial (Fin 2) K)
  ∀ (W : Type) [DivisionRing W] [Algebra F W],
  let A := algebraMap F W
  ∀ (q1 p1 q2 p2 : W),
  q1 * q2 = q2 * q1 → p1 * p2 = p2 * p1 → p1 * q1 = q1 * p1 + 1 →
  p2 * q2 = q2 * p2 + 1 → p1 * q2 = q2 * p1 → p2 * q1 = q1 * p2 →
  (∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
    q1 ∈ S → p1 ∈ S → q2 ∈ S → p2 ∈ S → ∀ w, w ∈ S) →
  ∀ (τ : W →+* W),
  (∀ f : F, τ (A f) = A f) → τ q1 = q1 → τ p1 = p1 → τ q2 = -q2 → τ p2 = -p2 →
  ∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
    q1 ∈ S → p1 ∈ S → q2 * q2 ∈ S → q2⁻¹ * p2 ∈ S → ∀ w, τ w = w → w ∈ S

/-- D_4 x Z/2 descent core: invariant Weyl pairs generating q1, p1, q2^2, q2^-1 * p2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let F := FractionRing (MvPolynomial (Fin 2) K)
  let pF := algebraMap (MvPolynomial (Fin 2) K) F
  ∀ (W : Type) [DivisionRing W] [Algebra F W] (g2 : WeylAlgebra F 2 →ₐ[F] W),
  IsFractionEmbedding g2.toRingHom →
  let A := algebraMap F W
  let l1 := A (pF (MvPolynomial.X 0)); let l2 := A (pF (MvPolynomial.X 1))
  ∀ (q1 p1 q2 p2 : W),
  q1 * q2 = q2 * q1 → p1 * p2 = p2 * p1 → p1 * q1 = q1 * p1 + 1 →
  p2 * q2 = q2 * p2 + 1 → p1 * q2 = q2 * p1 → p2 * q1 = q1 * p2 →
  (∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
    q1 ∈ S → p1 ∈ S → q2 ∈ S → p2 ∈ S → ∀ w, w ∈ S) →
  ∀ (τ Γ1 Γ2 Γ3 : W →+* W),
  (∀ f : F, τ (A f) = A f) → τ q1 = q1 → τ p1 = p1 → τ q2 = -q2 → τ p2 = -p2 →
  (∀ w, τ (τ w) = w) →
  Γ1 l1 = -l1 → Γ1 l2 = l2 → Γ2 l1 = l1 → Γ2 l2 = -l2 → Γ3 l1 = l2 → Γ3 l2 = l1 →
  (let M := q1 * p2 + q2 * p1
   let X0 := 2⁻¹ * (q1 + q2); let DY0 := 2⁻¹ * (q2 - q1); let DX0 := p1 + p2; let Y0 := p1 - p2
   let fm := fun l => (M - 2⁻¹ - l) * (M - 2⁻¹ + l)⁻¹
   let fp := fun l => (M + 2⁻¹ + l) * (M + 2⁻¹ - l)⁻¹
   Γ1 X0 = fm l1 * X0 ∧ Γ1 Y0 = fm l1 * Y0 ∧ Γ1 DX0 = fp l1 * DX0 ∧ Γ1 DY0 = fp l1 * DY0 ∧
   Γ2 X0 = fm l2 * X0 ∧ Γ2 Y0 = fm l2 * Y0 ∧ Γ2 DX0 = fp l2 * DX0 ∧ Γ2 DY0 = fp l2 * DY0 ∧
   Γ3 q1 = q1 ∧ Γ3 p1 = p1 ∧ Γ3 q2 = q2 ∧ Γ3 p2 = p2) →
  let fix := fun x : W => τ x = x ∧ Γ1 x = x ∧ Γ2 x = x ∧ Γ3 x = x
  ∃ (X1 D1 X2 D2 : W),
    fix X1 ∧ fix D1 ∧ fix X2 ∧ fix D2 ∧
    X1 * X2 = X2 * X1 ∧ D1 * D2 = D2 * D1 ∧ D1 * X1 = X1 * D1 + 1 ∧
    D2 * X2 = X2 * D2 + 1 ∧ D1 * X2 = X2 * D1 ∧ D2 * X1 = X1 * D2 ∧
    ∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
      X1 ∈ S → D1 ∈ S → X2 ∈ S → D2 ∈ S →
      q1 ∈ S ∧ p1 ∈ S ∧ q2 * q2 ∈ S ∧ q2⁻¹ * p2 ∈ S

theorem main : H1 → H2 → OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hH1 hH2 K _ _ _ F pF W _ _ g2 hg2 A l1 l2 q1 p1 q2 p2 hq12 hp12 hp1q1 hp2q2 hp1q2 hp2q1
    hgen τ Γ1 Γ2 Γ3 hτF hτq1 hτp1 hτq2 hτp2 hτ2 hΓ1l1 hΓ1l2 hΓ2l1 hΓ2l2 hΓ3l1 hΓ3l2 hcoc
  obtain ⟨X1, D1, X2, D2, hfX1, hfD1, hfX2, hfD2, r1, r2, r3, r4, r5, r6, hS⟩ :=
    hH2 K W g2 hg2 q1 p1 q2 p2 hq12 hp12 hp1q1 hp2q2 hp1q2 hp2q1 hgen τ Γ1 Γ2 Γ3
      hτF hτq1 hτp1 hτq2 hτp2 hτ2 hΓ1l1 hΓ1l2 hΓ2l1 hΓ2l2 hΓ3l1 hΓ3l2 hcoc
  refine ⟨X1, D1, X2, D2, hfX1, hfD1, hfX2, hfD2, r1, r2, r3, r4, r5, r6, ?_⟩
  intro S hSinv hSF hX1 hD1 hX2 hD2 w hw
  obtain ⟨m1, m2, m3, m4⟩ := hS S hSinv hSF hX1 hD1 hX2 hD2
  exact hH1 K W q1 p1 q2 p2 hq12 hp12 hp1q1 hp2q2 hp1q2 hp2q1 hgen τ hτF hτq1 hτp1 hτq2 hτp2
    S hSinv hSF m1 m2 m3 m4 w hw

end OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
