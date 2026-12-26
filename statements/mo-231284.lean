import Mathlib

/-!
# Distinguishing the PBW and Duflo star products on `S(sl_2)` and scaling `U_ħ(g)`

Source: https://mathoverflow.net/q/231284
- Question body: for a finite-dimensional Lie algebra `g`, recalls the identification of
  `S(g)` with polynomial functions on `g*` equipped with the KKS Poisson bracket, the
  `ħ`-scaled enveloping algebra `U_ħ = U(g_ħ)` with bracket `ħ • [X, Y]` (commutative at
  `ħ = 0`), the PBW star product `m_pbw` pulled back from `U(g)` via symmetrization, and
  the Duflo isomorphism / star product `m_d` leaving the Poisson center `S(g)^g` undeformed.
- Comment 1: notes that specializing `U_ħ` at `ħ = 1` recovers `U(g)`, so restricting the
  Duflo isomorphism recovers `S(g)^g ≃ Z(U(g))`.

Conventions:
- `k : Type` is a field of characteristic `0`.
- `ScaledLie g ħ` is `g` with bracket `ħ • ⁅X, Y⁆`; we state the universal enveloping
  algebra properties at `ħ = 0` (commutativity) and `ħ ≠ 0` (algebra isomorphism with
  `UniversalEnvelopingAlgebra k g`, covering `ħ = 1`).
- For `sl_2(k)` (generators `e, f, h` corresponding to `0, 1, 2 : Fin 3`, bracket
  `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`), `poissonSl2` is the KKS Poisson bracket
  on `MvPolynomial (Fin 3) k`, `casimirPoly = h^2 + 4ef`, `casimirElem A E F H = H^2 + 2(EF + FE)`,
  `symC = casimirElem`, `symC2` is the full symmetrized image of `casimirPoly^2`
  (averaging over all permutations of the letters in each monomial), and `dufloOp` is the
  truncated Duflo differential operator `1 + (1/6) Q(∂) + (1/120) Q(∂)^2` where
  `Q(∂) = ∂_h^2 + ∂_e ∂_f`.
- Not stated: the general existence of the Duflo star product for arbitrary
  finite-dimensional Lie algebras `g` (Kontsevich formality / Duflo's theorem in full
  generality), nor the formal power series completion `S(g)[[ħ]]`.

Credit: @yhay81
-/

namespace OMA.S_mo_231284

/-- Type synonym of a Lie algebra `g` equipped with the scaled bracket `ħ • ⁅X, Y⁆`. -/
def ScaledLie {k : Type} [Field k] (g : Type) [LieRing g] [LieAlgebra k g] (_ħ : k) : Type := g

instance scaledLieAddCommGroup {k : Type} [Field k] (g : Type) [LieRing g] [LieAlgebra k g] (ħ : k) :
    AddCommGroup (ScaledLie (k := k) g ħ) := inferInstanceAs (AddCommGroup g)

instance scaledLieModule {k : Type} [Field k] (g : Type) [LieRing g] [LieAlgebra k g] (ħ : k) :
    Module k (ScaledLie (k := k) g ħ) := inferInstanceAs (Module k g)

instance scaledLieBracket {k : Type} [Field k] (g : Type) [LieRing g] [LieAlgebra k g] (ħ : k) :
    Bracket (ScaledLie (k := k) g ħ) (ScaledLie (k := k) g ħ) where
  bracket x y := ħ • @Bracket.bracket g g (@LieRing.toBracket g _) x y

instance scaledLieRing {k : Type} [Field k] (g : Type) [LieRing g] [LieAlgebra k g] (ħ : k) :
    LieRing (ScaledLie (k := k) g ħ) where
  add_lie x y z := by
    let x' : g := x; let y' : g := y; let z' : g := z
    change ħ • ⁅x' + y', z'⁆ = ħ • ⁅x', z'⁆ + ħ • ⁅y', z'⁆
    rw [add_lie, smul_add]
  lie_add x y z := by
    let x' : g := x; let y' : g := y; let z' : g := z
    change ħ • ⁅x', y' + z'⁆ = ħ • ⁅x', y'⁆ + ħ • ⁅x', z'⁆
    rw [lie_add, smul_add]
  lie_self x := by
    let x' : g := x
    change ħ • ⁅x', x'⁆ = 0
    rw [lie_self, smul_zero]
  leibniz_lie x y z := by
    let x' : g := x; let y' : g := y; let z' : g := z
    change ħ • ⁅x', ħ • ⁅y', z'⁆⁆ = ħ • ⁅ħ • ⁅x', y'⁆, z'⁆ + ħ • ⁅y', ħ • ⁅x', z'⁆⁆
    rw [lie_smul, smul_lie, lie_smul, leibniz_lie, smul_add, smul_add]

instance scaledLieAlgebra {k : Type} [Field k] (g : Type) [LieRing g] [LieAlgebra k g] (ħ : k) :
    LieAlgebra k (ScaledLie (k := k) g ħ) where
  lie_smul c x y := by
    let x' : g := x; let y' : g := y
    change ħ • ⁅x', c • y'⁆ = c • (ħ • ⁅x', y'⁆)
    rw [lie_smul, smul_comm]

/-- The Lie algebra `sl_2(k)` realized as traceless `2 × 2` matrices. -/
noncomputable def sl2Sub (k : Type) [Field k] :
    @LieSubalgebra k (Matrix (Fin 2) (Fin 2) k) _
      LieRing.ofAssociativeRing
      (LieAlgebra.ofAssociativeAlgebra (R := k) (A := Matrix (Fin 2) (Fin 2) k)) :=
  letI : LieRing (Matrix (Fin 2) (Fin 2) k) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (Matrix (Fin 2) (Fin 2) k) := LieAlgebra.ofAssociativeAlgebra
  { carrier := {A | Matrix.trace A = 0}
    add_mem' := fun {a b} ha hb => by
      change (a + b).trace = 0; rw [Matrix.trace_add, ha, hb, add_zero]
    zero_mem' := by simp
    smul_mem' := fun c {a} ha => by
      change (c • a).trace = 0; rw [Matrix.trace_smul, ha, smul_zero]
    lie_mem' := fun {a b} _ _ => by
      change (a * b - b * a).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] }

/-- Generator `e = E_{01}` of `sl_2(k)`. -/
def sl2E (k : Type) [Field k] : sl2Sub k :=
  ⟨!![0, 1; 0, 0], by change Matrix.trace !![0, 1; 0, 0] = 0; rw [Matrix.trace_fin_two]; simp⟩

/-- Generator `f = E_{10}` of `sl_2(k)`. -/
def sl2F (k : Type) [Field k] : sl2Sub k :=
  ⟨!![0, 0; 1, 0], by change Matrix.trace !![0, 0; 1, 0] = 0; rw [Matrix.trace_fin_two]; simp⟩

/-- Generator `h = E_{00} - E_{11}` of `sl_2(k)`. -/
def sl2H (k : Type) [Field k] : sl2Sub k :=
  ⟨!![1, 0; 0, -1], by change Matrix.trace !![1, 0; 0, -1] = 0; rw [Matrix.trace_fin_two]; simp⟩

/-- KKS Poisson bracket on `S(sl_2) = k[e, f, h]` where `X 0 = e`, `X 1 = f`, `X 2 = h`. -/
noncomputable def poissonSl2 {k : Type} [Field k] (p q : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k :=
  (MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 1 q - MvPolynomial.pderiv 1 p * MvPolynomial.pderiv 0 q) *
    MvPolynomial.X 2 +
  (MvPolynomial.pderiv 2 p * MvPolynomial.pderiv 0 q - MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 2 q) *
    (2 * MvPolynomial.X 0) +
  (MvPolynomial.pderiv 1 p * MvPolynomial.pderiv 2 q - MvPolynomial.pderiv 2 p * MvPolynomial.pderiv 1 q) *
    (2 * MvPolynomial.X 1)

/-- The quadratic Casimir polynomial `C = h^2 + 4ef` in `S(sl_2)`. -/
noncomputable def casimirPoly (k : Type) [Field k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 2 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1

/-- The quadratic Laplacian `Q(∂) = ∂_h^2 + ∂_e ∂_f` on `S(sl_2)`. -/
noncomputable def casimirLap {k : Type} [Field k] (p : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k :=
  MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p) + MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p)

/-- The truncated Duflo operator `j^{1/2}(∂) = 1 + (1/6) Q(∂) + (1/120) Q(∂)^2` on `S(sl_2)`. -/
noncomputable def dufloOp {k : Type} [Field k] [CharZero k] (p : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k :=
  p + (6 : k)⁻¹ • casimirLap p + (120 : k)⁻¹ • casimirLap (casimirLap p)

/-- The Casimir element `Ω = H^2 + 2(EF + FE)` for an `sl_2`-triple `(E, F, H)` in a `k`-algebra. -/
def casimirElem {k A : Type} [Field k] [Ring A] [Algebra k A] (E F H : A) : A :=
  H ^ 2 + 2 * (E * F + F * E)

/-- Symmetrized product of the 12 distinct orderings of `(H, H, E, F)`. -/
def symH2EF {k A : Type} [Field k] [Ring A] [Algebra k A] (E F H : A) : A :=
  (12 : k)⁻¹ •
    (H * H * E * F + H * E * H * F + H * E * F * H + E * H * H * F + E * H * F * H + E * F * H * H +
     H * H * F * E + H * F * H * E + H * F * E * H + F * H * H * E + F * H * E * H + F * E * H * H)

/-- Symmetrized product of the 6 distinct orderings of `(E, E, F, F)`. -/
def symE2F2 {k A : Type} [Field k] [Ring A] [Algebra k A] (E F : A) : A :=
  (6 : k)⁻¹ •
    (E * E * F * F + E * F * E * F + E * F * F * E + F * E * E * F + F * E * F * E + F * F * E * E)

/-- Symmetrized image `sym(C^2)` of `C^2 = h^4 + 8 h^2 ef + 16 e^2 f^2`. -/
def symC2 {k A : Type} [Field k] [Ring A] [Algebra k A] (E F H : A) : A :=
  H ^ 4 + 8 * symH2EF (k := k) E F H + 16 * symE2F2 (k := k) E F

/-- `sl_2` commutation relations in an associative `k`-algebra. -/
def IsSl2Triple {k A : Type} [Field k] [Ring A] [Algebra k A] (E F H : A) : Prop :=
  H * E - E * H = 2 * E ∧ H * F - F * H = -2 * F ∧ E * F - F * E = H

/-- For every Lie algebra `g`, `U(g_0)` is commutative and `U(g_ħ) ≃ₐ U(g)` for `ħ ≠ 0`
(in particular at `ħ = 1`); on `S(sl_2)` the KKS Poisson bracket makes `C = h^2 + 4ef`
Poisson-central; for every `sl_2`-triple the Casimir `Ω` is central and
`sym(C)^2 - sym(C^2) = (4/3) Ω`; in `U(sl_2)`, `m_pbw(C, C) = C^2 + (4/3) C ≠ C^2` while
the Duflo operator `j^{1/2}(∂)` maps `C ↦ C + 1` and `C^2 ↦ C^2 + (10/3) C + 1` so that
`sym(j^{1/2}(∂)(C^2)) = sym(j^{1/2}(∂)(C))^2 = (Ω + 1)^2`. -/
theorem main : ∀ (k : Type) [Field k] [CharZero k], (∀ (g : Type) [LieRing g] [LieAlgebra k g], (∀ x y : ScaledLie (k := k) g 0, UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y = UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x) ∧ (∀ ħ : k, ħ ≠ 0 → Nonempty (UniversalEnvelopingAlgebra k (ScaledLie (k := k) g ħ) ≃ₐ[k] UniversalEnvelopingAlgebra k g))) ∧ (∀ p q r : MvPolynomial (Fin 3) k, poissonSl2 p q = -poissonSl2 q p ∧ poissonSl2 p (q * r) = poissonSl2 p q * r + q * poissonSl2 p r ∧ poissonSl2 p (poissonSl2 q r) + poissonSl2 q (poissonSl2 r p) + poissonSl2 r (poissonSl2 p q) = 0 ∧ poissonSl2 p (casimirPoly k) = 0) ∧ (∀ (A : Type) [Ring A] [Algebra k A] (E F H : A), IsSl2Triple (k := k) E F H → (casimirElem (k := k) E F H * E = E * casimirElem (k := k) E F H ∧ casimirElem (k := k) E F H * F = F * casimirElem (k := k) E F H ∧ casimirElem (k := k) E F H * H = H * casimirElem (k := k) E F H) ∧ symC2 (k := k) E F H = casimirElem (k := k) E F H ^ 2 - (4 / 3 : k) • casimirElem (k := k) E F H ∧ casimirElem (k := k) E F H ^ 2 - symC2 (k := k) E F H = (4 / 3 : k) • casimirElem (k := k) E F H) ∧ (dufloOp (1 : MvPolynomial (Fin 3) k) = 1 ∧ dufloOp (casimirPoly k) = casimirPoly k + 1 ∧ dufloOp (casimirPoly k ^ 2) = casimirPoly k ^ 2 + (10 / 3 : k) • casimirPoly k + 1) ∧ (letI : LieRing (Matrix (Fin 2) (Fin 2) k) := LieRing.ofAssociativeRing; letI : LieAlgebra k (Matrix (Fin 2) (Fin 2) k) := LieAlgebra.ofAssociativeAlgebra; let E : UniversalEnvelopingAlgebra k (sl2Sub k) := UniversalEnvelopingAlgebra.ι k (sl2E k); let F : UniversalEnvelopingAlgebra k (sl2Sub k) := UniversalEnvelopingAlgebra.ι k (sl2F k); let H : UniversalEnvelopingAlgebra k (sl2Sub k) := UniversalEnvelopingAlgebra.ι k (sl2H k); let Ω : UniversalEnvelopingAlgebra k (sl2Sub k) := casimirElem (k := k) E F H; let D : (Fin 3 → k) → UniversalEnvelopingAlgebra k (sl2Sub k) := fun p => p 0 • 1 + p 1 • Ω + p 2 • symC2 (k := k) E F H; IsSl2Triple (k := k) E F H ∧ Ω ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k (sl2Sub k)) ∧ Ω ≠ 0 ∧ symC2 (k := k) E F H ≠ Ω ^ 2 ∧ D (fun i => if i = 0 then 1 else if i = 1 then (10 / 3 : k) else 1) = (Ω + 1) ^ 2) := by sorry

end OMA.S_mo_231284
