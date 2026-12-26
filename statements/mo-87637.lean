import Mathlib

/-!
# Affine Loop Algebra sl_2[t, t⁻¹] ⊕ kK, Critical-Level Sugawara Operator, and z df/dz = α f

Source: https://mathoverflow.net/q/87637
The question discusses Beilinson-Drinfeld's Hitchin D-modules arising from the center of the
(completed) universal enveloping algebra of the affine loop Lie algebra `g((t))` at the critical
level, and a comment discusses the regular holonomic differential equation `z df/dz = α f` on `C^×`
(printed in the comment with a typo as `df/dz = α z f`).

This formalization establishes:
1. The untwisted affine Lie algebra `sl_2[t, t⁻¹] ⊕ k K` over any field `k` with `CharZero k`:
   skew-symmetry and the Jacobi identity for the central extension bracket
   `[(X, m, a), (Y, n, b)] = ([X, Y], m + n, m δ_{m+n, 0} Tr(X Y))`.
2. For any restricted level-`κ` representation `ρ` of `sl_2[t, t⁻¹] ⊕ k K` on a `k`-vector space `V`
   (meaning `ρ(K) = κ • id` and for each `v ∈ V`, `ρ(X, m) v = 0` for all sufficiently large `m`),
   the normal-ordered Segal-Sugawara operator
   `L_0(v) = ½ Ω_0(v) + ∑_{m ≥ 1} (E(-m) F(m) + F(-m) E(m) + ½ H(-m) H(m)) v`
   is well-defined and satisfies the exact Virasoro commutation relation
   `L_0 (ρ(X, n) v) - ρ(X, n) (L_0 v) = -((κ + 2) * (n : k)) • ρ(X, n) v`
   for all `X ∈ sl_2`, `n ∈ ℤ`, and `v ∈ V`.
   In particular, at the critical level `κ = -2`, `L_0` commutes with the entire affine loop algebra
   (Feigin-Frenkel centrality), and for any mode with `n ≠ 0` and `ρ(X, n) ≠ 0`, `L_0` commutes with
   `ρ(X, n)` if and only if `κ = -2`.
3. For the differential equation `z f'(z) = α f(z)` on `C^×`: `f(t) = exp(α * (2πi) * t)` solves
   `f'(t) = 2πi α f(t)` with monodromy `f(t + 1) = exp(2πi α) f(t)`, and when `α` is irrational
   (`¬ ∃ q : ℚ, (q : ℝ) = α`), `exp(2πi α)` is not a root of unity (`∀ m ≥ 1, exp(2πi α)^m ≠ 1`).
   (Also noted honestly: the literal equation printed in the comment, `f'(z) = α z f(z)`, instead
   has entire single-valued solution `f(z) = exp(α z^2 / 2)`.)

Not formalized: Hitchin systems, geometric Langlands equivalence, or non-Hitchin Hecke eigensheaves.

Credit: @yhay81
-/

namespace OMA.S_mo_87637

/-- Basis elements `E, F, H` of `sl_2`. -/
inductive SL2B : Type
  | E | F | H
  deriving DecidableEq, Repr

/-- Standard trace form `B(X, Y) = Tr(XY)` on `sl_2` (`B(H,H)=2, B(E,F)=B(F,E)=1`). -/
def sl2Form (k : Type) [Field k] : SL2B → SL2B → k
  | .E, .F => 1 | .F, .E => 1 | .H, .H => 2 | _, _ => 0

/-- Lie bracket `[X, Y]` on `sl_2` represented as a `Fin 3`-like function `SL2B → k`. -/
def sl2Br (k : Type) [Field k] : SL2B → SL2B → (SL2B → k)
  | .H, .E => fun b => if b = .E then 2 else 0
  | .E, .H => fun b => if b = .E then -2 else 0
  | .H, .F => fun b => if b = .F then -2 else 0
  | .F, .H => fun b => if b = .F then 2 else 0
  | .E, .F => fun b => if b = .H then 1 else 0
  | .F, .E => fun b => if b = .H then -1 else 0
  | _, _ => fun _ => 0

/-- A restricted level-`κ` representation of the affine Kac-Moody algebra `sl_2[t, t⁻¹] ⊕ k K`. -/
structure AffSL2Rep (k V : Type) [Field k] [AddCommGroup V] [Module k V] (κ : k) where
  act : SL2B → ℤ → (V →ₗ[k] V)
  comm : ∀ (X Y : SL2B) (m n : ℤ),
    (act X m).comp (act Y n) - (act Y n).comp (act X m) =
      (sl2Br k X Y .E • act .E (m + n) + sl2Br k X Y .F • act .F (m + n) +
       sl2Br k X Y .H • act .H (m + n)) +
        (if m + n = 0 then (m : k) * sl2Form k X Y * κ else 0) • LinearMap.id
  restricted : ∀ v : V, ∃ M : ℕ, ∀ (X : SL2B) (m : ℤ), (M : ℤ) < m → act X m v = 0

/-- Finite truncation of the normal-ordered Sugawara operator `L_0` up to mode `M`. -/
noncomputable def sugawaraTrunc {k V : Type} [Field k] [AddCommGroup V] [Module k V] {κ : k}
    (ρ : AffSL2Rep k V κ) (M : ℕ) (v : V) : V :=
  ((2 : k)⁻¹) • (ρ.act .E 0 (ρ.act .F 0 v) + ρ.act .F 0 (ρ.act .E 0 v) + ((2 : k)⁻¹) • ρ.act .H 0 (ρ.act .H 0 v)) +
    ∑ m ∈ Finset.Icc (1 : ℕ) M,
      (ρ.act .E (-(m : ℤ)) (ρ.act .F (m : ℤ) v) +
       ρ.act .F (-(m : ℤ)) (ρ.act .E (m : ℤ) v) +
       ((2 : k)⁻¹) • ρ.act .H (-(m : ℤ)) (ρ.act .H (m : ℤ) v))

/-- Elements of the untwisted affine Lie algebra `sl_2[t, t⁻¹] ⊕ k K` with modes indexed by `ℤ`. -/
abbrev AffSL2 (k : Type) [Field k] : Type := ((SL2B × ℤ) →₀ k) × k

/-- The affine Lie bracket on `sl_2[t, t⁻¹] ⊕ k K`. -/
noncomputable def affBracket {k : Type} [Field k] (u w : AffSL2 k) : AffSL2 k :=
  (u.1.sum fun p a => w.1.sum fun q b =>
      Finsupp.single (SL2B.E, p.2 + q.2) (a * b * sl2Br k p.1 q.1 .E) +
      Finsupp.single (SL2B.F, p.2 + q.2) (a * b * sl2Br k p.1 q.1 .F) +
      Finsupp.single (SL2B.H, p.2 + q.2) (a * b * sl2Br k p.1 q.1 .H),
   u.1.sum fun p a => w.1.sum fun q b =>
      if p.2 + q.2 = 0 then a * b * (p.2 : k) * sl2Form k p.1 q.1 else 0)

theorem main : (∀ (k : Type) [Field k] [CharZero k], (∀ u : AffSL2 k, affBracket u u = 0) ∧ (∀ u v w : AffSL2 k, affBracket u (affBracket v w) + affBracket v (affBracket w u) + affBracket w (affBracket u v) = 0)) ∧ (∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V] (κ : k) (ρ : AffSL2Rep k V κ), ∃ L0 : V →ₗ[k] V, (∀ (v : V) (M : ℕ), (∀ (X : SL2B) (m : ℤ), (M : ℤ) < m → ρ.act X m v = 0) → L0 v = sugawaraTrunc ρ M v) ∧ (∀ (X : SL2B) (n : ℤ) (v : V), L0 (ρ.act X n v) - ρ.act X n (L0 v) = -((κ + 2) * (n : k)) • ρ.act X n v) ∧ (κ = -2 → ∀ (X : SL2B) (n : ℤ) (v : V), L0 (ρ.act X n v) = ρ.act X n (L0 v)) ∧ (∀ (X : SL2B) (n : ℤ), n ≠ 0 → ρ.act X n ≠ 0 → ((∀ v : V, L0 (ρ.act X n v) = ρ.act X n (L0 v)) ↔ κ = -2))) ∧ (∀ α : ℝ, (¬ ∃ q : ℚ, (q : ℝ) = α) → (∀ t : ℂ, HasDerivAt (fun s : ℂ => Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * s)) (2 * Real.pi * Complex.I * (α : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * t)) t) ∧ (∀ t : ℂ, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (t + 1)) = Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * t)) ∧ (∀ m : ℕ, 1 ≤ m → (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))) ^ m ≠ 1) ∧ (∀ z : ℂ, HasDerivAt (fun w : ℂ => Complex.exp ((α : ℂ) * w ^ 2 / 2)) ((α : ℂ) * z * Complex.exp ((α : ℂ) * z ^ 2 / 2)) z)) := by sorry

end OMA.S_mo_87637
