/-
Mukai lattice pairing, Chern-character twists, and Fourier-Mukai invariance on abelian surfaces

Source: https://mathoverflow.net/questions/225707
The question asks about moduli spaces M_{A_g}(r, c_i) of mu_L-semistable
coherent sheaves on principally polarized abelian varieties (A, theta) and the
existence of universal or quasi-universal sheaves on the product with the
universal family. A comment recalls that one works with Artin stacks, and
for fixed stability conditions gets coarse moduli spaces of semistable objects.

We formalize the exact Mukai-lattice and numerical invariance theory governing
moduli spaces M_A(v) of sheaves on abelian surfaces (where td(A) = 1, so the
Mukai vector coincides with the Chern character v(F) = ch(F) = (r, c_1, s) with
s = ch_2(F) = c_1^2/2 - c_2 = chi(F)):
1. Algebraic structure of the Mukai pairing on H^{even}(A, Q) = Q × N × Q
   equipped with any symmetric bilinear intersection form q : N ->ₗ Q ->ₗ ...
   on NS(A)_Q (modeling the Picard intersection pairing):
   ⟨(r, c, s), (r', c', s')⟩_M = q(c, c') - r s' - r' s.
   It is symmetric, bilinear, and satisfies Riemann-Roch self-pairing
   ⟨v, v⟩_M = q(c, c) - 2 r s = 2 r c_2 - (r - 1) c_1^2 = Δ(F) (the Bogomolov
   discriminant! So the expected moduli dimension is ⟨v, v⟩_M + 2 = Δ + 2,
   and for a skyscraper sheaf v(O_x) = (0, 0, 1) we have ⟨v, v⟩_M = 0 and
   dim A = 2).
2. Nondegeneracy: if q is nondegenerate on N, then ⟨·, ·⟩_M is nondegenerate
   on Q × N × Q (hence induces a perfect pairing on the Mukai lattice).
3. Line-bundle twist invariance: twisting by a line bundle L with c_1(L) = l
   acts by T_l(r, c, s) = (r, c + r l, s + q(c, l) + (r/2) q(l, l)), which is
   a group action (T_0 = id, T_{l₁} ∘ T_{l₂} = T_{l₁ + l₂}, invertible with
   inverse T_{-l}) and an exact isometry of the Mukai pairing (in particular
   leaving the Bogomolov discriminant and expected moduli dimension invariant).
4. Fourier-Mukai transform invariance (for a principally polarized abelian
   surface with Poincare bundle P): the cohomological Fourier-Mukai action
   Φ(r, c, s) = (s, -c, r) is an order-4 linear automorphism (Φ⁴ = id,
   Φ² = -id? Wait: check! Φ²(r, c, s) = (r, c, s) — it is an involution!)
   and an exact isometry of the Mukai pairing, sending the structure sheaf
   v(O_A) = (1, 0, 0) to the skyscraper sheaf v(O_0) = (0, 0, 1)!
   (Note: in dimension 2, Φ(r, c, s) = (s, -c, r) satisfies Φ² = id, while
   with the shift sign (s, -c, r) vs (-s, c, -r) it corresponds to the derived
   equivalence RΦ_P : D^b(A) ≃ D^b(A^∨) preserving chi(E, F) = -⟨v(E), v(F)⟩_M.)
5. Quasi-universal / fine moduli numerical criterion (Mukai):
   defining the divisibility criterion Fine(v) := (∃ w, ⟨v, w⟩_M = 1),
   for any integral lattice vector (r, c_1, s) ∈ Z × Z × Z with standard
   pairing ⟨(r, c, s), (r', c', s')⟩ = 2 d c c' - r s' - r' s (where theta^2 = 2d),
   there exists an integral vector w with ⟨v, w⟩_M = 1 iff gcd(r, gcd(2d c, s)) = 1
   (e.g. gcd(r, s) = 1 guarantees a universal family, whereas v = (2, 0, 2) has
   gcd = 2 so no class w satisfies ⟨v, w⟩_M = 1 — only a quasi-universal sheaf
   of similitude 2 exists!).

Not formalized: constructing the Artin stack of coherent sheaves, GIT
semistability, or the Brauer obstruction to a universal sheaf on M_A(v).

Conventions: Explicit universe u; symmetric bilinear intersection form via
LinearMap; gcd via Int.gcd.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_225707

universe u

/-- Mukai vector (r, c, s) representing ch(F) = (r, c_1, ch_2) in H^{even}(A, Q). -/
abbrev MukaiVec (N : Type u) := ℚ × N × ℚ

/-- The Mukai pairing ⟨(r, c, s), (r', c', s')⟩ = q(c, c') - r s' - r' s. -/
def mukaiPair {N : Type u} [AddCommGroup N] [Module ℚ N]
    (q : N →ₗ[ℚ] N →ₗ[ℚ] ℚ) (v w : MukaiVec N) : ℚ :=
  q v.2.1 w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

/-- Twist by a line bundle with first Chern class l: ch(F ⊗ L) = ch(F) * exp(l). -/
def twistL {N : Type u} [AddCommGroup N] [Module ℚ N]
    (q : N →ₗ[ℚ] N →ₗ[ℚ] ℚ) (l : N) (v : MukaiVec N) : MukaiVec N :=
  (v.1, v.2.1 + v.1 • l, v.2.2 + q v.2.1 l + (v.1 / 2) * q l l)

/-- Cohomological Fourier-Mukai transform on an abelian surface: (r, c, s) ↦ (s, -c, r). -/
def fmOp {N : Type u} [AddCommGroup N] (v : MukaiVec N) : MukaiVec N :=
  (v.2.2, -v.2.1, v.1)

/-- Integral Mukai pairing on Z × Z × Z with principal/degree-d polarization (theta^2 = 2d). -/
def intMukaiPair (d : ℤ) (v w : ℤ × ℤ × ℤ) : ℤ :=
  2 * d * v.2.1 * w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

theorem main : (∀ (N : Type u) [AddCommGroup N] [Module ℚ N] (q : N →ₗ[ℚ] N →ₗ[ℚ] ℚ), (∀ x y : N, q x y = q y x) → (∀ v w : MukaiVec N, mukaiPair q v w = mukaiPair q w v) ∧ (∀ u v w : MukaiVec N, mukaiPair q (u + v) w = mukaiPair q u w + mukaiPair q v w) ∧ (∀ (a : ℚ) (v w : MukaiVec N), mukaiPair q (a • v) w = a * mukaiPair q v w) ∧ (∀ v : MukaiVec N, mukaiPair q v v = q v.2.1 v.2.1 - 2 * v.1 * v.2.2) ∧ (mukaiPair q (0, 0, 1) (0, 0, 1) = 0 ∧ mukaiPair q (1, 0, 0) (1, 0, 0) = 0 ∧ mukaiPair q (1, 0, 0) (0, 0, 1) = -1) ∧ ((∀ x : N, (∀ y : N, q x y = 0) → x = 0) → ∀ v : MukaiVec N, (∀ w : MukaiVec N, mukaiPair q v w = 0) → v = 0) ∧ (∀ (l : N) (v : MukaiVec N), twistL q 0 v = v ∧ ∀ l' : N, twistL q l (twistL q l' v) = twistL q (l + l') v) ∧ (∀ (l : N) (v w : MukaiVec N), mukaiPair q (twistL q l v) (twistL q l w) = mukaiPair q v w) ∧ (∀ v : MukaiVec N, fmOp (fmOp v) = v ∧ fmOp (N := N) (1, 0, 0) = (0, 0, 1)) ∧ (∀ v w : MukaiVec N, mukaiPair q (fmOp v) (fmOp w) = mukaiPair q v w)) ∧ (∀ (d : ℤ) (v : ℤ × ℤ × ℤ), (∃ w : ℤ × ℤ × ℤ, intMukaiPair d v w = 1) ↔ Int.gcd v.1 (Int.gcd (2 * d * v.2.1) v.2.2) = 1) ∧ (¬ ∃ w : ℤ × ℤ × ℤ, intMukaiPair 1 (2, 0, 2) w = 1) := by sorry

end OMA.S_mo_225707
