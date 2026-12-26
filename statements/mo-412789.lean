import Mathlib

/-!
# Koiso's Compact Irreducible Symmetric Spaces, Cartan Decomposition, and Killing Form

Source: https://mathoverflow.net/q/412789 (question body and answer A0).

The question asks about Einstein rigidity of compact irreducible symmetric spaces, citing
Koiso's five possibly non-rigid families:
`SU(p+q)/S(U(p)×U(q))` (`p ≥ q ≥ 2`), `SU(m)/SO(m)`, `SU(2m)/Sp(m)`, `SU(m)` (`m ≥ 3`), and
`E_6/F_4`. Answer A0 notes that Batat-Hall-Murphy-Waldron proved rigidity of the bi-invariant
Einstein metric on `SU(m)` for odd `m`.

We formalize:
1. Exact real dimension identities for all five Koiso families:
   - `((p + q)² - 1) - (p² + q² - 1) = 2 p q`,
   - `2 * (m² - 1) - m * (m - 1) = (m - 1) * (m + 2)` (so `dim(SU(m)/SO(m)) = (m-1)(m+2)/2`),
   - `(4 m² - 1) - m * (2 m + 1) = (m - 1) * (2 m + 1)` (`dim(SU(2m)/Sp(m))`),
   - `dim(E_6/F_4) = 78 - 52 = 26`, and `dim(SU(m)) = m² - 1` (with `2 ∣ m - 1` for odd `m ≥ 3`).
2. General Cartan decomposition of `su(m)` for `SU(m)/SO(m)` induced by complex conjugation
   `θ(X) = X*` (`X` entrywise conjugate):
   - `θ` is an involutive Lie algebra automorphism preserving `su(m) = {X : Xᴴ = -X ∧ tr X = 0}`,
   - `+1` eigenspace `k = so(m)` (real skew-symmetric matrices) and `-1` eigenspace `p = i Sym_0(m)`
     (purely imaginary traceless symmetric matrices) satisfy `[k, k] ⊆ k`, `[k, p] ⊆ p`,
     `[p, p] ⊆ k`, `k ∩ p = {0}`, and unique splitting `su(m) = k ⊕ p`.
3. General Cartan decomposition of `su(p + q)` for `SU(p+q)/S(U(p)×U(q))` induced by
   `σ(X) = J X J` with `J = diag(I_p, -I_q)`:
   - `σ` is an involutive Lie algebra automorphism preserving `su(p + q)`,
   - its `±1` eigenspaces satisfy `[k, k] ⊆ k`, `[k, p] ⊆ p`, `[p, p] ⊆ k`, `k ∩ p = {0}`,
     and unique splitting `X = (X + σ X)/2 + (X - σ X)/2`.
4. Exact general Killing form of `gl(m, ℂ)` and `sl(m, ℂ)` (and hence `su(m)`) for **all** `m : ℕ`:
   `tr_{Mat_m}(ad X ∘ ad Y) = 2 m tr(X Y) - 2 tr(X) tr(Y)`,
   so for all traceless `X, Y` (including all `X, Y ∈ su(m)`), `B(X, Y) = 2 m tr(X Y)`, and for
   all `X ∈ su(m)`, `B(X, X) = -2 m ∑_{i,j} |X_{ij}|² ≤ 0` (with equality iff `X = 0`, showing
   compact negative-definiteness and the positive bi-invariant Einstein constant!).

Not formalized: Koiso's infinitesimal deformation analysis on symmetric 2-tensors or the
Batat-Hall-Murphy-Waldron rigidity theorem for odd `m`.

Credit: @yhay81
-/

namespace OMA.S_mo_412789

/-- Membership in `su(m)`: skew-Hermitian traceless `m × m` complex matrices. -/
def inSU (m : ℕ) (X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  X.conjTranspose = -X ∧ X.trace = 0

/-- Lie bracket `[X, Y] = X Y - Y X`. -/
def lbr {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X * Y - Y * X

/-- Lie bracket `[X, Y] = X Y - Y X` on block matrices over `Fin p ⊕ Fin q`. -/
def lbrS {p q : ℕ} (X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  X * Y - Y * X

/-- Entrywise complex conjugation involution `θ(X) = X̄` giving `SU(m)/SO(m)`. -/
def conjInv {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => star (X i j)

/-- Block-grading matrix `J = diag(I_p, -I_q)` on `Fin p ⊕ Fin q`. -/
def blockJ (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Block Cartan involution `σ(X) = J X J` giving `SU(p+q)/S(U(p)×U(q))`. -/
def blockInv {p q : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  blockJ p q * X * blockJ p q

/-- Trace of the endomorphism `Z ↦ [X, [Y, Z]]` on `Mat_m(ℂ)` computed in the `E_{ab}` basis. -/
noncomputable def killingMat (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∑ a : Fin m, ∑ b : Fin m, lbr X (lbr Y (Matrix.single a b (1 : ℂ))) a b

theorem main : (∀ p q : ℕ, ((p + q) ^ 2 - 1) - (p ^ 2 + q ^ 2 - 1) = 2 * p * q) ∧ (∀ m : ℕ, 1 ≤ m → 2 ∣ (m - 1) * (m + 2) ∧ 2 * (m ^ 2 - 1) - m * (m - 1) = (m - 1) * (m + 2) ∧ (4 * m ^ 2 - 1) - m * (2 * m + 1) = (m - 1) * (2 * m + 1) ∧ 78 - 52 = 26) ∧ (∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ), conjInv (conjInv X) = X ∧ conjInv (lbr X Y) = lbr (conjInv X) (conjInv Y) ∧ (inSU m X → inSU m (conjInv X)) ∧ (inSU m X → inSU m Y → inSU m (lbr X Y)) ∧ (inSU m X → ∃ K P : Matrix (Fin m) (Fin m) ℂ, inSU m K ∧ inSU m P ∧ conjInv K = K ∧ conjInv P = -P ∧ X = K + P ∧ ∀ K' P', conjInv K' = K' → conjInv P' = -P' → X = K' + P' → K' = K ∧ P' = P) ∧ (conjInv X = X → conjInv Y = Y → conjInv (lbr X Y) = lbr X Y) ∧ (conjInv X = X → conjInv Y = -Y → conjInv (lbr X Y) = -lbr X Y) ∧ (conjInv X = -X → conjInv Y = -Y → conjInv (lbr X Y) = lbr X Y)) ∧ (∀ (p q : ℕ) (X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ), blockInv (blockInv X) = X ∧ blockInv (lbrS X Y) = lbrS (blockInv X) (blockInv Y) ∧ (X.conjTranspose = -X ∧ X.trace = 0 → (blockInv X).conjTranspose = -blockInv X ∧ (blockInv X).trace = 0) ∧ (blockInv X = X → blockInv Y = Y → blockInv (lbrS X Y) = lbrS X Y) ∧ (blockInv X = X → blockInv Y = -Y → blockInv (lbrS X Y) = -lbrS X Y) ∧ (blockInv X = -X → blockInv Y = -Y → blockInv (lbrS X Y) = lbrS X Y) ∧ (blockInv X = X → blockInv X = -X → X = 0)) ∧ (∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ), killingMat m X Y = 2 * (m : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace ∧ (X.trace = 0 → killingMat m X Y = 2 * (m : ℂ) * (X * Y).trace) ∧ (inSU m X → (killingMat m X X).im = 0 ∧ (killingMat m X X).re = -2 * (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (X i j) ∧ (killingMat m X X).re ≤ 0 ∧ (1 ≤ m → ((killingMat m X X).re = 0 ↔ X = 0)))) := by sorry

end OMA.S_mo_412789
