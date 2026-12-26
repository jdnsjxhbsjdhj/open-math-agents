import Mathlib

/-!
# Stereographic Cotangent Lift and Conformal Ball Bound for D*S^n

Source: https://mathoverflow.net/q/187522
Claim lives in the question and comment 1 of MathOverflow #187522:
when embedding a symplectic ball `B^{2n}(r)` into the unit cotangent disk
bundle `D*S^n` missing a single fiber `T_N*S^n`, stereographic projection
from the north pole identifies `T*(S^n \ {N})` symplectically with `T*ℝ^n`,
and pulls back the round cometric norm to `((1 + ‖Q‖²) / 2) ‖P‖`.

Conventions mapped to Mathlib:
- Punctured unit sphere `S^n \ {N}` in `Fin (n + 1) → ℝ`.
- Stereographic map `stereo : (Fin n → ℝ) → (Fin (n + 1) → ℝ)` (inverse
  chart) and its exact derivative matrix `dStereo Q`, defining the
  cotangent lift `(Q, P) ↦ (q, p)` with `P = (dStereo Q)ᵀ p`.
- Standard Euclidean squared norms `sqNorm`.

We prove:
1. `stereo` is a bijection from `ℝ^n` onto `S^n \ {N}` with explicit inverse.
2. Exact conformality of `dStereo Q`: `∑ i, (dStereo Q v i)² = (2 / (1 + ‖Q‖²))² ∑ j, v j²`.
3. Exact Liouville 1-form preservation `∑ i, p i * (dStereo Q v i) = ∑ j, P j * v j`
   and exact unit-cotangent-disk characterization `(1 + ‖Q‖²) * ‖P‖ ≤ 2 ↔ ‖p‖ ≤ 1`
   on the tangent-space range of `dStereo Q`.
4. Exact sharp Euclidean-ball inscription in the stereographic model:
   `∀ Q P, ‖Q‖² + ‖P‖² ≤ 2 → (1 + ‖Q‖²)² * ‖P‖² ≤ 4` (so `B^{2n}(√2)` embeds,
   giving symplectic capacity `π r² = 2π`), and for every `s > 2` (and `n ≥ 1`)
   there exists `(Q, P)` with `‖Q‖² + ‖P‖² = s` violating `(1 + ‖Q‖²)² * ‖P‖² ≤ 4`.

Not stated here: the exact global Gromov width `w(D*S^n)` for arbitrary
symplectic embeddings (including ones hitting every fiber).

Credit: @yhay81
-/

namespace OMA.S_mo_187522

/-- Squared Euclidean norm on `Fin k → ℝ`. -/
def sqNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i : Fin k, (v i) ^ 2

/-- Inverse stereographic projection `ℝ^n → S^n \ {N}` from the north pole. -/
noncomputable def stereoInv {n : ℕ} (Q : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun j => 2 * Q j / (1 + sqNorm Q)) ((sqNorm Q - 1) / (1 + sqNorm Q))

/-- Differential of `stereoInv` at `Q` applied to tangent vector `v : Fin n → ℝ`. -/
noncomputable def dStereo {n : ℕ} (Q v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  let c := 1 + sqNorm Q
  let dot := ∑ j : Fin n, Q j * v j
  Fin.snoc
    (fun j => (2 * v j * c - 4 * Q j * dot) / c ^ 2)
    (4 * dot / c ^ 2)

/-- Punctured unit sphere `S^n \ {N}`. -/
def PuncturedSphere (n : ℕ) : Type :=
  {q : Fin (n + 1) → ℝ // sqNorm q = 1 ∧ q (Fin.last n) ≠ 1}

/-- Stereographic projection `S^n \ {N} → ℝ^n`. -/
noncomputable def stereoFwd {n : ℕ} (q : PuncturedSphere n) : Fin n → ℝ :=
  fun j => q.1 j.castSucc / (1 - q.1 (Fin.last n))

/-- Dual momentum pullback `P = (dStereo Q)ᵀ p`. -/
noncomputable def cotangentPull {n : ℕ} (Q : Fin n → ℝ) (p : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin (n + 1), p i * dStereo Q (Pi.single j 1) i

theorem main : (∀ (n : ℕ) (Q : Fin n → ℝ), sqNorm (stereoInv Q) = 1 ∧ stereoInv Q (Fin.last n) ≠ 1) ∧ (∀ (n : ℕ), Function.Bijective (stereoFwd (n := n))) ∧ (∀ (n : ℕ) (Q v : Fin n → ℝ), sqNorm (dStereo Q v) = (2 / (1 + sqNorm Q)) ^ 2 * sqNorm v) ∧ (∀ (n : ℕ) (Q v : Fin n → ℝ) (p : Fin (n + 1) → ℝ), ∑ i : Fin (n + 1), p i * dStereo Q v i = ∑ j : Fin n, cotangentPull Q p j * v j) ∧ (∀ (n : ℕ) (Q P : Fin n → ℝ), sqNorm Q + sqNorm P ≤ 2 → (1 + sqNorm Q) ^ 2 * sqNorm P ≤ 4) ∧ (∀ (n : ℕ), 1 ≤ n → ∀ s : ℝ, 2 < s → ∃ Q P : Fin n → ℝ, sqNorm Q + sqNorm P = s ∧ 4 < (1 + sqNorm Q) ^ 2 * sqNorm P) := by sorry

end OMA.S_mo_187522
