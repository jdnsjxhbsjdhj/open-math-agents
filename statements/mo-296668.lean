import Mathlib

/-!
# Archimedean Euler factors at real and complex places, and the L-function hypotheses for projective space

Source: https://mathoverflow.net/questions/296668

The post lists four hypotheses on L(H^i(X), s) for a smooth projective variety X over ℚ from the paper of Schneider on
the Beilinson conjectures: (1) absolute convergence and no zero for Re s > 1 + i/2, (2) meromorphic continuation with the
only possible pole at s = 1 + i/2, (3) no zero at 1 + i/2, (4) a functional equation for s ↦ i + 1 - s after multiplication
with the archimedean factor. Question 1: how is the Euler factor at a complex place defined? Question 2: for which
varieties are the hypotheses proved?

`LR i h hplus hminus s` is the factor at a real place for a Hodge structure of weight i with Hodge numbers h p = h^{p, i-p}
for p < i/2, where hplus and hminus are the dimensions of the parts of H^{i/2, i/2} on which the involution F_∞ is
(-1)^{i/2} and -(-1)^{i/2}. `LC i h s` is the factor at a complex place: the product of Γ_ℂ(s - min(p, q))^{h^{p,q}}
over all p + q = i. These are the recipes of Serre, with Γ_ℝ and Γ_ℂ from Mathlib.

`main` states:
1. (Question 1.) The factor at a complex place equals the factor at a real place of the Hodge structure obtained by
   restriction of scalars: the Hodge numbers are doubled and F_∞ swaps the two copies, so hplus = hminus = h^{i/2, i/2}.
2. (Question 2, the simplest case.) For H^{2j} of a projective space over ℚ, where the Frobenius at p acts by p^j, the
   Euler product converges to ζ(s - j) for Re s > 1 + j and has no zero there, ζ(s - j) is differentiable away from
   s = 1 + j, it has no zero on the line Re s = 1 + j away from the pole, the completed function is invariant under
   s ↦ 2j + 1 - s, and it is the quotient of the L-function and the factor `LR` of the Hodge structure of type (j, j)
   with F_∞ = (-1)^j.
-/

namespace OMA.S_mo_296668

open Complex

/-- The archimedean Euler factor at a real place. -/
noncomputable def LR (i : ℕ) (h : ℕ → ℕ) (hplus hminus : ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ h p) *
    (if 2 ∣ i then Gammaℝ (s - (i / 2 : ℕ)) ^ hplus * Gammaℝ (s - (i / 2 : ℕ) + 1) ^ hminus else 1)

/-- The archimedean Euler factor at a complex place. -/
noncomputable def LC (i : ℕ) (h : ℕ → ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Finset.range (i + 1), Gammaℂ (s - (min p (i - p) : ℕ)) ^ h p

theorem main :
    (∀ (i : ℕ) (h : ℕ → ℕ), (∀ p ≤ i, h (i - p) = h p) → ∀ s : ℂ,
      LC i h s = LR i (fun p => 2 * h p) (h (i / 2)) (h (i / 2)) s) ∧
    (∀ j : ℕ,
      (∀ s : ℂ, 1 + (j : ℝ) < s.re →
        HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ j * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta (s - j)) ∧
        riemannZeta (s - j) ≠ 0) ∧
      (∀ s : ℂ, s ≠ 1 + j → DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z - j)) s) ∧
      (∀ s : ℂ, s.re = 1 + j → s ≠ 1 + j → riemannZeta (s - j) ≠ 0) ∧
      (∀ s : ℂ, completedRiemannZeta (2 * j + 1 - s - j) = completedRiemannZeta (s - j)) ∧
      (∀ s : ℂ, s ≠ j →
        riemannZeta (s - j) = completedRiemannZeta (s - j) / LR (2 * j) (fun _ => 0) 1 0 s)) := by
  sorry

end OMA.S_mo_296668
