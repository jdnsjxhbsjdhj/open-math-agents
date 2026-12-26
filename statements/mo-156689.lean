import Mathlib

/-!
# Harish-Chandra spherical function and global matrix coefficient bound for PGL_2

Source: https://mathoverflow.net/questions/156689
Credit: @Kay0k1

For a non-archimedean local field with residue cardinality q >= 2, the Harish-Chandra spherical
function Xi_q of PGL_2 evaluated at a(varpi^(-e)) = diag(varpi^(-e), 1) is given by
  Xi_q(e) = q^(-e/2) * (1 + ((q - 1) / (q + 1)) * e).
We prove:
1. Initial values Xi_q(0) = 1 and Xi_q(1) = 2 * sqrt(q) / (q + 1).
2. Exact tempered Hecke eigenfunction recurrence:
   (1 / (q + 1)) * Xi_q(e - 1) + (q / (q + 1)) * Xi_q(e + 1) = (2 * sqrt(q) / (q + 1)) * Xi_q(e)
   for all e >= 1.
3. Local Ramanujan-twisted bound: for any 0 <= alpha < 1/2, q >= 2, and e : Nat,
   0 < Xi_q(e) * q^(alpha * e) <= (e + 1) * q^(-(1/2 - alpha) * e).
4. Global product bound over any finite set of places S with conductors e_p and norm
   N = prod_{p in S} q_p^(e_p) and divisor count d(N) = prod_{p in S} (e_p + 1):
   prod_{p in S} (Xi_{q_p}(e_p) * q_p^(alpha * e_p)) <= d(N) * N^(alpha - 1/2).

Scope: exact explicit formula, Hecke recurrence, and sharp local/global Ramanujan bound matching
the exact parameters (q_p, e_p, N, alpha) of the post. Does not formalize the adelic representation
theory of L^2(PGL_2(F)\PGL_2(A_F)) or reduce arbitrary K-finite matrix coefficients to Xi_q.
-/

namespace OMA.S_mo_156689

theorem main :
    ∀ (q : ℝ), 2 ≤ q →
      let Ξ : ℝ → ℕ → ℝ :=
        fun r e => r ^ (-(e : ℝ) / 2) * (1 + ((r - 1) / (r + 1)) * (e : ℝ))
      -- (1) Normalization
      Ξ q 0 = 1 ∧
      Ξ q 1 = 2 * Real.sqrt q / (q + 1) ∧
      -- (2) Exact tempered Hecke recurrence on PGL_2(F_p)
      (∀ e : ℕ, 1 ≤ e →
        (1 / (q + 1)) * Ξ q (e - 1) + (q / (q + 1)) * Ξ q (e + 1) =
          (2 * Real.sqrt q / (q + 1)) * Ξ q e) ∧
      -- (3) Local bound with Ramanujan parameter 0 <= alpha < 1/2
      (∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∀ e : ℕ,
        0 < Ξ q e * q ^ (α * (e : ℝ)) ∧
        Ξ q e * q ^ (α * (e : ℝ)) ≤ ((e : ℝ) + 1) * q ^ ((α - 1 / 2) * (e : ℝ))) ∧
      -- (4) Global adelic product bound
      (∀ {ι : Type} (S : Finset ι) (qp : ι → ℝ) (ep : ι → ℕ) (α : ℝ),
        (∀ p ∈ S, 2 ≤ qp p) →
        0 ≤ α → α < 1 / 2 →
        ∏ p ∈ S, (Ξ (qp p) (ep p) * (qp p) ^ (α * (ep p : ℝ))) ≤
          (∏ p ∈ S, ((ep p : ℝ) + 1)) * (∏ p ∈ S, (qp p) ^ (ep p)) ^ (α - 1 / 2)) := by
  sorry

end OMA.S_mo_156689
