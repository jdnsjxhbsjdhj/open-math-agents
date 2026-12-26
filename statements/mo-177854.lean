import Mathlib

namespace OMA.S_mo_177854

/-!
# Relative Thom-Pontryagin collapse map, stereographic bijection, and normal framing splitting

Source: https://mathoverflow.net/q/177854 (question body outlines a relative Thom-Pontryagin
correspondence between [(M, A), (S^n, *)] and framed neat submanifolds N subset M with
dN subset B, sending a neighborhood of N to S^n \ {*}, the exterior to *, and N to the
north pole).

Formalized here are the exact geometric and linear-algebraic building blocks:
(1) exact n-dimensional stereographic projection S^n \ {N} ~= R^n (with north pole N = (0, 1)
    and south pole * = (0, -1) mapped to 0 in R^n): inverse map
    stereoInv(p) = (2 p / (1 + |p|^2), (|p|^2 - 1) / (1 + |p|^2)) lies on the unit sphere S^n,
    sends 0 to (0, -1), misses (0, 1), and is a two-sided inverse to stereo(x, z) = x / (1 - z);
(2) exact radial collapse cutoff rho_eps(r) = min 1 (r / eps) for eps > 0: continuous,
    maps [0, infty) to [0, 1], sends 0 to 0 (north pole), sends [eps, infty) identically to 1
    (south pole *), and keeps the tubular neighborhood [0, eps) strictly inside [0, 1);
(3) exact codimension-n normal framing splitting: for any linear map L : V -> W between
    finite-dimensional real vector spaces admitting a right inverse R : W -> V (L o R = id),
    every v in V decomposes as (v - R(L v)) + R(L v) with v - R(L v) in ker(L),
    ker(L) intersect range(R) = {0}, and finrank(ker L) + finrank(W) = finrank(V).

Not formalized: smooth corner-straightening of M x [0, 1] or the homotopy-class bijection
between [(M, A), (S^n, *)] and framed cobordism classes of neat submanifolds.

Credit: @yhay81
-/

noncomputable def stereoFwd {n : ℕ} (x : Fin n → ℝ) (z : ℝ) : Fin n → ℝ := fun i => x i / (1 - z)

noncomputable def stereoInv {n : ℕ} (p : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  let s := ∑ i : Fin n, p i ^ 2
  (fun i => 2 * p i / (1 + s), (s - 1) / (1 + s))

theorem main : (∀ (n : ℕ) (p : Fin n → ℝ), let q := stereoInv p; (∑ i : Fin n, q.1 i ^ 2) + q.2 ^ 2 = 1 ∧ q.2 < 1 ∧ stereoFwd q.1 q.2 = p) ∧ (∀ (n : ℕ), stereoInv (0 : Fin n → ℝ) = (0, -1)) ∧ (∀ (n : ℕ) (x : Fin n → ℝ) (z : ℝ), (∑ i : Fin n, x i ^ 2) + z ^ 2 = 1 → z ≠ 1 → stereoInv (stereoFwd x z) = (x, z)) ∧ (∀ (ε r : ℝ), 0 < ε → let ρ := min (1 : ℝ) (r / ε); (0 ≤ r → 0 ≤ ρ ∧ ρ ≤ 1) ∧ min (1 : ℝ) ((0 : ℝ) / ε) = 0 ∧ (ε ≤ r → ρ = 1) ∧ (r < ε → ρ < 1)) ∧ (∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (L : V →ₗ[ℝ] W) (R : W →ₗ[ℝ] V), (∀ w : W, L (R w) = w) → (∀ v : V, v - R (L v) ∈ LinearMap.ker L) ∧ LinearMap.ker L ⊓ LinearMap.range R = ⊥ ∧ Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ W = Module.finrank ℝ V) := by sorry

end OMA.S_mo_177854
