import Mathlib

namespace OMA.S_mo_128024

/-!
# Atiyah-Hitchin-Singer ASD instanton deformation complex and Hodge star splitting on R^4

Source: https://mathoverflow.net/q/128024 (question body studies the instanton deformation
complex 0 -> Gamma(ad P) ->^{d_A} Gamma(T^* M (x) ad P) ->^{pi^- d_A} Gamma(Lambda^2 T_-^* M (x) ad P) -> 0
from Nash's book, its cohomology H^1, H^2, H^3, and vanishing of h^3 for self-dual 4-manifolds
with positive scalar curvature; comment [C0] cites Atiyah-Hitchin-Singer).

Formalized here are the exact algebraic and Hodge-theoretic foundations:
(1) exact Euler-characteristic identity for a finite-dimensional 3-term cochain complex
    0 -> V_0 ->^{d_0} V_1 ->^{d_1} V_2 -> 0 (d_1 o d_0 = 0):
    finrank H^0 - finrank H^1 + finrank H^2 = finrank V_0 - finrank V_1 + finrank V_2,
    where H^0 = ker d_0, H^1 = ker d_1 / range d_0, and H^2 = V_2 / range d_1;
    in particular, when H^0 = 0 and H^2 = 0, finrank H^1 = finrank V_1 - finrank V_0 - finrank V_2;
(2) exact Hodge-star splitting of Lambda^2(R^4) = R^6 into self-dual (+1) and anti-self-dual (-1)
    3-dimensional eigenspaces: star(a, b) = (b, a) satisfies star^2 = id, tr(star) = 0,
    and orthogonal decomposition (a, b) = ((a+b)/2, (a+b)/2) + ((a-b)/2, -(a-b)/2) into
    Lambda^2_+ and Lambda^2_-;
(3) exact Bochner positivity vanishing criterion for h^3: if a symmetric operator L = Delta + c R
    satisfies <Delta v, v> >= 0, c > 0, and R > 0, then L v = 0 implies v = 0;
(4) exact Atiyah-Hitchin-Singer SU(2) instanton dimension arithmetic on S^4:
    dim M_k = 8 k - 3 (giving 5 for k = 1, matching H^5), and 4 k * 2 - 3 = 8 k - 3.

Not formalized: the Weitzenbock curvature tensor expansion on curved self-dual 4-manifolds
or elliptic regularity / Atiyah-Singer index computation for the differential operators.

Credit: @yhay81
-/

theorem main : (∀ (V0 V1 V2 : Type) [AddCommGroup V0] [Module ℝ V0] [FiniteDimensional ℝ V0] [AddCommGroup V1] [Module ℝ V1] [FiniteDimensional ℝ V1] [AddCommGroup V2] [Module ℝ V2] [FiniteDimensional ℝ V2] (d0 : V0 →ₗ[ℝ] V1) (d1 : V1 →ₗ[ℝ] V2) (hd : d1.comp d0 = 0), ((Module.finrank ℝ (LinearMap.ker d0) : ℤ) - (Module.finrank ℝ (LinearMap.ker d1 ⧸ LinearMap.range (d0.codRestrict (LinearMap.ker d1) (fun x => LinearMap.mem_ker.mpr (congr_arg (fun f : V0 →ₗ[ℝ] V2 => f x) hd)))) : ℤ) + (Module.finrank ℝ (V2 ⧸ LinearMap.range d1) : ℤ) = (Module.finrank ℝ V0 : ℤ) - (Module.finrank ℝ V1 : ℤ) + (Module.finrank ℝ V2 : ℤ))) ∧ (∀ (a b : Fin 3 → ℝ), let star : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun p => (p.2, p.1); let pPlus := ((fun i => (a i + b i) / 2), (fun i => (a i + b i) / 2)); let pMinus := ((fun i => (a i - b i) / 2), (fun i => -(a i - b i) / 2)); star (star (a, b)) = (a, b) ∧ star pPlus = pPlus ∧ star pMinus = -pMinus ∧ pPlus + pMinus = (a, b) ∧ ((∑ i : Fin 3, pPlus.1 i * pMinus.1 i) + (∑ i : Fin 3, pPlus.2 i * pMinus.2 i) = 0)) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (inner : V → V → ℝ) (Δ : V → V) (c R : ℝ) (v : V), (∀ x : V, 0 ≤ inner x x ∧ (inner x x = 0 → x = 0)) → 0 ≤ inner (Δ v) v → 0 < c → 0 < R → (inner (Δ v + (c * R) • v) v = inner (Δ v) v + c * R * inner v v) → (Δ v + (c * R) • v = 0 → inner 0 v = 0) → Δ v + (c * R) • v = 0 → v = 0) ∧ (∀ k : ℕ, 1 ≤ k → (4 * k * 2 : ℤ) - 3 = 8 * k - 3 ∧ (k = 1 → (8 * k - 3 : ℤ) = 5)) := by sorry

end OMA.S_mo_128024
