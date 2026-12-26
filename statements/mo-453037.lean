/-
Invariance of plurigenera for surfaces: blowup discrepancy, Noether formula, and Kodaira models

Source: https://mathoverflow.net/questions/453037
The question asks about deformation invariance of plurigenera P_m(X) = h^0(m K_X)
for families of (possibly singular log-canonical) surfaces, recalling Iitaka's
theorem for smooth surfaces and the birational invariance of m-genera.

We formalize the exact blowup intersection calculus, Noether formula invariance,
fixed-component multiplicity bound (underlying P_m(Bl_p X) = P_m(X)), and
minimal-model plurigenera across Kodaira classes:
1. Smooth surface blowup intersection pairing (K_Bl = pi^* K_X + E, E^2 = -1,
   pi^* D . E = 0):
   For any intersection pairing with (K^2, e) and blowup class K + E:
   - K_Bl . E = -1 (E is a (-1)-curve);
   - K_Bl^2 = K^2 - 1 and e_Bl = e + 1;
   - Exact Noether-formula invariance: K_Bl^2 + e_Bl = K^2 + e (and after ANY k
     point blowups, (K^2 - k) + (e + k) = K^2 + e, preserving chi(O_X)!).
2. Fixed-component stripping bound (why P_m(Bl_p X) = P_m(X) for every m >= 1):
   If an effective divisor D ~ m * (pi^* K_X + E) splits as D = D' + t * E with
   D' . E >= 0 (no E component left) and E^2 = -1, then
     D . E = -m  ->  D' . E - t = -m  ->  m <= t
   (so E appears with multiplicity at least m in every effective divisor in
    |m K_Bl|, matching H^0(m K_Bl) = H^0(m K_X)!).
3. Minimal-surface plurigenera formulas:
   - Minimal surface of general type (K^2 >= 1, m >= 2):
       pGen chi K2 m = chi + m * (m - 1) * K2 / 2
     satisfies pGen chi K2 (m + 1) - pGen chi K2 m = m * K2 > 0 (strict growth
     for all m >= 1!) and integrality for all integers chi, K2, m!
   - Enriques surface (2 K ~ 0, K not ~ 0): parity formula
     if Even m then 1 else 0 gives P_1 = 0, P_2 = 1, P_3 = 0, P_4 = 1.

Not formalized: deformation invariance of plurigenera for flat families of
log-canonical compact complex surfaces in Fujiki class C (open question).

Conventions: invariants live in Z and N.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_453037

/-- Plurigenus formula P_m = chi(O_X) + m*(m-1)*K^2 / 2 for minimal surfaces of general type (m >= 2). -/
def pGen (χ K2 m : ℤ) : ℤ :=
  χ + m * (m - 1) * K2 / 2

theorem main : (∀ (V : Type) [AddCommGroup V] (dot : V →+ (V →+ ℤ)) (K E : V) (e k : ℤ), dot K E = 0 → dot E K = 0 → dot E E = -1 → dot (K + E) E = -1 ∧ dot (K + E) (K + E) = dot K K - 1 ∧ dot (K + E) (K + E) + (e + 1) = dot K K + e ∧ (dot K K - k) + (e + k) = dot K K + e) ∧ (∀ (V : Type) [AddCommGroup V] (dot : V →+ (V →+ ℤ)) (K E D' : V) (m t : ℤ), dot K E = 0 → dot E E = -1 → 0 ≤ dot D' E → D' + t • E = m • (K + E) → m ≤ t) ∧ (∀ (χ K2 m : ℤ), 2 ∣ m * (m - 1) ∧ (1 ≤ K2 → 1 ≤ m → pGen χ K2 m < pGen χ K2 (m + 1))) ∧ (let pEnr : ℕ → ℕ := fun m => if Even m then 1 else 0; pEnr 1 = 0 ∧ pEnr 2 = 1 ∧ pEnr 3 = 0 ∧ pEnr 4 = 1) := by sorry

end OMA.S_mo_453037
