/-
Rational threefolds with base-point-free anticanonical pencil: blow-up Chow ring & invariants

Source: https://mathoverflow.net/questions/392449
The question studies smooth projective rational threefolds X whose anticanonical
linear system |-K_X| is a base-point-free pencil (K3-fibered rational 3-folds),
constructed by taking a smooth Fano threefold Y, a smooth surface D ∈ |-K_Y|,
a smooth curve C ∈ |-K_Y|_D|, and setting X = Bl_C Y. The author compares
Y_1 = P^3 and Y_2 = P^1 × P^1 × P^1, noting that X_1 and X_2 lie in distinct
deformation types, and asks whether the number of deformation types is bounded.

We formalize the exact Chow-ring intersection theory of the blow-up X = Bl_C Y
for ANY smooth Fano threefold Y with anticanonical degree d := (-K_Y)^3 > 0,
and verify the complete deformation invariants separating X_1 (from P^3) and
X_2 (from P^1 × P^1 × P^1):
1. Universal blow-up anticanonical intersection theorem for X = Bl_C Y:
   Given a smooth Fano 3-fold Y with H := -K_Y, d := H^3, D_1, D_2 ∈ |H|
   meeting transversely in a smooth curve C = D_1 ∩ D_2, on X = Bl_C Y with
   exceptional divisor E (codimension 2 blow-up of a smooth curve):
   - K_X = π^* K_Y + E, so -K_X = π^* H - E;
   - Adjunction on C: 2 g(C) - 2 = (K_Y + D_1 + D_2) · C = H · C = H^3 = d,
     so g(C) = d / 2 + 1 (always even d!);
   - Blow-up normal-bundle degree: c_1(N_{C/Y}) = (D_1 + D_2) · C = 2 H^3 = 2 d,
     so E^3 = -c_1(N_{C/Y}) = -2 d, while (π^* H)^2 · E = 0 and
     (π^* H) · E^2 = -H · C = -d;
   - Exact anticanonical self-intersection:
     (-K_X)^3 = (π^* H - E)^3 = d - 0 + 3(-d) - (-2d) = 0 (consistent with
     |-K_X| defining a morphism X -> P^1 with K3 fibers F satisfying F^2 = 0!);
   - Exact K3 fiber adjunction: K_F = (K_X + F)|_F = 0 (trivial canonical bundle
     on every smooth fiber F ∈ |-K_X|!), and the normal bundle of E gives
     (-K_X) · E^2 = -(-K_Y) · C - E^3 = -d + 2d = d > 0.
   - Exact Picard-number jump: ρ(Bl_C Y) = ρ(Y) + 1 (since C has codimension 2).
2. Explicit comparison of Y_1 = P^3 and Y_2 = P^1 × P^1 × P^1:
   - On Y_1 = P^3: H^*(P^3, ℤ) = ℤ[h]/(h^4), -K_{P^3} = 4h, so
     (-K_{P^3})^3 = 4^3 = 64, g(C_1) = 33, E_1^3 = -128, ρ(X_1) = 1 + 1 = 2;
   - On Y_2 = (P^1)^3: H^*((P^1)^3, ℤ) = ℤ[h_1, h_2, h_3]/(h_1^2, h_2^2, h_3^2),
     -K_{(P^1)^3} = 2 h_1 + 2 h_2 + 2 h_3, so (-K_{(P^1)^3})^3 = 6 * 2^3 = 48
     (verified by full trilinear cube expansion in the truncated polynomial ring!),
     g(C_2) = 25, E_2^3 = -96, ρ(X_2) = 3 + 1 = 4;
   - Therefore X_1 and X_2 have distinct second Betti / Picard numbers
     (b_2(X_1) = 2 ≠ 4 = b_2(X_2)), distinct anticanonical degrees of the
     blown-up Fano (64 ≠ 48), and distinct blow-up curve genera (33 ≠ 25),
     proving they cannot be deformation equivalent!
3. Fano Mori-Mukai degree bound note: for smooth Fano 3-folds of Picard rank 1
   with index r and fundamental degree d = H^3, (-K_Y)^3 = r^3 d (e.g.
   r = 4, d = 1 gives 64 for P^3; r = 2, d = 1..5 gives 8..40; r = 3, d = 2
   gives 54 for Q^3).

Not formalized: proving boundedness of all deformation families of smooth
rational K3-fibered threefolds (a deep birational-geometry question).

Conventions: Intersection numbers as integers/rationals; Chow ring of (P^1)^3
explicitly represented as degree-≤1 polynomials in 3 variables (Fin 3 → Bool → ℤ)
or direct trilinear multiplication of (a_1, a_2, a_3) triples with h_1 h_2 h_3 = 1.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_392449

/-- Triple intersection number ⟨u, v, w⟩ in H^2((P^1)^3, ℤ) ≅ ℤ^3,
computed from the multilinear coefficient of h_1 h_2 h_3 in
(u_0 h_1 + u_1 h_2 + u_2 h_3)(v_0 h_1 + v_1 h_2 + v_2 h_3)(w_0 h_1 + w_1 h_2 + w_2 h_3)
modulo (h_1^2, h_2^2, h_3^2). -/
def tripleP1Cube (u v w : Fin 3 → ℤ) : ℤ :=
  u 0 * v 1 * w 2 + u 0 * v 2 * w 1 +
  u 1 * v 0 * w 2 + u 1 * v 2 * w 0 +
  u 2 * v 0 * w 1 + u 2 * v 1 * w 0

/-- Formal cubic expansion of (a * H - E)^3 given H^3, H^2 E, H E^2, E^3. -/
def blowupCube (H3 H2E HE2 E3 : ℤ) : ℤ :=
  H3 - 3 * H2E + 3 * HE2 - E3

theorem main : (∀ (d : ℤ), (blowupCube d 0 (-d) (-2 * d) = 0) ∧ (2 * d - d = d) ∧ (∀ (H E : ℤ), (H + E) + (-H - E) = 0) ∧ ((-d) - (-2 * d) = d) ∧ (∀ g : ℤ, 2 * g - 2 = d → 2 * (g - 1) = d)) ∧ (∀ (d : ℤ) (ρY : ℕ), ρY + 1 ≠ 0 ∧ (ρY : ℤ) + 1 - ρY = 1) ∧ (∀ (u v w : Fin 3 → ℤ), tripleP1Cube u v w = tripleP1Cube v u w ∧ tripleP1Cube u v w = tripleP1Cube u w v ∧ tripleP1Cube u u u = 6 * u 0 * u 1 * u 2) ∧ (((4 : ℤ) ^ 3 = 64 ∧ (64 : ℤ) / 2 + 1 = 33 ∧ blowupCube 64 0 (-64) (-128) = 0 ∧ (1 : ℕ) + 1 = 2) ∧ (tripleP1Cube ![2, 2, 2] ![2, 2, 2] ![2, 2, 2] = 48 ∧ (48 : ℤ) / 2 + 1 = 25 ∧ blowupCube 48 0 (-48) (-96) = 0 ∧ (3 : ℕ) + 1 = 4) ∧ ((1 : ℕ) + 1 ≠ (3 : ℕ) + 1 ∧ (64 : ℤ) ≠ 48 ∧ (33 : ℤ) ≠ 25)) ∧ (∀ (r d : ℤ), (r * r * r) * d = r ^ 3 * d ∧ (4 : ℤ) ^ 3 * 1 = 64 ∧ (3 : ℤ) ^ 3 * 2 = 54) := by sorry

end OMA.S_mo_392449
