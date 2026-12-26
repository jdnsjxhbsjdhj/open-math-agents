import Mathlib

namespace OMA.S_mo_338326

/-!
# Handlebody mapping class group: H^2 restriction on 2-cocycles, Harer torsion, and g = 1 Mod(H_1)

Source: https://mathoverflow.net/q/338326 (question body asks about H^2(Mod(H_g), Z) for a genus-g
handlebody H_g viewing Mod(H_g) <= Mod(Sigma_g) via boundary restriction, recalling Harer's
theorem H^2(Mod(Sigma_g), Z) = Z oplus Z/(2g - 2)Z for g >= 5).

Formalized here are the exact group-cohomology, Harer-torsion, and genus-1 handlebody identities:
(1) exact 2-cocycle / 2-coboundary restriction functoriality along any group homomorphism
    f : H ->* G (modeling Mod(H_g) hookrightarrow Mod(Sigma_g)):
    - pullback of a group 2-cocycle c : G -> G -> A is a 2-cocycle on H;
    - pullback of a group 2-coboundary delta(b) is the 2-coboundary delta(b o f) on H;
    - every 2-coboundary delta(b) is automatically a 2-cocycle (d^2 = 0);
(2) exact Harer torsion arithmetic for g >= 5: 2 * g - 2 >= 8, 2 | (2 * g - 2),
    card (ZMod (2 * g - 2)) = 2 * g - 2, and at g = 5 the torsion factor has order 8;
(3) exact genus-1 solid-torus handlebody mapping class group Mod(H_1) = {[[eps, m], [0, eps]] |
    eps in {1, -1}, m in Z} <= SL(2, Z): det = 1, closed under multiplication and inverse, and
    preserves the meridian vector (1, 0) up to sign eps!

Not formalized: computation of H^2(Mod(H_g), Z) for g >= 2 (open question asked in the post) or
Harer's stability theorem for H^2(Mod(Sigma_g), Z).

Credit: @yhay81
-/

universe u v w

def isCocycle2 {G : Type u} {A : Type v} [Group G] [AddCommGroup A] (c : G → G → A) : Prop :=
  ∀ g1 g2 g3 : G, c g1 g2 + c (g1 * g2) g3 = c g2 g3 + c g1 (g2 * g3)

def cobound2 {G : Type u} {A : Type v} [Group G] [AddCommGroup A] (b : G → A) (g1 g2 : G) : A :=
  b g1 - b (g1 * g2) + b g2

def h1Mat (ε m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := ![![ε, m], ![0, ε]]

theorem main : (∀ (G : Type u) (H : Type v) (A : Type w) [Group G] [Group H] [AddCommGroup A] (f : H →* G) (c : G → G → A) (b : G → A), (isCocycle2 c → isCocycle2 (fun h1 h2 => c (f h1) (f h2))) ∧ (∀ h1 h2, cobound2 b (f h1) (f h2) = cobound2 (b ∘ f) h1 h2) ∧ isCocycle2 (cobound2 b)) ∧ (∀ g : ℕ, 5 ≤ g → 8 ≤ 2 * g - 2 ∧ 2 ∣ 2 * g - 2 ∧ Nat.card (ZMod (2 * g - 2)) = 2 * g - 2 ∧ 2 * 5 - 2 = 8) ∧ (∀ (ε1 ε2 m1 m2 : ℤ), ε1 ^ 2 = 1 → ε2 ^ 2 = 1 → (h1Mat ε1 m1).det = 1 ∧ h1Mat ε1 m1 * h1Mat ε2 m2 = h1Mat (ε1 * ε2) (ε1 * m2 + m1 * ε2) ∧ h1Mat ε1 m1 * h1Mat ε1 (-m1) = 1 ∧ (h1Mat ε1 m1).mulVec ![1, 0] = ![ε1, 0]) := by sorry

end OMA.S_mo_338326
