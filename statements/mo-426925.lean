import Mathlib

/- The first two chromatic layers of the Adams-Novikov 1-line and 2-line at the prime 2, computed from
   the right unit of BP_*BP in Hazewinkel generators:
     eta(v1) = v1 + 2 t1,   eta(v2) = v2 - 5 v1 t1^2 - 3 v1^2 t1 + 2 t2 - 4 t1^3.
   An element v1^s/2^j or x^k/2^j lies in the first layer when the numerator is invariant modulo 2^j,
   and v2^s/(2, v1^j) lies in the second layer when v2^s is invariant modulo (2, v1^j).
   Clause 1: v1^s is invariant modulo 2^j iff 2^j divides 2s (family alpha_(s/j), stem 2s-1).
   Clause 2: x = v1^2 - 4 v1^(-1) v2 has x^k invariant modulo 2^j, for all values of the parameters, iff
   2^j divides 8k (stem 4k-1). These are the 2-primary orders 8, 16, 8, 32, 8, 16, 8 of the image of J
   in stems 3, 7, 11, 15, 19, 23, 27.
   Clause 3: v2^s is invariant modulo (2, v1^j) iff j is at most the 2-part of s (family beta_(s/j),
   stem 6s-2j-2).
   Clause 4: the chart of all pairs (s,j) of clause 3 whose stem is at most 30, among them beta_(2/2) in
   stem 6, beta_3 and beta_(4/4) in stem 14, beta_4 in stem 20 and beta_(8/8) in stem 30.
   Scope: algebra of the chromatic E_1 term. Which classes survive the Adams-Novikov spectral sequence,
   the hidden extensions, the refined beta elements such as beta_(4/2,2), and the layers of height three
   and more are not covered. Names of stems are interpretation and not formalized homotopy theory. -/
namespace OMA.S_mo_426925

open MvPolynomial

/-- The right unit on v2 at the prime 2, in Hazewinkel generators. -/
def etaV2 {S : Type} [CommRing S] (v1 v2 t1 t2 : S) : S :=
  v2 - 5 * v1 * t1 ^ 2 - 3 * v1 ^ 2 * t1 + 2 * t2 - 4 * t1 ^ 3

/-- The corrected generator x = v1^2 - 4 v1^(-1) v2 of the first chromatic layer. -/
def xel {S : Type} [CommRing S] (v1 : Sˣ) (v2 : S) : S :=
  (v1 : S) ^ 2 - 4 * ((v1⁻¹ : Sˣ) : S) * v2

/-- Invariance of v1^s modulo 2^j in Z[v1,t1]. -/
def InvV1 (s j : ℕ) : Prop :=
  (2 : MvPolynomial (Fin 2) ℤ) ^ j ∣ (X 0 + 2 * X 1) ^ s - X 0 ^ s

/-- Universal invariance of x^k modulo 2^j, over every ring where v1 and eta(v1) are units. -/
def InvX (k j : ℕ) : Prop :=
  ∀ (S : Type) [CommRing S] (v1 w1 : Sˣ) (v2 t1 t2 : S), (w1 : S) = v1 + 2 * t1 →
    (2 : S) ^ j ∣ xel w1 (etaV2 (v1 : S) v2 t1 t2) ^ k - xel v1 v2 ^ k

/-- Invariance of v2^s modulo (2, v1^j), in F_2[v1,v2,t1,t2]. -/
def InvV2 (s j : ℕ) : Prop :=
  (X 0 : MvPolynomial (Fin 4) (ZMod 2)) ^ j ∣ etaV2 (X 0) (X 1) (X 2) (X 3) ^ s - X 1 ^ s

theorem main :
    (∀ s j : ℕ, 1 ≤ s → (InvV1 s j ↔ 2 ^ j ∣ 2 * s)) ∧
    (∀ k j : ℕ, 1 ≤ k → (InvX k j ↔ 2 ^ j ∣ 8 * k)) ∧
    (∀ (i : Fin 7) (j : ℕ), InvX (i + 1) j ↔ j ≤ ![3, 4, 3, 5, 3, 4, 3] i) ∧
    (∀ s j : ℕ, 1 ≤ s → (InvV2 s j ↔ j ≤ 2 ^ padicValNat 2 s)) ∧
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ InvV2 p.1 p.2 ∧ 6 * p.1 ≤ 2 * p.2 + 2 + 30} =
      {(1, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 2), (4, 3), (4, 4), (5, 1), (6, 2), (8, 8)} := by
  sorry

end OMA.S_mo_426925
