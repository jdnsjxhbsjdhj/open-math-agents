import Mathlib

/- Character theory side of Morava E theory of BG. Over a complete local ring, a power series whose reduction has order p to the n, such as the p series of a height n formal group law, has free quotient of rank p to the n. This equals the number of conjugacy classes of commuting n tuples of p power order in the cyclic group of order p. Burnside counting for such tuples in every finite group, and recovery of ordinary conjugacy classes at height one for p groups. The Hopkins Kuhn Ravenel character isomorphism itself is not formalised. -/
namespace OMA.S_mo_322614

def Tup (G : Type) [Group G] (p n : ℕ) :=
  {t : Fin n → G // (∀ i j, Commute (t i) (t j)) ∧ ∀ i, ∃ k : ℕ, t i ^ p ^ k = 1}

def Conj (G : Type) [Group G] (p n : ℕ) (a b : Tup G p n) : Prop :=
  ∃ g : G, ∀ i, b.1 i = g * a.1 i * g⁻¹

theorem main :
    (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (p n : ℕ), p.Prime → ∀ g : PowerSeries R,
      (PowerSeries.map (IsLocalRing.residue R) g).order = ((p ^ n : ℕ) : ℕ∞) →
        Module.Free R (PowerSeries R ⧸ Ideal.span {g}) ∧
        Module.finrank R (PowerSeries R ⧸ Ideal.span {g}) =
          Nat.card (Quot (Conj (Multiplicative (ZMod p)) p n))) ∧
    (∀ (p n : ℕ), p.Prime → Nat.card (Quot (Conj (Multiplicative (ZMod p)) p n)) = p ^ n ∧
      Nat.card (ConjClasses (Multiplicative (ZMod p))) = p ∧ (2 ≤ n → p < p ^ n)) ∧
    (∀ (G : Type) [Group G] [Finite G] (p n : ℕ),
      Nat.card (Quot (Conj G p n)) * Nat.card G =
        Nat.card {x : Tup G p n × G // ∀ i, Commute x.2 (x.1.1 i)}) ∧
    (∀ (G : Type) [Group G] (p : ℕ), IsPGroup p G →
      Nat.card (Quot (Conj G p 1)) = Nat.card (ConjClasses G)) := by
  sorry

end OMA.S_mo_322614
