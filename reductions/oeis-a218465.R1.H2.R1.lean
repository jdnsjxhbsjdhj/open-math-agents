import OMAReductions.R_oeis_a218465_R1

-- Reduction oeis-a218465.R1.H2.R1 of step oeis-a218465.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a218465_R1_H2_R1

open Polynomial OMA.S_oeis_a218465

-- CRT gives two fields, each with exactly p Frobenius-fixed elements.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Polynomial (ZMod p)),
    Irreducible a → Irreducible b → ¬ a * a ∣ a * b →
    Nat.card {x : AdjoinRoot (a * b) // x ^ p = x} = p * p

-- Sieve only through one third of the degree. For a squarefree polynomial
-- the fixed-point count is a power of p with exponent the factor count.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p < (n + 1) * (n + 2) ∧
      let f := (S n).map (Int.castRingHom (ZMod p))
      f ≠ 0 ∧ ¬ IsUnit f ∧
      (∀ g : Polynomial (ZMod p), ¬ IsUnit g → ¬ g * g ∣ f) ∧
      (∀ g : Polynomial (ZMod p), ¬ IsUnit g → g ∣ f → f.natDegree < 3 * g.natDegree) ∧
      (∀ m : ℕ, Nat.card {x : AdjoinRoot f // x ^ p = x} ≠ m * m)

-- Each nonunit side of a proper split must itself be irreducible.
lemma left_factor {p : ℕ} [Fact p.Prime] {f a b : Polynomial (ZMod p)}
    (hz : f ≠ 0)
    (hs : ∀ g : Polynomial (ZMod p), ¬ IsUnit g → g ∣ f → f.natDegree < 3 * g.natDegree)
    (hab : f = a * b) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    Irreducible a := by
  refine ⟨ha, ?_⟩
  intro c d hcd
  by_cases hc : IsUnit c
  · exact Or.inl hc
  right
  by_contra hd
  have he : f = c * d * b := by rw [hab, hcd]
  have lc := hs c hc ⟨d * b, by rw [he, mul_assoc]⟩
  have ld := hs d hd ⟨c * b, by rw [he, mul_comm c d, mul_assoc]⟩
  have lb := hs b hb ⟨a, by rw [hab, mul_comm]⟩
  have hn : c * d * b ≠ 0 := he ▸ hz
  obtain ⟨hcd0, hb0⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hc0, hd0⟩ := mul_ne_zero_iff.mp hcd0
  have hdeg : f.natDegree = c.natDegree + d.natDegree + b.natDegree := by
    rw [he, natDegree_mul hcd0 hb0, natDegree_mul hc0 hd0]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a218465_R1.H2 := by
  intro hcount hsieve n hn
  obtain ⟨p, hp, hlt, h⟩ := hsieve n hn
  letI : Fact p.Prime := hp
  refine ⟨p, hp, hlt, ?_⟩
  obtain ⟨hz, hu, hsf, hs, hns⟩ := h
  refine ⟨hu, ?_⟩
  intro a b hab
  by_cases ha : IsUnit a
  · exact Or.inl ha
  right
  by_contra hb
  have ia := left_factor hz hs hab ha hb
  have ib := left_factor hz hs (hab.trans (mul_comm a b)) hb ha
  have hsq := hsf a ha
  rw [hab] at hsq
  apply hns p
  rw [hab]
  exact hcount p a b ia ib hsq

end OMA.R_oeis_a218465_R1_H2_R1
