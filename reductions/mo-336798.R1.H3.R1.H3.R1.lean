import OMAReductions.R_mo_336798_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3` into incidence-geometric and combinatorial targets:
- `H1`: Every thick generalized quadrangle `GQ(q, q^2)` (`q >= 2`) with trivial collineation
  group has an asymmetric Krein-tight strongly regular collinearity graph.
- `H2`: Every 3-isoregular Menon graph on `n = 16 * m^2` vertices (`m != 0`) defines a
  symmetric `+-1` Hadamard spin model.
- `H3`: Existence of either an asymmetric `GQ(q, q^2)` (`q >= 2`) or an asymmetric
  3-isoregular Menon graph on `16 * m^2` vertices (`m != 0`).
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1

/-- Every asymmetric `GQ(q, q^2)` yields an asymmetric Krein-tight SRG. -/
def H1 : Prop :=
  ∀ {n m q : ℕ} (I : Fin n → Fin m → Prop) (G : SimpleGraph (Fin n)),
    (∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l) →
    (2 ≤ q ∧ 2 ≤ n ∧
      (∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1) ∧
      (∀ p : Fin n, {l : Fin m | I p l}.ncard = q ^ 2 + 1) ∧
      (∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ l₁ l₂ : Fin m,
        I p₁ l₁ → I p₂ l₁ → I p₁ l₂ → I p₂ l₂ → l₁ = l₂) ∧
      (∀ (p : Fin n) (l : Fin m), ¬ I p l →
        ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')) →
    (∀ (f : Fin n ≃ Fin n) (g : Fin m ≃ Fin m),
      (∀ p l, I (f p) (g l) ↔ I p l) → ∀ p, f p = p) →
    2 ≤ n ∧ (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    (∃ (k lam mu : ℕ) (r s : ℤ),
      0 < k ∧ 0 < mu ∧ s < (k : ℤ) ∧
      (lam : ℤ) - (mu : ℤ) = r + s ∧
      (mu : ℤ) - (k : ℤ) = r * s ∧
      ((k : ℤ) + s) * (r + 1) ^ 2 = (s + 1) * ((k : ℤ) + s + 2 * r * s) ∧
      (∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
      (∀ x y : Fin n, x ≠ y →
        (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
        (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu)))

/-- Every 3-isoregular Menon graph on `16 * m^2` vertices yields a Hadamard spin model. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (G : SimpleGraph (Fin n)),
    (m ≠ 0 ∧ (n : ℤ) = 16 * m ^ 2 ∧
      (∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m) ∧
      (∀ x y : Fin n, x ≠ y →
        ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m) ∧
      (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
        (((¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
          (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
          ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m) ∧
        (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
          (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
          ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m))) →
    2 ≤ n ∧
    (∃ (r : ℤ) (H : Fin n → Fin n → ℤ),
      (n : ℤ) = 4 * r ^ 2 ∧
      (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
      (∀ x : Fin n, H x x = 1) ∧
      (∀ x y : Fin n, H x y = H y x) ∧
      (∀ x y : Fin n, G.Adj x y ↔ H x y = -1) ∧
      (∀ x : Fin n, ∑ y : Fin n, H x y = 2 * r) ∧
      (∀ x y : Fin n, ∑ w : Fin n, H x w * H y w = if x = y then (n : ℤ) else 0) ∧
      (∀ x y z : Fin n, ∑ w : Fin n, H x w * H y w * H z w = 2 * r * H x y * H y z * H z x))

/-- Existence of an asymmetric `GQ(q, q^2)` or an asymmetric 3-isoregular Menon graph. -/
def H3 : Prop :=
  (∃ (n m q : ℕ) (I : Fin n → Fin m → Prop),
    (2 ≤ q ∧ 2 ≤ n ∧
      (∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1) ∧
      (∀ p : Fin n, {l : Fin m | I p l}.ncard = q ^ 2 + 1) ∧
      (∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ l₁ l₂ : Fin m,
        I p₁ l₁ → I p₂ l₁ → I p₁ l₂ → I p₂ l₂ → l₁ = l₂) ∧
      (∀ (p : Fin n) (l : Fin m), ¬ I p l →
        ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')) ∧
    (∀ (f : Fin n ≃ Fin n) (g : Fin m ≃ Fin m),
      (∀ p l, I (f p) (g l) ↔ I p l) → ∀ p, f p = p)) ∨
  (∃ (n : ℕ) (m : ℤ) (G : SimpleGraph (Fin n)),
    (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    (m ≠ 0 ∧ (n : ℤ) = 16 * m ^ 2 ∧
      (∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m) ∧
      (∀ x y : Fin n, x ≠ y →
        ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m) ∧
      (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
        (((¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
          (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
          ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m) ∧
        (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
          (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
          (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
          ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m))))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, m, q, I, hgq, hasym⟩ | ⟨n, m, G, hasym, hmen⟩)
  · let G : SimpleGraph (Fin n) :=
      { Adj := fun x y => x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l
        symm := ⟨fun _ _ ⟨hne, l, hx, hy⟩ => ⟨hne.symm, l, hy, hx⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    rcases h1 I G (fun _ _ => Iff.rfl) hgq hasym with ⟨hn, hga, hkrein⟩
    exact ⟨n, G, hn, hga, Or.inl hkrein⟩
  · rcases h2 m G hmen with ⟨hn, hspin⟩
    exact ⟨n, G, hn, hasym, Or.inr hspin⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1
