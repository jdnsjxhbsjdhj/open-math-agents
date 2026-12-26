import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3` eliminating incidence geometry from `GQ(q, q^2)`
and eliminating non-adjacent triple conditions from 3-isoregular Menon graphs:

- `H1`: Cameron-Goethals-Seidel recognition theorem for `GQ(q, q^2)`: every strongly regular
  graph on `n = (q + 1) * (q ^ 3 + 1)` vertices (`q >= 2`) with `k = q * (q ^ 2 + 1)`,
  `lam = q - 1`, `mu = q ^ 2 + 1` is the collinearity graph of a `GQ(q, q^2)` (via `q^2_{22} = 0`
  forcing `a2 = 0` and unique maximal `(q + 1)`-cliques as lines), preserving asymmetry.
- `H2`: Local-to-global 3-isoregularity for Menon graphs: every strongly regular Menon graph
  on `16 * m ^ 2` vertices (`m != 0`, `k = 8 * m ^ 2 - 2 * m`, `lam = mu = 4 * m ^ 2 - 2 * m`)
  whose triangles have `2 * m ^ 2 - m` common neighbors and whose 2-edge triples have
  `2 * m ^ 2 - 2 * m` common neighbors (i.e., strongly regular first subconstituents)
  automatically satisfies the 1-edge and 0-edge triple conditions as well.
- `H3`: Existence of either an asymmetric strongly regular graph with `GQ(q, q^2)` parameters
  (`q >= 2`) or an asymmetric strongly regular Menon graph on `16 * m ^ 2` vertices (`m != 0`)
  with strongly regular first subconstituents.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1

/-- Every asymmetric SRG with `GQ(q, q^2)` parameters (`q >= 2`) induces an asymmetric `GQ(q, q^2)`. -/
def H1 : Prop :=
  ∀ {n q : ℕ} (G : SimpleGraph (Fin n)),
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    (∀ (f : G ≃g G) (v : Fin n), f v = v) →
    (∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1)) →
    (∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1)) →
    ∃ (m : ℕ) (I : Fin n → Fin m → Prop),
      (2 ≤ q ∧ 2 ≤ n ∧
        (∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1) ∧
        (∀ p : Fin n, {l : Fin m | I p l}.ncard = q ^ 2 + 1) ∧
        (∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ l₁ l₂ : Fin m,
          I p₁ l₁ → I p₂ l₁ → I p₁ l₂ → I p₂ l₂ → l₁ = l₂) ∧
        (∀ (p : Fin n) (l : Fin m), ¬ I p l →
          ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')) ∧
      (∀ (f : Fin n ≃ Fin n) (g : Fin m ≃ Fin m),
        (∀ p l, I (f p) (g l) ↔ I p l) → ∀ p, f p = p)

/-- A Menon SRG on `16 * m^2` vertices with strongly regular first subconstituents is 3-isoregular. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (G : SimpleGraph (Fin n)),
    m ≠ 0 →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m) →
    (∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m) →
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m) →
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → ¬ G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m) →
    ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      (((¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
        ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m) ∧
      (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
        (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
        ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m)

/-- Existence of an asymmetric SRG with `GQ(q, q^2)` parameters or an asymmetric locally-SRG Menon graph. -/
def H3 : Prop :=
  (∃ (n q : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    (∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1)) ∧
    (∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))) ∨
  (∃ (n : ℕ) (m : ℤ) (G : SimpleGraph (Fin n)),
    (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m) ∧
    (∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m) ∧
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m) ∧
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → ¬ G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, q, G, hq, hn, hasym, hdeg, hsrg⟩ | ⟨n, m, G, hasym, hm, hn, hdeg, hpair, htri, hcher⟩)
  · rcases h1 G hq hn hasym hdeg hsrg with ⟨m, I, hgq, hiasym⟩
    exact Or.inl ⟨n, m, q, I, hgq, hiasym⟩
  · exact Or.inr ⟨n, m, G, hasym, hm, hn, hdeg, hpair, h2 m G hm hn hdeg hpair htri hcher⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1
