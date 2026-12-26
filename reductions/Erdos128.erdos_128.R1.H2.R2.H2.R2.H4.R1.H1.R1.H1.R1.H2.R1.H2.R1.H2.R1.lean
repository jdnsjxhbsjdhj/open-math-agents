import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Remove the vertices adjacent to every member of an independent set before
counting shared neighbors. Each removed vertex contributes one to every
pair's codegree and contributes the size of the independent set to its degree sum.
The remaining neighbor counts give both a second moment bound and integer
bounds for every threshold k.
-/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (m : ℕ),
    (∀ x y, x ≠ y → ¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ m) →
    ∀ R S : Finset V, G.IsIndepSet (S : Set V) → (∀ r ∈ R, ∀ s ∈ S, G.Adj r s) →
      let B := (∑ v ∈ S, (G.neighborSet v).ncard) - R.card * S.card
      let L := Fintype.card V - S.card - R.card
      let M := (m - R.card) * S.card * (S.card - 1)
      B ^ 2 ≤ L * (B + M) ∧ ∀ k : ℕ, 2 * k * B ≤ k * (k + 1) * L + M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let c := fun u v => (N u ∩ N v).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let D := ∑ v, d v ^ 2
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 200 * e < 23 * n ^ 2 →
    2 * D ≤ n * e → 11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u v, ¬ G.Adj u v → 2 * (N u ∪ N v).ncard < n) →
    (∀ u v w, ¬ G.Adj u v → ¬ G.Adj u w → ¬ G.Adj v w →
      2 * (N u ∪ N v ∪ N w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 250 * d v < 67 * n) → (∃ v, 4 * d v < n) →
    (∀ u v, G.Adj u v → 2 * (d u + d v) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * E R < 43 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2) →
    a ≠ b → ¬ G.Adj a b → 2 ≤ c a b →
    3 * n ≤ 70 * c a b + 12 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → c x y ≤ c a b) →
    D + c a b * (2 * e + n) ≤ 2 * e + c a b * (n * n) →
    (2 * e)^2 + n * (c a b * (2 * e + n)) ≤ n * (2 * e + c a b * (n * n)) →
    (∀ R S : Finset V, G.IsIndepSet (S : Set V) → (∀ r ∈ R, ∀ s ∈ S, G.Adj r s) →
      let B := (∑ v ∈ S, d v) - R.card * S.card
      let L := n - S.card - R.card
      let M := (c a b - R.card) * S.card * (S.card - 1)
      B ^ 2 ≤ L * (B + M) ∧ ∀ k : ℕ, 2 * k * B ≤ k * (k + 1) * L + M) →
    (∀ S, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ S, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hcount hrest
  classical
  intro V _ G a b n e N d c E D hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp
    hdeg hmin hsum hedge hab hna hM2 h24 hshort hmax hmom hpoly hind hlarge hhalf
  exact hrest V G a b hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge
    hab hna hM2 hshort hmax hmom hpoly (hcount V G (c a b) hmax) hlarge hhalf

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
