import OMAReductions.R_mo_251558_R1_H2_R2_H3_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R2.H3.R1.H2.R1 of step mo-251558.R1.H2.R2.H3.R1.H2.
-- Credit: @bigdegenenergy
-- Splits the non-closed-set open core into:
--   H1: general k-vertex zigzag reroute (for arbitrary k >= 2, subsuming 2- and 3-vertex reroutes),
--   H2: bipartite detour reroute (single-interval, parallel bridge+detour, crossing bridge+detour),
--   H3: the remaining open core excluding both reroute families.

namespace OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1

/-- General k-vertex zigzag reroute for arbitrary k >= 2. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    let g := P.getVert
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ (k : ℕ) (a b : ℕ → ℕ) (o : ℕ → V),
      2 ≤ k ∧ a 0 < a 1 ∧
      (∀ i, i + 1 < k → a (i + 1) ≤ b i) ∧
      (∀ i, i + 2 < k → b i < a (i + 2)) ∧
      b (k - 2) < b (k - 1) ∧ b (k - 1) ≤ P.length ∧
      (a 1 - a 0) + (∑ i ∈ Finset.range (k - 2), (a (i + 2) - b i)) +
        (b (k - 1) - b (k - 2)) < 2 * k ∧
      (∀ i < k, o i ∉ P.support) ∧
      (∀ i < k, ∀ j < k, o i = o j → i = j) ∧
      (∀ i < k, G.Adj (g (a i)) (o i) ∧ G.Adj (o i) (g (b i)))) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- Bipartite detour reroute: single-interval, parallel bridge+detour, or crossing bridge+detour. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    let g := P.getVert
    let R := G.Adj
    let D (u v r : ℕ) (A : ℕ → Prop) (F : V → Prop) : Prop :=
      ∃ (c : ℕ → ℕ) (od : ℕ → V),
        (∀ j < r, A (c j)) ∧ (∀ i < r, ∀ j < r, c i = c j → i = j) ∧
        (∀ j ≤ r, F (od j)) ∧ (∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j) ∧
        R (g u) (od 0) ∧ (∀ j < r, R (od j) (g (c j)) ∧ R (g (c j)) (od (j + 1))) ∧ R (od r) (g v)
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, R u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    ((∃ a b r, a < b ∧ b ≤ P.length ∧ b - a < 2 * r + 2 ∧
        D a b r (fun k => a < k ∧ k < b) (· ∉ P.support)) ∨
     (∃ a b p q r o0, a < b ∧ b ≤ P.length ∧ p < q ∧ q ≤ P.length ∧ (b ≤ p ∨ q ≤ a) ∧
        (b - a) + (q - p) < 2 * r + 4 ∧ o0 ∉ P.support ∧ R (g p) o0 ∧ R o0 (g q) ∧
        D a b r (fun k => (a < k ∧ k < b) ∨ (p < k ∧ k < q)) (fun v => v ∉ P.support ∧ v ≠ o0)) ∨
     (∃ a b x z r o0, a < b ∧ b ≤ x ∧ x < z ∧ z ≤ P.length ∧
        (b - a) + (z - x) < 2 * r + 4 ∧ o0 ∉ P.support ∧ R (g a) o0 ∧ R o0 (g x) ∧
        D b z r (fun k => (a < k ∧ k < b) ∨ (x < k ∧ k < z)) (fun v => v ∉ P.support ∧ v ≠ o0))) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- Remaining open core excluding general k-vertex zigzags and bipartite detour reroutes. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
  let g := P.getVert; let L := P.length; let S := P.support; let R := G.Adj; let PE := P.edges
  let I a b k := a < k ∧ k < b; let F o0 v := v ∉ S ∧ v ≠ o0
  let E (T : Finset V) j := ∃ i k, i < j ∧ j < k ∧ k ≤ L ∧ g i ∈ T ∧ g k ∈ T ∧ g j ∉ T ∧ (g (j-1) ∈ T ∨ g (j+1) ∈ T)
  let D u v r (A : ℕ → Prop) (Q : V → Prop) := ∃ (c : ℕ → ℕ) (od : ℕ → V),
    (∀ j < r, A (c j)) ∧ Set.InjOn c (Set.Iio r) ∧ (∀ j ≤ r, Q (od j)) ∧ Set.InjOn od (Set.Iic r) ∧
    R (g u) (od 0) ∧ (∀ j < r, R (od j) (g (c j)) ∧ R (g (c j)) (od (j+1))) ∧ R (od r) (g v)
  G.Connected → G.minDegree = 3 → P.IsPath → (∀ u v, R u v → s(u,v) ∉ PE → (u ∈ S ↔ v ∉ S)) →
  (¬∃ a b, a+2 ≤ b ∧ b ≤ L ∧
    let C := (G.deleteEdges ({e | e ∈ PE} ∪ {e | ∃ u ∈ S, (∀ i, a ≤ i → i ≤ b → u ≠ g i) ∧ u ∈ e})).Reachable
    ∀ x, ¬C x (g a) → ¬C x (g b) → Even {y | (∃ i, I a b i ∧ y = g i) ∧ C x y}.ncard) →
  (¬∃ T : Finset V, (∀ u ∈ T, u ∈ S) ∧ (∀ u ∈ T, ∀ v, s(u,v) ∈ PE → v ∉ T) ∧ (∃ j, E T j) ∧
    (∀ j, E T j → ∃ o ∉ S, R (g j) o ∧ ∃ u ∈ T, R o u)) →
  (¬∃ (k : ℕ) (a b : ℕ → ℕ) (o : ℕ → V), 2 ≤ k ∧ a 0 < a 1 ∧ (∀ i, i+1 < k → a (i+1) ≤ b i) ∧
    (∀ i, i+2 < k → b i < a (i+2)) ∧ b (k-2) < b (k-1) ∧ b (k-1) ≤ L ∧
    (a 1 - a 0) + (∑ i ∈ Finset.range (k-2), (a (i+2) - b i)) + (b (k-1) - b (k-2)) < 2*k ∧
    (∀ i < k, o i ∉ S) ∧ Set.InjOn o (Set.Iio k) ∧ (∀ i < k, R (g (a i)) (o i) ∧ R (o i) (g (b i)))) →
  (¬((∃ a b r, a < b ∧ b ≤ L ∧ b-a < 2*r+2 ∧ D a b r (I a b) (· ∉ S)) ∨
    (∃ a b p q r o0, a < b ∧ b ≤ L ∧ p < q ∧ q ≤ L ∧ (b ≤ p ∨ q ≤ a) ∧ (b-a)+(q-p) < 2*r+4 ∧
      o0 ∉ S ∧ R (g p) o0 ∧ R o0 (g q) ∧ D a b r (fun k => I a b k ∨ I p q k) (F o0)) ∨
    (∃ a b x z r o0, a < b ∧ b ≤ x ∧ x < z ∧ z ≤ L ∧ (b-a)+(z-x) < 2*r+4 ∧
      o0 ∉ S ∧ R (g a) o0 ∧ R o0 (g x) ∧ D b z r (fun k => I a b k ∨ I x z k) (F o0)))) →
  ∃ Q : G.Walk s t, Q.IsPath ∧ L < Q.length

theorem main : H1 → H2 → H3 → OMA.R_mo_251558_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ s t P
  dsimp only
  intro hconn hdeg hP hbip _ hsp _ hS
  by_cases hzz : ∃ (k : ℕ) (a b : ℕ → ℕ) (o : ℕ → V),
      2 ≤ k ∧ a 0 < a 1 ∧
      (∀ i, i + 1 < k → a (i + 1) ≤ b i) ∧
      (∀ i, i + 2 < k → b i < a (i + 2)) ∧
      b (k - 2) < b (k - 1) ∧ b (k - 1) ≤ P.length ∧
      (a 1 - a 0) + (∑ i ∈ Finset.range (k - 2), (a (i + 2) - b i)) +
        (b (k - 1) - b (k - 2)) < 2 * k ∧
      (∀ i < k, o i ∉ P.support) ∧
      (∀ i < k, ∀ j < k, o i = o j → i = j) ∧
      (∀ i < k, G.Adj (P.getVert (a i)) (o i) ∧ G.Adj (o i) (P.getVert (b i)))
  · exact h1 V G s t P hconn hdeg hP hbip hzz
  · let D (u v r : ℕ) (A : ℕ → Prop) (F : V → Prop) : Prop :=
      ∃ (c : ℕ → ℕ) (od : ℕ → V),
        (∀ j < r, A (c j)) ∧ (∀ i < r, ∀ j < r, c i = c j → i = j) ∧
        (∀ j ≤ r, F (od j)) ∧ (∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j) ∧
        G.Adj (P.getVert u) (od 0) ∧
        (∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1))) ∧
        G.Adj (od r) (P.getVert v)
    by_cases hdet :
        (∃ a b r, a < b ∧ b ≤ P.length ∧ b - a < 2 * r + 2 ∧
          D a b r (fun k => a < k ∧ k < b) (· ∉ P.support)) ∨
        (∃ a b p q r o0, a < b ∧ b ≤ P.length ∧ p < q ∧ q ≤ P.length ∧ (b ≤ p ∨ q ≤ a) ∧
          (b - a) + (q - p) < 2 * r + 4 ∧ o0 ∉ P.support ∧
          G.Adj (P.getVert p) o0 ∧ G.Adj o0 (P.getVert q) ∧
          D a b r (fun k => (a < k ∧ k < b) ∨ (p < k ∧ k < q))
            (fun v => v ∉ P.support ∧ v ≠ o0)) ∨
        (∃ a b x z r o0, a < b ∧ b ≤ x ∧ x < z ∧ z ≤ P.length ∧
          (b - a) + (z - x) < 2 * r + 4 ∧ o0 ∉ P.support ∧
          G.Adj (P.getVert a) o0 ∧ G.Adj o0 (P.getVert x) ∧
          D b z r (fun k => (a < k ∧ k < b) ∨ (x < k ∧ k < z))
            (fun v => v ∉ P.support ∧ v ≠ o0))
    · exact h2 V G s t P hconn hdeg hP hbip hdet
    · refine h3 V G s t P hconn hdeg hP hbip ?_ ?_ ?_ ?_
      · intro h
        apply hsp
        simpa only [and_assoc] using h
      · intro hT
        apply hS
        rcases hT with ⟨T, hT1, hT2, ⟨j, i, k, hij, hjk, hkL, hiT, hkT, hjT, hadjT⟩, hT4⟩
        refine ⟨T, hT1, hT2, ⟨i, j, k, hij, hjk, hkL, hiT, hkT, hjT, hadjT⟩, ?_⟩
        intro i' j' k' hi'j' hj'k' hk'L hi'T hk'T hj'T hadj'T
        exact hT4 j' ⟨i', k', hi'j', hj'k', hk'L, hi'T, hk'T, hj'T, hadj'T⟩
      · intro h
        apply hzz
        rcases h with ⟨k, a, b, o, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        exact ⟨k, a, b, o, h1, h2, h3, h4, h5, h6, h7, h8,
          fun i hi j hj heq => h9 hi hj heq, h10⟩
      · intro h
        apply hdet
        rcases h with ⟨a, b, r, h1, h2, h3, c, od, hc1, hc2, ho1, ho2, ha1, ha2, ha3⟩ |
          ⟨a, b, p, q, r, o0, h1, h2, h3, h4, h5, h6, h7, h8, h9, c, od, hc1, hc2, ho1, ho2, ha1, ha2, ha3⟩ |
          ⟨a, b, x, z, r, o0, h1, h2, h3, h4, h5, h6, h7, h8, c, od, hc1, hc2, ho1, ho2, ha1, ha2, ha3⟩
        · exact Or.inl ⟨a, b, r, h1, h2, h3, c, od, hc1, fun i hi j hj e => hc2 hi hj e,
            ho1, fun i hi j hj e => ho2 hi hj e, ha1, ha2, ha3⟩
        · exact Or.inr (Or.inl ⟨a, b, p, q, r, o0, h1, h2, h3, h4, h5, h6, h7, h8, h9, c, od,
            hc1, fun i hi j hj e => hc2 hi hj e, ho1, fun i hi j hj e => ho2 hi hj e, ha1, ha2, ha3⟩)
        · exact Or.inr (Or.inr ⟨a, b, x, z, r, o0, h1, h2, h3, h4, h5, h6, h7, h8, c, od,
            hc1, fun i hi j hj e => hc2 hi hj e, ho1, fun i hi j hj e => ho2 hi hj e, ha1, ha2, ha3⟩)

end OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1
