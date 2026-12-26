import OMAReductions.R_mo_251558_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R2.H3.R1.H2.R1.H3.R1 of step mo-251558.R1.H2.R2.H3.R1.H2.R1.H3.
-- Credit: @bigdegenenergy
-- Splits the open core H3 into:
--   H1: the internal-degree-1 / 3-coverable case (includes all cubic graphs and all graphs
--       whose off-path bipartite graph admits a thinning assigning each internal path vertex
--       to a single outside vertex while keeping degree >= 3 on every used outside vertex),
--       which always admits a closed set via Fleischner-Stiebitz (1992) + Alon-Tarsi (1992).
--   H2: the strictly non-3-coverable core where no such thinning exists.

namespace OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1_H3_R1

/-- The internal-degree-1 / 3-coverable case: each internal vertex of `P` can be assigned to an
outside neighbour `f i` so that every used outside vertex still has at least 3 neighbours among
the endpoints of `P` and the internal vertices assigned to it. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
  let g := P.getVert; let L := P.length; let S := P.support; let R := G.Adj; let PE := P.edges
  let E (T : Finset V) j := ∃ i k, i < j ∧ j < k ∧ k ≤ L ∧ g i ∈ T ∧ g k ∈ T ∧ g j ∉ T ∧ (g (j-1) ∈ T ∨ g (j+1) ∈ T)
  G.Connected → G.minDegree = 3 → P.IsPath → (∀ u v, R u v → s(u,v) ∉ PE → (u ∈ S ↔ v ∉ S)) →
  (∀ i < L, ∀ o ∉ S, ¬(R (g i) o ∧ R o (g (i + 1)))) →
  (¬∃ T : Finset V, (∀ u ∈ T, u ∈ S) ∧ (∀ u ∈ T, ∀ v, s(u,v) ∈ PE → v ∉ T) ∧ (∃ j, E T j) ∧
    (∀ j, E T j → ∃ o ∉ S, R (g j) o ∧ ∃ u ∈ T, R o u)) →
  (∃ f : ℕ → V,
    (∀ i, 0 < i → i < L → f i ∉ S ∧ R (g i) (f i)) ∧
    (∀ i, 0 < i → i < L →
      3 ≤ {j | j ≤ L ∧ (j = 0 ∨ j = L ∨ f j = f i) ∧ R (g j) (f i)}.ncard)) →
  ∃ Q : G.Walk s t, Q.IsPath ∧ L < Q.length

/-- The remaining non-3-coverable core. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
 let g:=P.getVert; let L:=P.length; let S:=P.support; let R:=G.Adj; let PE:=P.edges
 let I a b k:=a < k ∧ k < b; let F o v:=v ∉ S ∧ v ≠ o; let M u o v:=o ∉ S ∧ R (g u) o ∧ R o (g v)
 let E (T : Finset V) j:=∃ i k, i < j ∧ j < k ∧ k ≤ L ∧ g i ∈ T ∧ g k ∈ T ∧ g j ∉ T ∧ (g (j-1) ∈ T ∨ g (j+1) ∈ T)
 let D u v r (A : ℕ → Prop) (Q : V → Prop):=∃ (c : ℕ → ℕ) (d : ℕ → V),
  (∀ j < r, A (c j)) ∧ Set.InjOn c (Set.Iio r) ∧ (∀ j ≤ r, Q (d j)) ∧ Set.InjOn d (Set.Iic r) ∧
  R (g u) (d 0) ∧ (∀ j < r, R (d j) (g (c j)) ∧ R (g (c j)) (d (j+1))) ∧ R (d r) (g v)
 G.Connected → G.minDegree = 3 → P.IsPath → (∀ u v, R u v → s(u,v) ∉ PE → (u ∈ S ↔ v ∉ S)) →
 (¬∃ a b, a+2 ≤ b ∧ b ≤ L ∧
  let C:=(G.deleteEdges ({e | e ∈ PE} ∪ {e | ∃ u ∈ S, (∀ i, a ≤ i → i ≤ b → u ≠ g i) ∧ u ∈ e})).Reachable
  ∀ x, ¬C x (g a) → ¬C x (g b) → Even {y | (∃ i, I a b i ∧ y = g i) ∧ C x y}.ncard) →
 (¬∃ T : Finset V, (∀ u ∈ T, u ∈ S) ∧ (∀ u ∈ T, ∀ v, s(u,v) ∈ PE → v ∉ T) ∧ (∃ j, E T j) ∧
  (∀ j, E T j → ∃ o ∉ S, R (g j) o ∧ ∃ u ∈ T, R o u)) →
 (¬∃ (k : ℕ) (a b : ℕ → ℕ) (o : ℕ → V), 2 ≤ k ∧ a 0 < a 1 ∧ (∀ i, i+1 < k → a (i+1) ≤ b i) ∧
  (∀ i, i+2 < k → b i < a (i+2)) ∧ b (k-2) < b (k-1) ∧ b (k-1) ≤ L ∧
  (a 1-a 0)+(∑ i ∈ Finset.range (k-2), (a (i+2)-b i))+(b (k-1)-b (k-2)) < 2*k ∧
  Set.InjOn o (Set.Iio k) ∧ (∀ i < k, M (a i) (o i) (b i))) →
 (¬((∃ a b r, a < b ∧ b ≤ L ∧ b-a < 2*r+2 ∧ D a b r (I a b) (· ∉ S)) ∨
  (∃ a b p q r o, a < b ∧ b ≤ L ∧ p < q ∧ q ≤ L ∧ (b ≤ p ∨ q ≤ a) ∧ (b-a)+(q-p) < 2*r+4 ∧
   M p o q ∧ D a b r (fun k => I a b k ∨ I p q k) (F o)) ∨
  (∃ a b x z r o, a < b ∧ b ≤ x ∧ x < z ∧ z ≤ L ∧ (b-a)+(z-x) < 2*r+4 ∧
   M a o x ∧ D b z r (fun k => I a b k ∨ I x z k) (F o)))) →
 (¬∃ f : ℕ → V, (∀ i, I 0 L i → f i ∉ S ∧ R (g i) (f i)) ∧
  (∀ i, I 0 L i → 3 ≤ {j | j ≤ L ∧ (j = 0 ∨ j = L ∨ f j = f i) ∧ R (g j) (f i)}.ncard)) →
 ∃ Q : G.Walk s t, Q.IsPath ∧ L < Q.length

theorem main : H1 → H2 → OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 V _ _ G _ s t P
  dsimp only
  intro hconn hdeg hP hbip hsp hS hzz hdet
  by_cases hcov : ∃ f : ℕ → V,
      (∀ i, 0 < i → i < P.length → f i ∉ P.support ∧ G.Adj (P.getVert i) (f i)) ∧
      (∀ i, 0 < i → i < P.length →
        3 ≤ {j | j ≤ P.length ∧ (j = 0 ∨ j = P.length ∨ f j = f i) ∧ G.Adj (P.getVert j) (f i)}.ncard)
  · refine h1 V G s t P hconn hdeg hP hbip ?_ hS hcov
    intro i hi o ho ⟨h1adj, h2adj⟩
    apply hdet
    refine Or.inl ⟨i, i + 1, 0, by omega, by omega, by omega,
      fun _ => 0, fun _ => o, ?_, ?_, ?_, ?_, h1adj, ?_, h2adj⟩
    · intro j hj; omega
    · intro a ha b hb _; simp only [Set.mem_Iio] at ha; omega
    · intro j _; exact ho
    · intro a ha b hb _
      simp only [Set.mem_Iic] at ha hb
      omega
    · intro j hj; omega
  · refine h2 V G s t P hconn hdeg hP hbip hsp hS ?_ ?_ ?_
    · intro ⟨k, a, b, o, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact hzz ⟨k, a, b, o, h1, h2, h3, h4, h5, h6, h7,
        fun i hi => (h9 i hi).1, h8, fun i hi => (h9 i hi).2⟩
    · intro h
      apply hdet
      simpa only [and_assoc] using h
    · intro ⟨f, hf1, hf2⟩
      exact hcov ⟨f, fun i h1 h2 => hf1 i ⟨h1, h2⟩, fun i h1 h2 => hf2 i ⟨h1, h2⟩⟩

end OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1_H3_R1
