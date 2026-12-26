import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
For any subset of the common neighbors, every vertex in the union of the
two root neighborhoods contributes zero to its degree sum. Removing the
roots and this entire union sharpens the degree-sum bounds.
-/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (m : ℕ),
    (∀ x y, x ≠ y → ¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ m) →
    ∀ R S U : Finset V,
      Disjoint R U → S ⊆ U →
      (∀ x ∈ U, ∀ s ∈ S, ¬ G.Adj x s) →
      (∀ r ∈ R, ∀ s ∈ S, G.Adj r s) →
      let B := (∑ v ∈ S, (G.neighborSet v).ncard) - R.card * S.card
      let L := Fintype.card V - U.card - R.card
      let M := (m - R.card) * S.card * (S.card - 1)
      B ^ 2 ≤ L * (B + M) ∧ ∀ k : ℕ, 2 * k * B ≤ k * (k + 1) * L + M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let A := G.Adj
    let c := fun u v => (N u ∩ N v).ncard
    let m := c a b
    let E := fun S => (G.induce S).edgeSet.ncard
    let U := N a ∪ N b
    let D := ∑ v, d v ^ 2
    let Q := fun r s u b : ℕ =>
      let B := b - r * s
      let L := n - u - r
      let M := (m - r) * s * (s - 1)
      B ^ 2 ≤ L * (B + M) ∧ ∀ k : ℕ, 2 * k * B ≤ k * (k + 1) * L + M
    let P := m * (2 * e + n)
    let Q₀ := 2 * e + m * (n * n)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 200 * e < 23 * n ^ 2 →
    2 * D ≤ n * e → 11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 1000 * I.ncard < 357 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, A u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u v, ¬ A u v → 2 * (N u ∪ N v).ncard < n) →
    (∀ u v w, ¬ A u v → ¬ A u w → ¬ A v w →
      2 * (N u ∪ N v ∪ N w).ncard < n) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 250 * d v < 67 * n) → (∃ v, 4 * d v < n) →
    (∀ u v, A u v → 2 * (d u + d v) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      A u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, A x y → d x + d y ≤ d u + d v) ∧
      1000 * E R < 43 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2) →
    a ≠ b → ¬ A a b → 2 ≤ m →
    3 * n ≤ 70 * m + 12 →
    (∀ x y, x ≠ y → ¬ A x y → c x y ≤ m) →
    D + P ≤ Q₀ →
    (2 * e)^2 + n * P ≤ n * Q₀ →
    (∀ R S : Finset V, G.IsIndepSet (S : Set V) → (∀ r ∈ R, ∀ s ∈ S, A r s) →
      Q R.card S.card S.card (∑ v ∈ S, d v)) →
    (∀ S : Finset V, (S : Set V) ⊆ N a ∩ N b →
      Q 2 S.card U.ncard (∑ v ∈ S, d v)) →
    (∀ S, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ S, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hbound hrest
  classical
  intro V _ G a b n e N d c E D hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp
    hdeg hmin hsum hedge hab hna hM2 hshort hmax hmom hpoly hind hlarge hhalf
  let R : Finset V := {a, b}
  let U := ((N a ∪ N b).toFinite).toFinset
  have hR : R.card = 2 := by simp [R, hab]
  have hU : U.card = (N a ∪ N b).ncard := Set.ncard_eq_toFinset_card _ |>.symm
  have hdisj : Disjoint R U := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxR hxU
    have hx : x ∈ N a ∪ N b := by simpa [U] using hxU
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
    rcases hxR with hxR | hxR <;> subst x
    · exact hx.elim (fun haa => G.irrefl haa) (fun hba => hna ((show G.Adj b a from hba).symm))
    · exact hx.elim hna (fun hbb => G.irrefl hbb)
  have hsharp (S : Finset V) (hS : (S : Set V) ⊆ N a ∩ N b) :
      let B := (∑ v ∈ S, d v) - 2 * S.card
      let L := n - (N a ∪ N b).ncard - 2
      let M := (c a b - 2) * S.card * (S.card - 1)
      B ^ 2 ≤ L * (B + M) ∧ ∀ k : ℕ, 2 * k * B ≤ k * (k + 1) * L + M := by
    have hsub : S ⊆ U := by
      intro s hs
      simpa [U] using (Or.inl (hS hs).1 : s ∈ N a ∪ N b)
    have hzero : ∀ x ∈ U, ∀ s ∈ S, ¬ G.Adj x s := by
      intro x hx s hs hxs
      have hNx : x ∈ N a ∪ N b := by simpa [U] using hx
      rcases hNx with hxa | hxb
      · exact (G.isIndepSet_neighborSet_of_triangleFree hTF a) hxa (hS hs).1 hxs.ne hxs
      · exact (G.isIndepSet_neighborSet_of_triangleFree hTF b) hxb (hS hs).2 hxs.ne hxs
    have hjoin : ∀ r ∈ R, ∀ s ∈ S, G.Adj r s := by
      intro r hr s hs
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr <;> subst r
      · exact (hS hs).1
      · exact (hS hs).2
    have h := hbound V G (c a b) hmax R S U hdisj hsub hzero hjoin
    dsimp only at h ⊢
    simpa only [hR, hU] using h
  exact hrest V G a b hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge
    hab hna hM2 hshort hmax hmom hpoly hind hsharp hlarge hhalf

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
