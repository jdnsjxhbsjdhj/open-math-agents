import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Pad the union of the root neighborhoods without using either root.
The maximum codegree bounds the edges from each new vertex to the union. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V) (U : Set V) (c : ℕ),
    let n := Fintype.card V
    let E := fun S => (G.induce S).edgeSet.ncard
    let k := n/2-U.ncard
    G.CliqueFree 3 → 4 ≤ n → U.ncard ≤ n/2 → a ∉ U → b ∉ U →
    (∀ x ∉ U, x ≠ a → x ≠ b → (G.neighborSet x ∩ U).ncard ≤ c) →
    (∀ S, n ≤ 2*S.ncard+1 → n^2 < 50*E S) →
    n^2 < 50*(E U+k*c+k^2/4)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard
  let N := G.neighborSet; let d := fun v => (N v).ncard
  let c := fun u v => (N u ∩ N v).ncard
  let m := c a b; let E := fun S => (G.induce S).edgeSet.ncard; let U := N a ∪ N b; let D := ∑ v, d v^2
  let Q := fun r s u b : ℕ =>
    let B := b-r*s; let L := n-u-r; let M := (m-r)*s*(s-1)
    B^2≤ L*(B+M)∧ ∀ k : ℕ, 2*k*B≤ k*(k+1)*L+M
  G.CliqueFree 3→ 16≤ n→ ¬ G.Colorable 4→
  934*n^2< 10000*e→ 200*e< 23*n^2→
  2*D≤ n*e→ 11240*D+931*n^3< 14163*n*e→
  (∀ I, G.IsIndepSet I→ 1000*I.ncard< 357*n)→
  (¬ ∃ φ : V→ Fin 5, ∀ u v, G.Adj u v→ φ u+1 = φ v ∨ φ v+1 = φ u)→
  (∀ u v, ¬ G.Adj u v→ 2*(N u ∪ N v).ncard< n)→
  (∀ u v w, ¬ G.Adj u v→ ¬ G.Adj u w→ ¬ G.Adj v w→
    2*(N u ∪ N v ∪ N w).ncard< n)→
  10*n*e< 6*D+n^3→
  3*n*D+8*e^2< 2*n^2*e+6*(∑ v, d v^3)→
  (∀ v, 4*E (Set.univ \ N v)< (n-1-d v)*(n-2*d v))→
  (∀ v, 250*d v< 67*n)→ (∃ v, 4*d v< n)→
  (∀ u v, G.Adj u v→ 2*(d u+d v)≤ n)→
  (∃ u v, let R := Set.univ \ (N u ∪ N v)
    G.Adj u v∧ d u≤ d v∧ 33*n< 200*d u∧ 4*e≤ n*(d u+d v)∧ 
    (∀ x y, G.Adj x y→ d x+d y≤ d u+d v)∧ 
    1000*E R< 43*n^2∧ ¬ (G.induce R).Colorable 2)→
  a ≠ b→ ¬ G.Adj a b→ 2≤ m→ 3*n≤ 70*m+12→
  (∀ x y, x ≠ y→ ¬ G.Adj x y→ c x y≤ m)→
  D+m*(2*e+n)≤ 2*e+m*(n*n)→ (2*e)^2+n*(m*(2*e+n))≤ n*(2*e+m*(n*n))→
  (∀ R S : Finset V, G.IsIndepSet (S : Set V)→ (∀ r ∈ R, ∀ s ∈ S, G.Adj r s)→
    Q R.card S.card S.card (∑ v ∈ S, d v))→
  (∀ S : Finset V, (S : Set V) ⊆ N a ∩ N b→
    Q 2 S.card U.ncard (∑ v ∈ S, d v))→
  (∀ x ∉ U, x ≠ a→ x ≠ b→
    2*(U.ncard+d x+(N x ∩ N a ∩ N b).ncard)< n+4*m)→
  (∀ S, n≤ 2*S.ncard→ 2*S.ncard^2< 25*E S)→
  (∀ S, n^2< 50*(E S+(n/2-S.ncard)*((67*n-1)/250)))→
  (let k := n/2-U.ncard
   n^2< 50*(min (d a-m) (d b-m)*min m (max (d a-m) (d b-m))+k*(2*m)+k^2/4))→
  (∀ S ⊆ U, let x := (S ∩ (N a \ N b)).ncard; let y := (S ∩ (N b \ N a)).ncard
    E S≤ min x y*min m (max x y))→ False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hpad hrest V _ G a b n e N d c m E U D Q hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu
    hcomp hdeg hmin hsum hedge hab hna hM2 hshort hmax hmom hpoly hind hsharp hbudget hlarge hglobal hcut
  have hUa : a ∉ U := by simp [U, N, SimpleGraph.mem_neighborSet, hna, G.adj_comm]
  have hUb : b ∉ U := by simp [U, N, SimpleGraph.mem_neighborSet, hna]
  have hUs : U.ncard ≤ n/2 := by
    have h := hp a b hna
    change 2*U.ncard < n at h
    omega
  have hattach (x : V) (hx : x ∉ U) (hxa : x ≠ a) (hxb : x ≠ b) :
      (N x ∩ U).ncard ≤ 2*m := by
    have hxna : ¬ G.Adj x a := fun h => hx (Or.inl h.symm)
    have hxnb : ¬ G.Adj x b := fun h => hx (Or.inr h.symm)
    have ha := hmax x a hxa hxna
    have hb := hmax x b hxb hxnb
    have huv : (N x ∩ U).ncard ≤ c x a + c x b := by
      change (N x ∩ (N a ∪ N b)).ncard ≤ (N x ∩ N a).ncard + (N x ∩ N b).ncard
      rw [Set.inter_union_distrib_left]
      exact Set.ncard_union_le _ _
    omega
  have hhalf (S : Set V) (hS : n ≤ 2*S.ncard+1) : n^2 < 50*E S := by
    have h := hglobal S
    have hg : n/2-S.ncard = 0 := by omega
    simpa [hg] using h
  have hpadU := hpad V G a b U (2*m) hTF (by omega) hUs hUa hUb hattach hhalf
  have hx : (U ∩ (N a \ N b)).ncard = d a-m := by
    have heq : U ∩ (N a \ N b) = N a \ N b := by
      exact Set.inter_eq_right.mpr (fun _ h => Or.inl h.1)
    rw [heq]
    have h := Set.ncard_union_eq (Set.disjoint_sdiff_inter (s := N a) (t := N b))
    rw [Set.sdiff_union_inter] at h
    change d a = (N a \ N b).ncard + m at h
    omega
  have hy : (U ∩ (N b \ N a)).ncard = d b-m := by
    have heq : U ∩ (N b \ N a) = N b \ N a := by
      exact Set.inter_eq_right.mpr (fun _ h => Or.inr h.1)
    rw [heq]
    have h := Set.ncard_union_eq (Set.disjoint_sdiff_inter (s := N b) (t := N a))
    rw [Set.sdiff_union_inter, Set.inter_comm (N b) (N a)] at h
    change d b = (N b \ N a).ncard + m at h
    omega
  have hcutU := hcut U (Set.Subset.rfl)
  dsimp only at hcutU
  rw [hx, hy] at hcutU
  have hbound :
      n^2 < 50*(min (d a-m) (d b-m)*min m (max (d a-m) (d b-m))+
        (n/2-U.ncard)*(2*m)+(n/2-U.ncard)^2/4) := by
    exact hpadU.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right hcutU _) _))
  exact hrest V G a b hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge
    hab hna hM2 hshort hmax hmom hpoly hind hsharp hbudget hlarge hglobal hbound hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
