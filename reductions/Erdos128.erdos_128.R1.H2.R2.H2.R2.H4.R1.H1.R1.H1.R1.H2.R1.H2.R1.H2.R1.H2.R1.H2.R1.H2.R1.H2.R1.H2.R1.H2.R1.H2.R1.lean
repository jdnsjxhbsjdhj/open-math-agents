import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Clear the denominator of the root padding constraint and use its
quadratic bound to tighten the root-union cut at small codegree. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n m x y k : ℕ,
    2*(x+y+m+k) ≤ n →
    n^2 < 50*(min x y*min m (max x y)+k*(2*m)+k^2/4) →
    8*n^2+200*m^2 < 100*n*m+600*m*k+100*k^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard
  let N := G.neighborSet; let d := fun v => (N v).ncard
  let c := fun u v => (N u ∩ N v).ncard
  let m := c a b; let E := fun S => (G.induce S).edgeSet.ncard; let U := N a ∪ N b; let D := ∑ v, d v^2
  let Q := fun r s u b : ℕ =>
    let B := b-r*s; let L := n-u-r; let M := (m-r)*s*(s-1)
    B^2≤L*(B+M)∧∀ k : ℕ, 2*k*B≤k*(k+1)*L+M
  let k := n/2-U.ncard
  G.CliqueFree 3→ 16≤n→ ¬ G.Colorable 4→
  934*n^2<10000*e→ 200*e<23*n^2→
  2*D≤n*e→ 11240*D+931*n^3<14163*n*e→
  (∀ I, G.IsIndepSet I→ 1000*I.ncard<357*n)→
  (¬ ∃ φ : V→ Fin 5, ∀ u v, G.Adj u v→ φ u+1 = φ v ∨ φ v+1 = φ u)→
  (∀ u v, ¬ G.Adj u v→ 2*(N u ∪ N v).ncard<n)→
  (∀ u v w, ¬ G.Adj u v→ ¬ G.Adj u w→ ¬ G.Adj v w→
    2*(N u ∪ N v ∪ N w).ncard<n)→
  10*n*e<6*D+n^3→
  3*n*D+8*e^2<2*n^2*e+6*(∑ v, d v^3)→
  (∀ v, 4*E (Set.univ \ N v)<(n-1-d v)*(n-2*d v))→
  (∀ v, 250*d v<67*n)→ (∃ v, 4*d v<n)→
  (∀ u v, G.Adj u v→ 2*(d u+d v)≤n)→
  (∃ u v, let R := Set.univ \ (N u ∪ N v)
    G.Adj u v∧d u≤d v∧33*n<200*d u∧4*e≤n*(d u+d v)∧
    (∀ x y, G.Adj x y→ d x+d y≤d u+d v)∧
    1000*E R<43*n^2∧¬ (G.induce R).Colorable 2)→
  a ≠ b→ ¬ G.Adj a b→ 2≤ m→ 3*n≤70*m+12→
  (∀ x y, x ≠ y→ ¬ G.Adj x y→ c x y≤ m)→
  D+m*(2*e+n)≤2*e+m*(n*n)→ (2*e)^2+n*(m*(2*e+n))≤n*(2*e+m*(n*n))→
  (∀ R S : Finset V, G.IsIndepSet (S : Set V)→ (∀ r ∈ R, ∀ s ∈ S, G.Adj r s)→
    Q R.card S.card S.card (∑ v ∈ S, d v))→
  (∀ S : Finset V, (S : Set V) ⊆ N a ∩ N b→
    Q 2 S.card U.ncard (∑ v ∈ S, d v))→
  (∀ x ∉ U, x ≠ a→ x ≠ b→
    2*(U.ncard+d x+(N x ∩ N a ∩ N b).ncard)<n+4*m)→
  (∀ S, n≤2*S.ncard→ 2*S.ncard^2<25*E S)→
  (∀ S, n^2<50*(E S+(n/2-S.ncard)*((67*n-1)/250)))→
  n^2<50*(min (d a-m) (d b-m)*min m (max (d a-m) (d b-m))+k*(2*m)+k^2/4)→
  (20*m≤n→39*U.ncard<16*n)→
  (8*n^2+200*m^2<100*n*m+600*m*k+100*k^2)→
  (∀ S ⊆ U, let x := (S ∩ (N a \ N b)).ncard; let y := (S ∩ (N b \ N a)).ncard
    E S≤ min x y*min m (max x y))→ False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hnum hrest V _ G a b n e N d c m E U D Q hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu
    hcomp hdeg hmin hsum hedge hab hna hM2 hshort hmax hmom hpoly hind hsharp hbudget hlarge hglobal hbound hsize hcut
  let k := n/2-U.ncard
  have hU := hp a b hna
  change 2*U.ncard < n at hU
  have hm_a : m ≤ d a := Set.ncard_le_ncard Set.inter_subset_left
  have hm_b : m ≤ d b := Set.ncard_le_ncard Set.inter_subset_right
  have hUnion := Set.ncard_union_add_ncard_inter (N a) (N b)
  change U.ncard + m = d a + d b at hUnion
  have hs : 2*((d a-m)+(d b-m)+m+k) ≤ n := by
    dsimp only [k]
    omega
  have hquad := hnum n m (d a-m) (d b-m) k hs hbound
  have htight (hmSmall : 20*m ≤ n) : 39*U.ncard < 16*n := by
    have hold := hsize hmSmall
    by_contra! hbig
    have hk : 78*k ≤ 7*n := by
      dsimp only [k]
      omega
    have hmk := Nat.mul_le_mul hmSmall hk
    have hkk := Nat.mul_le_mul hk hk
    have hmi : (20:ℤ)*m ≤ n := by exact_mod_cast hmSmall
    have hleft : 0 ≤ (n:ℤ)-20*m := by omega
    have hright : 0 ≤ 9*(n:ℤ)-20*m := by omega
    have hni : (200:ℤ)*n*m ≤ 9*(n:ℤ)^2+400*m^2 := by
      nlinarith only [mul_nonneg hleft hright]
    have hnat : 200*n*m ≤ 9*n^2+400*m^2 := by exact_mod_cast hni
    nlinarith only [hquad, hmk, hkk, hnat, Nat.zero_le (n^2)]
  exact hrest V G a b hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge hab hna
    hM2 hshort hmax hmom hpoly hind hsharp hbudget hlarge hglobal hbound htight hquad hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
