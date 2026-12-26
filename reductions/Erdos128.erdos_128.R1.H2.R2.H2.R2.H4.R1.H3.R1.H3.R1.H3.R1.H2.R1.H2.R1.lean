import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-!
Delete a set from the maximum bipartite induced subgraph before orienting
its components. The exchange bound charges each deleted vertex and each
surviving neighbor linked to the opposite side.
-/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (I K S D : Set V),
    let W := (I\D) ∪ (K\D)
    let J := {y ∈ I\D | (∃ x ∈ S,G.Adj x y) ∧
      ∃ p q : W, p.val=y ∧ q.val∈K ∧ (∃ x ∈ S,G.Adj x q.val) ∧
        (G.induce W).Reachable p q}
    G.IsIndepSet I → G.IsIndepSet K → Disjoint I K →
    (∀ A B,G.IsIndepSet A→G.IsIndepSet B→Disjoint A B→A.ncard+B.ncard≤I.ncard+K.ncard) →
    S ⊆ (I ∪ K)ᶜ → G.IsIndepSet S → D ⊆ I ∪ K → S.ncard ≤ D.ncard + J.ncard

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (A B : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := univ\(N u∪N v)
    let T := (A∪B)ᶜ
    let J := fun (S I K D : Set V) =>
      let W := (I\D) ∪ (K\D)
      {y ∈ I\D | (∃ x ∈ S,G.Adj x y) ∧
      ∃ p q : W, p.val=y ∧ q.val∈K ∧ (∃ x ∈ S,G.Adj x q.val) ∧
        (G.induce W).Reachable p q}
    G.CliqueFree 3 → 12≤n → n^2<8*e → 25*e<4*n^2 →
    n*e≤2*(∑ x,d x^2) → 11240*(∑ x,d x^2)+931*n^3<14163*n*e →
    (∀ I,G.IsIndepSet I→5*I.ncard<2*n) → ¬ G.Colorable 3 →
    (¬ ∃ f : V → Fin 5,∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x) →
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n) →
    10*n*e<6*(∑ x,d x^2)+n^3 → 3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x)) →
    (∀ x,23*n<200*d x) → (∃ x,1000*d x<313*n) →
    (∀ x y,G.Adj x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n) →
    G.Adj u v → (∀ x y,G.Adj x y→d x+d y≤d u+d v) → 1000*E R<43*n^2 →
    (∃ a b c,¬ G.Adj a b∧¬ G.Adj a c∧¬ G.Adj b c∧n≤2*(N a∪N b∪N c).ncard) →
    (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a) →
    (∀ x∈R,d x+(N x∩R).ncard<R.ncard) →
    (∀ x y,¬ G.Adj x y→let U := N x∪N y; 2*(n-U.ncard)^2<25*E (univ\U)) →
    ¬ G.Colorable 4 →
    (∃ a : R,∃ q : (G.induce R).Walk a a,q.IsCycle∧Odd q.length∧5≤q.length∧q.length≤E R) →
    G.IsIndepSet A → G.IsIndepSet B → Disjoint A B → d u+d v≤A.ncard+B.ncard →
    ¬ (G.induce T).Colorable 2 →
    (∀ I K,G.IsIndepSet I→G.IsIndepSet K→Disjoint I K→I.ncard+K.ncard≤A.ncard+B.ncard) →
    (∀ S D,S⊆T→G.IsIndepSet S→D⊆A∪B→S.ncard≤D.ncard+min (J S A B D).ncard (J S B A D).ncard) →
    (∀ w : V → ℚ,(∀ x,0≤w x∧w x≤1)→
      ((n/2 : ℕ) : ℚ)≤∑ x,w x → (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro exchange finish V _ _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hcard hbip hopt _ hcut
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hcard hbip hopt ?_ hcut
  intro S D hST hS hDel
  rw [← min_add_add_left, le_min_iff]
  refine ⟨exchange V G A B S D hA hB hAB hopt hST hS hDel, ?_⟩
  apply exchange V G B A S D hB hA hAB.symm
  · intro I K hI hK hd
    simpa only [add_comm B.ncard A.ncard] using hopt I K hI hK hd
  · simpa only [Set.union_comm B A] using hST
  · exact hS
  · simpa only [Set.union_comm B A] using hDel

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
