import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Among the maximum bipartite vertex sets of greatest total degree, choose one
with the fewest retained edges. Every bipartite replacement of equal weight
must retain at least as many edges.
-/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Set V) (w : V → ℕ),
    let m := fun P : Set V => ∑ x ∈ P.toFinite.toFinset,((1 + ∑ y,w y) + w x)
    let E := fun S => (G.induce S).edgeSet.ncard
    G.IsIndepSet A → G.IsIndepSet B → Disjoint A B → ¬ G.Colorable 4 →
    ∃ I K,G.IsIndepSet I ∧ G.IsIndepSet K ∧ Disjoint I K ∧
      A.ncard + B.ncard ≤ I.ncard + K.ncard ∧ ¬ (G.induce (I ∪ K)ᶜ).Colorable 2 ∧
      (∀ P Q,G.IsIndepSet P → G.IsIndepSet Q → Disjoint P Q → P.ncard + Q.ncard ≤ I.ncard + K.ncard) ∧
      (∀ P Q,G.IsIndepSet P → G.IsIndepSet Q → Disjoint P Q → m P + m Q ≤ m I + m K) ∧
      (∀ P Q,G.IsIndepSet P → G.IsIndepSet Q → Disjoint P Q →
        m P + m Q = m I + m K → E (I ∪ K) ≤ E (P ∪ Q))

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (u v:V) (A B:Set V),
    let n:=Fintype.card V
    let e:=G.edgeSet.ncard
    let N:=G.neighborSet
    let d:=fun x => (N x).ncard
    let E:=fun S => (G.induce S).edgeSet.ncard
    let R:=univ\(N u∪N v)
    let T:=(A∪B)ᶜ
    let m:=fun (b:Bool) (P:Set V) => ∑ x∈P.toFinite.toFinset,if b then (1+∑ y,d y)+d x else 1
    let q:=∑ x,d x^2
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2 →
    n*e≤2*q→11240*q+931*n^3<14163*n*e →
    (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬ G.Colorable 3 →
    (¬ ∃ f:V→Fin 5,∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x) →
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n) →
    10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x)) →
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n) →
    (∀ x y,G.Adj x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n) →
    G.Adj u v→(∀ x y,G.Adj x y→d x+d y≤d u+d v)→1000*E R<43*n^2 →
    (∃ a b c,¬ G.Adj a b∧¬ G.Adj a c∧¬ G.Adj b c∧n≤2*(N a∪N b∪N c).ncard) →
    (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a) →
    (∀ x∈R,d x+(N x∩R).ncard<R.ncard) →
    (∀ x y,¬ G.Adj x y→let U:=N x∪N y; 2*(n-U.ncard)^2<25*E (univ\U)) →
    ¬ G.Colorable 4 →
    (∃ a:R,∃ q:(G.induce R).Walk a a,q.IsCycle∧Odd q.length∧5≤q.length∧q.length≤E R) →
    G.IsIndepSet A→G.IsIndepSet B→Disjoint A B→d u+d v≤A.ncard+B.ncard →
    ¬ (G.induce T).Colorable 2 →
    (∀ I K,G.IsIndepSet I→G.IsIndepSet K→Disjoint I K→I.ncard+K.ncard≤A.ncard+B.ncard ∧
      (m true I+m true K=m true A+m true B→E (A∪B)≤E (I∪K))) →
    (∀ b S Q D (f:V→V),S⊆T→Q⊆T→G.IsIndepSet S→G.IsIndepSet Q→Disjoint S Q→D⊆A∪B→
      let W:=(A\D)∪(B\D)
      (∀ x∈W,∀ y∈W,G.Adj x y→f x=f y) →
      let c:=fun S P i=>m b {x∈P | f x=i∧∃ y∈S,G.Adj y x}
      m b S+m b Q ≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i)) →
    (∀ w : V → ℚ,(∀ x,0≤w x∧w x≤1)→
      ((n/2 : ℕ) : ℚ)≤∑ x,w x → (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    False

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (I K : Set V) (w : V → ℕ),
    let m := fun P : Set V => ∑ x ∈ P.toFinite.toFinset,w x
    G.IsIndepSet I → G.IsIndepSet K → Disjoint I K →
    (∀ A B,G.IsIndepSet A → G.IsIndepSet B → Disjoint A B → m A + m B ≤ m I + m K) →
    ∀ (S Q D : Set V) (f : V → V),
      let T := (I ∪ K)ᶜ
      let W := (I \ D) ∪ (K \ D)
      let c := fun S P i => m {x ∈ P | f x = i ∧ ∃ y ∈ S,G.Adj y x}
      S ⊆ T → Q ⊆ T → G.IsIndepSet S → G.IsIndepSet Q → Disjoint S Q →
      D ⊆ I ∪ K → (∀ x ∈ W,∀ y ∈ W,G.Adj x y → f x = f y) →
      m S + m Q ≤ m D +
        ∑ i,min (c S (I \ D) i + c Q (K \ D) i) (c S (K \ D) i + c Q (I \ D) i)

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro select finish exchange V _ _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hcard _ _ _ hcut
  let d (x : V) := (G.neighborSet x).ncard
  obtain ⟨I, K, hI, hK, hIK, hsize, hbip, hopt, hweighted, hsparse⟩ :=
    select V G A B d hA hB hAB hnot4
  have hunit (P : Set V) : (∑ _ ∈ P.toFinite.toFinset, (1 : ℕ)) = P.ncard := by
    simp [Set.ncard_eq_toFinset_card P P.toFinite]
  refine finish V G u v I K hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hI hK hIK (hcard.trans hsize) hbip (fun P Q hP hQ hPQ =>
      ⟨hopt P Q hP hQ hPQ, hsparse P Q hP hQ hPQ⟩) ?_ hcut
  intro b S Q D f hS hQ hSi hQi hSQ hDel
  dsimp only
  intro hlabel
  cases b
  · refine exchange V G I K (fun _ => 1) hI hK hIK ?_ S Q D f hS hQ hSi hQi hSQ hDel hlabel
    intro P Q hP hQ hPQ
    simp only [hunit]
    exact hopt P Q hP hQ hPQ
  · exact exchange V G I K (fun x => (1 + ∑ y,d y) + d x) hI hK hIK hweighted
      S Q D f hS hQ hSi hQi hSQ hDel hlabel

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
