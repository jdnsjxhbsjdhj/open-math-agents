import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! On each side, the neighbors of an independent reserve set are disjoint
from the neighbors of its common neighbors. This gives a joint weight bound. -/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P S : Set V) (b : Bool),
    let d := fun x => (G.neighborSet x).ncard
    let m := fun Q : Set V => ∑ x ∈ Q.toFinite.toFinset, if b then (1 + ∑ y, d y) + d x else 1
    let X := {x ∈ P | ∃ y ∈ S, G.Adj y x}
    let Z := {x ∈ P | ∃ z, S ⊆ G.neighborSet z ∧ G.Adj z x}
    G.CliqueFree 3 → m S ≤ m X → m S + m Z ≤ m P

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (u v:V) (A B:Set V),
    let J:=G.IsIndepSet; let g:=G.Adj
    let n:=Fintype.card V; let e:=G.edgeSet.ncard
    let N:=G.neighborSet; let d:=fun x=>(N x).ncard
    let E:=fun S=>(G.induce S).edgeSet.ncard
    let R:=univ\(N u∪N v); let T:=(A∪B)ᶜ
    let m:=fun (b:Bool) (P:Set V)=> ∑ x∈P.toFinite.toFinset,if b then (1+∑ y,d y)+d x else 1
    let q:=∑ x,d x^2
    let k:=ncard (α:=V); let c:=fun x S=>k (N x∩S)
    let L:=fun P Q=>(∀ b S,S⊆T→J S→let X:={x∈P|∃ y∈S,g y x}; let Z:={x∈P|∃ z,S⊆N z∧g z x};
      m b S ≤ m b X∧m b S+m b Z ≤ m b P)∧∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→
      c y Q≤c x Q∧(g x y→2*c y Q≤k Q∧1+c x T≤c y T)
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→
    n*e≤2*q→11240*q+931*n^3<14163*n*e→
    (∀ I,J I→5*k I<2*n)→
    (¬ ∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
    10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
    (∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x))→
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
    (∀ x y,g x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n)→
    g u v→(∀ x y,g x y→d x+d y≤d u+d v)→1000*E R<43*n^2→
    (∃ a b c,¬ g a b∧¬ g a c∧¬ g b c∧n≤2*k (N a∪N b∪N c))→
    (16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
    (∀ x∈R,d x+c x R<k R)→
    (∀ x y,¬ g x y→let S:=N x∪N y; 2*k S<n∧2*(n-k S)^2<25*E (univ\S))→
    ¬G.Colorable 4→(∃ a:R,∃ q:(G.induce R).Walk a a,let l:=q.length; q.IsCycle∧Odd l∧5≤l∧l≤E R)→
    J A→J B→Disjoint A B→¬(G.induce T).Colorable 2→L A B∧L B A→
    (∀ I K,J I→J K→Disjoint I K→k I+k K≤k A+k B ∧
      (m true I+m true K=m true A+m true B→E (A∪B)≤E (I∪K)))→
    (∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆A∪B→
      let W:=(A\D)∪(B\D)
      (∀ x∈W,∀ y∈W,g x y→f x=f y)→
      let c:=fun S P i=>m b {x∈P | f x=i∧∃ y∈S,g y x}
      m b S+m b Q ≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i))→
    (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→
      (↑(n/2):ℚ)≤∑ x,w x→(n:ℚ)^2<25*∑ x,∑ y,if g x y then w x*w y else 0)→
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro exclude finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp hmin hlow hheavy
    huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip hsides hopt hex hcut
  exact finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip
    ⟨⟨fun b S hS hI => ⟨hsides.1.1 b S hS hI,
        exclude V G A S b hTF (hsides.1.1 b S hS hI)⟩, hsides.1.2⟩,
      ⟨fun b S hS hI => ⟨hsides.2.1 b S hS hI,
        exclude V G B S b hTF (hsides.2.1 b S hS hI)⟩, hsides.2.2⟩⟩ hopt hex hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
