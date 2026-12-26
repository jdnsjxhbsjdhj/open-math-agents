import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
A feasible one-vertex exchange that preserves total degree cannot decrease
the number of neighbors of the exchanged vertex on the opposite side.
-/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Set V),
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let m := fun S : Set V => ∑ x ∈ S.toFinite.toFinset, ((1 + ∑ z,d z) + d x)
    let E := fun S => (G.induce S).edgeSet.ncard
    G.IsIndepSet A → G.IsIndepSet B → Disjoint A B →
    (∀ I K,G.IsIndepSet I → G.IsIndepSet K → Disjoint I K →
      m I + m K = m A + m B → E (A ∪ B) ≤ E (I ∪ K)) →
    ∀ x ∈ (A ∪ B)ᶜ, ∀ y ∈ A, N x ∩ A ⊆ {y} → d x = d y →
      (N y ∩ B).ncard ≤ (N x ∩ B).ncard

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (u v:V) (A B:Set V),
    let J:=G.IsIndepSet
    let g:=G.Adj
    let U:=A∪B
    let n:=Fintype.card V
    let e:=G.edgeSet.ncard
    let N:=G.neighborSet
    let d:=fun x => (N x).ncard
    let E:=fun S => (G.induce S).edgeSet.ncard
    let R:=univ\(N u∪N v)
    let T:=Uᶜ
    let m:=fun (b:Bool) (P:Set V) => ∑ x∈P.toFinite.toFinset,if b then (1+∑ y,d y)+d x else 1
    let q:=∑ x,d x^2
    let L:=fun (P Q:Set V)=>∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→(N y∩Q).ncard≤(N x∩Q).ncard
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2 →
    n*e≤2*q→11240*q+931*n^3<14163*n*e →
    (∀ I,J I→5*I.ncard<2*n)→¬ G.Colorable 3 →
    (¬ ∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x) →
    (∀ x y,¬ g x y→2*(N x∪N y).ncard<n) →
    10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x)) →
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n) →
    (∀ x y,g x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n) →
    g u v→(∀ x y,g x y→d x+d y≤d u+d v)→1000*E R<43*n^2 →
    (∃ a b c,¬ g a b∧¬ g a c∧¬ g b c∧n≤2*(N a∪N b∪N c).ncard) →
    (16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a) →
    (∀ x∈R,d x+(N x∩R).ncard<R.ncard) →
    (∀ x y,¬ g x y→let U:=N x∪N y; 2*(n-U.ncard)^2<25*E (univ\U)) →
    ¬ G.Colorable 4 →
    (∃ a:R,∃ q:(G.induce R).Walk a a,q.IsCycle∧Odd q.length∧5≤q.length∧q.length≤E R) →
    J A→J B→Disjoint A B→d u+d v≤A.ncard+B.ncard →
    ¬ (G.induce T).Colorable 2 → L A B∧L B A →
    (∀ I K,J I→J K→Disjoint I K→I.ncard+K.ncard≤A.ncard+B.ncard ∧
      (m true I+m true K=m true A+m true B→E (U)≤E (I∪K))) →
    (∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆U→
      let W:=(A\D)∪(B\D)
      (∀ x∈W,∀ y∈W,g x y→f x=f y) →
      let c:=fun S P i=>m b {x∈P | f x=i∧∃ y∈S,g y x}
      m b S+m b Q ≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i)) →
    (∀ w : V → ℚ,(∀ x,0≤w x∧w x≤1)→
      ((n/2 : ℕ) : ℚ)≤∑ x,w x → (n : ℚ)^2<25*∑ x,∑ y,if g x y then w x*w y else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro swap finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hcard hbip hopt hex hcut
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot3 hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hcard hbip ⟨swap V G A B hA hB hAB ?_, ?_⟩ hopt hex hcut
  · intro I K hI hK hIK hw
    exact (hopt I K hI hK hIK).2 hw
  · rw [union_comm A B]
    refine swap V G B A hB hA hAB.symm ?_
    intro K I hK hI hKI hw
    rw [union_comm B A, union_comm K I]
    exact (hopt I K hI hK hKI.symm).2 ((Nat.add_comm _ _).trans (hw.trans (Nat.add_comm _ _)))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
