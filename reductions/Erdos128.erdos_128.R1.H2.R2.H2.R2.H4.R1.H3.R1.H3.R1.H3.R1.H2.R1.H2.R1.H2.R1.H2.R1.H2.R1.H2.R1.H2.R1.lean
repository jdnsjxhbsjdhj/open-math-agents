import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
If the inserted vertex is adjacent to the removed vertex, triangle-freeness
bounds the opposite-side degree. Degree balance bounds the reserve degree.
-/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Set V),
    let N := G.neighborSet
    let T := (A ∪ B)ᶜ
    let c := fun x S => (N x ∩ S).ncard
    G.CliqueFree 3 → G.IsIndepSet A → Disjoint A B →
    ∀ x ∈ T, ∀ y ∈ A, N x ∩ A ⊆ {y} → (N x).ncard = (N y).ncard →
      c y B ≤ c x B → G.Adj x y → 2 * c y B ≤ B.ncard ∧ 1 + c x T ≤ c y T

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
    let m:=fun (b:Bool) (P:Set V)=> ∑ x∈P.toFinite.toFinset,if b then (1+∑ y,d y)+d x else 1
    let q:=∑ x,d x^2
    let c:=fun x S=>(N x∩S).ncard
    let L:=fun P Q=>∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→
      c y Q≤c x Q∧(g x y→2*c y Q≤Q.ncard∧1+c x T≤c y T)
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2 →
    n*e≤2*q→11240*q+931*n^3<14163*n*e →
    (∀ I,J I→5*I.ncard<2*n)→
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
    J A→J B→Disjoint A B→
    ¬ (G.induce T).Colorable 2 → L A B∧L B A →
    (∀ I K,J I→J K→Disjoint I K→I.ncard+K.ncard≤A.ncard+B.ncard ∧
      (m true I+m true K=m true A+m true B→E U≤E (I∪K))) →
    (∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆U→
      let W:=(A\D)∪(B\D)
      (∀ x∈W,∀ y∈W,g x y→f x=f y) →
      let c:=fun S P i=>m b {x∈P | f x=i∧∃ y∈S,g y x}
      m b S+m b Q ≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i)) →
    (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→
      ((n/2:ℕ):ℚ)≤∑ x,w x → (n:ℚ)^2<25*∑ x,∑ y,if g x y then w x*w y else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bounds finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha _ hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB _ hbip hswap hopt hex hcut
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd
    hA hB hAB hbip ⟨?_, ?_⟩ hopt hex hcut
  · intro x hx y hy hxy hd
    have hcross := hswap.1 x hx y hy hxy hd
    exact ⟨hcross, bounds V G A B hTF hA hAB x hx y hy hxy hd hcross⟩
  · intro x hx y hy hxy hd
    have hcross := hswap.2 x hx y hy hxy hd
    have hx' : x ∈ (B ∪ A)ᶜ := by simpa only [union_comm B A] using hx
    have h := bounds V G B A hTF hB hAB.symm x hx' y hy hxy hd hcross
    exact ⟨hcross, by simpa only [union_comm B A] using h⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
