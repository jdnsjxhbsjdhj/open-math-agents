import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1

namespace OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»

def H1 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;let K n:=univ.filter fun c=>#(d c)=n;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let f b a:=(A.powerset×ˢA.powerset).filter fun r=>Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:_×_):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if (h b a).Nonempty∧(h a b).Nonempty then -2 else (#(h b a)+#(h a b):ℤ);let o s j:=A.offDiag.filter fun p=>m p.1 p.2=s∧q p.1 p.2=j∧(h p.1 p.2).Nonempty;let V j:=#(o (-1) j);let B j:=#(o 1 j);let T:=(K 5).sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);(∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))∧(∀ x∈A,#(univ.filter fun c=>3≤#(d c)∧x∈d c)≤3)∧(∀ c e,c≠e→4≤#(d c)→3≤#(d e)→Disjoint (d c) (d e))∧(∀ c e,c≠e→#(d c)=6→(#A,#(d e))∈[(10,6),(11,6),(12,6),(13,6),(14,6),(10,5),(11,5),(12,5),(10,4)]→False)→T≤B 2∧B 4≤V 4∧B 3≤V 3∧B 2-T≤V 2∧2*T≤3*(V 4-B 4)∧(∀ j,2≤j→j≤4→∑ p∈o (-1) j,∑ r∈(f p.1 p.2).filter (fun r=>2≤#r.1∧e p.1 p.2 r=0),(1:ℚ)/4^#r.1≤1/2^(j+2)*((V j:ℚ)-B j+if j=2 then T else 0))∧5*#(K 5)=V 4-B 4+2*B 3+T∧6*#(K 6)=V 5+2*B 4∧V 3-B 3+2*(B 2-T)≤4*#(K 4)∧3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤3*#A∧5*#(K 5)+6*#(K 6)≤#A∧(#A≤7→3*(V 4-B 4)+B 3=2*T)∧(#A≤9→#(K 6)=0)∧(#A≤14→#(K 6)≤1)∧(#A≤12→#A/5*#(K 6)+#(K 5)≤#A/5)∧(10≤#A→#A≤12→(12-#A)*#(K 6)≤B 4)

def H2 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→#A=7→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;((∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))∧(∀ x∈A,#(univ.filter fun c=>3≤#(d c)∧x∈d c)≤3)∧(∀ c e,c≠e→4≤#(d c)→3≤#(d e)→Disjoint (d c) (d e))∧(∀ c e,c≠e→#(d c)=6→(#A,#(d e))∈[(10,6),(11,6),(12,6),(13,6),(14,6),(10,5),(11,5),(12,5),(10,4)]→False))→let c5:=univ.filter fun c=>#(d c)=5;let T:=c5.sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);T=0∨(T=3∧3≤#((univ.filter fun z=>∃ mw:ZMod M→ℕ,(∀ w,w∉A→mw w=0)∧(∑ w∈A,mw w)=4∧(∃ b∈A,2≤ mw b)∧(∑ w∈A,(mw w:ZMod M)*w)=z).filter fun z=>let px:=#(A.filter fun u=>∃ W∈(A.erase u).powersetCard 2,2*u+∑ w∈W,w=z);let py:=#(A.filter fun u=>∃ W∈A.powersetCard 2,u∈W∧2*u+∑ w∈W,w=z);3≤px∧px≤4∧px+py≤7)∧1≤#((univ.filter fun z=>∃ mw:ZMod M→ℕ,(∀ w,w∉A→mw w=0)∧(∑ w∈A,mw w)=4∧(∃ b∈A,2≤ mw b)∧(∑ w∈A,(mw w:ZMod M)*w)=z).filter fun z=>let px:=#(A.filter fun u=>∃ W∈(A.erase u).powersetCard 2,2*u+∑ w∈W,w=z);let py:=#(A.filter fun u=>∃ W∈A.powersetCard 2,u∈W∧2*u+∑ w∈W,w=z);3≤py∧0<px+py∧px+py≤7∧(px<2∨px≤4)))

def H3 : Prop := (∀{N},0<N→∀{A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→let S:=Finset (ZMod N);∀{F:Finset (S×S)},(∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→0<#(r.1∩s.2)∧0<#(s.1∩r.2))→let t (r:S×S):=#r.1+#r.2;let w r:=(1:ℚ)/2^t r;let k:=#(F.filter fun r=>#r.1=2);let Q:=∑ r∈F,w r;((∀ r∈F,0<t r)→∑ r∈F,(1:ℚ)/(t r).choose #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→Q<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→k≤3∧Q≤67/256∧Q+(3/512:ℚ)*k≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧Q≤9/32))→∀{M}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<128→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→#A=7→let d c:=A.filter (2*·-c∈A);let K n:=univ.filter fun c=>#(d c)=n;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let N b a:=(h b a).Nonempty;let P:=A.powerset;let f b a:=(P×ˢP).filter fun r=>Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:_×_):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if N b a∧N a b then -2 else (#(h b a)+#(h a b):ℤ);let o s j:=A.offDiag.filter fun p=>m p.1 p.2=s∧q p.1 p.2=j∧N p.1 p.2;let V j:=#(o (-1) j);let B j:=#(o 1 j);let k:=#(K 5);(∀ c,#(d c)≤6)→(let T:=(K 5).sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);T=3*k∧V 4=2*k∧B 3=0∧V 5=0∧B 4=0∧#(K 6)=0∧k≤1∧T≤B 2∧B 2-T≤V 2∧(∀ j,2≤j→j≤4→∑ p∈o (-1) j,∑ r∈(f p.1 p.2).filter (fun r=>2≤#r.1∧e p.1 p.2 r=0),(1:ℚ)/4^#r.1≤1/2^(j+2)*((V j:ℚ)-B j+if j=2 then T else 0))∧V 3+2*(B 2-T)≤4*#(K 4)∧3*V 3+6*k+V 2+B 2≤21)→(let Z:=univ.filter fun z=>∃ m:ZMod M→ℕ,(∀ w∉A,m w=0)∧∑ w∈A,m w=4∧(∃ b∈A,2≤ m b)∧∑ w∈A,(m w:ZMod M)*w=z;let x z:=#(A.filter fun u=>∃ W∈(A.erase u).powersetCard 2,2*u+∑ w∈W,w=z);let y z:=#(A.filter fun u=>∃ W∈A.powersetCard 2,u∈W∧2*u+∑ w∈W,w=z);k=0∨(3≤#(Z.filter fun z=>3≤x z∧x z≤4∧x z+y z≤7)∧1≤#(Z.filter fun z=>3≤y z∧x z+y z≤7)))→False

def H4 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let w (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/2^(#r.1+#r.2);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,w r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)≤3∧∑ r∈F,w r≤67/256∧∑ r∈F,w r+(3/512:ℚ)*#(F.filter fun r=>#r.1=2)≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,w r≤9/32))→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→6≤#A∧#A≤99∧#A≠7∧#A≠10∧#A≠12→let d c:=A.filter fun x=>2*x-c∈A;let K n:=univ.filter fun c=>#(d c)=n;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let f b a:=(A.powerset×ˢA.powerset).filter fun r=>Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:_×_):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if (h b a).Nonempty∧(h a b).Nonempty then -2 else (#(h b a)+#(h a b):ℤ);let o s j:=A.offDiag.filter fun p=>m p.1 p.2=s∧q p.1 p.2=j∧(h p.1 p.2).Nonempty;let V j:=#(o (-1) j);let B j:=#(o 1 j);let T:=(K 5).sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);(∀ c,#(d c)≤6)→(T≤B 2∧B 4≤V 4∧B 3≤V 3∧B 2-T≤V 2∧2*T≤3*(V 4-B 4)∧(∀ j,2≤j→j≤4→∑ p∈o (-1) j,∑ r∈(f p.1 p.2).filter (fun r=>2≤#r.1∧e p.1 p.2 r=0),(1:ℚ)/4^#r.1≤1/2^(j+2)*((V j:ℚ)-B j+if j=2 then T else 0))∧5*#(K 5)=V 4-B 4+2*B 3+T∧6*#(K 6)=V 5+2*B 4∧V 3-B 3+2*(B 2-T)≤4*#(K 4)∧3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤3*#A∧5*#(K 5)+6*#(K 6)≤#A∧(#A≤7→3*(V 4-B 4)+B 3=2*T)∧(#A≤9→#(K 6)=0)∧(#A≤14→#(K 6)≤1)∧(#A≤12→#A/5*#(K 6)+#(K 5)≤#A/5)∧(10≤#A→#A≤12→(12-#A)*#(K 6)≤B 4))→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1.H1 :=
by
  intro h1 h2 h3 h4 hss hcds M _ A hA hinj hM h6 h99 h10 h12 hno4
  have hsse6 : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      ∀ {F : Finset (Finset (ZMod N) × Finset (ZMod N))}, (∀ r ∈ F, r.1 ⊆ E ∧ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → (r.1 ∩ s.2).Nonempty ∧ (s.1 ∩ r.2).Nonempty) →
      ((∀ r ∈ F, r.1.Nonempty ∨ r.2.Nonempty) → ∑ r ∈ F, (1 : ℚ) / Nat.choose (#r.1 + #r.2) #r.1 ≤ 1) ∧
      ∀ d : ZMod N, (∀ r ∈ F, ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) →
      (∀ r ∈ F, #r.1 = #r.2 + 1 ∧ 1 ≤ #r.2) → #(F.filter fun r => #r.1 = 2 ∧ #r.2 = 1) ≤ 2 ∧ ∑ r ∈ F, (1 : ℚ) / 2 ^ (#r.1 + #r.2) ≤ 9 / 32 :=
    fun {_} hN {_ _} hEA hA' hinj' {_} hsub hcross =>
      let hs := @hss _ hN _ _ hEA hA' hinj' _ hsub hcross
      ⟨hs.1, fun d hdisp => (hs.2.2.2 d hdisp).2.2.2.2.2⟩
  have hssmed : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      ∀ {F : Finset (Finset (ZMod N) × Finset (ZMod N))}, (∀ r ∈ F, r.1 ⊆ E ∧ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → (r.1 ∩ s.2).Nonempty ∧ (s.1 ∩ r.2).Nonempty) →
      let w (r : Finset (ZMod N) × Finset (ZMod N)) := (1 : ℚ) / 2 ^ (#r.1 + #r.2);
      ((∀ r ∈ F, r.1.Nonempty ∨ r.2.Nonempty) → ∑ r ∈ F, (1 : ℚ) / Nat.choose (#r.1 + #r.2) #r.1 ≤ 1) ∧
      ∀ d : ZMod N, (∀ r ∈ F, ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) →
      ((∀ r ∈ F, #r.1 = #r.2 ∧ 1 ≤ #r.1) → ∑ r ∈ F, w r < 1 / 3) ∧
      ((∀ r ∈ F, #r.1 = #r.2 ∧ 2 ≤ #r.1) → #(F.filter fun r => #r.1 = 2) ≤ 3 ∧ ∑ r ∈ F, w r ≤ 67 / 256 ∧ ∑ r ∈ F, w r + (3 / 512 : ℚ) * #(F.filter fun r => #r.1 = 2) ≤ 137 / 512) ∧
      ((∀ r ∈ F, #r.1 = #r.2 + 1 ∧ 1 ≤ #r.2) → #(F.filter fun r => #r.1 = 2 ∧ #r.2 = 1) ≤ 2 ∧ ∑ r ∈ F, w r ≤ 9 / 32) :=
    fun {_} hN {_ _} hEA hA' hinj' {_} hsub hcross =>
      let hs := @hss _ hN _ _ hEA hA' hinj' _ hsub hcross
      ⟨hs.1, fun d hdisp =>
        let hd := hs.2.2.2 d hdisp
        ⟨hd.1, fun hbal => let h5 := hd.2.1 hbal; ⟨h5.1, h5.2.1, by linarith [h5.2.2]⟩, hd.2.2.2.2.2⟩⟩
  have hssn7 : ∀{N},0<N→∀{A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→let S:=Finset (ZMod N);∀{F:Finset (S×S)},(∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→0<#(r.1∩s.2)∧0<#(s.1∩r.2))→let t (r:S×S):=#r.1+#r.2;let w r:=(1:ℚ)/2^t r;let k:=#(F.filter fun r=>#r.1=2);let Q:=∑ r∈F,w r;((∀ r∈F,0<t r)→∑ r∈F,(1:ℚ)/(t r).choose #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→Q<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→k≤3∧Q≤67/256∧Q+(3/512:ℚ)*k≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧Q≤9/32) :=
    fun {_} hN {_ _} hEA hA' hinj' {_} hsub hcross =>
      let hs := @hss _ hN _ _ hEA hA' hinj' _ (fun r hr => ⟨Finset.subset_union_left.trans (hsub r hr).1, Finset.subset_union_right.trans (hsub r hr).1, (hsub r hr).2⟩) (fun r hr s hs' hne => ⟨Finset.card_pos.mp (hcross r hr s hs' hne).1, Finset.card_pos.mp (hcross r hr s hs' hne).2⟩)
      ⟨fun hne => hs.1 (fun r hr => by
          by_cases h1 : r.1.Nonempty
          · exact Or.inl h1
          · refine Or.inr (Finset.card_pos.mp ?_)
            have h := hne r hr
            have h0 : #r.1 = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h1)
            change 0 < #r.1 + #r.2 at h
            omega),
       fun d hdisp =>
        let hd := hs.2.2.2 d hdisp
        ⟨hd.1, fun hbal => let h5 := hd.2.1 hbal; ⟨h5.1, h5.2.1, by linarith [h5.2.2]⟩, hd.2.2.2.2.2⟩⟩
  have hcm := @hcds M _ A hA hinj hM hno4
  have hd6 : ∀ c : ZMod M, #(A.filter fun x => 2 * x - c ∈ A) ≤ 6 := fun c => (hcm.1 c).1
  have hE := @h1 hsse6 M _ A hA hinj hM hno4 hcm
  rcases hE with ⟨hTB2, hB4V4, hB3V3, hB2V2, h2T, hE9, h5k, h6k, h4k, h11a, h11b, h12_7, h12_9, h12_14, h12_12, h12_1012⟩
  by_cases h7 : #A = 7
  · have hC7 := @h2 hsse6 M _ A hA hinj h7 hM hno4 hcm
    have hK6 := h12_9 (by omega)
    have hE7 := h12_7 (by omega)
    have hM128 : M < 128 := by rw [h7] at hM; norm_num at hM; exact hM
    have h3' := @h3 hssn7 M _ A hA hinj hM128 hno4 h7 hd6
    have hK6z : #(univ.filter fun c => #(A.filter fun x => 2 * x - c ∈ A) = 6) = 0 := hK6
    rw [hK6z] at h6k
    rw [h7, hK6] at h11b
    rw [h7] at h11a
    simp only [mul_zero, add_zero] at h5k h6k hE7 h2T h11b h11a
    have hV5z := (Nat.add_eq_zero_iff.mp h6k.symm).1
    have hB4z := (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h6k.symm).2).resolve_left (by decide)
    simp only [hV5z, hB4z, Nat.sub_zero, mul_zero, add_zero, zero_add] at h11a hE7 h5k
    rcases hC7 with h0 | ⟨h3, hC30, hC03⟩
    · simp only [h0, mul_zero, add_zero] at hE7 h5k h4k hTB2 hB2V2 hE9
      have hB3z := (Nat.add_eq_zero_iff.mp hE7).2
      have hV4z := (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hE7).1).resolve_left (by decide)
      simp only [hB3z, hV4z, mul_zero, add_zero, zero_add, Nat.sub_zero] at h11a h5k h4k
      have hK5z : #(univ.filter fun c => #(A.filter fun x => 2 * x - c ∈ A) = 5) = 0 := by omega
      have hK5z' : #(univ.filter fun c => #(A.filter (2 * · - c ∈ A)) = 5) = 0 := hK5z
      exact h3'
        ⟨by simp only [h0, hK5z', mul_zero], by simp only [hV4z, hK5z', mul_zero],
         hB3z, hV5z, hB4z, hK6, by omega,
         by simp only [h0]; exact hTB2,
         by simp only [h0, Nat.sub_zero]; exact hB2V2,
         by simpa only [h7, h0] using hE9,
         by simp only [h0, Nat.sub_zero]; exact h4k,
         by simp only [hK5z', mul_zero, add_zero]; rw [show 3 * 7 = 21 by decide, ← add_assoc] at h11a; exact h11a⟩
        (Or.inl hK5z')
    · simp only [h3] at hE7 h2T h5k h4k hTB2 hB2V2 hE9
      simp only [hB4z, Nat.sub_zero] at h2T
      have hB3z := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left ((hE7.le.trans h2T).trans_eq (add_zero _).symm))
      have hV4t := Nat.mul_left_cancel (by decide : 0 < 3) (by simpa only [hB3z, add_zero] using hE7.trans (by decide : 2 * 3 = 3 * 2))
      simp only [hB3z, hV4t, mul_zero, add_zero, Nat.sub_zero] at h11a h5k h4k
      have hK5o : #(univ.filter fun c => #(A.filter fun x => 2 * x - c ∈ A) = 5) = 1 := by omega
      have hK5o' : #(univ.filter fun c => #(A.filter (2 * · - c ∈ A)) = 5) = 1 := hK5o
      exact h3'
        ⟨by simp only [h3, hK5o', mul_one], by simp only [hV4t, hK5o', mul_one],
         hB3z, hV5z, hB4z, hK6, by omega,
         by simp only [h3]; exact hTB2,
         by simp only [h3]; exact hB2V2,
         by simpa only [h7, h3, hK5o', mul_one] using hE9,
         by simp only [h3, hK5o', mul_one]; exact h4k,
         by simp only [hK5o', mul_one]; rw [show 3 * 7 = 21 by decide, mul_add, show 3 * 2 = 6 by decide, ← add_assoc] at h11a; exact h11a⟩
        (Or.inr ⟨hC30.trans (Finset.card_le_card fun z hz => by
            have ⟨hm, h1', h2', h3'⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hm, h1', h2', h3'⟩),
          hC03.trans (Finset.card_le_card fun z hz => by
            have ⟨hm, h1', _, h3', _⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hm, h1', h3'⟩)⟩)
  · exact @h4 hssmed M _ A hA hinj hM hno4 ⟨h6, h99, h7, h10, h12⟩ hd6 ⟨hTB2, hB4V4, hB3V3, hB2V2, h2T, hE9, h5k, h6k, h4k, h11a, h11b, h12_7, h12_9, h12_14, h12_12, h12_1012⟩

end OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1
