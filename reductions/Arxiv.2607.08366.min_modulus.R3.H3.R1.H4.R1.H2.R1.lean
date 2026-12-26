import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1

namespace OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H2_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»

def H1 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→(#A=10∨#A=12)→let d c:=A.filter fun x=>2*x-c∈A;let K n:=univ.filter fun c=>#(d c)=n;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let f b a:=(A.powerset×ˢA.powerset).filter fun r=>Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:_×_):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if (h b a).Nonempty∧(h a b).Nonempty then -2 else (#(h b a)+#(h a b):ℤ);let o s j:=A.offDiag.filter fun p=>m p.1 p.2=s∧q p.1 p.2=j∧(h p.1 p.2).Nonempty;let V j:=#(o (-1) j);let B j:=#(o 1 j);let T:=(K 5).sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);(∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))∧(∀ x∈A,#(univ.filter fun c=>3≤#(d c)∧x∈d c)≤3)∧(∀ c e,c≠e→4≤#(d c)→3≤#(d e)→Disjoint (d c) (d e))∧(∀ c e,c≠e→#(d c)=6→(#A,#(d e))∈[(10,6),(12,6),(10,5),(12,5),(10,4)]→False)→T≤B 2∧B 4≤V 4∧B 3≤V 3∧B 2-T≤V 2∧2*T≤3*(V 4-B 4)∧(∀ j,2≤j→j≤4→∑ p∈o (-1) j,∑ r∈(f p.1 p.2).filter (fun r=>2≤#r.1∧e p.1 p.2 r=0),(1:ℚ)/4^#r.1≤1/2^(j+2)*((V j:ℚ)-B j+if j=2 then T else 0))∧5*#(K 5)=V 4-B 4+2*B 3+T∧6*#(K 6)=V 5+2*B 4∧V 3-B 3+2*(B 2-T)≤4*#(K 4)∧3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤3*#A∧5*#(K 5)+6*#(K 6)≤#A∧#(K 6)≤1∧#A/5*#(K 6)+#(K 5)≤#A/5∧(12-#A)*#(K 6)≤B 4∧(#A=10→8*#(K 6)+4*#(K 4)≤8∧V 2+27*#(K 6)≤30)

def H2 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32)→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;((∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))∧(∀ x∈A,#(univ.filter fun c=>3≤#(d c)∧x∈d c)≤3)∧(∀ c e,c≠e→4≤#(d c)→3≤#(d e)→Disjoint (d c) (d e))∧(∀ c e,c≠e→#(d c)=6→(#A,#(d e))∈[(10,6),(11,6),(12,6),(13,6),(14,6),(10,5),(11,5),(12,5),(10,4)]→False))→let c6:=univ.filter fun c=>#(d c)=6;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let f b a:=(A.powerset.product A.powerset).filter fun r=>Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:Finset (ZMod M)×Finset (ZMod M)):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if (h b a).Nonempty∧(h a b).Nonempty then -2 else (#(h b a)+#(h a b):ℤ);let B4:=#(A.offDiag.filter fun p=>m p.1 p.2=1∧q p.1 p.2=4∧(h p.1 p.2).Nonempty);let L s a b:=#(univ.filter fun z=>a≤#(A.filter fun u=>∃ W∈(A.erase u).powersetCard (s-2),2*u+∑ x∈W,x=z)∧b≤#(A.filter fun u=>∃ W∈A.powersetCard (s-2),u∈W∧2*u+∑ x∈W,x=z));(#A=10→4*#c6≤L 5 4 0∧10*#c6≤L 5 3 1∧8*#c6≤L 6 4 0)∧(#A=12→36*#c6≤L 6 4 0+10*B4)

def H3 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→let S:=Finset (ZMod N);∀{F:Finset (S×S)},(∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→0<#(r.1∩s.2)∧0<#(s.1∩r.2))→let w (r:S×S):=(1:ℚ)/2^(#r.1+#r.2);let k:=#(F.filter fun r=>#r.1=2);((∀ r∈F,0<#r.1+#r.2)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,w r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→k≤3∧∑ r∈F,w r≤67/256∧∑ r∈F,w r+(3/512:ℚ)*k≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,w r≤9/32))→∀{M}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→#A=10→let d c:=A.filter (2*·-c∈A);let K n:=univ.filter fun c=>#(d c)=n;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let f b a:=(A.powerset×ˢA.powerset).filter fun r=>Disjoint r.1 r.2∧0<#r.1∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:_×_):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if (h b a).Nonempty∧(h a b).Nonempty then -2 else (#(h b a)+#(h a b):ℤ);let o s j:=A.offDiag.filter fun p=>m p.1 p.2=s∧q p.1 p.2=j∧(h p.1 p.2).Nonempty;let V j:=#(o (-1) j);let B j:=#(o 1 j);let T:=(K 5).sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);(∀ c,#(d c)≤6)→(let g:=#(K 6);T≤B 2∧B 4≤V 4∧B 3≤V 3∧B 2-T≤V 2∧2*T≤3*(V 4-B 4)∧(∀ j,2≤j→j≤4→∑ p∈o (-1) j,∑ r∈(f p.1 p.2).filter (fun r=>2≤#r.1∧e p.1 p.2 r=0),(1:ℚ)/4^#r.1≤1/2^(j+2)*((V j:ℚ)-B j+if j=2 then T else 0))∧5*#(K 5)=V 4-B 4+2*B 3+T∧6*g=V 5+2*B 4∧V 3-B 3+2*(B 2-T)≤4*#(K 4)∧3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤30∧2*g+#(K 5)≤2∧2*g≤B 4∧2*g+#(K 4)≤2∧V 2+27*g≤30∧(g=1→let p s z:=#(A.filter fun u=>∃ W∈(A.erase u).powersetCard s,2*u+∑ x∈W,x=z);4≤#(univ.filter (4≤p 3 ·))∧10≤#(univ.filter fun z=>3≤p 3 z∧∃ u∈A,∃ W∈A.powersetCard 3,u∈W∧2*u+∑ x∈W,x=z)∧8≤#(univ.filter (4≤p 4 ·))))→False

def H4 : Prop := (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→let S:=Finset (ZMod N);∀{F:Finset (S×S)},(∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→0<#(r.1∩s.2)∧0<#(s.1∩r.2))→let w (r:S×S):=(1:ℚ)/2^(#r.1+#r.2);let k:=#(F.filter fun r=>#r.1=2);((∀ r∈F,0<#r.1+#r.2)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,w r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→k≤3∧∑ r∈F,w r≤67/256∧∑ r∈F,w r+(3/512:ℚ)*k≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,w r≤9/32))→∀{M}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→#A=12→let d c:=A.filter (2*·-c∈A);let K n:=univ.filter fun c=>#(d c)=n;let h b a:=A.filter fun u=>u≠b∧u≠a∧∃ c∈A,c≠b∧c≠a∧c≠u∧2*b+u=2*c+a;let f b a:=(A.powerset×ˢA.powerset).filter fun r=>Disjoint r.1 r.2∧0<#r.1∧#r.1=#r.2∧2*b+∑ x∈r.1,x=2*a+∑ x∈r.2,x;let e b a (r:_×_):=(if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0);let m b a:=if p:((f b a).filter fun r=>#r.1=1).Nonempty then (e b a (Classical.choose p):ℤ) else -1;let q b a:=if (h b a).Nonempty∧(h a b).Nonempty then -2 else (#(h b a)+#(h a b):ℤ);let o s j:=A.offDiag.filter fun p=>m p.1 p.2=s∧q p.1 p.2=j∧(h p.1 p.2).Nonempty;let V j:=#(o (-1) j);let B j:=#(o 1 j);let T:=(K 5).sum fun c=>#((d c).filter fun b=>2*b-c∈d c∧4*b-3*c∈d c∧4*b-3*c≠b);(∀ c,#(d c)≤6)→(let g:=#(K 6);T≤B 2∧B 4≤V 4∧B 3≤V 3∧B 2-T≤V 2∧2*T≤3*(V 4-B 4)∧(∀ j,2≤j→j≤4→∑ p∈o (-1) j,∑ r∈(f p.1 p.2).filter (fun r=>2≤#r.1∧e p.1 p.2 r=0),(1:ℚ)/4^#r.1≤1/2^(j+2)*((V j:ℚ)-B j+if j=2 then T else 0))∧5*#(K 5)=V 4-B 4+2*B 3+T∧6*g=V 5+2*B 4∧V 3-B 3+2*(B 2-T)≤4*#(K 4)∧3*(V 3+B 3+V 4+B 4+V 5)+(V 2+B 2)≤36∧5*#(K 5)+6*g≤12∧g≤1∧2*g+#(K 5)≤2∧36*g≤#(univ.filter fun z=>4≤#(A.filter fun u=>∃ W∈(A.erase u).powersetCard 4,2*u+∑ x∈W,x=z))+10*B 4)→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1.H2 :=
by
  intro h1 h2 h3 h4 hss hcds M _ A hA hinj hM h1012 hno4
  have hsse6 : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      ∀ {F : Finset (Finset (ZMod N) × Finset (ZMod N))}, (∀ r ∈ F, r.1 ⊆ E ∧ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → (r.1 ∩ s.2).Nonempty ∧ (s.1 ∩ r.2).Nonempty) →
      ((∀ r ∈ F, r.1.Nonempty ∨ r.2.Nonempty) → ∑ r ∈ F, (1 : ℚ) / Nat.choose (#r.1 + #r.2) #r.1 ≤ 1) ∧
      ∀ d : ZMod N, (∀ r ∈ F, ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) →
      (∀ r ∈ F, #r.1 = #r.2 + 1 ∧ 1 ≤ #r.2) → #(F.filter fun r => #r.1 = 2 ∧ #r.2 = 1) ≤ 2 ∧ ∑ r ∈ F, (1 : ℚ) / 2 ^ (#r.1 + #r.2) ≤ 9 / 32 :=
    fun {_} hN {_ _} hEA hA' hinj' {_} hsub hcross =>
      let hs := @hss _ hN _ _ hEA hA' hinj' _ hsub hcross
      ⟨hs.1, fun d hdisp => (hs.2.2.2 d hdisp).2.2.2.2.2⟩
  have hss1012 : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      let S := Finset (ZMod N); ∀ {F : Finset (S × S)}, (∀ r ∈ F, r.1 ∪ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → 0 < #(r.1 ∩ s.2) ∧ 0 < #(s.1 ∩ r.2)) →
      let w (r : S × S) := (1 : ℚ) / 2 ^ (#r.1 + #r.2);
      let k := #(F.filter fun r => #r.1 = 2);
      ((∀ r ∈ F, 0 < #r.1 + #r.2) → ∑ r ∈ F, (1 : ℚ) / Nat.choose (#r.1 + #r.2) #r.1 ≤ 1) ∧
      ∀ d : ZMod N, (∀ r ∈ F, ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) →
      ((∀ r ∈ F, #r.1 = #r.2 ∧ 1 ≤ #r.1) → ∑ r ∈ F, w r < 1 / 3) ∧
      ((∀ r ∈ F, #r.1 = #r.2 ∧ 2 ≤ #r.1) → k ≤ 3 ∧ ∑ r ∈ F, w r ≤ 67 / 256 ∧ ∑ r ∈ F, w r + (3 / 512 : ℚ) * k ≤ 137 / 512) ∧
      ((∀ r ∈ F, #r.1 = #r.2 + 1 ∧ 1 ≤ #r.2) → #(F.filter fun r => #r.1 = 2 ∧ #r.2 = 1) ≤ 2 ∧ ∑ r ∈ F, w r ≤ 9 / 32) :=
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
  have hE := @h1 hsse6 M _ A hA hinj hM hno4 h1012 ⟨hcm.1, hcm.2.1, hcm.2.2.1, fun c e hne hc6 hmem => hcm.2.2.2 c e hne hc6 (by
    rcases h1012 with h10 | h12
    · rw [h10] at hmem ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢; tauto
    · rw [h12] at hmem ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢; tauto)⟩
  have hS := @h2 hsse6 M _ A hA hinj hM hno4 hcm
  rcases hE with ⟨hTB2, hB4V4, hB3V3, hB2V2, h2T, hE9, h5k, h6k, h4k, h11a, h11b, hK6, h12_12, h12_1012, h12_10⟩
  rcases h1012 with h10 | h12
  · have hS10 := hS.1 h10
    have h12_10' := h12_10 h10
    have h3' := @h3 hss1012 M _ A hA hinj hM hno4 h10 hd6
    simp only [Finset.card_pos] at h3'
    exact h3' ⟨hTB2, hB4V4, hB3V3, hB2V2, h2T, hE9, h5k, h6k, h4k,
      by simpa only [h10] using h11a, by simpa only [h10] using h12_12,
      by simpa only [h10] using h12_1012,
      by have h8 := h12_10'.1; dsimp only at h8 ⊢; linarith,
      h12_10'.2,
      fun hK1 => by
        rcases hS10 with ⟨hS1, hS2, hS3⟩
        have hK1' : #(univ.filter fun c => #((fun c => A.filter fun x => 2 * x - c ∈ A) c) = 6) = 1 := hK1
        rw [hK1', mul_one] at hS1 hS2 hS3
        refine ⟨hS1.trans (Finset.card_le_card fun z hz => by
            have ⟨_, h1', _⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by simpa using h1'⟩),
          hS2.trans (Finset.card_le_card fun z hz => by
            have ⟨_, h1', h2'⟩ := Finset.mem_filter.mp hz
            obtain ⟨u, hu⟩ := Finset.card_pos.mp h2'
            simp only [Finset.mem_filter] at hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by simpa using h1', u, hu.1, by simpa using hu.2⟩),
          hS3.trans (Finset.card_le_card fun z hz => by
            have ⟨_, h1', _⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by simpa using h1'⟩)⟩⟩
  · have hS12 := hS.2 h12
    have h4' := @h4 hss1012 M _ A hA hinj hM hno4 h12 hd6
    simp only [Finset.card_pos] at h4'
    exact h4' ⟨hTB2, hB4V4, hB3V3, hB2V2, h2T, hE9, h5k, h6k, h4k,
      by simpa only [h12] using h11a, by simpa only [h12] using h11b, hK6,
      by simpa only [h12] using h12_12,
      hS12.trans (Nat.add_le_add (Finset.card_le_card fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.reduceSub, Nat.zero_le, and_true] at hz ⊢
        exact hz) (by apply Nat.le_of_eq; congr 1))⟩

end OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H2_R1
