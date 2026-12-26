import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1

namespace OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H1_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»

def H1 : Prop := (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,rc r≤1)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,rc r+∑ r∈F\M,rc r≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,rm r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→∑ r∈F,rm r≤67/256))→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2)

def H2 : Prop := (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→((∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)→(∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→∑ x∈r.1,x-∑ x∈r.2,x=a∨∑ x∈r.1,x-∑ x∈r.2,x=b)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤5/16)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤9/32))→(∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;∀ c,#(d c)≤6∧(#(d c)=6→#((d c).filter fun x=>2*x-c∈d c)≤2))→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→let d c:=A.filter fun x=>2*x-c∈A;(∀ x∈A,#(univ.filter fun c=>3≤#(d c)∧x∈d c)≤3)∧(∀ c e,c≠e→4≤#(d c)→3≤#(d e)→Disjoint (d c) (d e))∧(∀ c e,c≠e→#(d c)=6→(#A,#(d e))∈[(10,6),(11,6),(12,6),(13,6),(14,6),(10,5),(11,5),(12,5),(10,4)]→False)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1.H1 :=
by
  intro h1 h2 hss M _ A hA hinj hM hno4
  have hctr : ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)}, IsValidMod A → Set.InjOn (fun x : ZMod M => 2 * x) A → M < 2 ^ #A →
      (∀ c x, x ∈ A → 2 * x - c ∈ A → 4 * x - 3 * c ∈ A → 8 * x - 7 * c ∈ A → 4 * x - 3 * c = x ∨ 8 * x - 7 * c = x) →
      let d c := A.filter fun x => 2 * x - c ∈ A;
      ∀ c, #(d c) ≤ 6 ∧ (#(d c) = 6 → #((d c).filter fun x => 2 * x - c ∈ d c) ≤ 2) :=
    fun {_} _ {_} hA' hinj' hM' hno4' => @h1 (fun {_} hN {_ _} hEA hA'' hinj'' {_} hsub hcross =>
      let hs := @hss _ hN _ _ hEA hA'' hinj'' _ hsub hcross
      ⟨hs.1, hs.2.2.1, fun d hdisp => let hd := hs.2.2.2 d hdisp; ⟨hd.1, fun hbal => (hd.2.1 hbal).2.1⟩⟩) _ _ _ hA' hinj' hM' hno4'
  have hds := @h2 (fun {_} hN {_ _} hEA hA' hinj' {_} hsub hcross =>
    let hs := @hss _ hN _ _ hEA hA' hinj' _ hsub hcross
    ⟨hs.2.1, fun d hdisp => let hd := hs.2.2.2 d hdisp; ⟨hd.1, fun hbal => (hd.2.1 hbal).2.1, hd.2.2.2.2.2⟩⟩) (fun {_} _ {_} hA' hinj' hM' hno4' => @hctr _ _ _ hA' hinj' hM' hno4') M _ A hA hinj hM hno4
  exact ⟨@hctr M _ A hA hinj hM hno4, hds.1, hds.2.1, hds.2.2⟩

end OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H1_R1
