import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3

namespace OMA.R_Arxiv_2607_08366_min_modulus_R3_H2_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»

def H1 : Prop := ∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤2555/9792)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1+∑ r∈F\M,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)

def H2 : Prop := (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤2555/9792)→∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤1/4

def H3 : Prop := (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,rm r≤2555/9792)∧(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→∑ r∈F,rm r≤1/4)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,rc r+∑ r∈F\M,rc r≤1))→∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,rc r≤1)∧((∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)→(∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→∑ x∈r.1,x-∑ x∈r.2,x=a∨∑ x∈r.1,x-∑ x∈r.2,x=b)→∑ r∈F,rm r≤5/16)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,rm r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)=1→∑ r∈F,rm r≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,rm r≤9/32)

def H4 : Prop := (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤2555/9792)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤1/4)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)=1→∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256))→∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)≤3∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)≤67/256∧∑ r∈F,(1:ℚ)/2^(#r.1+#r.2)+(3/512:ℚ)*#(F.filter fun r=>#r.1=2)≤67/256+3/512

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R3.H2 :=
by
  intro h1 h2 h3 h4
  have h1_bal : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      ∀ {F : Finset (Finset (ZMod N) × Finset (ZMod N))}, (∀ r ∈ F, r.1 ⊆ E ∧ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → (r.1 ∩ s.2).Nonempty ∧ (s.1 ∩ r.2).Nonempty) →
      ∀ d : ZMod N, (∀ r ∈ F, ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) → (∀ r ∈ F, #r.1 = #r.2 ∧ 3 ≤ #r.1) →
      ∑ r ∈ F, (1 : ℚ) / 2 ^ (#r.1 + #r.2) ≤ 2555 / 9792 :=
    fun {_} hN {_ _} hEA hA hinj {_} hsub hcross d hdisp hbal => (h1 hN hEA hA hinj hsub hcross).1 d hdisp hbal
  have hm2ge2 : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      ∀ {F : Finset (Finset (ZMod N) × Finset (ZMod N))}, (∀ r ∈ F, r.1 ⊆ E ∧ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → (r.1 ∩ s.2).Nonempty ∧ (s.1 ∩ r.2).Nonempty) →
      ∀ d : ZMod N, (∀ r ∈ F, ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) → (∀ r ∈ F, #r.1 = #r.2 ∧ 2 ≤ #r.1) →
      2 ≤ #(F.filter fun r => #r.1 = 2) → ∑ r ∈ F, (1 : ℚ) / 2 ^ (#r.1 + #r.2) ≤ 1 / 4 :=
    fun {N} hN {A E} hEA hA hinj {F} hsub hcross d hdisp hbal hm2 => @h2 (fun {_} hN' {_ _} hEA' hA' hinj' {_} hsub' hcross' d' hdisp' hbal' => h1_bal hN' hEA' hA' hinj' hsub' hcross' d' hdisp' hbal') N hN A E hEA hA hinj F hsub hcross d hdisp hbal hm2
  have h1_mix : ∀ {N : ℕ} (hN : 0 < N) {A E : Finset (ZMod N)}, E ⊆ A → IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) A →
      ∀ {F : Finset (Finset (ZMod N) × Finset (ZMod N))}, (∀ r ∈ F, r.1 ⊆ E ∧ r.2 ⊆ E ∧ Disjoint r.1 r.2) →
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s → (r.1 ∩ s.2).Nonempty ∧ (s.1 ∩ r.2).Nonempty) →
      ∀ M ⊆ F, (∀ r ∈ F, 2 ≤ #r.1 ∧ 3 ≤ #r.2) → ∀ d : ZMod N, (∀ r ∈ M, #r.1 = 2 ∧ #r.2 = 3 ∧ ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = d) →
      ((∀ r ∈ F, r ∉ M → ¬(#r.1 = 2 ∧ #r.2 = 3)) ∨ ∃ e : ZMod N, ∀ r ∈ F, r ∉ M → #r.1 = 2 → #r.2 = 3 → ∑ x ∈ r.1, x - ∑ x ∈ r.2, x = e) →
      (1 + (if ∀ r ∈ F, r ∉ M → ¬(#r.1 = 2 ∧ #r.2 = 3) then (1 / 9 : ℚ) else 2 / 27)) * ∑ r ∈ M, (1 : ℚ) / Nat.choose (#r.1 + #r.2) #r.1 + ∑ r ∈ F \ M, (1 : ℚ) / Nat.choose (#r.1 + #r.2) #r.1 ≤ 1 :=
    fun {_} hN {_ _} hEA hA hinj {_} hsub hcross M hMF hsz d hM hoth => (h1 hN hEA hA hinj hsub hcross).2 M hMF hsz d hM hoth
  have h3' := fun {N} hN {A E} hEA hA hinj {F} hsub hcross => @h3 (fun {_} hN' {_ _} hEA' hA' hinj' {_} hsub' hcross' => ⟨fun d hdisp hbal => h1_bal hN' hEA' hA' hinj' hsub' hcross' d hdisp hbal, fun d hdisp hbal hm2 => hm2ge2 hN' hEA' hA' hinj' hsub' hcross' d hdisp hbal hm2, fun M hMF hsz d hM hoth => h1_mix hN' hEA' hA' hinj' hsub' hcross' M hMF hsz d hM hoth⟩) N hN A E hEA hA hinj F hsub hcross
  have h4' := fun {N} hN {A E} hEA hA hinj {F} hsub hcross d hdisp hbal => @h4 (fun {_} hN' {_ _} hEA' hA' hinj' {_} hsub' hcross' d' hdisp' => ⟨fun hbal' => h1_bal hN' hEA' hA' hinj' hsub' hcross' d' hdisp' hbal', fun hbal' hm2 => hm2ge2 hN' hEA' hA' hinj' hsub' hcross' d' hdisp' hbal' hm2, fun hbal' hm2 => ((h3' hN' hEA' hA' hinj' hsub' hcross').2.2 d' hdisp').2.1 hbal' hm2⟩) N hN A E hEA hA hinj F hsub hcross d hdisp hbal
  intro N hN A E hEA hA hinj F hsub hcross
  dsimp only
  have h3i := h3' hN hEA hA hinj hsub hcross
  refine ⟨h3i.1, h3i.2.1, fun M hMF hsz d hM hoth => h1_mix hN hEA hA hinj hsub hcross M hMF hsz d hM hoth, fun d hdisp => ?_⟩
  have h3d := h3i.2.2 d hdisp
  exact ⟨h3d.1, fun hbal => h4' hN hEA hA hinj hsub hcross d hdisp hbal, fun hbal => h1_bal hN hEA hA hinj hsub hcross d hdisp hbal, fun hbal hm2 => hm2ge2 hN hEA hA hinj hsub hcross d hdisp hbal hm2, h3d.2.1, h3d.2.2⟩

end OMA.R_Arxiv_2607_08366_min_modulus_R3_H2_R1
