import FormalConjectures.Arxiv.«2607.08366».MinModulus

namespace OMA.R_Arxiv_2607_08366_min_modulus_R3
open Finset
open scoped Classical
open Arxiv.«2607.08366»

def H1 : Prop := ∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→(0:ZMod M)∉A→M<2^#A→∀{g:ZMod M},g∈A→2*g∈A→4*g∈A→8*g∈A→(g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)→(M=2^#A-1∧addOrderOf g=M∧∀ x∈A,∃ k:ℕ,x=(2^k:ZMod M)*g)∨(M=2^#A-2∧#A%2=0∧addOrderOf g=2^(#A-1)-1∧(2^(#A-1):ZMod M)*g=g∧∃ e∈A,2*e=0∧∀ x∈A,x≠e→∃ k:ℕ,x=(2^k:ZMod M)*g)

def H2 : Prop := ∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,rc r≤1)∧((∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)→(∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→∑ x∈r.1,x-∑ x∈r.2,x=a∨∑ x∈r.1,x-∑ x∈r.2,x=b)→∑ r∈F,rm r≤5/16)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,rc r+∑ r∈F\M,rc r≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,rm r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)≤3∧∑ r∈F,rm r≤67/256∧∑ r∈F,rm r+(3/512:ℚ)*#(F.filter fun r=>#r.1=2)≤67/256+3/512)∧((∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,rm r≤2555/9792)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→∑ r∈F,rm r≤1/4)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)=1→∑ r∈F,rm r≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,rm r≤9/32)

def H3 : Prop := (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,rc r≤1)∧((∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)→(∃ a b:ZMod N,∀ r∈F,#r.1=2→#r.2=1→∑ x∈r.1,x-∑ x∈r.2,x=a∨∑ x∈r.1,x-∑ x∈r.2,x=b)→∑ r∈F,rm r≤5/16)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,rc r+∑ r∈F\M,rc r≤1)∧∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,rm r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)≤3∧∑ r∈F,rm r≤67/256∧∑ r∈F,rm r+(3/512:ℚ)*#(F.filter fun r=>#r.1=2)≤67/256+3/512)∧((∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,rm r≤2555/9792)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→∑ r∈F,rm r≤1/4)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)=1→∑ r∈F,rm r≤67/256)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,rm r≤9/32))→∀{M:ℕ}[NeZero M]{A:Finset (ZMod M)},IsValidMod A→Set.InjOn (fun x:ZMod M=>2*x) A→M<2^#A→6≤#A→(∀ c x,x∈A→2*x-c∈A→4*x-3*c∈A→8*x-7*c∈A→4*x-3*c=x∨8*x-7*c=x)→False

def H4 : Prop := (∀{m:ℕ}[NeZero m]{A:Finset (ZMod m)},IsValidMod A→Set.InjOn (fun x:ZMod m=>2*x) A→1≤#A→#A≤5→m<2^#A→(#A=1∧m=1)∨(#A=2∧m=3∧∃ u:(ZMod m)ˣ,∃ v,A=(({0,1}:Finset (ZMod m)).image fun x=>(u:ZMod m)*x+v))∨(#A=3∧m=7∧∃ u:(ZMod m)ˣ,∃ v,A=(((Finset.range 3).image fun k=>((2^k:ℕ):ZMod m)).image fun x=>(u:ZMod m)*x+v))∨(#A=4∧((m=14∧∃ u:(ZMod m)ˣ,∃ v,A=(([0,1,4,6]:List ℕ).map fun k:ℕ=>(k:ZMod m)).toFinset.image (fun x=>(u:ZMod m)*x+v))∨(m=15∧((∃ u:(ZMod m)ˣ,∃ v,A=(([0,1,3,7]:List ℕ).map fun k:ℕ=>(k:ZMod m)).toFinset.image (fun x=>(u:ZMod m)*x+v))∨(∃ u:(ZMod m)ˣ,∃ v,A=(([0,1,3,10]:List ℕ).map fun k:ℕ=>(k:ZMod m)).toFinset.image (fun x=>(u:ZMod m)*x+v))))))∨(#A=5∧m=31∧∃ u:(ZMod m)ˣ,∃ v,A=(([0,1,3,7,15]:List ℕ).map fun k:ℕ=>(k:ZMod m)).toFinset.image (fun x=>(u:ZMod m)*x+v)))∧(∀{C:Finset (ZMod 60)},#C=6→IsValidMod C→IsValidMod (C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30)))→#(C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30)))=5→(∃ u:(ZMod 15)ˣ,∃ v,(C.image (ZMod.castHom (⟨2,by ring⟩:30∣60) (ZMod 30))).image (ZMod.castHom (⟨2,by ring⟩:15∣30) (ZMod 15))=(([0,1,3,10]:List ℕ).map fun k:ℕ=>(k:ZMod 15)).toFinset.image (fun x=>(u:ZMod 15)*x+v))→False)∧(∀{r j:ℕ},2≤r→2^j≤r→let p:=2^r-2^j;∀{A:Finset (ZMod (2*p))},IsValidMod A→#A=r+1→¬Set.InjOn (fun x:ZMod (2*p)=>2*x) A→(∃ u:(ZMod p)ˣ,∃ v,(A.image (ZMod.castHom (⟨2,by ring⟩:p∣2*p) (ZMod p))).image (fun x=>(u:ZMod p)*x+v)=(Finset.range r).image fun k=>((2^k:ℕ):ZMod p))→2^(j+1)≤r+1∧∃ U:(ZMod (2*p))ˣ,∃ V,A.image (fun x=>(U:ZMod (2*p))*x+V)=(Finset.range (r+1)).image fun k=>((2^k:ℕ):ZMod (2*p)))∧(∀{r:ℕ},4≤r→ r % 2 = 0→let h:=2*(2^(r-1)-1);∀{A:Finset (ZMod (2*h))},IsValidMod A→#A=r+1→¬Set.InjOn (fun x:ZMod (2*h)=>2*x) A→(∃ u:(ZMod h)ˣ,∃ v,(A.image (ZMod.castHom (⟨2,by ring⟩:h∣2*h) (ZMod h))).image (fun x=>(u:ZMod h)*x+v)=insert ((2^(r-1)-1:ℕ):ZMod h) ((Finset.range (r-1)).image fun k=>((2^(k+1):ℕ):ZMod h)))→False)

lemma card_pos_of_mem {N : ℕ} {A : Finset (ZMod N)} {a : ZMod N} (ha : a ∈ A) : 0 < #A :=
  Finset.card_pos.mpr ⟨a, ha⟩
lemma isValidMod_affine {N : ℕ} {A : Finset (ZMod N)} (u : (ZMod N)ˣ) (v : ZMod N)
    (hA : IsValidMod A) : IsValidMod (A.image (fun x => v + (u : ZMod N) * x)) := by
  let f : ZMod N → ZMod N := fun x => v + (u : ZMod N) * x
  have hfinj : Function.Injective f := fun x y hxy => by
    have h1 : (u : ZMod N) * x = (u : ZMod N) * y := add_left_cancel hxy
    exact u.isUnit.mul_left_cancel h1
  intro m hm_card hm_sum b hb
  have hcard : #(A.image f) = #A := Finset.card_image_of_injective A hfinj
  let m' : ZMod N → ℕ := fun x => m (f x)
  have hm'_card : ∑ x ∈ A, m' x = #A := by
    rw [← hcard, ← hm_card, Finset.sum_image (fun x _ y _ h => hfinj h)]
  have hm'_sum : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    have hs1 : ∑ x ∈ A, (m' x : ZMod N) * f x = ∑ x ∈ A, f x := by
      rw [← Finset.sum_image (f := fun y => (m y : ZMod N) * y) (fun x _ y _ h => hfinj h),
          ← Finset.sum_image (f := fun y => y) (fun x _ y _ h => hfinj h)]
      exact hm_sum
    have hL : ∑ x ∈ A, (m' x : ZMod N) * f x =
        (∑ x ∈ A, m' x : ℕ) * v + (u : ZMod N) * ∑ x ∈ A, (m' x : ZMod N) * x := by
      calc ∑ x ∈ A, (m' x : ZMod N) * (v + (u : ZMod N) * x)
          = ∑ x ∈ A, ((m' x : ZMod N) * v + (u : ZMod N) * ((m' x : ZMod N) * x)) := by
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (∑ x ∈ A, (m' x : ZMod N) * v) + (∑ x ∈ A, (u : ZMod N) * ((m' x : ZMod N) * x)) :=
              Finset.sum_add_distrib
        _ = (∑ x ∈ A, m' x : ℕ) * v + (u : ZMod N) * ∑ x ∈ A, (m' x : ZMod N) * x := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; push_cast; rfl
    have hR : ∑ x ∈ A, f x = (#A : ZMod N) * v + (u : ZMod N) * ∑ x ∈ A, x := by
      calc ∑ x ∈ A, (v + (u : ZMod N) * x)
          = (∑ _x ∈ A, v) + ∑ x ∈ A, (u : ZMod N) * x := Finset.sum_add_distrib
        _ = (#A : ZMod N) * v + (u : ZMod N) * ∑ x ∈ A, x := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hL, hR, hm'_card] at hs1
    exact u.isUnit.mul_left_cancel (add_left_cancel hs1)
  rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
  exact hA m' hm'_card hm'_sum a ha
lemma isValidMod_affine_iff {N : ℕ} {A : Finset (ZMod N)} (u : (ZMod N)ˣ) (v : ZMod N) :
    IsValidMod (A.image (fun x => v + (u : ZMod N) * x)) ↔ IsValidMod A := by
  constructor
  · intro h
    have h2 := isValidMod_affine u⁻¹ (-(u⁻¹ : ZMod N) * v) h
    convert h2 using 1
    ext a
    simp only [Finset.mem_image]
    constructor
    · intro ha
      refine ⟨v + (u : ZMod N) * a, ⟨a, ha, rfl⟩, ?_⟩
      simp [mul_add, ← mul_assoc]
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      convert hb using 1
      simp [mul_add, ← mul_assoc]
  · exact isValidMod_affine u v
lemma subset_sum_inj_of_zero_mem {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {S T : Finset (ZMod N)}
    (hS : S ⊆ A.erase 0) (hT : T ⊆ A.erase 0)
    (hsum : ∑ x ∈ S, x = ∑ x ∈ T, x) : S = T := by
  classical
  have hle_or : #S ≤ #T ∨ #T ≤ #S := le_total _ _
  have aux : ∀ S T : Finset (ZMod N), S ⊆ A.erase 0 → T ⊆ A.erase 0 →
      ∑ x ∈ S, x = ∑ x ∈ T, x → #S ≤ #T → S = T := by
    intro S T hS hT hsum hle
    let d := #T - #S
    let R := A \ T
    let m : ZMod N → ℕ := fun x =>
      (if x ∈ S then 1 else 0) + (if x ∈ A \ T then 1 else 0) + (if x = 0 then d else 0)
    have hcard : ∑ x ∈ A, m x = #A := by
      have h1 : ∑ x ∈ A, (if x ∈ S then 1 else 0) = #S := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hx; exact Finset.mem_of_mem_erase (hS hx)
      have h2 : ∑ x ∈ A, (if x ∈ A \ T then 1 else 0) = #(A \ T) := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hx; exact (Finset.mem_sdiff.mp hx).1
      have h3 : ∑ x ∈ A, (if x = 0 then d else 0) = d := by
        simp [h0]
      have hTA : T ⊆ A := hT.trans (Finset.erase_subset 0 A)
      calc ∑ x ∈ A, m x
          = (∑ x ∈ A, (if x ∈ S then 1 else 0)) + (∑ x ∈ A, (if x ∈ A \ T then 1 else 0)) +
              (∑ x ∈ A, (if x = 0 then d else 0)) := by
              simp only [m, Finset.sum_add_distrib]
        _ = #S + #(A \ T) + (#T - #S) := by rw [h1, h2, h3]
        _ = #T + #(A \ T) := by omega
        _ = #A := by rw [Finset.card_sdiff_of_subset hTA]; have := Finset.card_le_card hTA; omega
    have hmsum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
      have h1 : ∑ x ∈ A, ((if x ∈ S then 1 else 0 : ℕ) : ZMod N) * x = ∑ x ∈ S, x := by
        calc ∑ x ∈ A, ((if x ∈ S then 1 else 0 : ℕ) : ZMod N) * x
            = ∑ x ∈ A, if x ∈ S then x else 0 := Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x ∈ A.filter (· ∈ S), x := (Finset.sum_filter _ _).symm
          _ = ∑ x ∈ S, x := by
              congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hx => Finset.mem_of_mem_erase (hS hx)
      have h2 : ∑ x ∈ A, ((if x ∈ A \ T then 1 else 0 : ℕ) : ZMod N) * x = ∑ x ∈ A \ T, x := by
        calc ∑ x ∈ A, ((if x ∈ A \ T then 1 else 0 : ℕ) : ZMod N) * x
            = ∑ x ∈ A, if x ∈ A \ T then x else 0 := Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x ∈ A.filter (· ∈ A \ T), x := (Finset.sum_filter _ _).symm
          _ = ∑ x ∈ A \ T, x := by
              congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hx => (Finset.mem_sdiff.mp hx).1
      have h3 : ∑ x ∈ A, ((if x = 0 then d else 0 : ℕ) : ZMod N) * x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx <;> simp [hx]
      have hTA : T ⊆ A := hT.trans (Finset.erase_subset 0 A)
      have hsplit : ∑ x ∈ A \ T, x + ∑ x ∈ T, x = ∑ x ∈ A, x := Finset.sum_sdiff hTA
      calc ∑ x ∈ A, (m x : ZMod N) * x
          = ∑ x ∈ A, (((if x ∈ S then 1 else 0 : ℕ) : ZMod N) * x +
              ((if x ∈ A \ T then 1 else 0 : ℕ) : ZMod N) * x +
              ((if x = 0 then d else 0 : ℕ) : ZMod N) * x) := by
              refine Finset.sum_congr rfl fun x _ => by simp only [m]; push_cast; ring
        _ = (∑ x ∈ S, x) + (∑ x ∈ A \ T, x) + 0 := by
              simp only [Finset.sum_add_distrib, h1, h2, h3]
        _ = ∑ x ∈ A \ T, x + ∑ x ∈ T, x := by rw [hsum]; ring
        _ = ∑ x ∈ A, x := hsplit
    have hall := hA m hcard hmsum
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      constructor
      · intro hx; exact absurd rfl (Finset.ne_of_mem_erase (hS hx))
      · intro hx; exact absurd rfl (Finset.ne_of_mem_erase (hT hx))
    · constructor
      · intro hxS
        have hxA : x ∈ A := Finset.mem_of_mem_erase (hS hxS)
        have hmx := hall x hxA
        simp only [m, hxS, hx0, ite_true, ite_false, add_zero] at hmx
        by_contra hxT
        have hxAT : x ∈ A \ T := Finset.mem_sdiff.mpr ⟨hxA, hxT⟩
        simp [hxAT] at hmx
      · intro hxT
        have hxA : x ∈ A := Finset.mem_of_mem_erase (hT hxT)
        have hmx := hall x hxA
        have hxAT : x ∉ A \ T := fun h => (Finset.mem_sdiff.mp h).2 hxT
        simp only [m, hxAT, hx0, ite_false, add_zero] at hmx
        by_contra hxS
        simp [hxS] at hmx
  rcases hle_or with h | h
  · exact aux S T hS hT hsum h
  · exact (aux T S hT hS hsum.symm h).symm
lemma two_pow_pred_le_of_isValidMod {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : IsValidMod A) : 2 ^ (#A - 1) ≤ N := by
  by_cases hne : A.Nonempty
  · rcases hne with ⟨a0, ha0⟩
    let B := A.image (fun x => -a0 + (1 : (ZMod N)ˣ) * x)
    have hB : IsValidMod B := isValidMod_affine 1 (-a0) hA
    have h0B : (0 : ZMod N) ∈ B := by
      refine Finset.mem_image.mpr ⟨a0, ha0, by simp⟩
    have hcardB : #B = #A := by
      refine Finset.card_image_of_injective A fun x y h => by simpa using h
    have hcardE : #(B.erase 0) = #A - 1 := by
      rw [Finset.card_erase_of_mem h0B, hcardB]
    have hinj : Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (B.erase 0).powerset := by
      intro S hS T hT hsum
      exact subset_sum_inj_of_zero_mem hB h0B
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hsum
    have hle := Finset.card_le_card_of_injOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa [Finset.card_powerset, hcardE, ZMod.card] using hle
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.zero_sub, pow_zero]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
lemma eq_indicator_of_subset_sum {N : ℕ} {A S : Finset (ZMod N)} (hA : IsValidMod A)
    (hS : S ⊆ A) (m : ZMod N → ℕ)
    (hm_card : ∑ x ∈ A, m x = #S)
    (hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ S, x) :
    ∀ x ∈ A, m x = if x ∈ S then 1 else 0 := by
  classical
  let m' : ZMod N → ℕ := fun x => m x + if x ∈ A \ S then 1 else 0
  have h1 : ∑ x ∈ A, (if x ∈ A \ S then 1 else 0) = #(A \ S) := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => (Finset.mem_sdiff.mp hx).1
  have hcard : ∑ x ∈ A, m' x = #A := by
    rw [show ∑ x ∈ A, m' x = (∑ x ∈ A, m x) + (∑ x ∈ A, if x ∈ A \ S then 1 else 0) from
      Finset.sum_add_distrib, hm_card, h1, Finset.card_sdiff_of_subset hS]
    have := Finset.card_le_card hS; omega
  have h2 : ∑ x ∈ A, ((if x ∈ A \ S then 1 else 0 : ℕ) : ZMod N) * x = ∑ x ∈ A \ S, x := by
    calc ∑ x ∈ A, ((if x ∈ A \ S then 1 else 0 : ℕ) : ZMod N) * x
        = ∑ x ∈ A, if x ∈ A \ S then x else 0 := Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = ∑ x ∈ A.filter (· ∈ A \ S), x := (Finset.sum_filter _ _).symm
      _ = ∑ x ∈ A \ S, x := by
          congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hx => (Finset.mem_sdiff.mp hx).1
  have hmsum : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    calc ∑ x ∈ A, (m' x : ZMod N) * x
        = (∑ x ∈ A, (m x : ZMod N) * x) +
            ∑ x ∈ A, ((if x ∈ A \ S then 1 else 0 : ℕ) : ZMod N) * x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by simp only [m']; push_cast; ring
      _ = ∑ x ∈ S, x + ∑ x ∈ A \ S, x := by rw [hm_sum, h2]
      _ = ∑ x ∈ A \ S, x + ∑ x ∈ S, x := add_comm _ _
      _ = ∑ x ∈ A, x := Finset.sum_sdiff hS
  have hall := hA m' hcard hmsum
  intro x hx
  have hmx := hall x hx
  simp only [m'] at hmx
  by_cases hxS : x ∈ S
  · have : x ∉ A \ S := fun h => (Finset.mem_sdiff.mp h).2 hxS
    simp only [this, ite_false, add_zero] at hmx
    simpa [hxS] using hmx
  · have : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
    simp only [this, ite_true] at hmx
    simp only [hxS, ite_false]; omega
lemma pair_sum_eq_of_inj_double {N : ℕ} {A : Finset (ZMod N)} (hA : IsValidMod A)
    (hinj : Set.InjOn (fun x : ZMod N => 2 * x) A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hsum : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  by_cases hab : a = b
  · subst hab
    have hcd : c = d := by
      by_contra hne
      let S : Finset (ZMod N) := {c, d}
      have hSA : S ⊆ A := by intro x hx; simp [S] at hx; rcases hx with rfl | rfl <;> assumption
      let m : ZMod N → ℕ := fun x => if x = a then 2 else 0
      have hm_card : ∑ x ∈ A, m x = #S := by
        simp [m, ha, S, Finset.card_pair hne]
      have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ S, x := by
        simp [m, ha, S, Finset.sum_pair hne, two_mul, hsum]
      have hres := eq_indicator_of_subset_sum hA hSA m hm_card hm_sum a ha
      simp only [m, ite_true] at hres
      split_ifs at hres <;> omega
    subst hcd
    have hac : a = c := hinj ha hc (by simpa [two_mul] using hsum)
    exact Or.inl ⟨hac, hac⟩
  · let S : Finset (ZMod N) := {a, b}
    have hSA : S ⊆ A := by intro x hx; simp [S] at hx; rcases hx with rfl | rfl <;> assumption
    let m : ZMod N → ℕ := fun x => (if x = c then 1 else 0) + (if x = d then 1 else 0)
    have hm_card : ∑ x ∈ A, m x = #S := by
      simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', hc, hd, ite_true, S,
        Finset.card_pair hab]
    have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ S, x := by
      simp only [m, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      have hs1 : ∑ x ∈ A, ((if x = c then 1 else 0 : ℕ) : ZMod N) * x = c := by simp [hc]
      have hs2 : ∑ x ∈ A, ((if x = d then 1 else 0 : ℕ) : ZMod N) * x = d := by simp [hd]
      rw [hs1, hs2, Finset.sum_pair hab, hsum]
    have hres := eq_indicator_of_subset_sum hA hSA m hm_card hm_sum
    have hrc := hres c hc
    have hcS : c ∈ S := by
      by_contra hnot
      simp only [m, hnot, ite_true, ite_false] at hrc
      omega
    have hrd := hres d hd
    have hdS : d ∈ S := by
      by_contra hnot
      simp only [m, hnot, ite_true, ite_false] at hrd
      omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hcS hdS
    rcases hcS with rfl | rfl <;> rcases hdS with rfl | rfl
    · simp only [m, ite_true, S, Finset.mem_insert, Finset.mem_singleton, true_or] at hrc
      norm_num at hrc
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · simp only [m, ite_true, S, Finset.mem_insert, Finset.mem_singleton, or_true] at hrc
      norm_num at hrc
lemma antipodal_projection {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hA : IsValidMod A)
    (hnot : ¬ Set.InjOn (fun x : ZMod N => 2 * x) A) :
    ∃ (M : ℕ) (hNM : N = 2 * M), 0 < M ∧
      ∃ a ∈ A, a + (M : ZMod N) ∈ A ∧
        #(A.image (ZMod.castHom (⟨2, by rw [hNM, mul_comm]⟩ : M ∣ N) (ZMod M))) = #A - 1 ∧
        IsValidMod (A.image (ZMod.castHom (⟨2, by rw [hNM, mul_comm]⟩ : M ∣ N) (ZMod M))) := by
  classical
  have : NeZero N := ⟨by omega⟩
  simp only [Set.InjOn, not_forall] at hnot
  rcases hnot with ⟨a, ha, b, hb, h2eq, hne⟩
  rw [Finset.mem_coe] at ha hb
  have hdiff_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h2diff : (2 : ZMod N) * (b - a) = 0 := by rw [mul_sub, h2eq, sub_self]
  have hdvd0 : N ∣ 2 * (b - a).val := by
    have hz : ((2 * (b - a).val : ℕ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h2diff
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hvpos : 0 < (b - a).val := Nat.pos_of_ne_zero fun h =>
    hdiff_ne ((ZMod.val_eq_zero (b - a)).mp h)
  have hvlt : (b - a).val < N := ZMod.val_lt _
  have hmul : 2 * (b - a).val = N := by
    rcases hdvd0 with ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp at hk; exact absurd hk (by omega)
    · simpa using hk
    · nlinarith
  let M : ℕ := (b - a).val
  have hNM : N = 2 * M := hmul.symm
  have hMpos : 0 < M := hvpos
  have hb_eq : b = a + (M : ZMod N) := by
    have : b - a = (M : ZMod N) := by
      have := ZMod.natCast_zmod_val (b - a)
      exact this.symm
    exact eq_add_of_sub_eq' this
  rw [hb_eq] at hb
  have : NeZero M := ⟨by omega⟩
  have hM_ne_zero : (M : ZMod N) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff M N).mp h
    have := Nat.le_of_dvd hMpos this
    omega
  have h2M_zero : (2 : ZMod N) * (M : ZMod N) = 0 := by
    have : ((2 * M : ℕ) : ZMod N) = 0 := by rw [← hNM]; simp
    simpa using this
  let π : ZMod N →+* ZMod M := ZMod.castHom (⟨2, by rw [hNM, mul_comm]⟩ : M ∣ N) (ZMod M)
  have hker : ∀ x y : ZMod N, π x = π y ↔ x = y ∨ x = y + (M : ZMod N) := by
    intro x y
    constructor
    · intro hxy
      have h0 : π (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hdvd : M ∣ (x - y).val := by
        have hz : (((x - y).val : ℕ) : ZMod M) = 0 := by
          have : π (((x - y).val : ℕ) : ZMod N) = 0 := by
            simpa [ZMod.natCast_zmod_val] using h0
          simpa [π] using this
        exact (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hlt : (x - y).val < 2 * M := hNM ▸ ZMod.val_lt (x - y)
      rcases hdvd with ⟨k, hk⟩
      have hk_cases : k = 0 ∨ k = 1 := by
        rcases k with _ | _ | k
        · exact Or.inl rfl
        · exact Or.inr rfl
        · nlinarith
      rcases hk_cases with rfl | rfl
      · left
        have : x - y = 0 := (ZMod.val_eq_zero _).mp (by omega)
        exact eq_of_sub_eq_zero this
      · right
        have : x - y = (M : ZMod N) := by
          have := ZMod.natCast_zmod_val (x - y)
          rw [show (x - y).val = M by omega] at this
          exact this.symm
        exact eq_add_of_sub_eq' this
    · rintro (rfl | rfl)
      · rfl
      · simp [map_add, π]
  have huniq : ∀ x ∈ A, x + (M : ZMod N) ∈ A → x = a ∨ x = a + (M : ZMod N) := by
    intro x hx hxM
    by_contra hnotx
    push Not at hnotx
    have hxa : x ≠ a := hnotx.1
    have hxb : x ≠ a + (M : ZMod N) := hnotx.2
    have hxaM : x + (M : ZMod N) ≠ a := by
      intro h; apply hxb
      calc x = x + (M : ZMod N) + (M : ZMod N) := by
              rw [add_assoc, ← two_mul, h2M_zero, add_zero]
        _ = a + (M : ZMod N) := by rw [h]
    have hxbM : x + (M : ZMod N) ≠ a + (M : ZMod N) := fun h => hxa (add_right_cancel h)
    let S : Finset (ZMod N) := {x, a + (M : ZMod N)}
    have hSA : S ⊆ A := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hx; exact hb
    have hneS : x ≠ a + (M : ZMod N) := hxb
    let m : ZMod N → ℕ := fun z => (if z = a then 1 else 0) + (if z = x + (M : ZMod N) then 1 else 0)
    have hm_card : ∑ z ∈ A, m z = #S := by
      simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', ha, hxM, ite_true, S,
        Finset.card_pair hneS]
    have hm_sum : ∑ z ∈ A, (m z : ZMod N) * z = ∑ z ∈ S, z := by
      simp only [m, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      have hs1 : ∑ z ∈ A, ((if z = a then 1 else 0 : ℕ) : ZMod N) * z = a := by
        calc ∑ z ∈ A, ((if z = a then 1 else 0 : ℕ) : ZMod N) * z
            = ∑ z ∈ A, if z = a then z else 0 := Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
          _ = a := by simp [ha]
      have hs2 : ∑ z ∈ A, ((if z = x + (M : ZMod N) then 1 else 0 : ℕ) : ZMod N) * z =
          x + (M : ZMod N) := by
        calc ∑ z ∈ A, ((if z = x + (M : ZMod N) then 1 else 0 : ℕ) : ZMod N) * z
            = ∑ z ∈ A, if z = x + (M : ZMod N) then z else 0 :=
                Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
          _ = x + (M : ZMod N) := by simp [hxM]
      rw [hs1, hs2, Finset.sum_pair hneS]
      ring
    have hres := eq_indicator_of_subset_sum hA hSA m hm_card hm_sum a ha
    have ha_not_S : a ∉ S := by simp [S, Ne.symm hxa, hM_ne_zero]
    simp only [m, ite_true, ha_not_S, ite_false] at hres
    omega
  have hcard_img : #(A.image π) = #A - 1 := by
    have hfib : (A.erase (a + (M : ZMod N))).image π = A.image π := by
      ext y; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases h : x = a + (M : ZMod N)
        · subst h
          refine ⟨a, ⟨?_, ha⟩, ((hker (a + (M : ZMod N)) a).mpr (Or.inr rfl)).symm⟩
          intro h1; apply hM_ne_zero; linear_combination -h1
        · exact ⟨x, ⟨h, hx⟩, rfl⟩
    rw [← hfib, Finset.card_image_of_injOn]
    · exact Finset.card_erase_of_mem hb
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_erase] at hx hy
      rcases (hker x y).mp hxy with rfl | hxm
      · rfl
      · exfalso
        have h1 := huniq y hy.2 (hxm ▸ hx.2)
        rcases h1 with rfl | rfl
        · exact hx.1 hxm
        · exact hy.1 rfl
  have hvalid_img : IsValidMod (A.image π) := by
    intro m' hm'_card hm'_sum y hy
    have hlift_ex : ∀ z ∈ A.image π, ∃ x ∈ A, π x = z := fun z hz => Finset.mem_image.mp hz
    let lift : ZMod M → ZMod N := fun z =>
      if h : z ∈ A.image π then (hlift_ex z h).choose else 0
    have hlift_mem : ∀ z ∈ A.image π, lift z ∈ A := fun z hz => by
      simp only [lift, hz, dif_pos]; exact (hlift_ex z hz).choose_spec.1
    have hlift_π : ∀ z ∈ A.image π, π (lift z) = z := fun z hz => by
      simp only [lift, hz, dif_pos]; exact (hlift_ex z hz).choose_spec.2
    let lift' : ZMod M → ZMod N := fun z => if z = π a then a else lift z
    have hlift'_mem : ∀ z ∈ A.image π, lift' z ∈ A := fun z hz => by
      simp only [lift']; split_ifs with h
      · exact ha
      · exact hlift_mem z hz
    have hlift'_π : ∀ z ∈ A.image π, π (lift' z) = z := fun z hz => by
      simp only [lift']; split_ifs with h
      · exact h.symm
      · exact hlift_π z hz
    have hlift'_inj : Set.InjOn lift' (A.image π) := by
      intro z1 hz1 z2 hz2 heq
      rw [← hlift'_π z1 hz1, ← hlift'_π z2 hz2, heq]
    have himg_eq : (A.image π).image lift' = A.erase (a + (M : ZMod N)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        refine Finset.mem_erase.mpr ⟨?_, hlift'_mem z hz⟩
        intro hbad
        have hz_eq : z = π a := by
          rw [← hlift'_π z hz, hbad]; exact (hker (a + (M : ZMod N)) a).mpr (Or.inr rfl)
        simp only [lift', hz_eq, ite_true] at hbad
        apply hM_ne_zero; linear_combination -hbad
      · rw [Finset.card_image_of_injOn hlift'_inj, hcard_img, Finset.card_erase_of_mem hb]
    let Δ : ZMod N := ∑ x ∈ A, x - ∑ z ∈ A.image π, (m' z : ZMod N) * lift' z
    have hπΔ : π Δ = π a := by
      simp only [Δ, map_sub, map_sum, map_mul, map_natCast]
      have hsumA : ∑ x ∈ A, π x = (∑ z ∈ A.image π, z) + π a := by
        have hsplit := Finset.sum_erase_add A π hb
        rw [← hsplit, ← himg_eq, Finset.sum_image (fun z1 hz1 z2 hz2 heq => hlift'_inj hz1 hz2 heq)]
        have : ∑ z ∈ A.image π, π (lift' z) = ∑ z ∈ A.image π, z :=
          Finset.sum_congr rfl fun z hz => hlift'_π z hz
        rw [this, (hker (a + (M : ZMod N)) a).mpr (Or.inr rfl)]
      have hsum_m' : ∑ x ∈ A.image π, (m' x : ZMod M) * π (lift' x) =
          ∑ x ∈ A.image π, (m' x : ZMod M) * x :=
        Finset.sum_congr rfl fun z hz => by rw [hlift'_π z hz]
      rw [hsumA, hsum_m', hm'_sum]; ring
    have hΔ_cases : Δ = a ∨ Δ = a + (M : ZMod N) := (hker Δ a).mp hπΔ
    let m : ZMod N → ℕ := fun x =>
      (if x ∈ A.erase (a + (M : ZMod N)) then m' (π x) else 0) + (if x = Δ then 1 else 0)
    have hΔ_mem : Δ ∈ A := by
      rcases hΔ_cases with h | h <;> rw [h] <;> assumption
    have hm_card : ∑ x ∈ A, m x = #A := by
      have h1 : ∑ x ∈ A, (if x ∈ A.erase (a + (M : ZMod N)) then m' (π x) else 0) =
          ∑ z ∈ A.image π, m' z := by
        rw [← Finset.sum_filter, show A.filter (· ∈ A.erase (a + (M : ZMod N))) =
            A.erase (a + (M : ZMod N)) by ext x; simp]
        rw [← himg_eq, Finset.sum_image (fun z1 hz1 z2 hz2 heq => hlift'_inj hz1 hz2 heq)]
        exact Finset.sum_congr rfl fun z hz => by rw [hlift'_π z hz]
      have h2 : ∑ x ∈ A, (if x = Δ then 1 else 0) = 1 := by simp [hΔ_mem]
      rw [show ∑ x ∈ A, m x = _ + _ from Finset.sum_add_distrib, h1, h2, hm'_card, hcard_img]
      have := Finset.card_pos.mpr ⟨a, ha⟩; omega
    have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
      have h1 : ∑ x ∈ A, ((if x ∈ A.erase (a + (M : ZMod N)) then m' (π x) else 0 : ℕ) : ZMod N) * x =
          ∑ z ∈ A.image π, (m' z : ZMod N) * lift' z := by
        calc _ = ∑ x ∈ A, if x ∈ A.erase (a + (M : ZMod N)) then (m' (π x) : ZMod N) * x else 0 :=
                Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x ∈ A.erase (a + (M : ZMod N)), (m' (π x) : ZMod N) * x := by
                rw [← Finset.sum_filter]; congr 1; ext x; simp
          _ = ∑ z ∈ A.image π, (m' (π (lift' z)) : ZMod N) * lift' z := by
                rw [← himg_eq, Finset.sum_image (fun z1 hz1 z2 hz2 heq => hlift'_inj hz1 hz2 heq)]
          _ = ∑ z ∈ A.image π, (m' z : ZMod N) * lift' z :=
                Finset.sum_congr rfl fun z hz => by rw [hlift'_π z hz]
      have h2 : ∑ x ∈ A, ((if x = Δ then 1 else 0 : ℕ) : ZMod N) * x = Δ := by
        simp [hΔ_mem]
      calc ∑ x ∈ A, (m x : ZMod N) * x
          = (∑ x ∈ A, ((if x ∈ A.erase (a + (M : ZMod N)) then m' (π x) else 0 : ℕ) : ZMod N) * x) +
              ∑ x ∈ A, ((if x = Δ then 1 else 0 : ℕ) : ZMod N) * x := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by simp only [m]; push_cast; ring
        _ = (∑ z ∈ A.image π, (m' z : ZMod N) * lift' z) + Δ := by rw [h1, h2]
        _ = ∑ x ∈ A, x := by simp only [Δ]; ring
    have hall := hA m hm_card hm_sum
    have hΔ_eq : Δ = a + (M : ZMod N) := by
      rcases hΔ_cases with h | h
      · exfalso
        have hma := hall a ha
        have hmb := hall (a + (M : ZMod N)) hb
        have hb_not : a + (M : ZMod N) ∉ A.erase (a + (M : ZMod N)) := Finset.notMem_erase _ _
        have hb_ne : a + (M : ZMod N) ≠ Δ := by
          rw [h]; intro heq; apply hM_ne_zero; linear_combination heq
        simp only [m, hb_not, hb_ne, ite_false, add_zero] at hmb
        omega
      · exact h
    have hy_mem : lift' y ∈ A := hlift'_mem y hy
    have hmy := hall (lift' y) hy_mem
    have hy_in_er : lift' y ∈ A.erase (a + (M : ZMod N)) := by
      rw [← himg_eq]; exact Finset.mem_image_of_mem lift' hy
    have hy_ne_Δ : lift' y ≠ Δ := by
      rw [hΔ_eq]; exact (Finset.mem_erase.mp hy_in_er).1
    simp only [m, hy_in_er, hy_ne_Δ, ite_true, ite_false, add_zero, hlift'_π y hy] at hmy
    exact hmy
  exact ⟨M, hNM, hMpos, a, ha, hb, hcard_img, hvalid_img⟩

private lemma two_mul_half_zero (m : ℕ) : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
  have h : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

private lemma zmod_double_ker {m : ℕ} (hm : 0 < m) (u v : ZMod (2 * m)) :
    ZMod.castHom (⟨2, by ring⟩ : m ∣ 2 * m) (ZMod m) u =
    ZMod.castHom (⟨2, by ring⟩ : m ∣ 2 * m) (ZMod m) v ↔
      u = v ∨ u = v + (m : ZMod (2 * m)) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  let π : ZMod (2 * m) →+* ZMod m := ZMod.castHom (⟨2, by ring⟩ : m ∣ 2 * m) (ZMod m)
  constructor
  · intro huv
    have h0 : π (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hdvd : m ∣ (u - v).val := by
      have hz : (((u - v).val : ℕ) : ZMod m) = 0 := by
        have : π (((u - v).val : ℕ) : ZMod (2 * m)) = 0 := by simpa [ZMod.natCast_zmod_val] using h0
        simpa [π] using this
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hlt : (u - v).val < 2 * m := ZMod.val_lt (u - v)
    rcases hdvd with ⟨k, hk⟩
    rcases k with _ | _ | k
    · left; exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))
    · right
      have hsub : u - v = (m : ZMod (2 * m)) := by
        have hv := ZMod.natCast_zmod_val (u - v)
        rw [hk, show m * (0 + 1) = m by ring] at hv
        exact hv.symm
      exact eq_add_of_sub_eq' hsub
    · nlinarith
  · rintro (rfl | rfl)
    · rfl
    · simp [map_add]

private lemma lift_unit_double {m : ℕ} (hm : 0 < m) (u : (ZMod m)ˣ) :
    ∃ U : (ZMod (2 * m))ˣ,
      ZMod.castHom (⟨2, by ring⟩ : m ∣ 2 * m) (ZMod m) (U : ZMod (2 * m)) = (u : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have hcop : Nat.Coprime (u : ZMod m).val m := by
    have := ZMod.val_coe_unit_coprime u
    simpa using this
  by_cases hodd : Nat.Coprime (u : ZMod m).val 2
  · have hcop2 : Nat.Coprime (u : ZMod m).val (2 * m) := hodd.mul_right hcop
    refine ⟨ZMod.unitOfCoprime (u : ZMod m).val hcop2, ?_⟩
    simp [ZMod.unitOfCoprime]
  · have h2dvd : 2 ∣ (u : ZMod m).val :=
      Classical.not_not.mp ((Nat.prime_two.coprime_iff_not_dvd.not).mp (by rwa [Nat.coprime_comm] at hodd))
    have hnot2m : ¬ 2 ∣ m := fun h2m =>
      Nat.not_coprime_of_dvd_of_dvd (by omega) h2dvd h2m hcop
    have hodd2 : Nat.Coprime ((u : ZMod m).val + m) 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hd; exact hnot2m ((Nat.dvd_add_right h2dvd).mp hd)
    have hcop2 : Nat.Coprime ((u : ZMod m).val + m) (2 * m) :=
      hodd2.mul_right (by simpa [Nat.coprime_add_self_left] using hcop)
    refine ⟨ZMod.unitOfCoprime ((u : ZMod m).val + m) hcop2, ?_⟩
    change ZMod.castHom (⟨2, by ring⟩ : m ∣ 2 * m) (ZMod m) ((((u : ZMod m).val + m : ℕ) : ZMod (2 * m))) = _
    rw [map_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

private lemma affineEquiv_symm {m : ℕ} {A B : Finset (ZMod m)}
    (h : ∃ (u : (ZMod m)ˣ) (v : ZMod m), B = A.image (fun x => (u : ZMod m) * x + v)) :
    ∃ (u : (ZMod m)ˣ) (v : ZMod m), A = B.image (fun x => (u : ZMod m) * x + v) := by
  rcases h with ⟨u, v, rfl⟩
  refine ⟨u⁻¹, -((u⁻¹ : (ZMod m)ˣ) : ZMod m) * v, ?_⟩
  ext x; simp only [Finset.mem_image]
  constructor
  · intro hx; refine ⟨(u : ZMod m) * x + v, ⟨x, hx, rfl⟩, ?_⟩
    simp [mul_add, ← mul_assoc]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa [mul_add, ← mul_assoc] using hy

private lemma affineEquiv_trans {m : ℕ} {A B C : Finset (ZMod m)}
    (h1 : ∃ (u : (ZMod m)ˣ) (v : ZMod m), B = A.image (fun x => (u : ZMod m) * x + v))
    (h2 : ∃ (u : (ZMod m)ˣ) (v : ZMod m), C = B.image (fun x => (u : ZMod m) * x + v)) :
    ∃ (u : (ZMod m)ˣ) (v : ZMod m), C = A.image (fun x => (u : ZMod m) * x + v) := by
  rcases h1 with ⟨u1, v1, rfl⟩
  rcases h2 with ⟨u2, v2, rfl⟩
  refine ⟨u2 * u1, (u2 : ZMod m) * v1 + v2, ?_⟩
  ext x; simp only [Finset.mem_image, Units.val_mul]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by ring⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨(u1 : ZMod m) * z + v1, ⟨z, hz, rfl⟩, by ring⟩

private lemma affineEquiv_binary2 :
    (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) (({0, 1} : Finset (ZMod 3))) ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) 2 3) := by
  refine ⟨1, 1, ?_⟩
  decide
private lemma affineEquiv_binary4_15 :
    (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 7] 15) ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) 4 15) := by
  refine ⟨1, 1, ?_⟩
  decide
private lemma affineEquiv_binary5_31 :
    (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 7, 15] 31) ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) 5 31) := by
  refine ⟨1, 1, ?_⟩
  decide
private lemma affineEquiv_evenExc4 :
    (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) 4 14) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 4, 6] 14) := by
  refine ⟨ZMod.unitOfCoprime 3 (by decide), (8 : ZMod 14), ?_⟩
  decide
private lemma list_sum_count_zmod30_invalid {A W : List ℕ}
    (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < 30)
    (hlen : W.length = A.length)
    (hmem : ∀ w ∈ W, w ∈ A)
    (hsum : W.sum % 30 = A.sum % 30)
    (hne : ∃ a ∈ A, W.count a ≠ 1) :
    ¬ IsValidMod ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30) := by
  intro hval
  have hcast_inj : ∀ x ∈ A, ∀ y ∈ A, (x : ZMod 30) = (y : ZMod 30) → x = y := fun x hx y hy h => by
    have := (ZMod.natCast_eq_natCast_iff x y 30).mp h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at this
  have hS_eq : (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30 = A.toFinset.image (fun x : ℕ => (x : ZMod 30)) := by
    ext z; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  have hcard : #((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30) = A.length := by
    rw [hS_eq, Finset.card_image_of_injOn (fun x hx y hy h =>
      hcast_inj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h),
      List.toFinset_card_of_nodup hnd]
  let m : ZMod 30 → ℕ := fun z => W.count z.val
  have hsum_card : ∑ z ∈ (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30, m z = #((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30) := by
    rw [hS_eq, Finset.sum_image (fun x hx y hy h =>
      hcast_inj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h), ← hS_eq, hcard]
    have h1 : ∑ x ∈ A.toFinset, m (x : ZMod 30) = ∑ x ∈ A.toFinset, W.count x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxlt : x < 30 := hlt x (List.mem_toFinset.mp hx)
      simp [m, ZMod.val_natCast_of_lt hxlt]
    rw [h1]
    have htot : ∀ (L : List ℕ), (∀ w ∈ L, w ∈ A.toFinset) → ∑ x ∈ A.toFinset, L.count x = L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hsub
        have hhd : hd ∈ A.toFinset := hsub hd (by simp)
        have htl : ∀ w ∈ tl, w ∈ A.toFinset := fun w hw => hsub w (by simp [hw])
        have hsplit : ∑ x ∈ A.toFinset, (hd :: tl).count x =
            (∑ x ∈ A.toFinset, if hd = x then 1 else 0) + ∑ x ∈ A.toFinset, tl.count x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [List.count_cons, beq_iff_eq]; split_ifs <;> omega
        rw [hsplit, Finset.sum_ite_eq A.toFinset hd (fun _ => 1), if_pos hhd, ih htl]
        simp [add_comm]
    rw [htot W (fun w hw => List.mem_toFinset.mpr (hmem w hw)), hlen]
  have hsum_val : ∑ z ∈ (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30, (m z : ZMod 30) * z = ∑ z ∈ (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) A 30, z := by
    rw [hS_eq, Finset.sum_image (fun x hx y hy h =>
      hcast_inj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h),
      Finset.sum_image (fun x hx y hy h =>
      hcast_inj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h)]
    have hL : ∑ x ∈ A.toFinset, (m (x : ZMod 30) : ZMod 30) * (x : ZMod 30) = (W.sum : ZMod 30) := by
      have h1 : ∑ x ∈ A.toFinset, (m (x : ZMod 30) : ZMod 30) * (x : ZMod 30) =
          ((∑ x ∈ A.toFinset, W.count x * x : ℕ) : ZMod 30) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt : x < 30 := hlt x (List.mem_toFinset.mp hx)
        simp [m, ZMod.val_natCast_of_lt hxlt, Nat.cast_mul]
      rw [h1]; congr 1
      have htot : ∀ (L : List ℕ), (∀ w ∈ L, w ∈ A.toFinset) → ∑ x ∈ A.toFinset, L.count x * x = L.sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hsub
          have hhd : hd ∈ A.toFinset := hsub hd (by simp)
          have htl : ∀ w ∈ tl, w ∈ A.toFinset := fun w hw => hsub w (by simp [hw])
          have hsplit : ∑ x ∈ A.toFinset, (hd :: tl).count x * x =
              (∑ x ∈ A.toFinset, if hd = x then x else 0) + ∑ x ∈ A.toFinset, tl.count x * x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [List.count_cons, beq_iff_eq]; split_ifs <;> ring
          rw [hsplit, Finset.sum_ite_eq A.toFinset hd (fun x => x), if_pos hhd, ih htl]
          simp
      exact htot W (fun w hw => List.mem_toFinset.mpr (hmem w hw))
    have hR : ∑ x ∈ A.toFinset, (x : ZMod 30) = (A.sum : ZMod 30) := by
      rw [← Nat.cast_sum]; congr 1
      simpa using (List.sum_toFinset id hnd)
    rw [hL, hR]
    exact (ZMod.natCast_eq_natCast_iff W.sum A.sum 30).mpr hsum
  rcases hne with ⟨a, ha, hca⟩
  have hm1 := hval m hsum_card hsum_val (a : ZMod 30) (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  simp [m, ZMod.val_natCast_of_lt (hlt a ha)] at hm1
  exact hca hm1
private lemma invalidLifts30_all_ok : ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).all (fun p : List ℕ × List ℕ => p.1.Nodup && p.1.all (· < 30) && (p.2.length == p.1.length) && p.2.all (fun w => p.1.contains w) && (p.2.sum % 30 == p.1.sum % 30) && p.1.any (fun a => p.2.count a != 1)) = true := by decide
private lemma lift30_fib_mem {x : ZMod 30}
    (hmem : ZMod.castHom (⟨2, by ring⟩ : 15 ∣ 30) (ZMod 15) x ∈ (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] 15) :
    x ∈ (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10, 15, 16, 18, 25] 30 := by
  revert x hmem; decide
private lemma lift30_cand_lt {x : ℕ} (hx : x ∈ ([0, 1, 3, 10, 15, 16, 18, 25] : List ℕ)) : x < 30 := by
  revert x hx; decide
private lemma checkLift30Mask_ok : ∀ m : ℕ, m < 256 → (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) m = true := by
  intro m hm
  have h0 : (List.range' 0 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h1 : (List.range' 32 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h2 : (List.range' 64 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h3 : (List.range' 96 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h4 : (List.range' 128 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h5 : (List.range' 160 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h6 : (List.range' 192 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  have h7 : (List.range' 224 32).all (fun m : ℕ => let L := (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst; if L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15))) then ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)).contains L || ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)).any (fun p => p.1 == L) else true) = true := by decide
  by_cases c0 : m < 32; · exact List.all_eq_true.mp h0 m (List.mem_range'.mpr ⟨m, by omega, by omega⟩)
  by_cases c1 : m < 64; · exact List.all_eq_true.mp h1 m (List.mem_range'.mpr ⟨m - 32, by omega, by omega⟩)
  by_cases c2 : m < 96; · exact List.all_eq_true.mp h2 m (List.mem_range'.mpr ⟨m - 64, by omega, by omega⟩)
  by_cases c3 : m < 128; · exact List.all_eq_true.mp h3 m (List.mem_range'.mpr ⟨m - 96, by omega, by omega⟩)
  by_cases c4 : m < 160; · exact List.all_eq_true.mp h4 m (List.mem_range'.mpr ⟨m - 128, by omega, by omega⟩)
  by_cases c5 : m < 192; · exact List.all_eq_true.mp h5 m (List.mem_range'.mpr ⟨m - 160, by omega, by omega⟩)
  by_cases c6 : m < 224; · exact List.all_eq_true.mp h6 m (List.mem_range'.mpr ⟨m - 192, by omega, by omega⟩)
  exact List.all_eq_true.mp h7 m (List.mem_range'.mpr ⟨m - 224, by omega, by omega⟩)
private lemma bin1_eq : (Finset.univ : Finset (ZMod 1)) = ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) 1 1).image (fun x => ((1 : (ZMod 1)ˣ) : ZMod 1) * x + 0) := by decide
private lemma bin2_eq : (Finset.univ : Finset (ZMod (2 * 1))) = ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) 2 (2 * 1)).image (fun x => ((1 : (ZMod (2 * 1))ˣ) : ZMod (2 * 1)) * x + 0) := by decide
private lemma lift30_class_enum (L : List ℕ) (m : ℕ) (hm : m < 256)
    (hL : L = (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst)
    (hlen : L.length = 5) (hcov : ∀ k ∈ ([0, 1, 3, 10] : List ℕ), k ∈ L ∨ (k + 15) ∈ L) :
    L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)) ∨ ∃ W, (L, W) ∈ ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)) := by
  have hok := checkLift30Mask_ok m hm
  dsimp only at hok
  rw [← hL] at hok
  have hcond : (L.length == 5 && ([0, 1, 3, 10].all (fun k => L.contains k || L.contains (k + 15)))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨hlen, hcov⟩
  rw [hcond] at hok; simp only [ite_true, Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true] at hok
  rcases hok with h1 | ⟨⟨a, w⟩, hm', heq⟩
  · exact Or.inl (by simpa using h1)
  · simp only [beq_iff_eq] at heq; subst heq; exact Or.inr ⟨w, hm'⟩
private lemma lift30_proj_validLifts30 {L : List ℕ} (hL : L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ))) :
    (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] 15)
      (((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L 30).image (ZMod.castHom (⟨2, by ring⟩ : 15 ∣ 30) (ZMod 15))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨1, 0, by decide⟩
private lemma even_exc_of_ord {M r h : ℕ} [NeZero M] (hM2h : M = 2 * h) (hh_eq : 2 ^ (r - 1) - 1 = h) (hr4 : 4 ≤ r) (hh_pos : 0 < h)
    {B : Finset (ZMod M)} (hBcard : #B = r) (h0B : (0 : ZMod M) ∉ B)
    {g η : ZMod M} (hord : addOrderOf g = h) (hpowg : (2 ^ (r - 1) : ZMod M) * g = g)
    (hηB : η ∈ B) (h2η : 2 * η = 0) (hcyc : ∀ y ∈ B, y ≠ η → ∃ k : ℕ, y = (2 ^ k : ZMod M) * g)
    (h2dvd_g : 2 ∣ g.val) :
    (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) r M) B := by
  subst hM2h
  rcases h2dvd_g with ⟨v, hv⟩
  have hcop : Nat.Coprime v h := by
    set d := Nat.gcd v h
    have hdvdh : d ∣ h := Nat.gcd_dvd_right _ _
    have hdvdv : d ∣ v := Nat.gcd_dvd_left _ _
    have hzero : (h / d) • g = 0 := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val g, ← Nat.cast_mul, hv]
      have : (2 * h) ∣ h / d * (2 * v) := by
        rcases hdvdv with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, show h / d * (2 * (d * q)) = 2 * (d * (h / d)) * q by ring, Nat.mul_div_cancel' hdvdh]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr this
    have hdiv : h ∣ h / d := by have hd := addOrderOf_dvd_of_nsmul_eq_zero hzero; rwa [hord] at hd
    have hpos : 0 < h / d := Nat.div_pos (Nat.le_of_dvd hh_pos hdvdh) (Nat.gcd_pos_of_pos_right _ hh_pos)
    have hle : h ≤ h / d := Nat.le_of_dvd hpos hdiv
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hh_pos
    have : h / d * d ≤ h := Nat.div_mul_le_self h d
    nlinarith
  have hη_eq : η = ((h : ℕ) : ZMod (2 * h)) := by
    have h2η' : ((2 * η.val : ℕ) : ZMod (2 * h)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; exact h2η
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h2η'
    have hdvdh : h ∣ η.val := by rcases hdvd with ⟨q, hq⟩; exact ⟨q, by nlinarith⟩
    have hlt : η.val < 2 * h := ZMod.val_lt η
    rcases hdvdh with ⟨q, hq⟩
    have hq_cases : q = 0 ∨ q = 1 := by rcases q with _ | _ | q; exact Or.inl rfl; exact Or.inr rfl; nlinarith
    rcases hq_cases with rfl | rfl
    · exfalso; exact h0B (((ZMod.val_eq_zero η).mp (by omega)) ▸ hηB)
    · rw [← ZMod.natCast_zmod_val η, hq, mul_one]
  rcases lift_unit_double hh_pos (ZMod.unitOfCoprime v hcop) with ⟨U0, hU0⟩
  have h2U0 : (2 : ZMod (2 * h)) * (U0 : ZMod (2 * h)) = g := by
    have hπ : ZMod.castHom (⟨2, by ring⟩ : h ∣ 2 * h) (ZMod h) (U0 : ZMod (2 * h)) =
        ZMod.castHom (⟨2, by ring⟩ : h ∣ 2 * h) (ZMod h) (v : ZMod (2 * h)) := by
      simpa [ZMod.unitOfCoprime] using hU0
    have h2h : (2 : ZMod (2 * h)) * (h : ZMod (2 * h)) = 0 := two_mul_half_zero h
    rcases (zmod_double_ker hh_pos (U0 : ZMod (2 * h)) (v : ZMod (2 * h))).mp hπ with h1 | h2
    · rw [h1, ← ZMod.natCast_zmod_val g, hv]; push_cast; ring
    · rw [h2, mul_add, h2h, add_zero, ← ZMod.natCast_zmod_val g, hv]; push_cast; ring
  have hU0_h : (U0 : ZMod (2 * h)) * ((h : ℕ) : ZMod (2 * h)) = ((h : ℕ) : ZMod (2 * h)) := by
    have hcopU := ZMod.val_coe_unit_coprime U0
    have hodd : (U0 : ZMod (2 * h)).val % 2 = 1 := by
      have hnc : Nat.Coprime (U0 : ZMod (2 * h)).val 2 := hcopU.coprime_dvd_right ⟨h, by ring⟩
      have hnd : ¬ 2 ∣ (U0 : ZMod (2 * h)).val := Nat.prime_two.coprime_iff_not_dvd.mp hnc.symm
      omega
    rw [← ZMod.natCast_zmod_val (U0 : ZMod (2 * h)), ← Nat.cast_mul]
    have : (U0 : ZMod (2 * h)).val * h = ((U0 : ZMod (2 * h)).val / 2) * (2 * h) + h := by have hd := Nat.div_add_mod (U0 : ZMod (2 * h)).val 2; rw [hodd] at hd; nlinarith
    rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hsub : B ⊆ ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) r (2 * h)).image (fun z => (U0 : ZMod (2 * h)) * z + 0) := by
    intro y hy
    by_cases hyη : y = η
    · subst hyη
      exact Finset.mem_image.mpr ⟨((h : ℕ) : ZMod (2 * h)),
        by dsimp only; rw [hh_eq]; exact Finset.mem_insert_self _ _, by rw [add_zero, hU0_h, hη_eq]⟩
    · rcases hcyc y hy hyη with ⟨k, rfl⟩
      refine Finset.mem_image.mpr ⟨((2 ^ (k % (r - 1) + 1) : ℕ) : ZMod (2 * h)), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k % (r - 1), Finset.mem_range.mpr (Nat.mod_lt k (by omega)), rfl⟩)
      · rw [add_zero]
        have hpow_mod : (2 ^ k : ZMod (2 * h)) * g = (2 ^ (k % (r - 1)) : ZMod (2 * h)) * g := by
          have hrec : ∀ q : ℕ, (2 ^ (q * (r - 1)) : ZMod (2 * h)) * g = g := fun q => by
            induction q with
            | zero => simp
            | succ q ih =>
              calc (2 ^ ((q + 1) * (r - 1)) : ZMod (2 * h)) * g
                  = (2 ^ (q * (r - 1)) : ZMod (2 * h)) * ((2 ^ (r - 1) : ZMod (2 * h)) * g) := by
                      rw [show (q + 1) * (r - 1) = q * (r - 1) + (r - 1) by ring, pow_add, mul_assoc]
                _ = (2 ^ (q * (r - 1)) : ZMod (2 * h)) * g := by rw [hpowg]
                _ = g := ih
          calc (2 ^ k : ZMod (2 * h)) * g
              = (2 ^ (k % (r - 1) + k / (r - 1) * (r - 1)) : ZMod (2 * h)) * g := by
                  congr 2; rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
            _ = (2 ^ (k % (r - 1)) : ZMod (2 * h)) * ((2 ^ (k / (r - 1) * (r - 1)) : ZMod (2 * h)) * g) := by
                  rw [pow_add, mul_assoc]
            _ = (2 ^ (k % (r - 1)) : ZMod (2 * h)) * g := by rw [hrec (k / (r - 1))]
        rw [show ((2 ^ (k % (r - 1) + 1) : ℕ) : ZMod (2 * h)) =
            (2 ^ (k % (r - 1)) : ZMod (2 * h)) * 2 by push_cast; rw [pow_succ]]
        calc (U0 : ZMod (2 * h)) * ((2 ^ (k % (r - 1)) : ZMod (2 * h)) * 2)
            = (2 ^ (k % (r - 1)) : ZMod (2 * h)) * (2 * (U0 : ZMod (2 * h))) := by ring
          _ = (2 ^ (k % (r - 1)) : ZMod (2 * h)) * g := by rw [h2U0]
          _ = (2 ^ k : ZMod (2 * h)) * g := hpow_mod.symm
  have hle : #(((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) r (2 * h)).image (fun z => (U0 : ZMod (2 * h)) * z + 0)) ≤ #B := by
    calc #(((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) r (2 * h)).image (fun z => (U0 : ZMod (2 * h)) * z + 0))
        ≤ #((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) r (2 * h)) := Finset.card_image_le
      _ ≤ 1 + #((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod (2 * h)))) :=
          (Finset.card_insert_le _ _).trans_eq (by omega)
      _ ≤ 1 + #(Finset.range (r - 1)) := Nat.add_le_add_left Finset.card_image_le 1
      _ = 1 + (r - 1) := by rw [Finset.card_range]
      _ = #B := by omega
  exact ⟨U0, 0, Finset.eq_of_subset_of_card_le hsub hle⟩
private lemma even_exc_step_false (h4 : H4) {r M m : ℕ} (hr4 : 4 ≤ r) (hev : r % 2 = 0)
    (hMm : M = 2 * m) (hm_eq : m = 2 ^ r - 2)
    {A : Finset (ZMod M)} (hA : IsValidMod A) (hcard : #A = r + 1)
    (hinj : ¬ Set.InjOn (fun x : ZMod M => 2 * x) A)
    (heq : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) r m) (A.image (ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m)))) :
    False := by
  have h2eq : 2 ^ r - 2 = 2 * (2 ^ (r - 1) - 1) := by
    have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    have h2 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    omega
  rw [h2eq] at hm_eq
  subst hm_eq; subst hMm
  rcases affineEquiv_symm heq with ⟨u, v, huv⟩
  exact h4.2.2.2 hr4 hev hA hcard hinj ⟨u, v, huv.symm⟩
private lemma lift30_of_extra10 {A : Finset (ZMod 30)} (hA : IsValidMod A) (hcard : #A = 5)
    (hproj : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] 15)
      (A.image (ZMod.castHom (⟨2, by ring⟩ : 15 ∣ 30) (ZMod 15)))) :
    ∃ L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)), (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L 30) A := by
  let π : ZMod 30 →+* ZMod 15 := ZMod.castHom (⟨2, by ring⟩ : 15 ∣ 30) (ZMod 15)
  rcases affineEquiv_symm hproj with ⟨u, v, huv⟩
  rcases lift_unit_double (by decide : 0 < 15) u with ⟨U, hU⟩
  let V : ZMod 30 := (v.val : ZMod 30)
  have hV : π V = v := by simp [π, V]
  let B : Finset (ZMod 30) := A.image (fun x => (U : ZMod 30) * x + V)
  have hAB : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) A B := ⟨U, V, rfl⟩
  have hBval : IsValidMod B := by simpa [B, add_comm] using isValidMod_affine U V hA
  have hUinj : Function.Injective (fun x : ZMod 30 => (U : ZMod 30) * x + V) :=
    fun x y h => U.isUnit.mul_left_cancel (by linear_combination h)
  have hBcard : #B = 5 := by rw [Finset.card_image_of_injective _ hUinj, hcard]
  have hπB : B.image π = (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] 15 := by
    ext z; simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [map_add, map_mul, hU, hV]; rw [show (List.map (fun k : ℕ => (k : ZMod 15)) [0, 1, 3, 10]).toFinset = (A.image (ZMod.castHom (⟨2, by ring⟩ : 15 ∣ 30) (ZMod 15))).image (fun x => (u : ZMod 15) * x + v) from huv]
      exact Finset.mem_image.mpr ⟨π x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
    · intro hz
      have hz' : z ∈ (A.image π).image (fun w => (u : ZMod 15) * w + v) := huv ▸ hz
      rcases Finset.mem_image.mp hz' with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact ⟨(U : ZMod 30) * x + V, ⟨x, hx, rfl⟩, by rw [map_add, map_mul, hU, hV]⟩
  have hBsub : B ⊆ (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10, 15, 16, 18, 25] 30 := fun x hx =>
    lift30_fib_mem (hπB ▸ Finset.mem_image_of_mem π hx)
  have hfib : ∀ k ∈ ([0, 1, 3, 10] : List ℕ), (k : ZMod 30) ∈ B ∨ ((k + 15 : ℕ) : ZMod 30) ∈ B := by
    intro k hk
    have hm : (k : ZMod 15) ∈ B.image π := by
      rw [hπB]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨y, hy, hπy⟩
    rcases (zmod_double_ker (by decide : 0 < 15) y (k : ZMod 30)).mp (by simpa [π] using hπy) with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr (by push_cast; exact hy)
  let f : ℕ → Bool := fun k => decide ((k : ZMod 30) ∈ B)
  let base := [0, 1, 3, 10]
  let cand : List ℕ := ([0, 1, 3, 10, 15, 16, 18, 25] : List ℕ).filter f
  have hcand_eq : (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) cand 30 = B := by
    ext x; simp only [cand, List.mem_toFinset, List.mem_map, List.mem_filter, f, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨_, hkB⟩, rfl⟩; exact hkB
    · intro hxB
      have hm := hBsub hxB
      simp only [List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨k, hk, rfl⟩
      exact ⟨k, ⟨hk, hxB⟩, rfl⟩
  have hcand_nd : cand.Nodup := (by decide : ([0, 1, 3, 10, 15, 16, 18, 25] : List ℕ).Nodup).filter _
  have hcand_lt : ∀ x ∈ cand, x < 30 := fun x hx => lift30_cand_lt (List.mem_filter.mp hx).1
  have hcand_len : cand.length = 5 := by
    have hci : ∀ x ∈ cand, ∀ y ∈ cand, (x : ZMod 30) = (y : ZMod 30) → x = y := fun x hx y hy h => by
      have := (ZMod.natCast_eq_natCast_iff x y 30).mp h
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (hcand_lt x hx), Nat.mod_eq_of_lt (hcand_lt y hy)] at this
    have hc : #((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) cand 30) = cand.length := by
      have hS_eq : (fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) cand 30 = cand.toFinset.image (fun x : ℕ => (x : ZMod 30)) := by ext z; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
      rw [hS_eq, Finset.card_image_of_injOn (fun x hx y hy h =>
        hci x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h),
        List.toFinset_card_of_nodup hcand_nd]
    rw [hcand_eq, hBcard] at hc; exact hc.symm
  have hcand_cov : ∀ k ∈ base, k ∈ cand ∨ (k + 15) ∈ cand := by
    intro k hk
    rcases hfib k hk with h1 | h2
    · left; refine List.mem_filter.mpr ⟨?_, decide_eq_true h1⟩
      simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> decide
    · right; refine List.mem_filter.mpr ⟨?_, decide_eq_true h2⟩
      simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hclass : cand ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)) ∨ ∃ W, (cand, W) ∈ ([([0, 1, 3, 10, 15], [3, 3, 3, 10, 10]), ([0, 3, 10, 15, 16], [10, 16, 16, 16, 16]), ([0, 1, 10, 15, 18], [1, 1, 1, 1, 10]), ([0, 3, 15, 16, 25], [3, 3, 3, 25, 25]), ([0, 1, 15, 18, 25], [1, 1, 1, 1, 25]), ([0, 15, 16, 18, 25], [18, 18, 18, 25, 25]), ([0, 1, 3, 10, 16], [0, 0, 0, 0, 0]), ([1, 3, 10, 15, 16], [3, 3, 3, 3, 3]), ([1, 10, 15, 16, 18], [10, 10, 10, 15, 15]), ([0, 1, 3, 16, 25], [0, 0, 25, 25, 25]), ([0, 1, 16, 18, 25], [0, 0, 0, 0, 0]), ([1, 15, 16, 18, 25], [15, 15, 15, 15, 15]), ([0, 1, 3, 10, 18], [0, 0, 0, 1, 1]), ([1, 3, 10, 15, 18], [1, 1, 15, 15, 15]), ([3, 10, 15, 16, 18], [10, 10, 10, 16, 16]), ([0, 1, 3, 18, 25], [1, 1, 25, 25, 25]), ([0, 3, 16, 18, 25], [0, 0, 0, 16, 16]), ([3, 15, 16, 18, 25], [15, 15, 15, 16, 16]), ([0, 1, 3, 10, 25], [0, 0, 3, 3, 3]), ([0, 3, 10, 16, 25], [3, 3, 16, 16, 16]), ([3, 10, 15, 16, 25], [3, 3, 3, 15, 15]), ([0, 1, 10, 18, 25], [0, 0, 18, 18, 18]), ([1, 10, 15, 18, 25], [1, 1, 1, 18, 18]), ([10, 15, 16, 18, 25], [15, 15, 18, 18, 18])] : List (List ℕ × List ℕ)) := by
    let bval (b : Bool) (w : ℕ) : ℕ := if b then w else 0
    let m := bval (f 0) 1 + bval (f 1) 2 + bval (f 3) 4 + bval (f 10) 8 +
             bval (f 15) 16 + bval (f 16) 32 + bval (f 18) 64 + bval (f 25) 128
    have hm_lt : m < 256 := by dsimp [m, bval]; split_ifs <;> omega
    have hbit_aux : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) (i : ℕ), i < 8 →
        ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) + (if a3 then 8 else 0) +
         (if a4 then 16 else 0) + (if a5 then 32 else 0) + (if a6 then 64 else 0) + (if a7 then 128 else 0)).testBit i =
        match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 i hi
      interval_cases i <;> simp only [Nat.testBit_eq_decide_div_mod_eq] <;>
        cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> rfl
    have hbit := hbit_aux (f 0) (f 1) (f 3) (f 10) (f 15) (f 16) (f 18) (f 25)
    have hL : cand = (([0, 1, 3, 10, 15, 16, 18, 25].zip (List.range 8 |>.map (fun i => m.testBit i))).filter Prod.snd).map Prod.fst := by
      have h0 : m.testBit 0 = f 0 := hbit 0 (by decide)
      have h1 : m.testBit 1 = f 1 := hbit 1 (by decide)
      have h2 : m.testBit 2 = f 3 := hbit 2 (by decide)
      have h3 : m.testBit 3 = f 10 := hbit 3 (by decide)
      have h4 : m.testBit 4 = f 15 := hbit 4 (by decide)
      have h5 : m.testBit 5 = f 16 := hbit 5 (by decide)
      have h6 : m.testBit 6 = f 18 := hbit 6 (by decide)
      have h7 : m.testBit 7 = f 25 := hbit 7 (by decide)
      have hrg : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      rw [hrg]; simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, List.zip_cons_cons, List.zip_nil_right]
      have hstep : ∀ (x : ℕ) (xs : List ℕ) (ps : List (ℕ × Bool)),
          (xs.filter f = (ps.filter Prod.snd).map Prod.fst) →
          ((x :: xs).filter f) = (((x, f x) :: ps).filter Prod.snd).map Prod.fst := fun x xs ps ih => by
        rw [List.filter_cons]; cases f x <;> simp [ih]
      exact hstep 0 _ _ (hstep 1 _ _ (hstep 3 _ _ (hstep 10 _ _ (hstep 15 _ _ (hstep 16 _ _ (hstep 18 _ _ (hstep 25 [] [] rfl)))))))
    exact lift30_class_enum cand m hm_lt hL hcand_len hcand_cov
  rcases hclass with hok | ⟨W, hmemW⟩
  · exact ⟨cand, hok, hcand_eq.symm ▸ affineEquiv_symm hAB⟩
  · exfalso
    have hck := List.all_eq_true.mp invalidLifts30_all_ok (cand, W) hmemW
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, bne_iff_ne, decide_eq_true_eq] at hck
    exact list_sum_count_zmod30_invalid hck.1.1.1.1.1 hck.1.1.1.1.2 hck.1.1.1.2
      (fun w hw => List.contains_iff_mem.mp (hck.1.1.2 w hw)) hck.1.2 hck.2
      (hcand_eq.symm ▸ hBval)
private lemma lift30_step {M m : ℕ} (hMm : M = 2 * m) (hm : m = 15)
    {A : Finset (ZMod M)} (hA : IsValidMod A) (hcard : #A = 5)
    (heq : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] m)
      (A.image (ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m)))) :
    M = 30 ∧ ∃ L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)), (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L M) A := by
  subst hm; subst hMm
  exact ⟨rfl, lift30_of_extra10 hA hcard heq⟩
private lemma lift60_step_false (h4 : H4) {M m : ℕ} (hMm : M = 2 * m) (hm : m = 30)
    {A : Finset (ZMod M)} (hA : IsValidMod A) (hcard : #A = 6)
    (hA_bar : IsValidMod (A.image (ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m))))
    (hcard_bar : #(A.image (ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m))) = 5)
    {L : List ℕ} (hLmem : L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)))
    (heq : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L m)
      (A.image (ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m)))) :
    False := by
  subst hm; subst hMm
  have hL_proj := lift30_proj_validLifts30 hLmem
  rcases heq with ⟨u, v, hAB⟩
  let π15 : ZMod 30 →+* ZMod 15 := ZMod.castHom (⟨2, by ring⟩ : 15 ∣ 30) (ZMod 15)
  have hcop_u : Nat.Coprime (u : ZMod 30).val 15 :=
    (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by decide : 15 ∣ 30)
  let u15 : (ZMod 15)ˣ := ZMod.unitOfCoprime (u : ZMod 30).val hcop_u
  have hu15 : (u15 : ZMod 15) = π15 (u : ZMod 30) := by
    have h1 : (u15 : ZMod 15) = (((u : ZMod 30).val : ℕ) : ZMod 15) := by simp [u15, ZMod.unitOfCoprime]
    have h2 : π15 (u : ZMod 30) = π15 (((u : ZMod 30).val : ℕ) : ZMod 30) := by rw [ZMod.natCast_zmod_val]
    rw [h1, h2]; simp [π15]
  have haff15 : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) (((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L 30).image π15)
      ((A.image (ZMod.castHom (⟨2, by ring⟩ : 30 ∣ 60) (ZMod 30))).image π15) := by
    refine ⟨u15, π15 v, ?_⟩
    rw [hAB, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp [map_add, map_mul, hu15]
  exact h4.2.1 hcard hA hA_bar hcard_bar (affineEquiv_trans hL_proj haff15)
private lemma not_no4Dist_basic (h1 : H1) {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hA : IsValidMod A) (hinj : Set.InjOn (fun x : ZMod M => 2 * x) A)
    (hM : M < 2 ^ #A) (hnot : ¬ (∀ c x, x ∈ A → 2 * x - c ∈ A → 4 * x - 3 * c ∈ A → 8 * x - 7 * c ∈ A → 4 * x - 3 * c = x ∨ 8 * x - 7 * c = x)) :
    (M = 2 ^ #A - 1 ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) #A M) A) ∨
    (4 ≤ #A ∧ #A % 2 = 0 ∧ M = 2 ^ #A - 2 ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) #A M) A) := by
  push Not at hnot
  rcases hnot with ⟨c, x, hxA, h2xA, h4xA, h8A, hne4, hne8⟩
  have hc_not : c ∉ A := by
    intro hcA
    have hsum : x + x = c + (2 * x - c) := by ring
    rcases pair_sum_eq_of_inj_double hA hinj hxA hxA hcA h2xA hsum with ⟨hxc, _⟩ | ⟨hxc, _⟩
    · exact hne4 (by rw [hxc]; ring)
    · exact hne4 (by rw [show 4 * x - 3 * c = 2 * (2 * x - c) - c by ring, ← hxc]; linear_combination -hxc)
  let B : Finset (ZMod M) := A.image (fun z => (1 : (ZMod M)ˣ) * z + (-c))
  have hAB : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) A B := ⟨1, -c, rfl⟩
  have hB : IsValidMod B := by simpa [B, add_comm] using isValidMod_affine 1 (-c) hA
  have hBinj : Set.InjOn (fun z : ZMod M => 2 * z) B := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    have : 2 * a' = 2 * b' := by simp at hab; linear_combination hab
    rw [hinj ha' hb' this]
  have hBcard : #B = #A := Finset.card_image_of_injective A fun a b h => by simpa using h
  have h0B : (0 : ZMod M) ∉ B := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨a', ha', heq⟩
    have : a' = c := by simp at heq; linear_combination heq
    exact hc_not (this ▸ ha')
  let g : ZMod M := x - c
  have hg1 : g ∈ B := Finset.mem_image.mpr ⟨x, hxA, by simp [g]; ring⟩
  have hg2 : 2 * g ∈ B := Finset.mem_image.mpr ⟨2 * x - c, h2xA, by simp [g]; ring⟩
  have hg4 : 4 * g ∈ B := Finset.mem_image.mpr ⟨4 * x - 3 * c, h4xA, by simp [g]; ring⟩
  have hg8 : 8 * g ∈ B := Finset.mem_image.mpr ⟨8 * x - 7 * c, h8A, by simp [g]; ring⟩
  have hg_ne2 : g ≠ 2 * g := fun h => by
    have h0 : g = 0 := by linear_combination -h
    exact h0B (h0 ▸ hg1)
  have hg_ne4 : g ≠ 4 * g := fun h => hne4 (by dsimp [g] at h; linear_combination -h)
  have hg_ne8 : g ≠ 8 * g := fun h => hne8 (by dsimp [g] at h; linear_combination -h)
  have h2_ne4 : 2 * g ≠ 4 * g := fun h => hg_ne2 (hBinj hg1 hg2 (by linear_combination h))
  have h2_ne8 : 2 * g ≠ 8 * g := fun h => hg_ne4 (hBinj hg1 hg4 (by linear_combination h))
  have h4_ne8 : 4 * g ≠ 8 * g := fun h => h2_ne4 (hBinj hg2 hg4 (by linear_combination h))
  have hB4 : 4 ≤ #B := by
    let S4 : Finset (ZMod M) := {g, 2 * g, 4 * g, 8 * g}
    have hsub : S4 ⊆ B := fun z hz => by
      simp only [S4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : #S4 = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem (by simp [hg_ne2, hg_ne4, hg_ne8]),
          Finset.card_insert_of_notMem (by simp [h2_ne4, h2_ne8]),
          Finset.card_insert_of_notMem (by simp [h4_ne8]), Finset.card_singleton]
    exact hc4 ▸ Finset.card_le_card hsub
  have hres := h1 hB hBinj h0B (hBcard.symm ▸ hM)
    hg1 hg2 hg4 hg8 ⟨hg_ne2, hg_ne4, hg_ne8, h2_ne4, h2_ne8, h4_ne8⟩
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases hres with ⟨hMeq, hord, hcyc⟩ | ⟨hMeq, heven, hord, hpowg, η, hηB, h2η, hcyc⟩
  · left
    rw [hBcard] at hMeq
    have hcop : Nat.Coprime g.val M := by
      set d := Nat.gcd g.val M
      have hdvdM : d ∣ M := Nat.gcd_dvd_right _ _
      have hdvdg : d ∣ g.val := Nat.gcd_dvd_left _ _
      have hzero : (M / d) • g = 0 := by
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val g, ← Nat.cast_mul]
        have : M ∣ M / d * g.val := by
          rcases hdvdg with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [hq, show M / d * (d * q) = (d * (M / d)) * q by ring, Nat.mul_div_cancel' hdvdM]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr this
      have hdiv : M ∣ M / d := by have hd := addOrderOf_dvd_of_nsmul_eq_zero hzero; rwa [hord] at hd
      have hpos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hMpos hdvdM) (Nat.gcd_pos_of_pos_right _ hMpos)
      have hle : M ≤ M / d := Nat.le_of_dvd hpos hdiv
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hMpos
      have hd1 : d = 1 := by
        have := Nat.div_mul_le_self M d
        nlinarith
      exact hd1
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime g.val hcop
    have hu : (u : ZMod M) = g := by simp [u, ZMod.unitOfCoprime]
    have h2n1 : (2 ^ #A : ZMod M) = 1 := by
      have h0 : ((2 ^ #A - 1 : ℕ) : ZMod M) = 0 := hMeq ▸ ZMod.natCast_self M
      have hge1 : 1 ≤ 2 ^ #A := Nat.one_le_two_pow
      have hadd : ((2 ^ #A : ℕ) : ZMod M) = ((2 ^ #A - 1 : ℕ) : ZMod M) + 1 := by
        have hnat := congrArg (Nat.cast : ℕ → ZMod M) (show 2 ^ #A = (2 ^ #A - 1) + 1 by omega)
        simpa only [Nat.cast_add, Nat.cast_one] using hnat
      simpa [h0] using hadd
    have hsub : B ⊆ ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) #A M).image (fun z => (u : ZMod M) * z + 0) := by
      intro y hy
      rcases hcyc y hy with ⟨k, rfl⟩
      refine Finset.mem_image.mpr ⟨((2 ^ (k % #A) : ℕ) : ZMod M), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨k % #A, Finset.mem_range.mpr (Nat.mod_lt k (by omega)), rfl⟩
      · rw [add_zero, hu, mul_comm]
        congr 1
        have hpow_mod : (2 ^ k : ZMod M) = (2 ^ (k % #A) : ZMod M) := by
          conv_lhs => rw [← Nat.div_add_mod k #A]
          rw [pow_add, pow_mul, h2n1, one_pow, one_mul]
        push_cast; exact hpow_mod.symm
    have hle : #(((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) #A M).image (fun z => (u : ZMod M) * z + 0)) ≤ #B := by
      calc #(((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) #A M).image (fun z => (u : ZMod M) * z + 0))
          ≤ #((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) #A M) := Finset.card_image_le
        _ ≤ #(Finset.range #A) := Finset.card_image_le
        _ = #A := Finset.card_range _
        _ = #B := hBcard.symm
    have heqB : B = ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) #A M).image (fun z => (u : ZMod M) * z + 0) :=
      Finset.eq_of_subset_of_card_le hsub hle
    exact ⟨hMeq, affineEquiv_trans ⟨u, 0, heqB⟩ (affineEquiv_symm hAB)⟩
  · right
    rw [hBcard] at hMeq heven hord hpowg
    set r := #A
    have hr4 : 4 ≤ r := hBcard ▸ hB4
    set h := 2 ^ (r - 1) - 1
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    have hh_pos : 0 < h := by
      have : 8 ≤ 2 ^ (r - 1) := calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hM2h : M = 2 * h := by omega
    have h2dvd_g : 2 ∣ g.val := by
      have hg0_eq : ((h : ℕ) : ZMod M) * g = 0 := by
        have h1 : ((2 ^ (r - 1) : ℕ) : ZMod M) * g = g := by push_cast; exact hpowg
        have hge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
        have hsp : ((2 ^ (r - 1) : ℕ) : ZMod M) = ((h : ℕ) : ZMod M) + 1 := by
          have hnat := congrArg (Nat.cast : ℕ → ZMod M) (show 2 ^ (r - 1) = h + 1 by omega)
          simpa only [Nat.cast_add, Nat.cast_one] using hnat
        rw [hsp, add_mul, one_mul] at h1
        linear_combination h1
      rw [← ZMod.natCast_zmod_val g, ← Nat.cast_mul] at hg0_eq
      have hdvd : (2 * h) ∣ h * g.val := hM2h ▸ (ZMod.natCast_eq_zero_iff _ _).mp hg0_eq
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q, by nlinarith⟩
    exact ⟨hr4, heven, hMeq, affineEquiv_trans (even_exc_of_ord hM2h rfl hr4 hh_pos hBcard h0B hord hpowg hηB h2η hcyc h2dvd_g) (affineEquiv_symm hAB)⟩
private lemma classify_valid (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ M : ℕ, 0 < M → ∀ {n : ℕ} {A : Finset (ZMod M)},
      1 ≤ n → #A = n → M < 2 ^ n → IsValidMod A →
      (∃ j : ℕ, 2 ^ j ≤ n ∧ M = 2 ^ n - 2 ^ j ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) n M) A) ∨
      (4 ≤ n ∧ n % 2 = 0 ∧ M = 2 ^ n - 2 ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) n M) A) ∨
      (n = 4 ∧ M = 15 ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] M) A) ∨
      (n = 5 ∧ M = 30 ∧ ∃ L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)), (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L M) A) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hMpos n A hn hcard hMlt hA
    haveI : NeZero M := ⟨hMpos.ne'⟩
    by_cases hinj : Set.InjOn (fun x : ZMod M => 2 * x) A
    · by_cases h5 : n ≤ 5
      · rcases h4.1 hA hinj (hcard.symm ▸ hn) (hcard.symm ▸ h5) (hcard.symm ▸ hMlt) with
          ⟨hh1, hM1⟩ | ⟨h2, hM3, heq⟩ | ⟨h3, hM7, heq⟩ | ⟨h4, ⟨hM14, heq⟩ | ⟨hM15, heq | heq⟩⟩ | ⟨h5', hM31, heq⟩
        · have hn1 : n = 1 := by omega
          subst hn1; subst hM1; left
          refine ⟨0, by decide, by decide, 1, 0, ?_⟩
          have hAeq : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hcard)
          rw [hAeq]; exact bin1_eq
        · have hn2 : n = 2 := by omega
          subst hn2; subst hM3; left
          exact ⟨0, by decide, by decide, affineEquiv_trans (affineEquiv_symm affineEquiv_binary2) heq⟩
        · have hn3 : n = 3 := by omega
          subst hn3; subst hM7; left
          exact ⟨0, by decide, by decide, heq⟩
        · have hn4 : n = 4 := by omega
          subst hn4; subst hM14; right; left
          exact ⟨by decide, by decide, by decide, affineEquiv_trans affineEquiv_evenExc4 heq⟩
        · have hn4 : n = 4 := by omega
          subst hn4; subst hM15; left
          exact ⟨0, by decide, by decide, affineEquiv_trans (affineEquiv_symm affineEquiv_binary4_15) heq⟩
        · have hn4 : n = 4 := by omega
          subst hn4; subst hM15; right; right; left
          exact ⟨rfl, rfl, heq⟩
        · have hn5 : n = 5 := by omega
          subst hn5; subst hM31; left
          exact ⟨0, by decide, by decide, affineEquiv_trans (affineEquiv_symm affineEquiv_binary5_31) heq⟩
      · by_cases hno4 : (∀ c x, x ∈ A → 2 * x - c ∈ A → 4 * x - 3 * c ∈ A → 8 * x - 7 * c ∈ A → 4 * x - 3 * c = x ∨ 8 * x - 7 * c = x)
        · exact (h3 h2 hA hinj (hcard.symm ▸ hMlt) (by omega) hno4).elim
        · rcases not_no4Dist_basic h1 hA hinj (hcard.symm ▸ hMlt) hno4 with ⟨hMeq, heq⟩ | ⟨h4, hev, hMeq, heq⟩
          · left; exact ⟨0, by omega, by simpa [hcard] using hMeq, by simpa [hcard] using heq⟩
          · right; left; exact ⟨by omega, by omega, by simpa [hcard] using hMeq, by simpa [hcard] using heq⟩
    · rcases antipodal_projection hMpos hA hinj with ⟨m, hMm, hmpos, _, _, _, hcard_bar, hA_bar⟩
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        apply hinj
        intro x hx y hy _
        exact Finset.card_le_one.mp (by omega : #A ≤ 1) x hx y hy
      have hm_lt : m < 2 ^ (n - 1) := by
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
        omega
      let π : ZMod M →+* ZMod m := ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m)
      have hres := ih m (by omega) hmpos (by omega) (by rw [show A.image π = A.image (ZMod.castHom (⟨2, by rw [hMm, mul_comm]⟩ : m ∣ M) (ZMod m)) from rfl, hcard_bar, hcard]) hm_lt hA_bar
      rcases hres with ⟨j, hj, hm_eq, heq⟩ | ⟨hr4, hev, hm_eq, heq⟩ | ⟨hn1_4, hm15, heq⟩ | ⟨hn1_5, hm30, L, hLmem, heq⟩
      · left
        subst hMm
        by_cases hn1_ge2 : 2 ≤ n - 1
        swap
        ·
          have h1 : n - 1 = 1 := by omega
          have hj0 : j = 0 := by
            have : 2 ^ j ≤ 1 := h1 ▸ hj
            by_contra hne
            have : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          subst hj0
          have hm1 : m = 1 := by rw [hm_eq, h1]; decide
          subst hm1
          have hn_eq : n = 2 := by omega
          subst hn_eq
          refine ⟨1, by decide, by decide, 1, 0, ?_⟩
          have hAeq : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hcard)
          rw [hAeq]; exact bin2_eq
        subst hm_eq
        rcases affineEquiv_symm heq with ⟨u, v, huv⟩
        have hbl := h4.2.2.1 hn1_ge2 hj
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hA)
          (by omega : #A = (n - 1) + 1)
          hinj
          ⟨u, v, huv.symm⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hbl
        have h2eq : 2 * (2 ^ (n - 1) - 2 ^ j) = 2 ^ n - 2 ^ (j + 1) := by
          have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
          have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
          omega
        rcases hbl with ⟨hj', U, V, hUV⟩
        exact ⟨j + 1, hj', h2eq, affineEquiv_symm ⟨U, V, by simpa [add_comm] using hUV.symm⟩⟩
      · exact (even_exc_step_false h4 hr4 hev hMm hm_eq hA (by omega) hinj heq).elim
      · right; right; right
        have hn5 : n = 5 := by omega
        have hst := lift30_step hMm hm15 hA (by omega) heq
        exact ⟨hn5, hst.1, hst.2⟩
      · exact (lift60_step_false h4 hMm hm30 hA (by omega) hA_bar (by omega) hLmem heq).elim
private lemma parity_card_affine_even {M : ℕ} (hM : 0 < M) (heven : M % 2 = 0)
    {A B : Finset (ZMod M)} (heq : (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) A B) :
    #(B.filter fun a => a.val % 2 = 0) = #(A.filter fun a => a.val % 2 = 0) ∨
    #(B.filter fun a => a.val % 2 = 0) = #(A.filter fun a => a.val % 2 = 1) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  rcases heq with ⟨u, v, rfl⟩
  have hu_odd : (u : ZMod M).val % 2 = 1 := by
    have hnc : Nat.Coprime (u : ZMod M).val 2 :=
      (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by omega : 2 ∣ M)
    have hnd : ¬ 2 ∣ (u : ZMod M).val := Nat.prime_two.coprime_iff_not_dvd.mp hnc.symm
    omega
  have hval_par : ∀ x : ZMod M, ((u : ZMod M) * x + v).val % 2 = (x.val + v.val) % 2 := fun x => by
    have h1 : (((u : ZMod M).val * x.val + v.val : ℕ) : ZMod M) = (u : ZMod M) * x + v := by
      push_cast; simp
    have h2 : ((u : ZMod M) * x + v).val = ((u : ZMod M).val * x.val + v.val) % M := by
      rw [← h1, ZMod.val_natCast]
    rw [h2, Nat.mod_mod_of_dvd _ (by omega : 2 ∣ M), Nat.add_mod, Nat.mul_mod, hu_odd, one_mul, Nat.mod_mod, ← Nat.add_mod]
  have hinj : Function.Injective (fun x : ZMod M => (u : ZMod M) * x + v) :=
    fun x y h => u.isUnit.mul_left_cancel (by linear_combination h)
  by_cases hv : v.val % 2 = 0
  · left
    have hfe : (A.image (fun x => (u : ZMod M) * x + v)).filter (fun a => a.val % 2 = 0) =
        (A.filter fun a => a.val % 2 = 0).image (fun x => (u : ZMod M) * x + v) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hp⟩; exact ⟨x, ⟨hx, by have := hval_par x; omega⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hp⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by have := hval_par x; omega⟩
    rw [hfe, Finset.card_image_of_injective _ hinj]
  · right
    have hfe : (A.image (fun x => (u : ZMod M) * x + v)).filter (fun a => a.val % 2 = 0) =
        (A.filter fun a => a.val % 2 = 1).image (fun x => (u : ZMod M) * x + v) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hp⟩; exact ⟨x, ⟨hx, by have := hval_par x; omega⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hp⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by have := hval_par x; omega⟩
    rw [hfe, Finset.card_image_of_injective _ hinj]
private lemma parity_sum_card {M : ℕ} (A : Finset (ZMod M)) :
    #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = #A := by
  have hd : Disjoint (A.filter fun a => a.val % 2 = 0) (A.filter fun a => a.val % 2 = 1) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hu : (A.filter fun a => a.val % 2 = 0) ∪ (A.filter fun a => a.val % 2 = 1) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hx : x.val % 2 = 0
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, by omega⟩
  rw [← Finset.card_union_of_disjoint hd, hu]
private lemma min_parity_le_one_of_classify {M n : ℕ} (hM : 0 < M) (heven : M % 2 = 0)
    {A : Finset (ZMod M)} (hcard : #A = n)
    (h : (∃ j : ℕ, 2 ^ j ≤ n ∧ M = 2 ^ n - 2 ^ j ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) n M) A) ∨
      (4 ≤ n ∧ n % 2 = 0 ∧ M = 2 ^ n - 2 ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) n M) A) ∨
      (n = 4 ∧ M = 15 ∧ (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) [0, 1, 3, 10] M) A) ∨
      (n = 5 ∧ M = 30 ∧ ∃ L ∈ ([[0, 1, 3, 15, 25], [0, 1, 10, 16, 18], [0, 3, 10, 16, 18], [0, 10, 15, 16, 18], [0, 10, 16, 18, 25], [1, 3, 10, 15, 25], [1, 3, 15, 16, 25], [1, 3, 15, 18, 25]] : List (List ℕ)), (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) ((fun (L : List ℕ) (M : ℕ) => (L.map (fun k : ℕ => (k : ZMod M))).toFinset) L M) A)) :
    #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨ #(A.filter fun a => a.val % 2 = 1) ≤ 1 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hcard_eq : ∀ {S : Finset (ZMod M)}, (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) S A → #S = #A := by
    rintro S ⟨u, v, rfl⟩
    exact (Finset.card_image_of_injective S fun x y h => u.isUnit.mul_left_cancel (by linear_combination h)).symm
  have htrans : ∀ {S : Finset (ZMod M)}, (fun {m : ℕ} (S T : Finset (ZMod m)) => ∃ (u : (ZMod m)ˣ) (v : ZMod m), T = S.image (fun x => (u : ZMod m) * x + v)) S A →
      (#(S.filter fun a => a.val % 2 = 0) ≤ 1 ∨ #(S.filter fun a => a.val % 2 = 1) ≤ 1) →
      #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨ #(A.filter fun a => a.val % 2 = 1) ≤ 1 := by
    intro S hSA hS
    have hc := hcard_eq hSA
    have hSA_sum := parity_sum_card S
    have hA_sum := parity_sum_card A
    rcases parity_card_affine_even hM heven hSA with h0 | h1
    · rcases hS with hS0 | hS1
      · left; omega
      · right; omega
    · rcases hS with hS0 | hS1
      · right; omega
      · left; omega
  rcases h with ⟨_, _, _, hSA⟩ | ⟨hn4, _, _, hSA⟩ | ⟨_, hM15, _⟩ | ⟨_, hM30, L, hLmem, hSA⟩
  · refine htrans hSA (Or.inr ?_)
    have hsub : (((fun r m : ℕ => (Finset.range r).image (fun k => ((2 ^ k : ℕ) : ZMod m))) n M).filter fun a => a.val % 2 = 1) ⊆ {((1 : ℕ) : ZMod M)} := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxo⟩
      rcases Finset.mem_image.mp hxB with ⟨k, _, rfl⟩
      rcases k with _ | k
      · simp
      · exfalso
        have : (((2 ^ (k + 1) : ℕ) : ZMod M).val) % 2 = 0 := by
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by omega : 2 ∣ M), pow_succ]
          omega
        omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · refine htrans hSA (Or.inr ?_)
    have hsub : (((fun r M : ℕ => insert ((2 ^ (r - 1) - 1 : ℕ) : ZMod M) ((Finset.range (r - 1)).image (fun k => ((2 ^ (k + 1) : ℕ) : ZMod M)))) n M).filter fun a => a.val % 2 = 1) ⊆ {((2 ^ (n - 1) - 1 : ℕ) : ZMod M)} := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxE, hxo⟩
      rcases Finset.mem_insert.mp hxE with rfl | hx2
      · simp
      · exfalso
        rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
        have : (((2 ^ (k + 1) : ℕ) : ZMod M).val) % 2 = 0 := by
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by omega : 2 ∣ M), pow_succ]
          omega
        omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · omega
  · subst hM30
    refine htrans hSA ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hLmem
    rcases hLmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma min_modulus_proof (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), #A = n → ¬ IsValidMod A := by
  intro n N hn hNpos hNlt A hcard hA
  have hlt2n : N < 2 ^ n := lt_of_lt_of_le hNlt (Nat.sub_le _ _)
  rcases classify_valid h1 h2 h3 h4 N hNpos (by omega) hcard hlt2n hA with
    ⟨j, hj, hNeq, _⟩ | ⟨hn4, _, hNeq, _⟩ | ⟨hn4, hN15, _⟩ | ⟨hn5, hN30, _⟩
  · have hlog : j ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hj
    have hpow : 2 ^ j ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hlog
    unfold minModulus at hNlt; omega
  · have hlog : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    have hpow : 4 ≤ 2 ^ Nat.log 2 n := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hlog
    unfold minModulus at hNlt; omega
  · subst hn4; subst hN15; unfold minModulus at hNlt; rw [show Nat.log 2 4 = 2 by decide] at hNlt; norm_num at hNlt
  · subst hn5; subst hN30; unfold minModulus at hNlt; rw [show Nat.log 2 5 = 2 by decide] at hNlt; norm_num at hNlt

theorem main : H1 → H2 → H3 → H4 → type_of% @Arxiv.«2607.08366».min_modulus :=
  fun h1 h2 h3 h4 => min_modulus_proof h1 h2 h3 h4

end OMA.R_Arxiv_2607_08366_min_modulus_R3
