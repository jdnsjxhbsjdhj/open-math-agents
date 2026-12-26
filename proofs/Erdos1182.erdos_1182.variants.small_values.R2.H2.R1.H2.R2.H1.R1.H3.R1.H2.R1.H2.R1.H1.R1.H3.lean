import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Two normalized carrier bases and their 225 independently replayed
embedding certificates, checked in the existing 16 finite cells. -/
open Finset SimpleGraph
open scoped BigOperators
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3
def rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem rowCount_cons (a:Nat) (L:List Nat) (i:Fin 5):rowCount (a::L) i=(a.testBit i.val).toNat+rowCount L i:=by
  cases h:a.testBit i.val <;> simp [rowCount,h,Bool.toNat] <;> omega


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem rowCount_le (L:List Nat) (i:Fin 5):rowCount L i≤L.length:=List.length_filter_le _ _

def colGen : Nat→Nat→(Fin 5→Nat)→List (List Nat)
  | 0,_,rem=>if ∀ i,rem i=0 then [[]] else []
  | n+1,lo,rem=>
      ((List.range 31).filter fun r=>decide (lo≤r ∧ ∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤n)).flatMap
       fun r=>(colGen n r (fun i=>rem i-(r.testBit i.val).toNat)).map (r::·)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem colGen_complete (L:List Nat) (lo:Nat) (rem:Fin 5→Nat)
    (hs:L.Pairwise (·≤·)) (hlo:∀ r∈L,lo≤r) (hhi:∀ r∈L,r<31)
    (hcount:∀ i,rowCount L i=rem i):
    L∈colGen L.length lo rem:=by
  induction L generalizing lo rem with
  | nil =>
    have he:∀ i:Fin 5,rem i=0:=fun i=>by simpa [rowCount] using (hcount i).symm
    simp [colGen,he]
  | cons r R ih =>
    have hR:(r::R).Pairwise (·≤·):=hs
    have htail:R.Pairwise (·≤·):=List.pairwise_cons.mp hR |>.2
    have hlow:∀ x∈R,r≤x:=List.pairwise_cons.mp hR |>.1
    have hhigh:∀ x∈R,x<31:=fun x hx=>hhi x (List.mem_cons_of_mem _ hx)
    have hr:∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤R.length:=by
      intro i
      have h:=hcount i
      rw [rowCount_cons] at h
      have hh:=rowCount_le R i
      omega
    have ht:∀ i:Fin 5,rowCount R i=rem i-(r.testBit i.val).toNat:=by
      intro i
      have h:=hcount i
      rw [rowCount_cons] at h
      omega
    rw [List.length_cons,colGen]
    apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (hhi r List.mem_cons_self),decide_eq_true ⟨hlo r List.mem_cons_self,hr⟩⟩,?_⟩
    exact List.mem_map.mpr ⟨R,ih r _ htail hlow hhigh ht,rfl⟩

def remFit (r n:Nat) (rem:Fin 5→Nat):Bool:=
  let f (i:Fin 5):Bool:=let b:=(r.testBit i.val).toNat; b≤rem i && rem i-b≤n
  f 0 && f 1 && f 2 && f 3 && f 4


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem remFit_iff (r n:Nat) (rem:Fin 5→Nat):remFit r n rem=true↔∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤n:=by
  unfold remFit
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h i
    fin_cases i <;> tauto
  · intro h
    have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;have h4:=h 4
    tauto

def remZero (rem:Fin 5→Nat):Bool:=(rem 0==0)&&(rem 1==0)&&(rem 2==0)&&(rem 3==0)&&(rem 4==0)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem remZero_iff (rem:Fin 5→Nat):remZero rem=true↔∀ i,rem i=0:=by
  simp only [remZero,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h i;fin_cases i <;> tauto
  · intro h;have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;have h4:=h 4;tauto

def fastGen : Nat→Nat→(Fin 5→Nat)→List (List Nat)
  | 0,_,rem=>if remZero rem then [[]] else []
  | n+1,lo,rem=>
    ((List.range 31).filter fun r=>decide (lo≤r) && remFit r n rem).flatMap fun r=>
      (fastGen n r (![rem 0-(r.testBit 0).toNat,rem 1-(r.testBit 1).toNat,rem 2-(r.testBit 2).toNat,rem 3-(r.testBit 3).toNat,rem 4-(r.testBit 4).toNat])).map (r::·)


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem fastGen_eq (n lo:Nat) (rem:Fin 5→Nat):fastGen n lo rem=colGen n lo rem:=by
  induction n generalizing lo rem with
  | zero=>simp [fastGen,colGen,remZero_iff]
  | succ n ih=>
    rw [fastGen,colGen]
    have hfil:(List.range 31).filter (fun r=>decide (lo≤r) && remFit r n rem)=
      (List.range 31).filter (fun r=>decide (lo≤r ∧ ∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤n)):=by
      congr 1
      funext r
      apply Bool.eq_iff_iff.mpr
      simp [remFit_iff]
    rw [hfil]
    congr 1
    funext r
    rw [ih]
    congr 2
    funext i
    fin_cases i <;> rfl


def carrierMap (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)
def dcBase (k:Fin 2) (i j:Fin 9):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  if k=0 then decide ((a=5∨a=6)∧(b=7∨b=8))
  else decide ((a=4∨a=5)∧b=7 ∨ (a=5∨a=6)∧b=8)
def dcValid (k:Fin 2) (t:Nat):Bool:=
  decide (∀ i j:Fin 9,i<j→dcBase k i j=true→¬(t.testBit i.val=true ∧ t.testBit j.val=true))
def dcWeight (k:Fin 2) (t:Nat):Nat:=((List.finRange 5).filter fun i=>decide (i.val<5-k.val) && t.testBit i.val).length
def dcGate (k:Fin 2) (t:Nat):Bool:=
  decide (3≤dcWeight k t ∨ k=1 ∧ dcWeight k t=2 ∧ t.testBit 4=true)
def dcEdge (k:Fin 2) (t:Nat) (i j:Fin 10):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  if b=9 then decide (a<9) && t.testBit a
  else dcBase k (Fin.ofNat 9 a) (Fin.ofNat 9 b)
def dcGood (k:Fin 2) (t c:Nat):Prop:=
  Function.Injective (carrierMap c) ∧ ∀ i j:Fin 10,i<j→
    (72057645653176374:Nat).testBit (i.val*10+j.val)=false→dcEdge k t (carrierMap c i) (carrierMap c j)=false
def dcGoodDec (k:Fin 2) (t c:Nat):Decidable (dcGood k t c):=by
  unfold dcGood Function.Injective
  infer_instance
def dcGoodB (k:Fin 2) (t c:Nat):Bool:=@decide (dcGood k t c) (dcGoodDec k t c)
theorem dcGoodB_sound (k:Fin 2) (t c:Nat) (h:dcGoodB k t c=true):dcGood k t c:=
  @of_decide_eq_true (dcGood k t c) (dcGoodDec k t c) h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell0 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (0*64+t.val)) || dcGate 0 (0*64+t.val) ||
        dcGoodB 0 (0*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,9432106875),(1,4329016875),(2,4329106875),(3,4329186075),(4,4319206875),(5,4319286075),(6,4309286175),(8,4219306875),(9,4219386075),(10,4209386175),(12,4109386275),(16,3219406875),(17,3219486075),(18,3209486175),(20,3109486275),(24,2109486375),(32,4321096875),(33,4320916875),(34,4321906875),(35,4312876095),(36,4312906875),(37,4321876095),(38,4320876195),(40,4213906875),(41,4231876095),(42,4230876195),(44,4130876295),(48,3214906875),(49,3241876095),(50,3240876195),(52,3140876295),(56,2140876395)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell1 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (1*64+t.val)) || dcGate 0 (1*64+t.val) ||
        dcGoodB 0 (1*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,4321095876),(1,4320915876),(2,4321905876),(3,4312875096),(4,4312905876),(5,4321875096),(6,4320875196),(8,4213905876),(9,4231875096),(10,4230875196),(12,4130875296),(16,3214905876),(17,3241875096),(18,3240875196),(20,3140875296),(24,2140875396),(32,4321096875),(33,4302186795),(34,4312086795),(35,4328617509),(36,4321086795),(37,4318627509),(38,4308627519),(40,4231086795),(41,4218637509),(42,4208637519),(44,4108637529),(48,3241086795),(49,3218647509),(50,3208647519),(52,3108647529),(56,2108647539)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell2 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (2*64+t.val)) || dcGate 0 (2*64+t.val) ||
        dcGoodB 0 (2*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,4321098657),(1,4320918657),(2,4321908657),(3,4318620597),(4,4312908657),(5,4328610597),(6,4328601597),(8,4213908657),(9,4238610597),(10,4238601597),(12,4138602597),(16,3214908657),(17,3248610597),(18,3248601597),(20,3148602597),(24,2148603597)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell3 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (3*64+t.val)) || dcGate 0 (3*64+t.val) ||
        dcGoodB 0 (3*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell4 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (4*64+t.val)) || dcGate 0 (4*64+t.val) ||
        dcGoodB 0 (4*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,4321097658),(1,4320917658),(2,4321907658),(3,4317620598),(4,4312907658),(5,4327610598),(6,4327601598),(8,4213907658),(9,4237610598),(10,4237601598),(12,4137602598),(16,3214907658),(17,3247610598),(18,3247601598),(20,3147602598),(24,2147603598)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell5 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (5*64+t.val)) || dcGate 0 (5*64+t.val) ||
        dcGoodB 0 (5*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell6 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (6*64+t.val)) || dcGate 0 (6*64+t.val) ||
        dcGoodB 0 (6*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,4321098657),(1,4302168597),(2,4312068597),(3,4326815709),(4,4321068597),(5,4316825709),(6,4306825719),(8,4231068597),(9,4216835709),(10,4206835719),(12,4106835729),(16,3241068597),(17,3216845709),(18,3206845719),(20,3106845729),(24,2106845739)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell7 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 0 (7*64+t.val)) || dcGate 0 (7*64+t.val) ||
        dcGoodB 0 (7*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell8 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (0*64+t.val)) || dcGate 1 (0*64+t.val) ||
        dcGoodB 1 (0*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,9326104875),(1,3246190875),(2,3246091875),(3,3246109875),(4,3146092875),(5,3146209875),(6,3046219875),(8,2146093875),(9,2146309875),(10,2046319875),(12,1046329875),(16,3210968754),(17,3210968754),(18,3201968754),(20,3102968754),(24,2103968754),(32,3216094875),(33,3246190875),(34,3246091875),(35,3216874095),(36,3146092875),(37,3126874095),(38,3026874195),(40,2146093875),(41,2136874095),(42,2036874195),(44,1036874295),(48,3216094875),(49,3206814795),(50,3216804795),(52,3126804795),(56,2136804795)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell9 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (1*64+t.val)) || dcGate 1 (1*64+t.val) ||
        dcGoodB 1 (1*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,3291074865),(1,3214709865),(2,3204719865),(3,3214786095),(4,3104729865),(5,3124786095),(6,3024786195),(8,2104739865),(9,2134786095),(10,2034786195),(12,1034786295),(16,3216905874),(17,3218607549),(18,3208617549),(20,3108627549),(24,2108637549),(32,3241096875),(33,3204186795),(34,3214086795),(35,3214786095),(36,3124086795),(37,3124786095),(38,3024786195),(40,2134086795),(41,2134786095),(42,2034786195),(44,1034786295),(48,3216804975),(49,3218607549),(50,3208617549),(52,3108627549),(56,2108637549)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell10 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (2*64+t.val)) || dcGate 1 (2*64+t.val) ||
        dcGoodB 1 (2*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,3210946857),(1,3216490857),(2,3206491857),(3,3218640597),(4,3106492857),(5,3128640597),(6,3028641597),(8,2106493857),(9,2138640597),(10,2038641597),(12,1038642597)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell11 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (3*64+t.val)) || dcGate 1 (3*64+t.val) ||
        dcGoodB 1 (3*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,3210496857),(1,3201458697),(2,3210458697),(3,3218540697),(4,3120458697),(5,3128540697),(6,3028541697),(8,2130458697),(9,2138540697),(10,2038541697),(12,1038542697)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell12 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (4*64+t.val)) || dcGate 1 (4*64+t.val) ||
        dcGoodB 1 (4*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,3210964758),(1,3214690758),(2,3204691758),(3,3217460598),(4,3104692758),(5,3127460598),(6,3027461598),(8,2104693758),(9,2137460598),(10,2037461598),(12,1037462598),(16,3210657948),(17,3201657498),(18,3210657498),(20,3120657498),(24,2130657498)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell13 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (5*64+t.val)) || dcGate 1 (5*64+t.val) ||
        dcGoodB 1 (5*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell14 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (6*64+t.val)) || dcGate 1 (6*64+t.val) ||
        dcGoodB 1 (6*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[(0,3210648957),(1,3201648597),(2,3210648597),(3,3246105879),(4,3120648597),(5,3146205879),(6,3046215879),(8,2130648597),(9,2146305879),(10,2046315879),(12,1046325879)]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem dcCell15 :
  ∃ cert:Fin 64→Nat,(List.finRange 64).all (fun t=>
    !(dcValid 1 (7*64+t.val)) || dcGate 1 (7*64+t.val) ||
        dcGoodB 1 (7*64+t.val) (cert t))=true := by
  let rows:List (Nat×Nat):=[]
  let cert (t:Fin 64):Nat:=((rows.find? (fun r=>r.1==t.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

theorem dcComplete (k:Fin 2) (t:Fin 512)
  (hm:dcValid k t.val=true) (hg:dcGate k t.val=false):∃ c,dcGood k t.val c:=by
  let a:Fin 8:=⟨t.val/64,by omega⟩
  let b:Fin 64:=⟨t.val%64,by omega⟩
  have he:t.val=a.val*64+b.val:=by dsimp [a,b];omega
  rw [he] at hm hg ⊢
  have H:∀ k:Fin 2,∀ a:Fin 8,∃ cert:Fin 64→Nat,
      (List.finRange 64).all (fun t=>
      !(dcValid k (a.val*64+t.val)) || dcGate k (a.val*64+t.val) ||
        dcGoodB k (a.val*64+t.val) (cert t))=true:=by
    intro k a
    fin_cases k <;> fin_cases a
    · exact dcCell0
    · exact dcCell1
    · exact dcCell2
    · exact dcCell3
    · exact dcCell4
    · exact dcCell5
    · exact dcCell6
    · exact dcCell7
    · exact dcCell8
    · exact dcCell9
    · exact dcCell10
    · exact dcCell11
    · exact dcCell12
    · exact dcCell13
    · exact dcCell14
    · exact dcCell15

  obtain ⟨c,hc⟩:=H k a
  have h:=List.all_eq_true.mp hc b (List.mem_finRange _)
  simp [hm,hg] at h
  exact ⟨c b,dcGoodB_sound _ _ _ h⟩

def dcRows (k:Fin 2):List Nat:=if k=0 then [0,0,0,0,0,3,3] else [0,0,0,0,1,2,3]
def dcGen:List (List Nat):=fastGen 7 0 ![2,2,0,0,0]
theorem dcRowsComplete :
    dcGen.all (fun L=> !(L.any fun r=>r.testBit 0 && r.testBit 1) ||
       decide (L=dcRows 0∨L=dcRows 1))=true:=by decide

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3:=by
  intro L hlen hsort hhi hc hover
  have hgen:L∈dcGen:=by
    unfold dcGen
    rw [fastGen_eq]
    have H:=colGen_complete L 0 (![2,2,0,0,0]) hsort (fun _ _=>Nat.zero_le _)
      (fun r hr=>(hhi r hr).trans (by decide)) hc
    rwa [hlen] at H
  have H:=List.all_eq_true.mp dcRowsComplete L hgen
  rw [hover] at H
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at H
  obtain ⟨k,hk⟩:∃ k:Fin 2,L=dcRows k:=H.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  refine ⟨k,hk,?_⟩
  intro t hm hg
  obtain ⟨c,hi,hc'⟩:=dcComplete k t hm hg
  exact ⟨⟨carrierMap c,hi⟩,hc'⟩
