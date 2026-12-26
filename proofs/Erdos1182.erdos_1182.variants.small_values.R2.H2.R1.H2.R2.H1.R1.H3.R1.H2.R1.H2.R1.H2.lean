import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Two singleton attachments with distinct supports form a four-vertex
carrier (a matching or path) separated from the remaining five independent
vertices. The exact finite embedding certificate shows that another vertex
must meet at least three of those five. The nine vertices outside the carrier
and independent five-set would then be independent, contradicting alpha seven. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2
def d7Tag (p:Fin 4→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)
theorem d7TagLt : ∀ p:Fin 4→Bool,d7Tag p<16:=by decide
theorem d7TagBit : ∀ (p:Fin 4→Bool) (i:Fin 4),(d7Tag p).testBit i.val=p i:=by decide
def carrierWeight (t:Nat):Nat:=((List.finRange 5).filter fun i=>t.testBit i.val).length
def carrierValid (e t p:Nat):Bool:=
  decide (carrierWeight t≤2 ∧
    ¬(p.testBit 0=true ∧ p.testBit 1=true) ∧
    ¬(p.testBit 2=true ∧ p.testBit 3=true) ∧
    (e=1→¬(p.testBit 1=true ∧ p.testBit 2=true)))
def carrierEdge (e t p:Nat) (i j:Fin 10):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  if b=9 then if a<5 then t.testBit a else if a<9 then p.testBit (a-5) else false
  else decide ((a=5 ∧ b=6) ∨ (a=7 ∧ b=8) ∨ (e=1 ∧ a=6 ∧ b=7))
def carrierMap (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)
def carrierGood (e t p c:Nat):Prop:=
  Function.Injective (carrierMap c) ∧ ∀ i j:Fin 10,i<j→
    (72057645653176374:Nat).testBit (i.val*10+j.val)=false→carrierEdge e t p (carrierMap c i) (carrierMap c j)=false
def carrierGoodDec (e t p c:Nat):Decidable (carrierGood e t p c):=by
  unfold carrierGood Function.Injective
  infer_instance
def carrierGoodB (e t p c:Nat):Bool:=@decide (carrierGood e t p c) (carrierGoodDec e t p c)
theorem carrierGoodB_sound (e t p c:Nat) (h:carrierGoodB e t p c=true):carrierGood e t p c:=
  @of_decide_eq_true (carrierGood e t p c) (carrierGoodDec e t p c) h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell0 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 0 (0*8+t.val) p.val) ||
        carrierGoodB 0 (0*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,9432108765),(1,4321098765),(2,4321098756),(4,4321980657),(5,4321068975),(6,4321058976),(8,4321970658),(9,4321067985),(10,4321057986),(16,4321987650),(17,4321867095),(18,4321857096),(20,4321865097),(21,4328106759),(22,4328105769),(24,4321765098),(25,4327106859),(26,4327105869),(32,4320987651),(33,4320867195),(34,4320857196),(36,4320865197),(37,4328016759),(38,4328015769),(40,4320765198),(41,4327016859),(42,4327015869),(48,4328765109),(49,4328716059),(50,4328715069),(52,4382615079),(53,4328106759),(54,4328105769),(56,4372615089),(57,4327106859),(58,4327105869),(64,4310987652),(65,4310867295),(66,4310857296),(68,4310865297),(69,4318026759),(70,4318025769),(72,4310765298),(73,4317026859),(74,4317025869),(80,4318765209),(81,4318726059),(82,4318725069),(84,4381625079),(85,4318206759),(86,4318205769),(88,4371625089),(89,4317206859),(90,4317205869),(96,4308765219),(97,4308726159),(98,4308725169),(100,4380625179),(101,4308216759),(102,4308215769),(104,4370625189),(105,4307216859),(106,4307215869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell1 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 0 (1*8+t.val) p.val) ||
        carrierGoodB 0 (1*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,4210987653),(1,4210867395),(2,4210857396),(4,4210865397),(5,4218036759),(6,4218035769),(8,4210765398),(9,4217036859),(10,4217035869),(16,4218765309),(17,4218736059),(18,4218735069),(20,4281635079),(21,4218306759),(22,4218305769),(24,4271635089),(25,4217306859),(26,4217305869),(32,4208765319),(33,4208736159),(34,4208735169),(36,4280635179),(37,4208316759),(38,4208315769),(40,4270635189),(41,4207316859),(42,4207315869),(64,4108765329),(65,4108736259),(66,4108735269),(68,4180635279),(69,4108326759),(70,4108325769),(72,4170635289),(73,4107326859),(74,4107325869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell2 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 0 (2*8+t.val) p.val) ||
        carrierGoodB 0 (2*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,3210987654),(1,3210867495),(2,3210857496),(4,3210865497),(5,3218046759),(6,3218045769),(8,3210765498),(9,3217046859),(10,3217045869),(16,3218765409),(17,3218746059),(18,3218745069),(20,3281645079),(21,3218406759),(22,3218405769),(24,3271645089),(25,3217406859),(26,3217405869),(32,3208765419),(33,3208746159),(34,3208745169),(36,3280645179),(37,3208416759),(38,3208415769),(40,3270645189),(41,3207416859),(42,3207415869),(64,3108765429),(65,3108746259),(66,3108745269),(68,3180645279),(69,3108426759),(70,3108425769),(72,3170645289),(73,3107426859),(74,3107425869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell3 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 0 (3*8+t.val) p.val) ||
        carrierGoodB 0 (3*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,2108765439),(1,2108746359),(2,2108745369),(4,2180645379),(5,2108436759),(6,2108435769),(8,2170645389),(9,2107436859),(10,2107435869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell4 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 1 (0*8+t.val) p.val) ||
        carrierGoodB 1 (0*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,9432108576),(1,4321098765),(2,4321098576),(4,4321980567),(5,4321085967),(8,4321059876),(9,4321098765),(10,4321058976),(16,4329158076),(17,4328190765),(18,4382150976),(20,4352180967),(21,4302185697),(24,4321509876),(25,4321087659),(26,4302158796),(32,4329058176),(33,4328091765),(34,4382051976),(36,4352081967),(37,4312085697),(40,4320519876),(41,4320187659),(42,4312058796),(48,4381250976),(49,4328106759),(50,4318250796),(52,4315280697),(53,4382106579),(56,4352107869),(57,4317620895),(58,4352107869),(64,4319058276),(65,4318092765),(66,4381052976),(68,4351082967),(69,4321085697),(72,4310529876),(73,4310287659),(74,4321058796),(80,4382150976),(81,4318206759),(82,4328150796),(84,4325180697),(85,4381206579),(88,4351207869),(89,4327610895),(90,4351207869),(96,4382051976),(97,4308216759),(98,4328051796),(100,4325081697),(101,4380216579),(104,4350217869),(105,4327601895),(106,4350217869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell5 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 1 (1*8+t.val) p.val) ||
        carrierGoodB 1 (1*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,4219058376),(1,4218093765),(2,4281053976),(4,4251083967),(5,4231085697),(8,4210539876),(9,4210387659),(10,4231058796),(16,4283150976),(17,4218306759),(18,4238150796),(20,4235180697),(21,4281306579),(24,4251307869),(25,4237610895),(26,4251307869),(32,4283051976),(33,4208316759),(34,4238051796),(36,4235081697),(37,4280316579),(40,4250317869),(41,4237601895),(42,4250317869),(64,4183052976),(65,4108326759),(66,4138052796),(68,4135082697),(69,4180326579),(72,4150327869),(73,4137602895),(74,4150327869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell6 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 1 (2*8+t.val) p.val) ||
        carrierGoodB 1 (2*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,3219058476),(1,3218094765),(2,3281054976),(4,3251084967),(5,3241085697),(8,3210549876),(9,3210487659),(10,3241058796),(16,3284150976),(17,3218406759),(18,3248150796),(20,3245180697),(21,3281406579),(24,3251407869),(25,3247610895),(26,3251407869),(32,3284051976),(33,3208416759),(34,3248051796),(36,3245081697),(37,3280416579),(40,3250417869),(41,3247601895),(42,3250417869),(64,3184052976),(65,3108426759),(66,3148052796),(68,3145082697),(69,3180426579),(72,3150427869),(73,3147602895),(74,3150427869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem carrierCell7 :
  ∃ cert:Fin 8→Fin 16→Nat,(List.finRange 8).all (fun t=>
    (List.finRange 16).all (fun p=> !(carrierValid 1 (3*8+t.val) p.val) ||
        carrierGoodB 1 (3*8+t.val) p.val (cert t p)))=true := by
  let rows:List (Nat×Nat):=[(0,2184053976),(1,2108436759),(2,2148053796),(4,2145083697),(5,2180436579),(8,2150437869),(9,2147603895),(10,2150437869)]
  let cert (t:Fin 8) (p:Fin 16):Nat:=((rows.find? (fun r=>r.1==t.val*16+p.val)).getD (0,0)).2
  exact ⟨cert,by decide⟩

theorem carrierComplete (e:Fin 2) (t:Fin 32) (p:Fin 16)
  (hm:carrierValid e.val t.val p.val=true):∃ c,carrierGood e.val t.val p.val c:=by
  let a:Fin 4:=⟨t.val/8,by omega⟩
  let b:Fin 8:=⟨t.val%8,by omega⟩
  have he:t.val=a.val*8+b.val:=by dsimp [a,b];omega
  rw [he] at hm ⊢
  have H:∀ e:Fin 2,∀ a:Fin 4,∃ cert:Fin 8→Fin 16→Nat,
      (List.finRange 8).all (fun t=>(List.finRange 16).all (fun p=>
      !(carrierValid e.val (a.val*8+t.val) p.val) ||
        carrierGoodB e.val (a.val*8+t.val) p.val (cert t p)))=true:=by
    intro e a
    fin_cases e <;> fin_cases a
    · exact carrierCell0
    · exact carrierCell1
    · exact carrierCell2
    · exact carrierCell3
    · exact carrierCell4
    · exact carrierCell5
    · exact carrierCell6
    · exact carrierCell7

  obtain ⟨c,hc⟩:=H e a
  have h:=List.all_eq_true.mp hc b (List.mem_finRange _)
  have h':=List.all_eq_true.mp h p (List.mem_finRange _)
  simp [hm] at h'
  exact ⟨c b p,carrierGoodB_sound _ _ _ _ h'⟩

def carrierTag5 (p:Fin 5→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
  (if p 3 then 8 else 0)+(if p 4 then 16 else 0)
theorem carrierTag5Lt : ∀ p:Fin 5→Bool,carrierTag5 p<32:=by decide
theorem carrierTag5Bit : ∀ (p:Fin 5→Bool) (i:Fin 5),(carrierTag5 p).testBit i.val=p i:=by decide

theorem carrierLargeIntersect :
    ∀ p q:Fin 5→Bool,2<carrierWeight (carrierTag5 p)→
      2<carrierWeight (carrierTag5 q)→∃ i,p i=true ∧ q i=true:=by decide

set_option maxHeartbeats 3000000 in
theorem carrierLocal (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (g:Fin 10↪Fin 18)
    (he1:P.Adj (g 5) (g 6)) (he2:P.Adj (g 7) (g 8))
    (ha:∀ i j:Fin 10,i<j→j<9→P.Adj (g i) (g j)→
      (i=5∧j=6) ∨ (i=6∧j=7) ∨ (i=7∧j=8))
    (hw:carrierWeight (carrierTag5 (fun i=>decide (P.Adj (g (Fin.castAdd 5 i)) (g 9))))≤2):
    ∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  classical
  let U:Fin 5→Bool:=fun i=>decide (P.Adj (g (Fin.castAdd 5 i)) (g 9))
  let V:Fin 4→Bool:=fun i=>decide (P.Adj (g ⟨5+i.val,by omega⟩) (g 9))
  let e:Fin 2:=⟨(decide (P.Adj (g 6) (g 7))).toNat,by cases decide (P.Adj (g 6) (g 7)) <;> decide⟩
  let t:Fin 32:=⟨carrierTag5 U,carrierTag5Lt U⟩
  let p:Fin 16:=⟨d7Tag V,d7TagLt V⟩
  have hut (i:Fin 5):t.val.testBit i.val=U i:=carrierTag5Bit U i
  have hvp (i:Fin 4):p.val.testBit i.val=V i:=d7TagBit V i
  have hv:carrierValid e.val t.val p.val=true:=by
    unfold carrierValid
    simp only [decide_eq_true_eq]
    refine ⟨hw,?_,?_,?_⟩
    · rintro ⟨h0,h1⟩
      have H0:V 0=true:=(hvp 0).symm.trans h0
      have H1:V 1=true:=(hvp 1).symm.trans h1
      exact P.isIndepSet_neighborSet_of_triangleFree ht (g 9) (of_decide_eq_true H0).symm (of_decide_eq_true H1).symm (g.injective.ne (by intro h; have he:=congrArg Fin.val h; norm_num at he)) he1
    · rintro ⟨h2,h3⟩
      have H2:V 2=true:=(hvp 2).symm.trans h2
      have H3:V 3=true:=(hvp 3).symm.trans h3
      exact P.isIndepSet_neighborSet_of_triangleFree ht (g 9) (of_decide_eq_true H2).symm (of_decide_eq_true H3).symm (g.injective.ne (by intro h; have he:=congrArg Fin.val h; norm_num at he)) he2
    · intro he
      rintro ⟨h1,h2⟩
      have H1:V 1=true:=(hvp 1).symm.trans h1
      have H2:V 2=true:=(hvp 2).symm.trans h2
      have hed:P.Adj (g 6) (g 7):=by simpa [e] using he
      exact P.isIndepSet_neighborSet_of_triangleFree ht (g 9) (of_decide_eq_true H1).symm (of_decide_eq_true H2).symm (g.injective.ne (by intro h; have he:=congrArg Fin.val h; norm_num at he)) hed
  have hmodelLT (i j:Fin 10) (hij:i<j) (had:P.Adj (g i) (g j)):carrierEdge e.val t.val p.val i j=true:=by
    have hi:i.val<j.val:=hij
    unfold carrierEdge
    simp only [min_eq_left hi.le,max_eq_right hi.le]
    by_cases hj:j.val=9
    · simp only [if_pos hj]
      have hje:j=9:=Fin.ext hj
      by_cases hi5:i.val<5
      · simp only [if_pos hi5]
        let a:Fin 5:=⟨i.val,hi5⟩
        have hie:i=Fin.castAdd 5 a:=Fin.ext rfl
        rw [hie,hje] at had
        exact (hut a).trans (decide_eq_true had)
      · simp only [if_neg hi5,if_pos (show i.val<9 by omega)]
        let a:Fin 4:=⟨i.val-5,by omega⟩
        have hie:i=⟨5+a.val,by omega⟩:=Fin.ext (by dsimp [a];omega)
        have ha:P.Adj (g ⟨5+a.val,by omega⟩) (g 9):=by simpa [hie,hje] using had
        exact (hvp a).trans (decide_eq_true ha)
    · simp only [if_neg hj,decide_eq_true_eq]
      have H:=ha i j hij (show j<9 by change j.val<9;omega) had
      rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [e,had],rfl,rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hmodel (i j:Fin 10) (had:P.Adj (g i) (g j)):carrierEdge e.val t.val p.val i j=true:=by
    rcases lt_trichotomy i j with h|h|h
    · exact hmodelLT i j h had
    · subst j;exact (P.irrefl had).elim
    · have hh:=hmodelLT j i h had.symm
      simpa only [carrierEdge,min_comm,max_comm] using hh
  obtain ⟨c,hi,hc⟩:=carrierComplete e t p hv
  refine ⟨(⟨carrierMap c,hi⟩:Fin 10↪Fin 10).trans g,?_⟩
  intro i j hij hh had
  exact Bool.noConfusion ((hmodel _ _ had).symm.trans (hc i j hij hh))

set_option maxHeartbeats 1500000 in
theorem carrierSameSupport (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (S:Finset (Fin 18)) (hS:S.card=7) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (x y u:Fin 18) (hx:x∉S) (hy:y∉S) (hne:x≠y)
    (hfx:S.filter (P.Adj x)={u}) (hfy:S.filter (P.Adj y)={u}):False:=by
  classical
  have hm:u∈S.filter (P.Adj x):=by rw [hfx];simp
  have hu:u∈S:=(mem_filter.mp hm).1
  have hxu:P.Adj x u:=(mem_filter.mp hm).2
  have hyu:P.Adj y u:=(mem_filter.mp (show u∈S.filter (P.Adj y) by rw [hfy];simp)).2
  let T:=S.erase u
  let A:Finset (Fin 18):=insert x (insert y T)
  have hxT:x∉T:=fun h=>hx (mem_erase.mp h).2
  have hyT:y∉T:=fun h=>hy (mem_erase.mp h).2
  have hnot:x∉insert y T:=by simp [hne,hxT]
  have hA:A.card=8:=by rw [show A=insert x (insert y T) from rfl,card_insert_of_notMem hnot,card_insert_of_notMem hyT,show T=S.erase u from rfl,card_erase_of_mem hu,hS]
  have hno (a:Fin 18) (ha:a∈T):¬P.Adj x a:=fun h=>by
    have hh:a∈S.filter (P.Adj x):=mem_filter.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [hfx] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  have hno' (a:Fin 18) (ha:a∈T):¬P.Adj y a:=fun h=>by
    have hh:a∈S.filter (P.Adj y):=mem_filter.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [hfy] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  have hxy:¬P.Adj x y:=fun h=>P.isIndepSet_neighborSet_of_triangleFree ht u hxu.symm hyu.symm hne h
  have hAI:P.IsIndepSet (A:Set (Fin 18)):=by
    intro a ha b hb hab had
    change a∈insert x (insert y T) at ha
    change b∈insert x (insert y T) at hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    all_goals first | exact hab rfl | exact hxy had | exact hxy had.symm |
      exact hno _ hb had | exact hno _ ha had.symm | exact hno' _ hb had | exact hno' _ ha had.symm |
      exact hI (mem_erase.mp ha).2 (mem_erase.mp hb).2 hab had
  have hh:=hα A hAI
  omega

set_option maxHeartbeats 2000000 in
theorem carrierClosure (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (hn:¬∃ f:Fin 10↪Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (hα:∀ A:Finset (Fin 18),P.IsIndepSet (A:Set (Fin 18))→A.card≤7)
    (S:Finset (Fin 18)) (hS:S.card=7) (hI:P.IsIndepSet (S:Set (Fin 18)))
    (hL:2≤((univ\S).filter fun x=>(S.filter (P.Adj x)).card=1).card):False:=by
  classical
  let L:Finset (Fin 18):=(univ\S).filter fun x=>(S.filter (P.Adj x)).card=1
  obtain ⟨A,hAL,hA⟩:=exists_subset_card_eq (show 2≤L.card from hL)
  let xe:Fin 2≃A:=Fintype.equivOfCardEq (by simp [hA])
  let x:Fin 18:=(xe 0).val
  let y:Fin 18:=(xe 1).val
  have hxy:x≠y:=fun h=>(by decide: (0:Fin 2)≠1) (xe.injective (Subtype.ext h))
  have hxL:x∈L:=hAL (xe 0).property
  have hyL:y∈L:=hAL (xe 1).property
  have hx:x∉S:=(mem_sdiff.mp (mem_filter.mp hxL).1).2
  have hy:y∉S:=(mem_sdiff.mp (mem_filter.mp hyL).1).2
  obtain ⟨u,hfu⟩:=card_eq_one.mp (mem_filter.mp hxL).2
  obtain ⟨v,hfv⟩:=card_eq_one.mp (mem_filter.mp hyL).2
  have huv:u≠v:=by
    intro h
    exact carrierSameSupport P ht S hS hI hα x y u hx hy hxy hfu (by rw [hfv,←h])
  have hu:u∈S:=(mem_filter.mp (show u∈S.filter (P.Adj x) by rw [hfu];simp)).1
  have hv:v∈S:=(mem_filter.mp (show v∈S.filter (P.Adj y) by rw [hfv];simp)).1
  have hux:P.Adj u x:=(mem_filter.mp (show u∈S.filter (P.Adj x) by rw [hfu];simp)).2.symm
  have hyv:P.Adj y v:=(mem_filter.mp (show v∈S.filter (P.Adj y) by rw [hfv];simp)).2
  have hnoX (a:Fin 18) (ha:a∈S) (hne:a≠u):¬P.Adj x a:=fun h=>hne (mem_singleton.mp (hfu ▸ mem_filter.mpr ⟨ha,h⟩))
  have hnoY (a:Fin 18) (ha:a∈S) (hne:a≠v):¬P.Adj y a:=fun h=>hne (mem_singleton.mp (hfv ▸ mem_filter.mpr ⟨ha,h⟩))
  let C:=S.erase u |>.erase v
  have hv':v∈S.erase u:=mem_erase.mpr ⟨huv.symm,hv⟩
  have hC:C.card=5:=by rw [show C=(S.erase u).erase v from rfl,card_erase_of_mem hv',card_erase_of_mem hu,hS]
  let ce:Fin 5≃C:=Fintype.equivOfCardEq (by simp [hC])
  let c:Fin 5↪Fin 18:=⟨fun i=>(ce i).val,fun i j h=>ce.injective (Subtype.ext h)⟩
  have hcS (i:Fin 5):c i∈S:=(mem_erase.mp (mem_erase.mp (ce i).property).2).2
  have hcu (i:Fin 5):c i≠u:=(mem_erase.mp (mem_erase.mp (ce i).property).2).1
  have hcv (i:Fin 5):c i≠v:=(mem_erase.mp (ce i).property).1
  have hcx (i:Fin 5):c i≠x:=fun h=>hx (h ▸ hcS i)
  have hcy (i:Fin 5):c i≠y:=fun h=>hy (h ▸ hcS i)
  let R:=univ\insert x (insert y S)
  have hR:R.card=9:=by
    rw [show R=univ\insert x (insert y S) from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem (by simp [hxy,hx]),card_insert_of_notMem hy,hS];rfl
  have hlarge (z:Fin 18) (hz:z∈R):2<carrierWeight (carrierTag5 (fun i=>decide (P.Adj (c i) z))) := by
    by_contra! hsmall
    have hzN:= (mem_sdiff.mp hz).2
    have hzx:z≠x:=fun h=>hzN (by simp [h])
    have hzy:z≠y:=fun h=>hzN (by simp [h])
    have hzS:z∉S:=fun h=>hzN (by simp [h])
    have hzu:z≠u:=fun h=>hzS (h.symm ▸ hu)
    have hzv:z≠v:=fun h=>hzS (h.symm ▸ hv)
    have hux':u≠x:=fun h=>hx (h ▸ hu)
    have huy':u≠y:=fun h=>hy (h ▸ hu)
    have hvx':v≠x:=fun h=>hx (h ▸ hv)
    have hvy':v≠y:=fun h=>hy (h ▸ hv)
    let b:Fin 5→Fin 18:=![u,x,y,v,z]
    have hbi:Function.Injective b:=by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [b,hux',huy',hvx',hvy',hxy,huv,hzx,hzy,hzu,hzv,
        Ne.symm hux',Ne.symm huy',Ne.symm hvx',Ne.symm hvy',Ne.symm hxy,Ne.symm huv,
        Ne.symm hzx,Ne.symm hzy,Ne.symm hzu,Ne.symm hzv] at h ⊢
    have hdis (i j:Fin 5):c i≠b j:=by
      fin_cases j
      · exact hcu i
      · exact hcx i
      · exact hcy i
      · exact hcv i
      · exact fun h=>hzS ((show c i=z from h) ▸ hcS i)
    let g:Fin 10↪Fin 18:=⟨Fin.append c b,Fin.append_injective_iff.mpr ⟨c.injective,hbi,hdis⟩⟩
    have hgC (i:Fin 5):g (Fin.castAdd 5 i)=c i:=Fin.append_left _ _ _
    have hgB (i:Fin 5):g (Fin.natAdd 5 i)=b i:=Fin.append_right _ _ _
    have hg5:g 5=u:=hgB 0
    have hg6:g 6=x:=hgB 1
    have hg7:g 7=y:=hgB 2
    have hg8:g 8=v:=hgB 3
    have hg9:g 9=z:=hgB 4
    have hg1:P.Adj (g 5) (g 6):=by simpa only [hg5,hg6] using hux
    have hg2:P.Adj (g 7) (g 8):=by simpa only [hg7,hg8] using hyv
    have hca (i j:Fin 5):j<4→¬P.Adj (c i) (b j):=by
      intro h
      fin_cases j
      · exact fun h=>hI (hcS i) hu (hcu i) h
      · exact fun h=>hnoX (c i) (hcS i) (hcu i) h.symm
      · exact fun h=>hnoY (c i) (hcS i) (hcv i) h.symm
      · exact fun h=>hI (hcS i) hv (hcv i) h
      · exact (by decide:¬(4:Fin 5)<4) h |>.elim
    have hba (i j:Fin 5) (hij:i<j) (hj:j<4) (had:P.Adj (b i) (b j)):
        (i=0∧j=1)∨(i=1∧j=2)∨(i=2∧j=3):=by
      fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬(_:Fin 5)<_) hij)
      all_goals try (exfalso; exact (by decide : ¬(_ :Fin 5)<4) hj)
      all_goals first
        | decide
        | exact (hnoY u hu huv had.symm).elim
        | exact (hI hu hv huv had).elim
        | exact (hnoX v hv huv.symm had).elim
    have ha (i j:Fin 10) (hij:i<j) (hj:j<9) (had:P.Adj (g i) (g j)):
        (i=5∧j=6)∨(i=6∧j=7)∨(i=7∧j=8):=by
      have hij':i.val<j.val:=hij
      have hj':j.val<9:=hj
      by_cases hi5:i.val<5
      · let a:Fin 5:=⟨i.val,hi5⟩
        have hie:i=Fin.castAdd 5 a:=Fin.ext rfl
        by_cases hj5:j.val<5
        · let b':Fin 5:=⟨j.val,hj5⟩
          have hje:j=Fin.castAdd 5 b':=Fin.ext rfl
          have H:P.Adj (c a) (c b'):=by simpa only [hie,hje,hgC,hgB] using had
          exact (hI (hcS a) (hcS b') H.ne H).elim
        · let b':Fin 5:=⟨j.val-5,by omega⟩
          have hje:j=Fin.natAdd 5 b':=Fin.ext (by dsimp [b'];omega)
          have H:P.Adj (c a) (b b'):=by simpa only [hie,hje,hgC,hgB] using had
          exact (hca a b' (by change b'.val<4;dsimp [b'];omega) H).elim
      · let a:Fin 5:=⟨i.val-5,by omega⟩
        let b':Fin 5:=⟨j.val-5,by omega⟩
        have hie:i=Fin.natAdd 5 a:=Fin.ext (by dsimp [a];omega)
        have hje:j=Fin.natAdd 5 b':=Fin.ext (by dsimp [b'];omega)
        have H:P.Adj (b a) (b b'):=by simpa only [hie,hje,hgC,hgB] using had
        have hc:=hba a b' (by change a.val<b'.val;dsimp [a,b'];omega) (by change b'.val<4;dsimp [b'];omega) H
        rw [hie,hje]
        rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> decide
    have hw:carrierWeight (carrierTag5 (fun i=>decide (P.Adj (g (Fin.castAdd 5 i)) (g 9))))≤2:=by
      simpa only [hgC,hg9] using hsmall
    exact hn (carrierLocal P ht g hg1 hg2 ha hw)
  have hRI:P.IsIndepSet (R:Set (Fin 18)):=by
    intro z hz w hw hne had
    obtain ⟨i,hi,hj⟩:=carrierLargeIntersect
      (fun i=>decide (P.Adj (c i) z)) (fun i=>decide (P.Adj (c i) w)) (hlarge z hz) (hlarge w hw)
    exact P.isIndepSet_neighborSet_of_triangleFree ht (c i) (of_decide_eq_true hi) (of_decide_eq_true hj) hne had
  have hb:=hα R hRI
  omega
end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro P hmax hn hα _ _ hS _
  obtain ⟨S,hs,hi,hl⟩:=hS
  exact carrierClosure P hmax.1 hn hα S hs hi hl
