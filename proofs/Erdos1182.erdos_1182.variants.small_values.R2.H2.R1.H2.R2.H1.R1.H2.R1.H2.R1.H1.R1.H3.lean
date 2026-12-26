import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! The twelve weight lists with at most nine quotient vertices.
The verified smaller-order bound eliminates three lists. The other
lists use certified weighted graph isomorphism covers and explicit
embedding maps for the permitted maximal twin-free quotient graphs. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H3
abbrev packedList14 : List Nat := [81, 84, 85, 161, 204, 212, 220, 222, 236, 337, 369, 401, 433, 513, 593, 596, 597, 641, 673, 769, 849, 852, 853, 897]
abbrev packedList18 : List Nat := [1185, 3308, 3668, 4609, 5716, 5717, 5761, 5793, 6225, 6657, 6737, 6785, 6817, 9857, 9861, 10883, 11009, 13057, 13524, 13713, 13953, 14164, 14165, 14209, 14729, 14977, 15105, 15233, 15241, 17548, 17549, 17569, 17681, 20993, 22145, 22156, 22157, 22177, 22609, 23041, 23121, 25746, 25747, 25761, 28753, 28757]
abbrev packedList29 : List Nat := [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193]
abbrev packedList157 : List Nat := [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752, 2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330, 34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865, 36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152, 51864407138, 51914606092]
abbrev packedList164 : List Nat := [6395476, 7136406, 7514316, 10692225, 11740801, 11755601, 19355265, 19720453, 19753219, 19755077, 25877009, 26011905, 27743873, 27974161, 28012625, 30206209, 36399137, 43212937, 45295233, 45303313, 45310089, 50780241, 51693654, 51695701, 52914433, 55010561, 59168849, 59943116, 59957333, 59990097, 70427025, 70459729, 70664333, 76843651, 81084513, 103455249, 104370709, 104403469, 104403489, 104466963, 109881475, 110660115, 110888097, 118364241, 137261141, 138028677, 145037889, 145496145, 146544721, 154805893, 154806915, 201500876, 204370005, 210061827, 234985100]
abbrev packedList186 : List Nat := [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413, 7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165, 17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107, 18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083, 20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921, 25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393, 26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915, 30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452, 41946595469, 42077432012, 64430904972]
abbrev packedList222 : List Nat := [36274, 39587, 169393, 267681, 279845, 333217, 345381, 346403, 550181, 615717, 616739, 812325, 877861, 878883, 1054962, 1055395, 1087730, 1088163, 1092003, 1134693, 1316257, 1328421, 1331301, 1381793, 1393957, 1396837, 1396899, 1576370, 1578401, 1579418, 1579683, 1612186, 1612451, 1838514, 1840545]
abbrev packedList228 : List Nat := [11540849, 12064177, 12065193, 13702513, 19490085, 20009061, 21522723, 25850003, 39332131, 39334163, 53810593, 53822757, 55855395, 70324593, 70324837, 70341221, 72356515, 72372899, 72635043, 76679843, 76696339, 87117925, 87118437, 87118499, 89150115, 93473555, 103356713, 103360803, 103362829, 103362835, 104411405, 104411917, 105059697, 105394451, 106443027, 106443539, 109717667, 110766243, 110766755, 117609905, 137369842, 137370275, 145758577, 146281905, 146282921, 151545125, 153707813, 154226789, 154668466, 154671779, 155739429, 155740451, 156767649, 168827290, 170924442, 170924707, 173294885, 185604338, 205803621, 234917298, 234920346, 234920611, 235148705, 251694514, 251827633]
abbrev packedList246 : List Nat := [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611, 14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369, 23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723, 38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089]
abbrev packedList297 : List Nat := [110940, 139633, 140045, 205042, 205210, 205475, 221426, 221594, 340622, 393997, 402189, 406285, 410381, 664165, 1048812, 1159516, 1188076, 1188188, 1188209, 1188621, 1253618, 1253786, 1254051, 1270002, 1270170, 1310956, 1311318, 1327340, 1327702, 1442140, 1442573, 1458524, 1458957, 1573100, 1712364, 1712726, 1712741, 1835244]
abbrev packedList299 : List Nat := [7479532, 7479644, 10826509, 13894042, 13910426, 19206757, 19223141, 21635747, 22160014, 22160035, 25576205, 25578253, 26215181, 26354445, 26477325, 26493709, 26739469, 74842460, 74858844, 75112684, 75113046, 76808561, 76808973, 80093971, 81002738, 81002906, 81003171, 81527026, 81527194, 86315621, 86315683, 87364197, 88474381, 88490765, 89522830, 89539214, 92668685, 92670733, 92685069, 93586189, 93717261, 93719309, 93733645, 93848333, 102965658, 102965923, 105251597, 105259789, 105259795, 110363237, 138551971, 141697260, 141697372, 141697622, 145044237, 148111770, 148128154, 148381938, 148382106, 148382371, 153694806, 153694995, 155329187, 155853475, 156377742, 156377763, 159986445, 160432909, 160957197, 160965389, 172106515, 173154902, 173155091, 205660529, 205660585, 205660941, 235020657, 235021069, 237183386, 237183651, 237318798, 239214961, 239215373, 239469325, 239477517, 239477523, 239481613]
abbrev packedList323 : List Nat := [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933, 11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821, 19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261, 30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499, 47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem first_ramsey3 (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (A:Finset (Fin 18)) (hA:6≤A.card):
    ∃ B⊆A,B.card=3 ∧ P.IsIndepSet (B:Set (Fin 18)):=by
  classical
  obtain ⟨v,hv⟩:=card_pos.mp (show 0<A.card by omega)
  let N:=A.filter (P.Adj v)
  by_cases hN:3≤N.card
  · obtain ⟨B,hBN,hB⟩:=exists_subset_card_eq hN
    refine ⟨B,hBN.trans (filter_subset _ _),hB,?_⟩
    exact (P.isIndepSet_neighborSet_of_triangleFree ht v).mono (fun x hx=>(mem_filter.mp (hBN hx)).2)
  let C:=A\insert v N
  have hvN:v∉N:=fun h=>P.irrefl (mem_filter.mp h).2
  have hsub:insert v N⊆A:=insert_subset hv (filter_subset _ _)
  have hc:3≤C.card:=by
    rw [show C=A\insert v N from rfl,card_sdiff_of_subset hsub,card_insert_of_notMem hvN]
    omega
  obtain ⟨D,hDC,hD⟩:=exists_subset_card_eq hc
  have hnon:∃ x∈D,∃ y∈D,x≠y ∧ ¬P.Adj x y:=by
    by_contra! h
    exact ht D ⟨(by
      intro x hx y hy hne
      exact h x hx y hy hne),hD⟩
  obtain ⟨x,hx,y,hy,hne,hna⟩:=hnon
  have hxC:=hDC hx
  have hyC:=hDC hy
  have hxA: x∈A:=(mem_sdiff.mp hxC).1
  have hyA: y∈A:=(mem_sdiff.mp hyC).1
  have hxv:x≠v:=fun he=>(mem_sdiff.mp hxC).2 (he.symm ▸ mem_insert_self _ _)
  have hyv:y≠v:=fun he=>(mem_sdiff.mp hyC).2 (he.symm ▸ mem_insert_self _ _)
  have hnx:¬P.Adj v x:=fun ha=>(mem_sdiff.mp hxC).2 (mem_insert_of_mem (mem_filter.mpr ⟨hxA,ha⟩))
  have hny:¬P.Adj v y:=fun ha=>(mem_sdiff.mp hyC).2 (mem_insert_of_mem (mem_filter.mpr ⟨hyA,ha⟩))
  refine ⟨{v,x,y},insert_subset hv (insert_subset hxA (singleton_subset_iff.mpr hyA)),?_,?_⟩
  · simp [hxv.symm,hyv.symm,hne]
  · intro a ha b hb hab had
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    all_goals first | exact hab rfl | exact hnx had | exact hnx had.symm | exact hny had | exact hny had.symm | exact hna had | exact hna had.symm


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem first_ramsey4 (P:SimpleGraph (Fin 18)) (ht:P.CliqueFree 3)
    (A:Finset (Fin 18)) (hA:9≤A.card):
    ∃ B⊆A,B.card=4 ∧ P.IsIndepSet (B:Set (Fin 18)):=by
  classical
  obtain ⟨C,hCA,hC⟩:=exists_subset_card_eq hA
  by_cases hbig:∃ v∈C,4≤(C.filter (P.Adj v)).card
  · obtain ⟨v,hv,hN⟩:=hbig
    obtain ⟨B,hBN,hB⟩:=exists_subset_card_eq hN
    exact ⟨B,hBN.trans ((filter_subset _ _).trans hCA),hB,
      (P.isIndepSet_neighborSet_of_triangleFree ht v).mono (fun x hx=>(mem_filter.mp (hBN hx)).2)⟩
  by_cases hsmall:∃ v∈C,(C.filter (P.Adj v)).card≤2
  · obtain ⟨v,hv,hN⟩:=hsmall
    let D:=C\insert v (C.filter (P.Adj v))
    have hvN:v∉C.filter (P.Adj v):=fun h=>P.irrefl (mem_filter.mp h).2
    have hsub:insert v (C.filter (P.Adj v))⊆C:=insert_subset hv (filter_subset _ _)
    have hD:6≤D.card:=by rw [show D=C\insert v (C.filter (P.Adj v)) from rfl,card_sdiff_of_subset hsub,card_insert_of_notMem hvN,hC];omega
    obtain ⟨B,hBD,hB,hI⟩:=first_ramsey3 P ht D hD
    have hvB:v∉B:=fun h=>(mem_sdiff.mp (hBD h)).2 (mem_insert_self _ _)
    have hBsub:B⊆C:=hBD.trans sdiff_subset
    have hno (x:Fin 18) (hx:x∈B):¬P.Adj v x:=fun ha=>(mem_sdiff.mp (hBD hx)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hBsub hx,ha⟩))
    refine ⟨insert v B,(insert_subset hv hBsub).trans hCA,by rw [card_insert_of_notMem hvB,hB],?_⟩
    intro x hx y hy hne had
    change x∈insert v B at hx
    change y∈insert v B at hy
    rcases mem_insert.mp hx with hx|hx <;> rcases mem_insert.mp hy with hy|hy
    · exact hne (hx.trans hy.symm)
    · exact hno _ hy (by simpa only [hx] using had)
    · exact hno _ hx (by simpa only [hy] using had.symm)
    · exact hI hx hy hne had
  push Not at hbig hsmall
  have hreg (v:Fin 18) (hv:v∈C):(C.filter (P.Adj v)).card=3:=by
    have h1:=hbig v hv
    have h2:=hsmall v hv
    omega
  let Q:=P.induce (C:Set (Fin 18))
  have hq (v:C):Q.degree v=3:=by
    have he: (Q.neighborFinset v).map ⟨Subtype.val,Subtype.val_injective⟩=C.filter (P.Adj v.val):=by
      ext x
      simp only [mem_map,mem_neighborFinset,mem_filter]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property,hz⟩
      · rintro ⟨hx,ha⟩
        exact ⟨⟨x,hx⟩,ha,rfl⟩
    have H:=congrArg Finset.card he
    rw [card_map,card_neighborFinset_eq_degree,hreg _ v.property] at H
    exact H
  have H:=Q.sum_degrees_eq_twice_card_edges
  have hh:(∑ v:C,Q.degree v)=27:=by
    simp [hq,hC]
  change (∑ v:C,Q.degree v)=2*Q.edgeFinset.card at H
  rw [hh] at H
  omega

def d6Tag (p:Fin 6→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
  (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem d6TagBit : ∀ (p:Fin 6→Bool) (i:Fin 6),(d6Tag p).testBit i.val=p i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem denseTwinCoreLower (n:Nat) (Q:SimpleGraph (Fin n)) (f:Fin 18→Fin n)
    (hlo:9≤n) (hsurj:Function.Surjective f)
    (hfib:∀ z:Fin n,((univ:Finset (Fin 18)).filter (fun x=>f x=z)).card≤2)
    (ht:(Q.comap f).CliqueFree 3)
    (hα:∀ A:Finset (Fin 18),(Q.comap f).IsIndepSet (A:Set (Fin 18))→A.card≤6):
    10≤n:=by
  classical
  by_contra! h
  have hn:n=9:=by omega
  let P:=Q.comap f
  let g (i:Fin n):Fin 18:=Classical.choose (hsurj i)
  have hfg (i:Fin n):f (g i)=i:=Classical.choose_spec (hsurj i)
  have hgi:Function.Injective g:=fun i j he=>by rw [←hfg i,←hfg j,he]
  let w (i:Fin n):Nat:=((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card
  have hw:∑ i:Fin n,w i=18:=by
    simpa [w] using (card_eq_sum_card_fiberwise (f:=f) (s:=(univ:Finset (Fin 18))) (t:=(univ:Finset (Fin n))) (by simp)).symm
  have hwall (i:Fin n):w i=2:=by
    by_contra hne
    have hle:w i≤1:=by have hh:=hfib i;change w i≤2 at hh;omega
    let B:Finset (Fin n):=univ.erase i
    have hb:B.card=8:=by rw [show B=univ.erase i from rfl,card_erase_of_mem (mem_univ _),card_univ];simp [hn]
    have hB:∑ j∈B,w j≤2*B.card:=by
      calc
        _≤∑ j∈B,(2:Nat):=sum_le_sum fun j _=>hfib j
        _=_:=by simp [Nat.mul_comm]
    have hi:i∉B:=notMem_erase _ _
    have hu:insert i B=univ:=insert_erase (mem_univ _)
    rw [←hu,sum_insert hi] at hw
    omega
  let S:Finset (Fin 18):=univ.image g
  have hS:S.card=9:=by rw [show S=univ.image g from rfl,card_image_of_injective _ hgi];simp [hn]
  obtain ⟨T,hTS,hT,hI⟩:=first_ramsey4 P ht S (by omega)
  let U:=T.image f
  have hfinj: Set.InjOn f (T:Set (Fin 18)):=by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩:=mem_image.mp (hTS ha)
    obtain ⟨j,_,rfl⟩:=mem_image.mp (hTS hb)
    rw [hfg,hfg] at he
    exact congrArg g he
  have hU:U.card=4:=by rw [show U=T.image f from rfl,card_image_of_injOn hfinj,hT]
  let A:Finset (Fin 18):=univ.filter fun x=>f x∈U
  have hA:A.card=8:=by
    have hh:=card_eq_sum_card_fiberwise (f:=f) (s:=A) (t:=U) (by intro x hx;exact (mem_filter.mp hx).2)
    rw [hh]
    calc
      _=∑ i∈U,w i:=by
        apply sum_congr rfl
        intro i hi
        congr 1
        ext x
        simp only [A,w,mem_filter,mem_univ,true_and]
        exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hi,h⟩⟩
      _=8:=by simp [hwall,hU]
  have hAI:P.IsIndepSet (A:Set (Fin 18)):=by
    intro a ha b hb hab had
    obtain ⟨i,hi,hei⟩:=mem_image.mp (mem_filter.mp ha).2
    obtain ⟨j,hj,hej⟩:=mem_image.mp (mem_filter.mp hb).2
    change Q.Adj (f a) (f b) at had
    by_cases h:i=j
    · rw [←hei,←hej,h] at had
      exact Q.irrefl had
    · apply hI hi hj h
      change Q.Adj (f i) (f j)
      rwa [hei,hej]
  have H:=hα A hAI
  omega

def tcMask {n:Nat} (m:Nat) (i j:Fin n):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  decide (a<b) && m.testBit (b*(b-1)/2+a)

def tcModel {n:Nat} (m:Nat) (p:Fin n→Bool) (i j:Fin (n+1)):Bool:=
  if hi:i.val<n then
    if hj:j.val<n then tcMask m ⟨i.val,hi⟩ ⟨j.val,hj⟩ else p ⟨i.val,hi⟩
  else if hj:j.val<n then p ⟨j.val,hj⟩ else false

def tcBoolGood {n:Nat} (E:Fin n→Fin n→Bool):Prop:=
  (∀ i:Fin n,((univ:Finset (Fin n)).filter fun j=>E i j=true).card≤3) ∧
  (∀ i j k:Fin n,i<j→j<k→¬(E i j=true ∧ E i k=true ∧ E j k=true)) ∧
  (∀ i j k l:Fin n,i<j→j<k→k<l→¬(E i j=false ∧ E i k=false ∧ E i l=false ∧ E j k=false ∧ E j l=false ∧ E k l=false))

def tcPerm (n c:Nat) (i:Fin n):Fin n:=⟨(c/n^i.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def tcMasksTbl : List (List Nat) := [[0], [0], [0, 1], [0, 4, 6], [12, 30, 32, 44, 48, 56], [160, 224, 236, 368, 432, 496, 504, 672, 736], [1184, 3440, 5792, 6816, 7672, 7840, 7904, 13057, 14164, 14728, 15240, 17568, 20236, 22176, 25760], [104096, 244616, 255136, 382624, 414209, 477448, 747616, 844964, 1159504]]

def tcMasks (n:Nat):List Nat:=tcMasksTbl[n]?.getD []

def tcGood (n m:Nat) (p:Fin n→Bool) (a c:Nat):Prop:=
  a∈tcMasks (n+1) ∧ Function.Injective (tcPerm (n+1) c) ∧
  ∀ i j:Fin (n+1),tcModel m p i j=tcMask a (tcPerm (n+1) c i) (tcPerm (n+1) c j)

def tcValidDec {n:Nat} (E:Fin n→Fin n→Bool):Decidable (tcBoolGood E):=by unfold tcBoolGood;infer_instance

def tcValidB {n:Nat} (E:Fin n→Fin n→Bool):Bool:=@decide (tcBoolGood E) (tcValidDec E)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcValidB_true {n:Nat} (E:Fin n→Fin n→Bool) (h:tcBoolGood E):tcValidB E=true:=
  @decide_eq_true (tcBoolGood E) (tcValidDec E) h

def tcGoodDec (n m:Nat) (p:Fin n→Bool) (a c:Nat):Decidable (tcGood n m p a c):=by unfold tcGood Function.Injective;infer_instance

def tcGoodB (n m:Nat) (p:Fin n→Bool) (a c:Nat):Bool:=@decide (tcGood n m p a c) (tcGoodDec n m p a c)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcGoodB_sound (n m:Nat) (p:Fin n→Bool) (a c:Nat) (h:tcGoodB n m p a c=true):tcGood n m p a c:=
  @of_decide_eq_true (tcGood n m p a c) (tcGoodDec n m p a c) h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell0 :
  ∃ cert:Nat→Fin (2^0)→Nat×Nat,
    (tcMasks 0).all (fun m=>
      (List.finRange (2^0)).all (fun (b:Fin (2^0))=>
        !(tcValidB (tcModel m (fun i:Fin 0=>b.val.testBit i.val))) ||
        tcGoodB 0 m (fun i:Fin 0=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(0,0))]
  let cert (m:Nat) (b:Fin (2^0)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^0+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell1 :
  ∃ cert:Nat→Fin (2^1)→Nat×Nat,
    (tcMasks 1).all (fun m=>
      (List.finRange (2^1)).all (fun (b:Fin (2^1))=>
        !(tcValidB (tcModel m (fun i:Fin 1=>b.val.testBit i.val))) ||
        tcGoodB 1 m (fun i:Fin 1=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(0,2)),(1,(1,2))]
  let cert (m:Nat) (b:Fin (2^1)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^1+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell2 :
  ∃ cert:Nat→Fin (2^2)→Nat×Nat,
    (tcMasks 2).all (fun m=>
      (List.finRange (2^2)).all (fun (b:Fin (2^2))=>
        !(tcValidB (tcModel m (fun i:Fin 2=>b.val.testBit i.val))) ||
        tcGoodB 2 m (fun i:Fin 2=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(0,21)),(1,(4,19)),(2,(4,21)),(3,(6,21)),(4,(4,7)),(5,(6,11)),(6,(6,15))]
  let cert (m:Nat) (b:Fin (2^2)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^2+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell3 :
  ∃ cert:Nat→Fin (2^3)→Nat×Nat,
    (tcMasks 3).all (fun m=>
      (List.finRange (2^3)).all (fun (b:Fin (2^3))=>
        !(tcValidB (tcModel m (fun i:Fin 3=>b.val.testBit i.val))) ||
        tcGoodB 3 m (fun i:Fin 3=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(32,210)),(2,(32,216)),(3,(48,201)),(4,(32,228)),(5,(48,225)),(6,(48,228)),(7,(56,228)),(32,(32,120)),(33,(12,228)),(34,(48,156)),(35,(44,216)),(36,(48,180)),(37,(44,228)),(48,(48,57)),(49,(44,114)),(50,(44,120)),(51,(30,228)),(52,(56,180))]
  let cert (m:Nat) (b:Fin (2^3)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^3+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell4 :
  ∃ cert:Nat→Fin (2^4)→Nat×Nat,
    (tcMasks 4).all (fun m=>
      (List.finRange (2^4)).all (fun (b:Fin (2^4))=>
        !(tcValidB (tcModel m (fun i:Fin 4=>b.val.testBit i.val))) ||
        tcGoodB 4 m (fun i:Fin 4=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(192,(160,586)),(193,(224,714)),(194,(224,1022)),(195,(368,1398)),(196,(224,1102)),(197,(368,1478)),(200,(224,1210)),(202,(368,1790)),(204,(368,1830)),(480,(432,586)),(481,(496,294)),(482,(496,298)),(483,(504,1398)),(484,(496,486)),(488,(496,586)),(492,(504,1830)),(513,(160,2926)),(514,(160,2930)),(515,(224,2930)),(517,(672,2826)),(518,(672,2830)),(519,(736,2830)),(521,(672,2926)),(522,(672,2930)),(523,(736,2930)),(704,(672,586)),(705,(368,978)),(706,(368,1190)),(707,(236,2930)),(708,(736,1102)),(709,(496,1478)),(712,(736,1210)),(714,(496,1790)),(769,(224,2402)),(770,(672,1790)),(771,(368,2910)),(772,(672,1830)),(773,(368,2930)),(774,(432,2930)),(775,(496,2930)),(777,(736,2402)),(897,(736,1778)),(898,(736,1790)),(899,(496,2386)),(900,(736,1830)),(901,(496,2426)),(902,(496,2430)),(903,(504,2930))]
  let cert (m:Nat) (b:Fin (2^4)):Nat×Nat:=((rows.find? (fun r=>r.1==m*2^4+b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_0 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 160 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 160 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(1184,44790)),(3,(17568,40920)),(5,(17568,43140)),(7,(25760,41850)),(9,(17568,43680)),(11,(25760,42390)),(17,(17568,44790)),(21,(25760,44610)),(25,(25760,44790))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_1 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 224 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 224 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(17568,14980)),(2,(17568,15000)),(3,(13057,44300)),(5,(5792,30170)),(6,(5792,30180)),(7,(14728,44185)),(9,(5792,30710)),(10,(5792,30720)),(11,(14728,44725))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_2 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 236 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 236 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(0,(6816,7465)),(1,(7840,2975)),(2,(7840,3525)),(3,(7904,8530)),(4,(7840,5805)),(5,(7904,11860)),(8,(7840,6355)),(10,(7904,12770)),(16,(7840,7465)),(20,(7904,15050)),(24,(7904,15240))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_3 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 368 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 368 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(5792,12820)),(2,(5792,15000)),(3,(3440,44790)),(4,(25760,6025)),(5,(14728,17680)),(6,(14728,19860)),(7,(20236,43350)),(9,(7840,21855)),(18,(7840,22950))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_4 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 432 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 432 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(13057,15240)),(3,(14728,26310)),(5,(14728,26340)),(7,(15240,26340)),(9,(14728,29670)),(17,(14728,30750)),(25,(15240,30750))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_5 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 496 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 496 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(14728,7425)),(2,(22176,15000)),(3,(20236,30300)),(4,(22176,15060)),(5,(20236,30390)),(6,(15240,19860)),(7,(14164,44400)),(9,(7904,30710))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_6 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 504 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 504 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(15240,7425)),(2,(15240,7435)),(3,(14164,15140)),(4,(15240,7465)),(5,(14164,15230)),(6,(14164,15240)),(7,(7672,44790))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_7 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 672 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 672 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(17568,30710)),(3,(5792,43680)),(5,(5792,44790)),(6,(6816,44790)),(7,(7840,44790)),(9,(25760,36085)),(11,(22176,43680)),(17,(25760,38305)),(21,(22176,44790))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5_8 :
  ∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel 736 (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 736 (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(25760,22935)),(2,(25760,22950)),(3,(14728,38245)),(5,(7840,38125)),(6,(7840,38130)),(7,(7904,44790)),(9,(22176,30710)),(10,(22176,30720)),(11,(15240,44725))]
  let cert (b:Fin (2^5)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell5 :
  ∃ cert:Nat→Fin (2^5)→Nat×Nat,
    (tcMasks 5).all (fun m=>
      (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel m (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 m (fun i:Fin 5=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  classical
  have H:∀ m∈tcMasks 5,∃ cert:Fin (2^5)→Nat×Nat,
    (List.finRange (2^5)).all (fun (b:Fin (2^5))=>
        !(tcValidB (tcModel m (fun i:Fin 5=>b.val.testBit i.val))) ||
        tcGoodB 5 m (fun i:Fin 5=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
    intro m hm
    change m∈[160, 224, 236, 368, 432, 496, 504, 672, 736] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tcCell5_0
    · exact tcCell5_1
    · exact tcCell5_2
    · exact tcCell5_3
    · exact tcCell5_4
    · exact tcCell5_5
    · exact tcCell5_6
    · exact tcCell5_7
    · exact tcCell5_8
  let cert (m:Nat) (b:Fin (2^5)):Nat×Nat:=if h:m∈tcMasks 5 then (Classical.choose (H m h)) b else (0,0)
  refine ⟨cert,List.all_eq_true.mpr ?_⟩
  intro m hm
  simpa [cert,hm] using Classical.choose_spec (H m hm)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_0 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 1184 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 1184 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_1 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 3440 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 3440 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(9,(255136,76599)),(18,(255136,82797)),(36,(255136,111735))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_2 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 5792 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 5792 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(104096,800667)),(6,(477448,298389)),(7,(1159504,766851)),(9,(477448,328647)),(11,(1159504,782145))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_3 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 6816 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 6816 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(414209,232029)),(3,(477448,390915)),(5,(477448,399231)),(7,(747616,495621)),(9,(477448,443919)),(11,(747616,525609)),(17,(477448,452277)),(21,(747616,536025)),(33,(477448,467271)),(41,(747616,580419)),(49,(747616,584577))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_4 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 7672 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 7672 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_5 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 7840 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 7840 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(477448,114327)),(3,(1159504,459999)),(5,(1159504,464325)),(6,(747616,193095)),(7,(844964,795291)),(9,(255136,580371)),(11,(382624,577977)),(17,(255136,584571)),(21,(382624,584277))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_6 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 7904 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 7904 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(1,(747616,113985)),(2,(747616,114003)),(3,(844964,75213)),(5,(382624,317187)),(6,(382624,317199)),(7,(244616,670041)),(9,(382624,347469)),(10,(382624,347481)),(11,(244616,699735))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_7 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 13057 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 13057 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_8 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 14164 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 14164 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(244616,94419))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_9 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 14728 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 14728 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(1159504,343431)),(5,(1159504,343599)),(7,(844964,522033))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_10 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 15240 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 15240 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(844964,349539)),(5,(844964,349665)),(7,(244616,800667))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_11 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 17568 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 17568 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(414209,799899)),(7,(477448,799695)),(11,(477448,800577))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_12 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 20236 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 20236 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(5,(382624,75423)),(10,(382624,76623))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_13 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 22176 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 22176 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(1159504,584535)),(6,(747616,435183)),(7,(382624,785961)),(9,(747616,465159)),(11,(382624,800667))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6_14 :
  ∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel 25760 (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 25760 (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
  let rows:List (Nat×(Nat×Nat)):=[(3,(477448,694947)),(5,(477448,697173)),(7,(255136,800667)),(11,(747616,798519)),(21,(747616,800661))]
  let cert (b:Fin (2^6)):Nat×Nat:=((rows.find? (fun r=>r.1==b.val)).getD (0,0,0)).2
  exact ⟨cert,by decide⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCell6 :
  ∃ cert:Nat→Fin (2^6)→Nat×Nat,
    (tcMasks 6).all (fun m=>
      (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel m (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 m (fun i:Fin 6=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
  classical
  have H:∀ m∈tcMasks 6,∃ cert:Fin (2^6)→Nat×Nat,
    (List.finRange (2^6)).all (fun (b:Fin (2^6))=>
        !(tcValidB (tcModel m (fun i:Fin 6=>b.val.testBit i.val))) ||
        tcGoodB 6 m (fun i:Fin 6=>b.val.testBit i.val) (cert b).1 (cert b).2)=true:=by
    intro m hm
    change m∈[1184, 3440, 5792, 6816, 7672, 7840, 7904, 13057, 14164, 14728, 15240, 17568, 20236, 22176, 25760] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tcCell6_0
    · exact tcCell6_1
    · exact tcCell6_2
    · exact tcCell6_3
    · exact tcCell6_4
    · exact tcCell6_5
    · exact tcCell6_6
    · exact tcCell6_7
    · exact tcCell6_8
    · exact tcCell6_9
    · exact tcCell6_10
    · exact tcCell6_11
    · exact tcCell6_12
    · exact tcCell6_13
    · exact tcCell6_14
  let cert (m:Nat) (b:Fin (2^6)):Nat×Nat:=if h:m∈tcMasks 6 then (Classical.choose (H m h)) b else (0,0)
  refine ⟨cert,List.all_eq_true.mpr ?_⟩
  intro m hm
  simpa [cert,hm] using Classical.choose_spec (H m hm)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcTransition (n:Nat) (hn:n≤6) (m:Nat) (hm:m∈tcMasks n) (b:Fin (2^n))
    (h:tcBoolGood (tcModel m (fun i:Fin n=>b.val.testBit i.val))):
    ∃ a∈tcMasks (n+1),∃ e:Fin (n+1)≃Fin (n+1),
      ∀ i j,tcModel m (fun z:Fin n=>b.val.testBit z.val) i j=tcMask a (e i) (e j):=by
  have H:∀ n:Fin 7,∃ cert:Nat→Fin (2^n.val)→Nat×Nat,
    (tcMasks n.val).all (fun m=>
      (List.finRange (2^n.val)).all (fun (b:Fin (2^n.val))=>
        !(tcValidB (tcModel m (fun i:Fin n.val=>b.val.testBit i.val))) ||
        tcGoodB n.val m (fun i:Fin n.val=>b.val.testBit i.val) (cert m b).1 (cert m b).2))=true:=by
    intro n
    fin_cases n
    · exact tcCell0
    · exact tcCell1
    · exact tcCell2
    · exact tcCell3
    · exact tcCell4
    · exact tcCell5
    · exact tcCell6
  obtain ⟨c,hc⟩:=H ⟨n,by omega⟩
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp hc _ hm) b (by simp)
  have hv:=tcValidB_true _ h
  rw [hv] at hh
  simp at hh
  obtain ⟨ha,hi,hiso⟩:=tcGoodB_sound n m _ _ _ hh
  exact ⟨(c m b).1,ha,Equiv.ofBijective (tcPerm (n+1) (c m b).2) (Finite.injective_iff_bijective.mp hi),hiso⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcInducedProps {n m:Nat} (Q:SimpleGraph (Fin n)) (g:Fin m↪Fin n)
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤3)
    (hd:∀ i,Q.degree i≤3):
    (Q.comap g).CliqueFree 3 ∧
    (∀ A:Finset (Fin m),(Q.comap g).IsIndepSet (A:Set (Fin m))→A.card≤3) ∧
    ∀ i,(Q.comap g).degree i≤3:=by
  classical
  refine ⟨SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) g).isContained ht,?_,?_⟩
  · intro A hA
    have hI:Q.IsIndepSet (A.map g:Set (Fin n)):=by
      intro x hx y hy hne had
      obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
      exact hA hi hj (fun he=>hne (congrArg g he)) had
    have H:=hα _ hI
    rwa [card_map] at H
  · intro i
    have hsub:((Q.comap g).neighborFinset i).map g⊆Q.neighborFinset (g i):=by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
      exact (Q.mem_neighborFinset _ _).mpr (((Q.comap g).mem_neighborFinset _ _).mp hj)
    have hle:=card_le_card hsub
    rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hle
    exact hle.trans (hd _)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcGood_of_model {n:Nat} (Q:SimpleGraph (Fin n)) (E:Fin n→Fin n→Bool) (g:Fin n↪Fin n)
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤3)
    (hd:∀ i,Q.degree i≤3)
    (hmodel:∀ i j,E i j=true↔Q.Adj (g i) (g j)):tcBoolGood E:=by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i
    let T:Finset (Fin n):=univ.filter fun j=>E i j=true
    have hsub:T.map g⊆Q.neighborFinset (g i):=by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
      exact (Q.mem_neighborFinset _ _).mpr ((hmodel _ _).mp (mem_filter.mp hj).2)
    have hh:=card_le_card hsub
    rw [card_map,card_neighborFinset_eq_degree] at hh
    exact hh.trans (hd _)
  · intro i j k hij hjk h
    exact Q.isIndepSet_neighborSet_of_triangleFree ht _ ((hmodel _ _).mp h.1) ((hmodel _ _).mp h.2.1) (g.injective.ne hjk.ne) ((hmodel _ _).mp h.2.2)
  · intro i j k l hij hjk hkl h
    let T:Finset (Fin n):={i,j,k,l}
    have hT:T.card=4:=by simp [T,hij.ne,hjk.ne,hkl.ne,(hij.trans hjk).ne,(hjk.trans hkl).ne,(hij.trans (hjk.trans hkl)).ne]
    have hI:Q.IsIndepSet (T.map g:Set (Fin n)):=by
      intro u hu v hv hne had
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hu
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hv
      have hab:a≠b:=fun he=>hne (congrArg g he)
      have he: E a b=true:=(hmodel _ _).mpr had
      have he': E b a=true:=(hmodel _ _).mpr had.symm
      simp only [T,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
      all_goals first | exact hab rfl |
        exact Bool.noConfusion (he.symm.trans h.1) | exact Bool.noConfusion (he.symm.trans h.2.1) |
        exact Bool.noConfusion (he.symm.trans h.2.2.1) | exact Bool.noConfusion (he.symm.trans h.2.2.2.1) |
        exact Bool.noConfusion (he.symm.trans h.2.2.2.2.1) | exact Bool.noConfusion (he.symm.trans h.2.2.2.2.2) |
        exact Bool.noConfusion (he'.symm.trans h.1) | exact Bool.noConfusion (he'.symm.trans h.2.1) |
        exact Bool.noConfusion (he'.symm.trans h.2.2.1) | exact Bool.noConfusion (he'.symm.trans h.2.2.2.1) |
        exact Bool.noConfusion (he'.symm.trans h.2.2.2.2.1) | exact Bool.noConfusion (he'.symm.trans h.2.2.2.2.2)
    have H:=hα _ hI
    rw [card_map,hT] at H
    omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcTagBound : ∀ (k:Fin 7) (p:Fin 6→Bool),(∀ i:Fin 6,k.val≤ i.val→p i=false)→d6Tag p<2^k.val:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem tcCover (n:Nat) (hn:n≤7) (Q:SimpleGraph (Fin n))
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤3)
    (hd:∀ i,Q.degree i≤3):
    ∃ m∈tcMasks n,∃ e:Fin n≃Fin n,∀ i j,Q.Adj i j↔tcMask m (e i) (e j)=true:=by
  classical
  induction n with
  | zero =>
    refine ⟨0,by decide,Equiv.refl _,?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    let f:Fin n↪Fin (n+1):=Fin.castAddEmb 1
    let Q0:=Q.comap f
    obtain ⟨ht0,hα0,hd0⟩:=tcInducedProps Q f ht hα hd
    obtain ⟨m,hm,e,he⟩:=ih (by omega) Q0 ht0 hα0 hd0
    let a (i:Fin n):Fin (n+1):=f (e.symm i)
    let z (_:Fin 1):Fin (n+1):=Fin.last n
    have hai:Function.Injective a:=f.injective.comp e.symm.injective
    have haz (i:Fin n) (j:Fin 1):a i≠z j:=by
      intro hh
      have H:=congrArg Fin.val hh
      change (e.symm i).val=n at H
      omega
    let g:Fin (n+1)↪Fin (n+1):=⟨Fin.append a z,Fin.append_injective_iff.mpr ⟨hai,fun i j _=>Subsingleton.elim i j,haz⟩⟩
    let p (i:Fin n):Bool:=decide (Q.Adj (a i) (Fin.last n))
    have hga (i:Fin n):g (Fin.castAdd 1 i)=a i:=by simp [g]
    have hgz (i:Fin 1):g (Fin.natAdd n i)=Fin.last n:=by simp [g,z]
    have hmodel (i j:Fin (n+1)):tcModel m p i j=true↔Q.Adj (g i) (g j):=by
      unfold tcModel
      by_cases hi:i.val<n <;> by_cases hj:j.val<n
      · simp only [dif_pos hi,dif_pos hj]
        let u:Fin n:=⟨i.val,hi⟩
        let v:Fin n:=⟨j.val,hj⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change tcMask m u v=true↔Q.Adj (g i) (g j)
        have gu:g i=a u:=by rw [hie,hga]
        have gv:g j=a v:=by rw [hje,hga]
        rw [gu,gv]
        have H:=he (e.symm u) (e.symm v)
        rw [e.apply_symm_apply,e.apply_symm_apply] at H
        exact H.symm
      · simp only [dif_pos hi,dif_neg hj]
        let u:Fin n:=⟨i.val,hi⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.natAdd n (0:Fin 1):=Fin.ext (by change j.val=n;have := j.isLt;omega)
        change p u=true↔Q.Adj (g i) (g j)
        have gu:g i=a u:=by rw [hie,hga]
        have gv:g j=Fin.last n:=by rw [hje,hgz]
        rw [gu,gv]
        change decide (Q.Adj (a u) (Fin.last n))=true↔Q.Adj (a u) (Fin.last n)
        simp only [decide_eq_true_eq]
      · simp only [dif_neg hi,dif_pos hj]
        let v:Fin n:=⟨j.val,hj⟩
        have hie:i=Fin.natAdd n (0:Fin 1):=Fin.ext (by change i.val=n;have := i.isLt;omega)
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change p v=true↔Q.Adj (g i) (g j)
        have gu:g i=Fin.last n:=by rw [hie,hgz]
        have gv:g j=a v:=by rw [hje,hga]
        rw [gu,gv]
        change decide (Q.Adj (a v) (Fin.last n))=true↔Q.Adj (Fin.last n) (a v)
        simp only [decide_eq_true_eq];exact Q.adj_comm _ _
      · simp only [dif_neg hi,dif_neg hj,Bool.false_eq_true,false_iff]
        have he:i=j:=Fin.ext (by omega)
        rw [he]
        exact Q.irrefl
    have hgood:=tcGood_of_model Q (tcModel m p) g ht hα hd hmodel
    let p6 (j:Fin 6):Bool:=if h:j.val<n then p ⟨j.val,h⟩ else false
    let b0:Fin (2^n):=⟨d6Tag p6,tcTagBound ⟨n,by omega⟩ p6 (fun j hj=>by change n≤j.val at hj; exact dif_neg (not_lt_of_ge hj))⟩
    have hp:(fun i:Fin n=>b0.val.testBit i.val)=p:=by
      funext i
      have H:=d6TagBit p6 ⟨i.val,by omega⟩
      simpa [b0,p6,i.isLt] using H
    have hgood' : tcBoolGood (tcModel m (fun i:Fin n=>b0.val.testBit i.val)):=by rw [hp];exact hgood
    obtain ⟨b,hb,e',he'⟩:=tcTransition n (by omega) m hm b0 hgood'
    rw [hp] at he'
    let G:Fin (n+1)≃Fin (n+1):=Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
    refine ⟨b,hb,G.symm.trans e',?_⟩
    intro i j
    have H:=hmodel (G.symm i) (G.symm j)
    have hi:g (G.symm i)=i:=G.apply_symm_apply i
    have hj:g (G.symm j)=j:=G.apply_symm_apply j
    rw [hi,hj,he'] at H
    exact H.symm

def heavyWeight {n:Nat} (w:Fin n→Bool) (i:Fin n):Nat:=if w i then 3 else 2

def heavySet {n:Nat} (s:Fin (2^n)):Finset (Fin n):=univ.filter fun i=>s.val.testBit i.val

def heavyBad {n:Nat} (m:Nat) (w:Fin n→Bool) (s:Fin (2^n)):Prop:=
  (∀ i j:Fin n,i∈heavySet s→j∈heavySet s→tcMask m i j=false) ∧
  7<∑ i∈heavySet s,heavyWeight w i

def heavyBadDec {n:Nat} (m:Nat) (w:Fin n→Bool) (s:Fin (2^n)):Decidable (heavyBad m w s):=by unfold heavyBad;infer_instance

def heavyBadB {n:Nat} (m:Nat) (w:Fin n→Bool) (s:Fin (2^n)):Bool:=@decide (heavyBad m w s) (heavyBadDec m w s)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem heavyBound6 :
  ∀ m∈tcMasks 6, ∀ w:Fin 6→Bool, 17≤∑ i:Fin 6,heavyWeight w i →
    ∃ s:Fin 64,heavyBadB m w s=true:=by
  intro m hm
  simp [tcMasks,tcMasksTbl] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem heavyBound7 :
  ∀ m∈tcMasks 7, ∀ w:Fin 7→Bool, 18≤∑ i:Fin 7,heavyWeight w i →
    ∃ s:Fin 128,heavyBadB m w s=true:=by
  intro m hm
  simp [tcMasks,tcMasksTbl] at hm
  rcases hm with h|h|h|h|h|h|h|h|h <;> subst m <;> decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem heavyGraph6or7 (n:Nat) (hn: n=6 ∨ n=7)
    (Q:SimpleGraph (Fin n)) (ht:Q.CliqueFree 3)
    (w:Fin n→Nat) (hw:∀ i,2≤w i ∧ w i≤3)
    (hW:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7):
    (∑ i:Fin n,w i)<n+11:=by
  classical
  have hα (A:Finset (Fin n)) (hI:Q.IsIndepSet (A:Set (Fin n))):A.card≤3:=by
    have H:=hW A hI
    have h2:2*A.card≤∑ i∈A,w i:=by
      simpa [Nat.mul_comm] using (sum_le_sum (s:=A) (fun i _=> (hw i).1))
    omega
  have hd (i:Fin n):Q.degree i≤3:=by
    rw [←card_neighborFinset_eq_degree]
    apply hα
    simpa using (Q.isIndepSet_neighborSet_of_triangleFree ht i)
  obtain ⟨m,hm,e,he⟩:=tcCover n (by omega) Q ht hα hd
  let W (i:Fin n):Bool:=decide (w (e.symm i)=3)
  have hWw (i:Fin n):heavyWeight W i=w (e.symm i):=by
    have h:=hw (e.symm i)
    unfold heavyWeight W
    by_cases hh:w (e.symm i)=3 <;> simp [hh] <;> omega
  by_contra! hsum
  have hsum' : n+11≤∑ i:Fin n,heavyWeight W i:=by
    simp only [hWw]
    rw [Equiv.sum_comp e.symm w]
    exact hsum
  have bad:∃ s:Fin (2^n),heavyBadB m W s=true:=by
    rcases hn with h|h
    · subst n
      exact heavyBound6 m hm W hsum'
    · subst n
      exact heavyBound7 m hm W hsum'
  obtain ⟨s,hs⟩:=bad
  have hs':heavyBad m W s:=@of_decide_eq_true _ (heavyBadDec m W s) hs
  let A:Finset (Fin n):=(heavySet s).map e.symm.toEmbedding
  have hAI:Q.IsIndepSet (A:Set (Fin n)):=by
    intro i hi j hj hne had
    obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
    obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
    have hh:= (he _ _).mp had
    change tcMask m (e (e.symm a)) (e (e.symm b))=true at hh
    rw [e.apply_symm_apply,e.apply_symm_apply] at hh
    exact Bool.noConfusion (hh.symm.trans (hs'.1 a b ha hb))
  have H:=hW A hAI
  have hEq:(∑ i∈A,w i)=∑ i∈heavySet s,heavyWeight W i:=by
    simp [A,sum_map,hWw]
  rw [hEq] at H
  exact Nat.not_lt_of_ge H hs'.2


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem sevenCoreLowerEight (n:Nat) (Q:SimpleGraph (Fin n)) (ht:Q.CliqueFree 3)
    (w:Fin n→Nat) (hw:∀ i,1≤w i ∧ w i≤3) (hsum:∑ i:Fin n,w i=18)
    (hW:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→(∑ i∈A,w i)≤7):
    8≤n:=by
  classical
  by_contra! hn
  let A:Finset (Fin n):=univ.filter fun i=>2≤w i
  let B:Finset (Fin n):=univ\A
  let m:=A.card
  have hB:B.card=n-m:=by simp [B,m,card_sdiff_of_subset (subset_univ _)]
  have hm:m≤n:=by
    simpa [m] using (card_le_card (subset_univ A))
  have hBw (i:Fin n) (hi:i∈B):w i=1:=by
    have hna:i∉A:=(mem_sdiff.mp hi).2
    have h:=hw i
    simp [A] at hna
    omega
  have hBs:(∑ i∈B,w i)=B.card:=by simp [sum_congr rfl hBw]
  have hdis:Disjoint A B:=disjoint_sdiff
  have hun:A∪B=univ:=by simp [B]
  have hAs:(∑ i∈A,w i)=18-B.card:=by
    rw [←hun,sum_union hdis,hBs] at hsum
    omega
  have hAup:(∑ i∈A,w i)≤3*m:=by
    calc
      _≤∑ i∈A,(3:Nat):=sum_le_sum fun i _=>(hw i).2
      _=3*m:=by simp [m,Nat.mul_comm]
  have hmlo : 6 ≤ m :=by omega
  have hmc : m=6 ∨ m=7 :=by omega
  let E:Fin m≃ A:= (finCongr (show m=Fintype.card ↥A from by simp [m])).trans (Fintype.equivFin A).symm
  let g:Fin m↪Fin n:=E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let V:=Q.comap g
  let W:Fin m→Nat:=w∘g
  have hgA (i:Fin m):g i∈A:=(E i).2
  have hW' (i:Fin m):2≤W i∧W i≤3:=⟨(mem_filter.mp (hgA i)).2,(hw _).2⟩
  have hV:V.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) g).isContained ht
  have hWI (C:Finset (Fin m)) (hC:V.IsIndepSet (C:Set (Fin m))): (∑ i∈C,W i)≤7:=by
    have hI:Q.IsIndepSet (C.map g:Set (Fin n)):=by
      intro i hi j hj hne had
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
      exact hC ha hb (fun he=>hne (congrArg g he)) had
    simpa [sum_map,W] using hW _ hI
  have hmap:(univ:Finset (Fin m)).map g=A:=by
    ext i
    constructor
    · intro hi
      obtain ⟨x,_,rfl⟩:=mem_map.mp hi
      exact hgA _
    · intro hi
      refine mem_map.mpr ⟨E.symm ⟨i,hi⟩,mem_univ _,?_⟩
      change (E (E.symm ⟨i,hi⟩)).val=i
      simp
  have hEq:(∑ i:Fin m,W i)=∑ i∈A,w i:=by
    rw [←hmap,sum_map]
    rfl
  have H:=heavyGraph6or7 m hmc V hV W hW' hWI
  rw [hEq,hAs,hB] at H
  omega

def wcW (W:List Nat) (i:Fin W.length):Nat:=W[i.val]?.getD 0

def wcSet (n s:Nat):Finset (Fin n):=univ.filter fun i=>s.testBit i.val

def wcInd (n m s:Nat):Prop:=∀ i j:Fin n,i∈wcSet n s→j∈wcSet n s→tcMask m i j=false

def wcIndDec (n m s:Nat):Decidable (wcInd n m s):=by unfold wcInd;infer_instance

def wcIndB (n m s:Nat):Bool:=@decide (wcInd n m s) (wcIndDec n m s)

def wcHigh (W:List Nat) (m a t:Nat):Prop:=wcInd W.length m t ∧ 7< (∑ i∈wcSet W.length t,wcW W i)+a

def wcHighDec (W:List Nat) (m a t:Nat):Decidable (wcHigh W m a t):=by unfold wcHigh; exact @instDecidableAnd _ _ (wcIndDec ..) (inferInstance)

def wcHighB (W:List Nat) (m a t:Nat):Bool:=@decide (wcHigh W m a t) (wcHighDec W m a t)

def wcGuard (n m p:Nat) (T:List Nat):Bool:=
  wcIndB n m p && T.all (fun t => (p &&& t) != 0)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcGuardActual (W:List Nat) (m a p:Nat) (T:List Nat)
    (Q:SimpleGraph (Fin (W.length+1))) (ht:Q.CliqueFree 3)
    (w:Fin (W.length+1)→Nat)
    (hW:∀ A:Finset (Fin (W.length+1)),Q.IsIndepSet (A:Set (Fin (W.length+1)))→(∑ i∈A,w i)≤7)
    (hprev:∀ i:Fin W.length,w (Fin.castAdd 1 i)=wcW W i)
    (hlast:w (Fin.last W.length)=a)
    (hmodel:∀ i j:Fin (W.length+1),tcModel m (fun i:Fin W.length=>p.testBit i.val) i j=true↔Q.Adj i j)
    (hT:∀ t∈T,wcHighB W m a t=true):wcGuard W.length m p T=true:=by
  classical
  let n:=W.length
  let g:Fin n↪Fin (n+1):=Fin.castAddEmb 1
  have he (i j:Fin n):tcMask m i j=true↔Q.Adj (g i) (g j):=by
    have hi:i.val<W.length:=i.isLt
    have hj:j.val<W.length:=j.isLt
    simpa [tcModel,g,hi,hj] using hmodel (g i) (g j)
  have hp (i:Fin n):p.testBit i.val=true↔Q.Adj (g i) (Fin.last n):=by
    have hi:i.val<W.length:=i.isLt
    have hn:¬n<W.length:=by simp [n]
    simpa [tcModel,g,hi,hn] using hmodel (g i) (Fin.last n)
  unfold wcGuard
  rw [Bool.and_eq_true]
  constructor
  · apply @decide_eq_true _ (wcIndDec ..)
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro h
    have hi':p.testBit i.val=true:=(mem_filter.mp hi).2
    have hj':p.testBit j.val=true:=(mem_filter.mp hj).2
    have had:Q.Adj (g i) (g j):=(he i j).mp h
    exact Q.isIndepSet_neighborSet_of_triangleFree ht (Fin.last n) ((hp i).mp hi').symm ((hp j).mp hj').symm had.ne had
  · apply List.all_eq_true.mpr
    intro t htT
    have HH:wcHigh W m a t:=@of_decide_eq_true _ (wcHighDec ..) (hT t htT)
    apply bne_iff_ne.mpr
    intro hz
    let S:Finset (Fin n):=wcSet n t
    let A:Finset (Fin (n+1)):=insert (Fin.last n) (S.map g)
    have hnew:Fin.last n∉S.map g:=by
      intro hx
      obtain ⟨i,_,hi⟩:=mem_map.mp hx
      have H:=congrArg Fin.val hi
      change i.val=n at H
      omega
    have hcross (i:Fin n) (hi:i∈S):¬Q.Adj (g i) (Fin.last n):=by
      intro h
      have h1: p.testBit i.val=true:=(hp i).mpr h
      have h2: t.testBit i.val=true:=(mem_filter.mp hi).2
      have H:=congrArg (fun x:Nat=>x.testBit i.val) hz
      simp [Nat.testBit_and,h1,h2] at H
    have hAI:Q.IsIndepSet (A:Set (Fin (n+1))) :=by
      intro i hi j hj hne had
      rcases mem_insert.mp hi with rfl|hi
      · rcases mem_insert.mp hj with rfl|hj
        · exact hne rfl
        · obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
          exact hcross b hb had.symm
      · obtain ⟨b,hb,rfl⟩:=mem_map.mp hi
        rcases mem_insert.mp hj with rfl|hj
        · exact hcross b hb had
        · obtain ⟨c,hc,rfl⟩:=mem_map.mp hj
          exact Bool.noConfusion (((he b c).mpr had).symm.trans (HH.1 b c hb hc))
    have H:=hW A hAI
    rw [show A=insert (Fin.last n) (S.map g) from rfl,sum_insert hnew,sum_map] at H
    simp only [g,Fin.castAddEmb_apply,hprev,hlast,S,n] at H
    have hbad:=HH.2
    omega

def wcNextW (W:List Nat) (a:Nat) (i:Fin (W.length+1)):Nat:=if i.val<W.length then W[i.val]?.getD 0 else a

def wcGood (W:List Nat) (a m p b c:Nat) : Prop :=
  Function.Injective (tcPerm (W.length+1) c) ∧
  (∀ i:Fin (W.length+1),wcNextW W a i=wcNextW W a (tcPerm (W.length+1) c i)) ∧
  ∀ i j:Fin (W.length+1),tcModel m (fun i:Fin W.length=>p.testBit i.val) i j=
    tcMask b (tcPerm (W.length+1) c i) (tcPerm (W.length+1) c j)

def wcGoodDec (W:List Nat) (a m p b c:Nat):Decidable (wcGood W a m p b c):=by unfold wcGood Function.Injective;infer_instance

def wcGoodB (W:List Nat) (a m p b c:Nat):Bool:=@decide (wcGood W a m p b c) (wcGoodDec ..)

def wcCert (R:List (Nat×Nat×Nat)) (p:Nat):Nat×Nat:=((R.find? fun r=>r.1==p).getD (0,0,0)).2

def wcCell (W:List Nat) (a m:Nat) (targets T:List Nat) (R:List (Nat×Nat×Nat)):Prop:=
  T.all (wcHighB W m a)=true ∧
  (List.range (2^W.length)).all (fun p => !wcGuard W.length m p T ||
      (targets.contains (wcCert R p).1 && wcGoodB W a m p (wcCert R p).1 (wcCert R p).2))=true


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCellSound (W:List Nat) (a m:Nat) (targets T:List Nat) (R:List (Nat×Nat×Nat))
    (h:wcCell W a m targets T R)
    (p:Fin (2^W.length))
    (hp:wcGuard W.length m p.val T=true):
    ∃ b∈targets,∃ (e:Fin (W.length+1)≃Fin (W.length+1)),
      (∀ i,wcNextW W a i=wcNextW W a (e i)) ∧
      ∀ i j,tcModel m (fun i:Fin W.length=>p.val.testBit i.val) i j=tcMask b (e i) (e j):=by
  have hh:=List.all_eq_true.mp h.2 p.val (List.mem_range.mpr p.isLt)
  simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  have hh':wcGood W a m p.val (wcCert R p.val).1 (wcCert R p.val).2:=@of_decide_eq_true _ (wcGoodDec ..) hh.2
  obtain ⟨hi,hw,he⟩:=hh'
  refine ⟨(wcCert R p.val).1, List.contains_iff_mem.mp hh.1, Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi), hw, he⟩

def wcTag8 (p:Fin 8→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+
  (if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcTag8Bit : ∀ p:Fin 8→Bool,∀ i:Fin 8,(wcTag8 p).testBit i.val=p i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcTag8Bound : ∀ (k:Fin 9) (p:Fin 8→Bool),(∀ i:Fin 8,k.val ≤ i.val → p i=false)→wcTag8 p<2^k.val:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcTagExists (n:Nat) (hn:n≤8) (p:Fin n→Bool):
    ∃ b:Fin (2^n),∀ i:Fin n,b.val.testBit i.val=p i:=by
  let q (i:Fin 8):Bool:=if h:i.val<n then p ⟨i.val,h⟩ else false
  let b:Fin (2^n):=⟨wcTag8 q,wcTag8Bound ⟨n,by omega⟩ q (fun j hj=>by change n≤j.val at hj;exact dif_neg (not_lt_of_ge hj))⟩
  refine ⟨b,?_⟩
  intro i
  have H:=wcTag8Bit q ⟨i.val,by omega⟩
  simpa [b,q,i.isLt] using H

def wcCoverProp (W:List Nat) (M:List Nat):Prop:=
  ∀ (Q:SimpleGraph (Fin W.length)) (ht:Q.CliqueFree 3),
    (∀ A:Finset (Fin W.length),Q.IsIndepSet (A:Set (Fin W.length))→(∑ i∈A,wcW W i)≤7) →
    ∃ m∈M,∃ e:Fin W.length≃Fin W.length,
      (∀ i,wcW W i=wcW W (e i)) ∧ ∀ i j,Q.Adj i j↔tcMask m (e i) (e j)=true

def wcStepProp (W:List Nat) (a:Nat) (M N:List Nat):Prop:=
  ∀ m∈M,∃ T:List Nat,∃ R:List (Nat×Nat×Nat),wcCell W a m N T R


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCoverZero:wcCoverProp [] [0]:=by
  intro Q ht hW
  refine ⟨0,by simp,Equiv.refl _,?_⟩
  exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCoverStep (W:List Nat) (a:Nat) (M N:List Nat) (hn:W.length≤8)
    (hPrev:wcCoverProp W M) (hStep:wcStepProp W a M N):
    wcCoverProp (W++[a]) N:=by
  classical
  let n:=W.length
  have hlen:(W++[a]).length=n+1:=by simp [n]
  intro Q ht hW
  let g0:Fin (n+1)≃Fin (W++[a]).length:=finCongr hlen.symm
  let V:=Q.comap g0.toEmbedding
  have htV:V.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) g0.toEmbedding).isContained ht
  have hgw (i:Fin (n+1)):wcW (W++[a]) (g0 i)=wcNextW W a i:=by
    unfold wcW wcNextW
    change (W++[a])[i.val]?.getD 0 = _
    by_cases hi:i.val<W.length
    · rw [if_pos hi,List.getElem?_append_left hi]
    · have he:i.val=W.length:=by have hh:=i.isLt;change i.val<W.length+1 at hh;omega
      rw [if_neg hi,List.getElem?_append_right (by omega),he,Nat.sub_self]
      rfl
  have hWV (A:Finset (Fin (n+1))) (hI:V.IsIndepSet (A:Set (Fin (n+1)))) :
      (∑ i∈A,wcNextW W a i)≤7:=by
    have hI':Q.IsIndepSet (A.map g0.toEmbedding:Set (Fin (W++[a]).length)):=by
      intro i hi j hj hne had
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hi
      obtain ⟨c,hc,rfl⟩:=mem_map.mp hj
      exact hI hb hc (fun he=>hne (congrArg g0 he)) had
    simpa [sum_map,hgw] using hW _ hI'
  let f:Fin n↪Fin (n+1):=Fin.castAddEmb 1
  let Q0:=V.comap f
  have ht0:Q0.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=V) f).isContained htV
  have hfW (i:Fin n):wcNextW W a (f i)=wcW W i:=by
    have hi:i.val<W.length:=i.isLt
    simp [wcNextW,wcW,f,hi]
  have hW0 (A:Finset (Fin n)) (hI:Q0.IsIndepSet (A:Set (Fin n))):
      (∑ i∈A,wcW W i)≤7:=by
    have hI':V.IsIndepSet (A.map f:Set (Fin (n+1))):=by
      intro i hi j hj hne had
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hi
      obtain ⟨c,hc,rfl⟩:=mem_map.mp hj
      exact hI hb hc (fun he=>hne (congrArg f he)) had
    simpa [sum_map,hfW] using hWV _ hI'
  obtain ⟨m,hm,e,hew,he⟩:=hPrev Q0 ht0 hW0
  let a0 (i:Fin n):Fin (n+1):=f (e.symm i)
  let z (_:Fin 1):Fin (n+1):=Fin.last n
  have hai:Function.Injective a0:=f.injective.comp e.symm.injective
  have haz (i:Fin n) (j:Fin 1):a0 i≠z j:=by
    intro hh
    have H:=congrArg Fin.val hh
    change (e.symm i).val=n at H
    omega
  let g:Fin (n+1)↪Fin (n+1):=⟨Fin.append a0 z,Fin.append_injective_iff.mpr ⟨hai,fun i j _=>Subsingleton.elim i j,haz⟩⟩
  let p (i:Fin n):Bool:=decide (V.Adj (a0 i) (Fin.last n))
  have hga (i:Fin n):g (Fin.castAdd 1 i)=a0 i:=by simp [g]
  have hgz (i:Fin 1):g (Fin.natAdd n i)=Fin.last n:=by simp [g,z]
  have hmodel (i j:Fin (n+1)):tcModel m p i j=true↔V.Adj (g i) (g j):=by
    unfold tcModel
    by_cases hi:i.val<n <;> by_cases hj:j.val<n
    · simp only [dif_pos hi,dif_pos hj]
      let u:Fin n:=⟨i.val,hi⟩
      let v:Fin n:=⟨j.val,hj⟩
      have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
      have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
      change tcMask m u v=true↔V.Adj (g i) (g j)
      have gu:g i=a0 u:=by rw [hie,hga]
      have gv:g j=a0 v:=by rw [hje,hga]
      rw [gu,gv]
      have H:=he (e.symm u) (e.symm v)
      rw [e.apply_symm_apply,e.apply_symm_apply] at H
      exact H.symm
    · simp only [dif_pos hi,dif_neg hj]
      let u:Fin n:=⟨i.val,hi⟩
      have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
      have hje:j=Fin.natAdd n (0:Fin 1):=Fin.ext (by change j.val=n;have := j.isLt;omega)
      change p u=true↔V.Adj (g i) (g j)
      have gu:g i=a0 u:=by rw [hie,hga]
      have gv:g j=Fin.last n:=by rw [hje,hgz]
      rw [gu,gv]
      change decide (V.Adj (a0 u) (Fin.last n))=true↔V.Adj (a0 u) (Fin.last n)
      simp only [decide_eq_true_eq]
    · simp only [dif_neg hi,dif_pos hj]
      let v:Fin n:=⟨j.val,hj⟩
      have hie:i=Fin.natAdd n (0:Fin 1):=Fin.ext (by change i.val=n;have := i.isLt;omega)
      have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
      change p v=true↔V.Adj (g i) (g j)
      have gu:g i=Fin.last n:=by rw [hie,hgz]
      have gv:g j=a0 v:=by rw [hje,hga]
      rw [gu,gv]
      change decide (V.Adj (a0 v) (Fin.last n))=true↔V.Adj (Fin.last n) (a0 v)
      simp only [decide_eq_true_eq];exact V.adj_comm _ _
    · simp only [dif_neg hi,dif_neg hj,Bool.false_eq_true,false_iff]
      have he:i=j:=Fin.ext (by omega)
      rw [he]
      exact V.irrefl
  have hgp (i:Fin (n+1)):wcNextW W a (g i)=wcNextW W a i:=by
    by_cases hi:i.val<n
    · let u:Fin n:=⟨i.val,hi⟩
      have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
      rw [hie,hga]
      change wcNextW W a (f (e.symm u))=wcNextW W a (f u)
      rw [hfW,hfW,hew (e.symm u),e.apply_symm_apply]
    · have hie:i=Fin.natAdd n (0:Fin 1):=Fin.ext (by change i.val=n;have := i.isLt;omega)
      rw [hie,hgz]
      rfl
  let V' := V.comap g
  have htV':V'.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=V) g).isContained htV
  have hWV' (A:Finset (Fin (n+1))) (hI:V'.IsIndepSet (A:Set (Fin (n+1)))) :
      (∑ i∈A,wcNextW W a i)≤7:=by
    have hI':V.IsIndepSet (A.map g:Set (Fin (n+1))):=by
      intro i hi j hj hne had
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hi
      obtain ⟨c,hc,rfl⟩:=mem_map.mp hj
      exact hI hb hc (fun he=>hne (congrArg g he)) had
    simpa [sum_map,hgp] using hWV _ hI'
  obtain ⟨b0,hb0⟩:=wcTagExists n hn p
  have hp':(fun i:Fin n=>b0.val.testBit i.val)=p:=funext hb0
  obtain ⟨T,R,hcell⟩:=hStep m hm
  have hmodel':∀ i j:Fin (n+1),tcModel m (fun i:Fin n=>b0.val.testBit i.val) i j=true↔V'.Adj i j:=by
    rw [hp'];exact hmodel
  have hguard:=wcGuardActual W m a b0.val T V' htV' (wcNextW W a) hWV'
    (fun i=>hfW i) (by simp [wcNextW]) hmodel' (List.all_eq_true.mp hcell.1)
  obtain ⟨b,hb,E,hEw,hE⟩:=wcCellSound W a m N T R hcell b0 hguard
  rw [hp'] at hE
  let G:Fin (n+1)≃Fin (n+1):=Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
  let F:=g0.symm.trans (G.symm.trans (E.trans g0))

  refine ⟨b,hb,F,?_,?_⟩
  · intro i
    let u:=G.symm (g0.symm i)
    have h1:g0 (g0.symm i)=i:=g0.apply_symm_apply i
    have h2:g u=g0.symm i:=G.apply_symm_apply _
    have h3:F i=g0 (E u):=rfl
    calc
      wcW (W++[a]) i=wcW (W++[a]) (g0 (g u)):=by rw [h2,h1]
      _=wcNextW W a (g u):=hgw _
      _=wcNextW W a u:=hgp _
      _=wcNextW W a (E u):=hEw _
      _=wcW (W++[a]) (F i):=by rw [h3,hgw]
  · intro i j
    let u:=G.symm (g0.symm i)
    let v:=G.symm (g0.symm j)
    have h1:g u=g0.symm i:=G.apply_symm_apply _
    have h2:g v=g0.symm j:=G.apply_symm_apply _
    have H:=hmodel u v
    rw [h1,h2,hE] at H
    change _ ↔ tcMask b (g0 (E u)) (g0 (E v))=true
    have hh:V.Adj (g0.symm i) (g0.symm j)↔Q.Adj i j:=by
      change Q.Adj (g0 (g0.symm i)) (g0 (g0.symm j))↔_
      simp
    rw [hh] at H
    exact H.symm

def wcMax (n m:Nat):Prop:=
  ∀ i j:Fin n,i≠j→tcMask m i j=false→∃ z:Fin n,tcMask m i z=true∧tcMask m j z=true

def wcTwin (n m:Nat):Prop:=
  ∀ i j:Fin n,(∀ k:Fin n,tcMask m i k=tcMask m j k)→i=j

def wcMaxDec (n m:Nat):Decidable (wcMax n m):=by unfold wcMax;infer_instance

def wcTwinDec (n m:Nat):Decidable (wcTwin n m):=by unfold wcTwin;infer_instance

def wcMaxB (n m:Nat):Bool:=@decide (wcMax n m) (wcMaxDec n m)

def wcTwinB (n m:Nat):Bool:=@decide (wcTwin n m) (wcTwinDec n m)

def wcEmb (n:Nat) (b:Fin 18→Fin n) (m:Nat) (u:Fin 10→Fin 18):Prop:=
  Function.Injective u ∧ ∀ i j:Fin 10,i<j→
    (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→tcMask m (b (u i)) (b (u j))=false

def wcEmbDec (n:Nat) (b:Fin 18→Fin n) (m:Nat) (u:Fin 10→Fin 18):Decidable (wcEmb n b m u):=by unfold wcEmb Function.Injective;infer_instance

def wcEmbB (n:Nat) (b:Fin 18→Fin n) (m:Nat) (u:Fin 10→Fin 18):Bool:=@decide (wcEmb n b m u) (wcEmbDec ..)

def wcRead (n:Nat) (h:0<n) (L:List Nat) (i:Nat):Fin n:=⟨(L[i]?.getD 0)%n,Nat.mod_lt _ h⟩

def wcFinalCheck (n:Nat) (b:Fin 18→Fin n) (M:List Nat) (R:List (Nat×List Nat)):Prop:=
  M.all (fun m=> !wcMaxB n m || !wcTwinB n m ||
    wcEmbB n b m (fun i=>wcRead 18 (by decide) ((R.find? (fun r=>r.1==m)).getD (0,[])).2 i.val))=true


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinalSound (n:Nat) (b:Fin 18→Fin n) (M:List Nat) (R:List (Nat×List Nat))
    (h:wcFinalCheck n b M R) (m:Nat) (hm:m∈M) (hmax:wcMax n m) (htwin:wcTwin n m):
    ∃ u:Fin 10→Fin 18,wcEmb n b m u:=by
  have hh:=List.all_eq_true.mp h m hm
  have h1:wcMaxB n m=true:=@decide_eq_true _ (wcMaxDec n m) hmax
  have h2:wcTwinB n m=true:=@decide_eq_true _ (wcTwinDec n m) htwin
  simp only [h1,h2,Bool.not_true,Bool.false_or] at hh
  exact ⟨_,@of_decide_eq_true _ (wcEmbDec ..) hh⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFiberTransfer (n:Nat) (Q:SimpleGraph (Fin n)) (f b:Fin 18→Fin n) (m:Nat)
    (he:∀ i j,Q.Adj i j↔tcMask m i j=true)
    (hcard:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=
      ((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card)
    (u:Fin 10→Fin 18) (hu:wcEmb n b m u):
    ∃ e:Fin 10↪Fin 18,∀ i j,i<j→
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
  classical
  let E (i:Fin n):{x:Fin 18 // b x=i}≃{x:Fin 18 // f x=i}:=Fintype.equivOfCardEq (by
    simpa [Fintype.card_subtype] using (hcard i).symm)
  let F:=Equiv.ofFiberEquiv E
  have hF (x:Fin 18):f (F x)=b x:=Equiv.ofFiberEquiv_map E x
  refine ⟨⟨F∘u,F.injective.comp hu.1⟩,?_⟩
  intro i j hij hbit had
  change Q.Adj (f (F (u i))) (f (F (u j))) at had
  rw [hF,hF] at had
  exact Bool.noConfusion (((he _ _).mp had).symm.trans (hu.2 i j hij hbit))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinalActual (W:List Nat) (M:List Nat)
    (b:Fin 18→Fin W.length) (R:List (Nat×List Nat))
    (hcover:wcCoverProp W M) (hcheck:wcFinalCheck W.length b M R)
    (hb:∀ i,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=wcW W i)
    (Q:SimpleGraph (Fin W.length))
    (hm:Maximal (fun D:SimpleGraph (Fin W.length)=>D.CliqueFree 3) Q)
    (htwin:∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)
    (f:Fin 18→Fin W.length)
    (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=wcW W i)
    (hα:∀ A:Finset (Fin W.length),Q.IsIndepSet (A:Set (Fin W.length))→
      (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7):
    ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j):=by
  classical
  have hα':∀ A:Finset (Fin W.length),Q.IsIndepSet (A:Set (Fin W.length))→(∑ i∈A,wcW W i)≤7:=by
    intro A hA
    simpa only [hf] using hα A hA
  obtain ⟨m,hmM,E,hEw,hE⟩:=hcover Q hm.1 hα'
  let V:=Q.comap E.symm.toEmbedding
  let g:Fin 18→Fin W.length:=E∘f
  have he (i j:Fin W.length):V.Adj i j↔tcMask m i j=true:=by
    change Q.Adj (E.symm i) (E.symm j)↔_
    simpa only [Equiv.apply_symm_apply] using hE (E.symm i) (E.symm j)
  have hmax:wcMax W.length m:=by
    intro i j hne hn
    have hne':E.symm i≠E.symm j:=E.symm.injective.ne hne
    have hna:¬Q.Adj (E.symm i) (E.symm j):=fun h=>Bool.noConfusion (((he i j).mp h).symm.trans hn)
    obtain ⟨S,hi,hj,hI,hJ⟩:=Q.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne' hna
    have hS:S.card=1:=by have H:=hI.card_eq;rw [card_insert_of_notMem hi] at H;omega
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
    have hix:Q.Adj (E.symm i) x:=hI.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hi (he.symm ▸ hx))
    have hjx:Q.Adj (E.symm j) x:=hJ.isClique (mem_insert_self _ _) (mem_insert_of_mem hx) (fun he=>hj (he.symm ▸ hx))
    refine ⟨E x,(he _ _).mp ?_,(he _ _).mp ?_⟩
    all_goals change Q.Adj _ (E.symm (E x)); simpa
  have ht:wcTwin W.length m:=by
    intro i j h
    apply E.symm.injective
    apply htwin
    intro k
    have hi:=he i (E k)
    have hj:=he j (E k)
    change Q.Adj (E.symm i) (E.symm (E k))↔_ at hi
    change Q.Adj (E.symm j) (E.symm (E k))↔_ at hj
    rw [E.symm_apply_apply] at hi hj
    rw [hi,hj,h]
  have hcard (i:Fin W.length):
      ((univ:Finset (Fin 18)).filter (fun x=>g x=i)).card=
        ((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card:=by
    have h:=hEw (E.symm i)
    rw [E.apply_symm_apply] at h
    rw [hb,←h,←hf (E.symm i)]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,g,Function.comp_apply]
    exact E.apply_eq_iff_eq_symm_apply
  obtain ⟨u,hu⟩:=wcFinalSound W.length b M R hcheck m hmM hmax ht
  obtain ⟨v,hv⟩:=wcFiberTransfer W.length V g b m he hcard u hu
  refine ⟨v,?_⟩
  intro i j hij hbit had
  apply hv i j hij hbit
  change Q.Adj (E.symm (E (f (v i)))) (E.symm (E (f (v j))))
  simpa using had

def wcActualProp (W:List Nat):Prop:=
    ∀ (Q:SimpleGraph (Fin W.length))
    (hm:Maximal (fun D:SimpleGraph (Fin W.length)=>D.CliqueFree 3) Q)
    (htwin:∀ i j,(∀ k,Q.Adj i k↔Q.Adj j k)→i=j)
    (f:Fin 18→Fin W.length)
    (hf:∀ i,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=wcW W i)
    (hα:∀ A:Finset (Fin W.length),Q.IsIndepSet (A:Set (Fin W.length))→
      (∑ i∈A,((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card)≤7),
    ∃ e:Fin 10↪Fin 18,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬(Q.comap f).Adj (e i) (e j)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualAllDoubleNine : wcActualProp [2,2,2,2,2,2,2,2,2]:=by
  classical
  intro Q hm htwin f hf hα
  have h2 (i:Fin 9):((univ:Finset (Fin 18)).filter (fun x=>f x=i)).card=2:=by
    have H:∀ j:Fin 9,wcW [2,2,2,2,2,2,2,2,2] j=2:=by decide
    exact (hf i).trans (H i)
  have hsurj:Function.Surjective f:=by
    intro i
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<((univ:Finset (Fin 18)).filter (fun y=>f y=i)).card by rw [h2];decide)
    exact ⟨x,(mem_filter.mp hx).2⟩
  have hP:(Q.comap f).CliqueFree 3:=by

    intro A hA
    have hi:Set.InjOn f (A:Set (Fin 18)):=by
      intro x hx y hy he
      by_contra hn
      have had:Q.Adj (f x) (f y):=hA.isClique hx hy hn
      exact Q.irrefl (he ▸ had)
    apply hm.1 (A.image f)
    refine ⟨?_,by rw [card_image_of_injOn hi,hA.card_eq]⟩
    intro i hi j hj hne
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hj
    exact hA.isClique hx hy (fun he=>hne (congrArg f he))
  have hPα (S:Finset (Fin 18)) (hS:(Q.comap f).IsIndepSet (S:Set (Fin 18))):S.card≤6:=by
    let A:=S.image f
    have hAI:Q.IsIndepSet (A:Set (Fin 9)):=by
      intro i hi j hj hne had
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hj
      exact hS hx hy (fun he=>hne (congrArg f he)) had
    have H:=hα A hAI
    simp only [h2,sum_const,Nat.nsmul_eq_mul] at H
    let B:Finset (Fin 18):=univ.filter fun x=>f x∈A
    have hsub:S⊆B:=fun i hi=>mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
    have hB:B.card=2*A.card:=by
      rw [←sum_card_fiberwise_eq_card_filter univ A f]
      simp [h2,Nat.mul_comm]
    have H':=card_le_card hsub
    omega
  have bad:=denseTwinCoreLower 9 Q f (by decide) hsurj (fun i=>by rw [h2]) hP hPα
  omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3_0 : wcCell [] 3 0 [0] [] [(0,0,0)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33_0 : wcCell [3] 3 0 [0, 1] [] [(0,0,2),(1,1,2)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332_0 : wcCell [3, 3] 2 0 [1, 4, 5, 6] [3] [(1,4,19),(2,4,21),(3,6,21)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332_1 : wcCell [3, 3] 2 1 [1, 4, 5, 6] [] [(0,1,21),(1,5,19),(2,5,21)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322_0 : wcCell [3, 3, 2] 2 1 [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] [] [(0,1,228),(1,17,225),(2,17,228),(4,33,228),(5,49,225),(6,49,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322_1 : wcCell [3, 3, 2] 2 4 [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] [3] [(1,12,228),(2,20,228),(3,28,228),(5,44,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322_2 : wcCell [3, 3, 2] 2 5 [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] [] [(0,17,180),(1,13,228),(2,21,228),(4,49,180),(5,45,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322_3 : wcCell [3, 3, 2] 2 6 [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] [3] [(1,28,177),(2,28,180),(3,30,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333_0 : wcCell [3, 3] 3 0 [4, 6] [3] [(1,4,19),(2,4,21),(3,6,21)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333_1 : wcCell [3, 3] 3 1 [4, 6] [] [(0,4,7),(1,6,11),(2,6,15)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332_0 : wcCell [3, 3, 3] 2 4 [12, 22, 30, 44] [3, 5] [(1,12,228),(3,44,216),(5,44,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332_1 : wcCell [3, 3, 3] 2 6 [12, 22, 30, 44] [3] [(1,22,225),(2,22,228),(3,30,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333_0 : wcCell [3, 3, 3] 3 4 [12, 30, 44] [3, 5] [(1,12,228),(3,44,216),(5,44,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333_1 : wcCell [3, 3, 3] 3 6 [12, 30, 44] [3] [(1,44,114),(2,44,120),(3,30,228)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_0 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 104020 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [3, 13, 50, 76, 84, 104, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3 : wcStepProp [] 3 [0] [0]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  first | exact ⟨_,_,wcCell_3_0⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3:wcCoverProp [3] [0]:=wcCoverStep [] 3 [0] [0] (by decide) wcCoverZero wcStep_3


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33 : wcStepProp [3] 3 [0] [0, 1]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  first | exact ⟨_,_,wcCell_33_0⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33:wcCoverProp [3, 3] [0, 1]:=wcCoverStep [3] 3 [0] [0, 1] (by decide) wcCover_3 wcStep_33


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_332 : wcStepProp [3, 3] 2 [0, 1] [1, 4, 5, 6]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_332_0⟩ | exact ⟨_,_,wcCell_332_1⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_332:wcCoverProp [3, 3, 2] [1, 4, 5, 6]:=wcCoverStep [3, 3] 2 [0, 1] [1, 4, 5, 6] (by decide) wcCover_33 wcStep_332


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3322 : wcStepProp [3, 3, 2] 2 [1, 4, 5, 6] [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_3322_0⟩ | exact ⟨_,_,wcCell_3322_1⟩ | exact ⟨_,_,wcCell_3322_2⟩ | exact ⟨_,_,wcCell_3322_3⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3322:wcCoverProp [3, 3, 2, 2] [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49]:=wcCoverStep [3, 3, 2] 2 [1, 4, 5, 6] [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] (by decide) wcCover_332 wcStep_3322


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_0 : wcCell [3, 3, 2, 2] 2 1 packedList14 [13, 14] [(4,513,2830),(5,641,2826),(6,641,2830),(8,513,2930),(9,641,2926),(10,641,2930),(12,769,2930),(13,897,2926),(14,897,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_1 : wcCell [3, 3, 2, 2] 2 12 packedList14 [3] [(1,84,2226),(2,84,2430),(3,204,2930),(5,596,2226),(10,596,2430)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_2 : wcCell [3, 3, 2, 2] 2 13 packedList14 [] [(0,81,1830),(1,85,2226),(2,85,2430),(4,337,1726),(5,597,2226),(8,337,1830),(10,597,2430),(12,369,1830)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_3 : wcCell [3, 3, 2, 2] 2 17 packedList14 [13] [(1,81,2930),(4,161,2430),(5,337,2930),(6,401,2930),(8,641,2430),(9,593,2930),(12,673,2430),(13,849,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_4 : wcCell [3, 3, 2, 2] 2 20 packedList14 [3, 13] [(1,84,2930),(3,212,2930),(5,596,2830),(9,596,2930),(13,852,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_5 : wcCell [3, 3, 2, 2] 2 21 packedList14 [13] [(1,85,2930),(4,401,1730),(5,597,2830),(8,401,1830),(9,597,2930),(12,433,1830),(13,853,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_6 : wcCell [3, 3, 2, 2] 2 28 packedList14 [3] [(1,204,2430),(2,212,2430),(3,220,2930),(5,236,2430)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_7 : wcCell [3, 3, 2, 2] 2 30 packedList14 [3] [(1,220,1826),(2,220,1830),(3,222,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_8 : wcCell [3, 3, 2, 2] 2 33 packedList14 [] [(0,513,1830),(1,161,2926),(2,161,2930),(4,769,2230),(5,673,2826),(6,673,2830),(8,769,2430),(9,673,2926),(10,673,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_9 : wcCell [3, 3, 2, 2] 2 44 packedList14 [3] [(1,596,1726),(2,596,1830),(3,236,2930),(5,852,2226),(10,852,2430)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_10 : wcCell [3, 3, 2, 2] 2 45 packedList14 [] [(0,593,1830),(1,597,1726),(2,597,1830),(4,849,1726),(5,853,2226),(8,849,1830),(10,853,2430)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222_11 : wcCell [3, 3, 2, 2] 2 49 packedList14 [] [(0,641,1830),(1,337,2426),(2,401,2430),(4,673,1830),(5,369,2930),(6,433,2930),(8,897,2430),(9,849,2426)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33222 : wcStepProp [3, 3, 2, 2] 2 [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] [81, 84, 85, 161, 204, 212, 220, 222, 236, 337, 369, 401, 433, 513, 593, 596, 597, 641, 673, 769, 849, 852, 853, 897]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33222_0⟩ | exact ⟨_,_,wcCell_33222_1⟩ | exact ⟨_,_,wcCell_33222_2⟩ | exact ⟨_,_,wcCell_33222_3⟩ | exact ⟨_,_,wcCell_33222_4⟩ | exact ⟨_,_,wcCell_33222_5⟩ | exact ⟨_,_,wcCell_33222_6⟩ | exact ⟨_,_,wcCell_33222_7⟩ | exact ⟨_,_,wcCell_33222_8⟩ | exact ⟨_,_,wcCell_33222_9⟩ | exact ⟨_,_,wcCell_33222_10⟩ | exact ⟨_,_,wcCell_33222_11⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33222:wcCoverProp [3, 3, 2, 2, 2] [81, 84, 85, 161, 204, 212, 220, 222, 236, 337, 369, 401, 433, 513, 593, 596, 597, 641, 673, 769, 849, 852, 853, 897]:=wcCoverStep [3, 3, 2, 2] 2 [1, 12, 13, 17, 20, 21, 28, 30, 33, 44, 45, 49] [81, 84, 85, 161, 204, 212, 220, 222, 236, 337, 369, 401, 433, 513, 593, 596, 597, 641, 673, 769, 849, 852, 853, 897] (by decide) wcCover_3322 wcStep_33222


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_0 : wcCell [3, 3, 2, 2, 2] 2 81 packedList18 [13, 22, 28] [(4,1185,30750),(5,6225,43705),(6,6225,44790),(12,17681,36145),(13,22609,43705),(20,17681,38310),(22,22609,44790),(24,9857,30750),(28,28753,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_1 : wcCell [3, 3, 2, 2, 2] 2 84 packedList18 [3, 13, 28] [(5,17548,43350),(9,17548,43710),(13,25746,42450)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_2 : wcCell [3, 3, 2, 2, 2] 2 85 packedList18 [13, 28] [(4,6225,21570),(5,17549,43350),(8,6225,21930),(9,17549,43710),(12,10883,27150),(13,25747,42450),(20,9861,30390),(24,9861,30750),(28,28757,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_3 : wcCell [3, 3, 2, 2, 2] 2 161 packedList18 [21, 25] [(1,1185,44790),(5,17681,43350),(9,17681,43710),(16,6657,23010),(17,17569,44790),(20,11009,30390),(21,25761,44610),(24,11009,30750),(25,25761,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_4 : wcCell [3, 3, 2, 2, 2] 2 204 packedList18 [3, 28] [(5,3668,30385),(10,3668,30750)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_5 : wcCell [3, 3, 2, 2, 2] 2 212 packedList18 [3, 13, 28] [(5,3668,38130),(9,3668,38310),(13,13524,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_6 : wcCell [3, 3, 2, 2, 2] 2 220 packedList18 [3, 28] [(5,3308,30750)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_7 : wcCell [3, 3, 2, 2, 2] 2 222 packedList18 [3, 28] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_8 : wcCell [3, 3, 2, 2, 2] 2 236 packedList18 [3] [(1,3668,22825),(2,3668,23010),(3,3308,44790),(5,13524,29125),(10,13524,29670)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_9 : wcCell [3, 3, 2, 2, 2] 2 337 packedList18 [13] [(1,6225,30745),(4,17681,22830),(5,10883,44605),(6,9861,38130),(8,5761,30750),(9,6737,30745),(12,5793,30750),(13,14729,44785),(24,13953,30750)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_10 : wcCell [3, 3, 2, 2, 2] 2 369 packedList18 [] [(0,9857,23010),(1,9861,21925),(2,9861,23010),(4,28753,21570),(5,28757,26965),(6,28757,29130),(8,13953,21925),(9,13713,29665),(16,13953,23010),(18,13713,30750),(24,14209,30750)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_11 : wcCell [3, 3, 2, 2, 2] 2 401 packedList18 [13, 25] [(1,6225,38310),(5,9861,44610),(8,6785,30750),(9,6737,38310),(12,6817,30750),(13,13713,44790),(17,22609,38310),(24,14977,30750),(25,23121,38310)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_12 : wcCell [3, 3, 2, 2, 2] 2 433 packedList18 [25] [(1,10883,23010),(5,28757,35610),(8,14977,21930),(9,14729,29670),(16,14977,23010),(17,14729,30750),(24,15233,30750),(25,15241,30750)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_13 : wcCell [3, 3, 2, 2, 2] 2 513 packedList18 [13, 14, 21, 22] [(4,4609,44790),(5,6657,44785),(6,6657,44790),(12,20993,43710),(13,23041,43705),(14,23041,43710),(20,20993,44790),(21,23041,44785),(22,23041,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_14 : wcCell [3, 3, 2, 2, 2] 2 593 packedList18 [13, 22] [(4,17569,30750),(5,6737,43705),(6,6737,44790),(12,25761,29665),(13,23121,43705),(20,25761,30750),(22,23121,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_15 : wcCell [3, 3, 2, 2, 2] 2 596 packedList18 [3, 13] [(1,17548,30750),(3,3668,44790),(5,5716,44790),(9,25746,36145),(13,22156,43710)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_16 : wcCell [3, 3, 2, 2, 2] 2 597 packedList18 [13] [(1,17549,30750),(4,6737,21570),(5,5717,44790),(8,22609,21930),(9,25747,36145),(12,14729,20670),(13,22157,43710),(20,13713,22830)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_17 : wcCell [3, 3, 2, 2, 2] 2 641 packedList18 [13, 14, 21] [(4,6657,38130),(5,5761,44790),(6,6785,44790),(9,9857,44790),(12,11009,38310),(13,13953,44790),(14,14977,44790),(20,23041,38130),(21,22145,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_18 : wcCell [3, 3, 2, 2, 2] 2 673 packedList18 [21] [(1,17681,30745),(4,11009,22830),(5,5793,44790),(6,6817,44790),(9,28753,36150),(16,23041,23010),(17,25761,38305),(20,15105,30390),(21,22177,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_19 : wcCell [3, 3, 2, 2, 2] 2 769 packedList18 [13, 14] [(4,20993,30390),(5,11009,44605),(6,11009,44610),(8,20993,30750),(9,11009,44785),(10,11009,44790),(12,13057,44790),(13,15105,44785),(14,15105,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_20 : wcCell [3, 3, 2, 2, 2] 2 849 packedList18 [13] [(1,22609,30745),(4,25761,23010),(5,14729,38305),(6,13713,38310),(8,22145,30750),(9,23121,30745),(12,22177,30750),(13,15241,44785)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_21 : wcCell [3, 3, 2, 2, 2] 2 852 packedList18 [3, 13] [(1,25746,23010),(3,13524,38310),(5,22156,30390),(9,22156,30750),(13,14164,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_22 : wcCell [3, 3, 2, 2, 2] 2 853 packedList18 [13] [(1,25747,23010),(4,23121,21570),(5,22157,30390),(8,23121,21930),(9,22157,30750),(12,15241,20670),(13,14165,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222_23 : wcCell [3, 3, 2, 2, 2] 2 897 packedList18 [13, 14] [(4,23041,30390),(5,13953,38125),(6,14977,38130),(8,23041,30750),(9,13953,38305),(10,14977,38310),(12,15105,38310),(13,14209,44790),(14,15233,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_332222 : wcStepProp [3, 3, 2, 2, 2] 2 [81, 84, 85, 161, 204, 212, 220, 222, 236, 337, 369, 401, 433, 513, 593, 596, 597, 641, 673, 769, 849, 852, 853, 897] [1185, 3308, 3668, 4609, 5716, 5717, 5761, 5793, 6225, 6657, 6737, 6785, 6817, 9857, 9861, 10883, 11009, 13057, 13524, 13713, 13953, 14164, 14165, 14209, 14729, 14977, 15105, 15233, 15241, 17548, 17549, 17569, 17681, 20993, 22145, 22156, 22157, 22177, 22609, 23041, 23121, 25746, 25747, 25761, 28753, 28757]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_332222_0⟩ | exact ⟨_,_,wcCell_332222_1⟩ | exact ⟨_,_,wcCell_332222_2⟩ | exact ⟨_,_,wcCell_332222_3⟩ | exact ⟨_,_,wcCell_332222_4⟩ | exact ⟨_,_,wcCell_332222_5⟩ | exact ⟨_,_,wcCell_332222_6⟩ | exact ⟨_,_,wcCell_332222_7⟩ | exact ⟨_,_,wcCell_332222_8⟩ | exact ⟨_,_,wcCell_332222_9⟩ | exact ⟨_,_,wcCell_332222_10⟩ | exact ⟨_,_,wcCell_332222_11⟩ | exact ⟨_,_,wcCell_332222_12⟩ | exact ⟨_,_,wcCell_332222_13⟩ | exact ⟨_,_,wcCell_332222_14⟩ | exact ⟨_,_,wcCell_332222_15⟩ | exact ⟨_,_,wcCell_332222_16⟩ | exact ⟨_,_,wcCell_332222_17⟩ | exact ⟨_,_,wcCell_332222_18⟩ | exact ⟨_,_,wcCell_332222_19⟩ | exact ⟨_,_,wcCell_332222_20⟩ | exact ⟨_,_,wcCell_332222_21⟩ | exact ⟨_,_,wcCell_332222_22⟩ | exact ⟨_,_,wcCell_332222_23⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_332222:wcCoverProp [3, 3, 2, 2, 2, 2] [1185, 3308, 3668, 4609, 5716, 5717, 5761, 5793, 6225, 6657, 6737, 6785, 6817, 9857, 9861, 10883, 11009, 13057, 13524, 13713, 13953, 14164, 14165, 14209, 14729, 14977, 15105, 15233, 15241, 17548, 17549, 17569, 17681, 20993, 22145, 22156, 22157, 22177, 22609, 23041, 23121, 25746, 25747, 25761, 28753, 28757]:=wcCoverStep [3, 3, 2, 2, 2] 2 [81, 84, 85, 161, 204, 212, 220, 222, 236, 337, 369, 401, 433, 513, 593, 596, 597, 641, 673, 769, 849, 852, 853, 897] [1185, 3308, 3668, 4609, 5716, 5717, 5761, 5793, 6225, 6657, 6737, 6785, 6817, 9857, 9861, 10883, 11009, 13057, 13524, 13713, 13953, 14164, 14165, 14209, 14729, 14977, 15105, 15233, 15241, 17548, 17549, 17569, 17681, 20993, 22145, 22156, 22157, 22177, 22609, 23041, 23121, 25746, 25747, 25761, 28753, 28757] (by decide) wcCover_33222 wcStep_332222


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_0 : wcCell [3, 3, 2, 2, 2, 2] 2 1185 packedList29 [21, 25, 38, 42, 52, 56] [(48,575521,584577),(52,1836193,800373),(56,1836193,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_1 : wcCell [3, 3, 2, 2, 2, 2] 2 3308 packedList29 [3, 52, 56] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_2 : wcCell [3, 3, 2, 2, 2, 2] 2 3668 packedList29 [3, 13, 44, 52] [(5,104020,699825),(13,1222860,782145)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_3 : wcCell [3, 3, 2, 2, 2, 2] 2 4609 packedList29 [13, 14, 21, 22, 41, 42, 49, 50] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_4 : wcCell [3, 3, 2, 2, 2, 2] 2 5716 packedList29 [3, 13, 50] [(3,104020,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_5 : wcCell [3, 3, 2, 2, 2, 2] 2 5717 packedList29 [13, 50] [(20,448593,318213),(40,448593,347613)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_6 : wcCell [3, 3, 2, 2, 2, 2] 2 5761 packedList29 [13, 14, 21, 42] [(6,206465,569877),(9,206465,584571),(12,174849,584577),(13,464513,785961),(14,464513,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_7 : wcCell [3, 3, 2, 2, 2, 2] 2 5793 packedList29 [21, 42] [(6,923729,433167),(9,923729,448743),(48,449025,349671)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_8 : wcCell [3, 3, 2, 2, 2, 2] 2 6225 packedList29 [13, 22, 28, 41, 56] [(12,346627,578109),(13,829571,796257),(24,206465,467271),(28,923729,800667),(56,1269841,699825)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_9 : wcCell [3, 3, 2, 2, 2, 2] 2 6657 packedList29 [13, 14, 21, 22, 41, 49] [(5,575521,798021),(13,829697,796257),(21,829697,800373)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_10 : wcCell [3, 3, 2, 2, 2, 2] 2 6737 packedList29 [13, 22, 41] [(5,170577,800667),(12,477449,328797),(13,1223049,782145)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_11 : wcCell [3, 3, 2, 2, 2, 2] 2 6785 packedList29 [13, 14, 21, 41, 49] [(5,206465,670719),(9,206465,699825),(13,432769,800667),(21,1255041,670719),(41,1255041,699825)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_12 : wcCell [3, 3, 2, 2, 2, 2] 2 6817 packedList29 [21, 41, 49] [(1,346627,349671),(5,923729,534009),(9,923729,563997),(17,477449,452277),(21,749649,536361),(33,477449,467271),(41,749649,580461),(48,481793,349671),(49,747617,584577)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_13 : wcCell [3, 3, 2, 2, 2, 2] 2 9857 packedList29 [13, 14, 21, 38, 52] [(4,575521,467271),(5,206465,786255),(6,206465,800667),(12,1836193,448749),(13,1269841,767733),(14,1269841,782145),(20,829697,570165),(21,1255041,786255),(36,829697,584577),(38,1255041,800667),(52,846081,584577)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_14 : wcCell [3, 3, 2, 2, 2, 2] 2 9861 packedList29 [13, 21, 52] [(4,206465,330267),(5,170577,584283),(12,923729,312039),(13,1237077,782145),(17,829571,570165),(20,464513,452277),(21,1223049,670713),(36,432769,466683),(52,711185,584283)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_15 : wcCell [3, 3, 2, 2, 2, 2] 2 10883 packedList29 [14, 49, 52] [(20,464513,318213),(36,464513,347025),(52,743945,584283)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_16 : wcCell [3, 3, 2, 2, 2, 2] 2 11009 packedList29 [13, 14, 37, 49] [(5,174849,800667),(9,1836193,664839),(13,1237153,782145),(36,479745,466683),(37,1223425,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_17 : wcCell [3, 3, 2, 2, 2, 2] 2 13057 packedList29 [13, 14, 49, 50] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_18 : wcCell [3, 3, 2, 2, 2, 2] 2 13524 packedList29 [3, 13, 28] [(5,1222860,464331),(9,1222860,465213),(13,844950,796257)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_19 : wcCell [3, 3, 2, 2, 2, 2] 2 13713 packedList29 [13, 25] [(1,829571,349671),(5,1237077,579579),(8,1255041,331149),(9,1223049,465213),(12,749649,312039),(13,844965,796257),(17,448593,584577),(24,480897,452865),(25,449105,584577)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_20 : wcCell [3, 3, 2, 2, 2, 2] 2 13953 packedList29 [13, 14, 21] [(4,829697,349377),(5,464513,584277),(6,432769,699825),(9,1269841,465207),(12,1237153,465213),(13,743945,798603),(14,711185,697767),(20,449025,584283),(21,480897,584277)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_21 : wcCell [3, 3, 2, 2, 2, 2] 2 14164 packedList29 [3, 13, 50] [(3,844950,349671)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_22 : wcCell [3, 3, 2, 2, 2, 2] 2 14165 packedList29 [13, 50] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_23 : wcCell [3, 3, 2, 2, 2, 2] 2 14209 packedList29 [13, 14] [(4,846081,349377),(5,711185,452271),(6,711185,466683),(8,846081,349671),(9,711185,452859),(10,711185,467271),(12,846113,349671),(13,441217,671007),(14,441217,699825)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_24 : wcCell [3, 3, 2, 2, 2, 2] 2 14729 packedList29 [14, 49] [(5,1237077,464325),(24,480897,318801)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_25 : wcCell [3, 3, 2, 2, 2, 2] 2 14977 packedList29 [13, 14, 21, 49] [(5,464513,699825),(9,1269841,580461),(13,711185,798609),(20,481793,584283),(21,480897,699825)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_26 : wcCell [3, 3, 2, 2, 2, 2] 2 15105 packedList29 [13, 14, 49] [(5,1237153,579573),(9,1237153,580455),(13,846113,796257)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_27 : wcCell [3, 3, 2, 2, 2, 2] 2 15233 packedList29 [13, 14, 49] [(5,743945,466683),(9,743945,467271),(13,441217,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_28 : wcCell [3, 3, 2, 2, 2, 2] 2 15241 packedList29 [14, 49] [(5,844965,349665)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_29 : wcCell [3, 3, 2, 2, 2, 2] 2 17548 packedList29 [3, 21, 28, 42, 44] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_30 : wcCell [3, 3, 2, 2, 2, 2] 2 17549 packedList29 [21, 28, 42, 44] [(12,170577,312039),(24,829571,436395),(28,1237077,637491),(36,829571,464331),(44,1237077,695415)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_31 : wcCell [3, 3, 2, 2, 2, 2] 2 17569 packedList29 [21, 25, 38, 42] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_32 : wcCell [3, 3, 2, 2, 2, 2] 2 17681 packedList29 [13, 25, 38, 44] [(5,346627,800367),(12,174849,460509),(13,477449,800661),(40,829697,465213),(44,1237153,695415)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_33 : wcCell [3, 3, 2, 2, 2, 2] 2 20993 packedList29 [13, 14, 21, 22, 41, 42] [(12,414209,800667),(13,479745,800661),(14,479745,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_34 : wcCell [3, 3, 2, 2, 2, 2] 2 22145 packedList29 [13, 14, 21, 42] [(6,1255041,569877),(9,1255041,584571),(12,1223425,584577),(13,480897,785961),(14,480897,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_35 : wcCell [3, 3, 2, 2, 2, 2] 2 22156 packedList29 [3, 21, 42] [(3,1222860,584577)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_36 : wcCell [3, 3, 2, 2, 2, 2] 2 22157 packedList29 [21, 42] [(12,449105,312039)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_37 : wcCell [3, 3, 2, 2, 2, 2] 2 22177 packedList29 [21, 42] [(6,749649,435519),(9,749649,465207)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_38 : wcCell [3, 3, 2, 2, 2, 2] 2 22609 packedList29 [13, 22, 28, 41] [(5,829571,699525),(12,477449,580461),(13,448593,800667),(24,1255041,467271),(28,749649,699825)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_39 : wcCell [3, 3, 2, 2, 2, 2] 2 23041 packedList29 [13, 14, 21, 22, 41] [(5,829697,699525),(12,479745,697767),(13,449025,800667),(14,481793,800667),(21,846081,800373)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_40 : wcCell [3, 3, 2, 2, 2, 2] 2 23121 packedList29 [13, 22, 41] [(5,1223049,584571),(12,747617,465213),(13,449105,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_41 : wcCell [3, 3, 2, 2, 2, 2] 2 25746 packedList29 [3, 25, 28, 38] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_42 : wcCell [3, 3, 2, 2, 2, 2] 2 25747 packedList29 [25, 28, 38] [(12,1223049,328791),(20,1223049,334965),(28,844965,436395)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_43 : wcCell [3, 3, 2, 2, 2, 2] 2 25761 packedList29 [21, 25, 38] [(5,477449,697173),(20,1223425,466683),(21,747617,800661)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_44 : wcCell [3, 3, 2, 2, 2, 2] 2 28753 packedList29 [13, 22, 28] [(4,1836193,349671),(5,923729,697761),(6,923729,699825),(12,1237153,331143),(13,749649,798603),(20,1237153,335265),(22,749649,800667),(24,846081,436401),(28,846113,537243)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3322222_45 : wcCell [3, 3, 2, 2, 2, 2] 2 28757 packedList29 [13, 28] [(4,1269841,330267),(5,1237077,328203),(8,1269841,331149),(9,1237077,328791),(12,743945,312039),(13,844965,528123),(20,711185,318213),(24,711185,318801),(28,441217,402885)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3322222 : wcStepProp [3, 3, 2, 2, 2, 2] 2 [1185, 3308, 3668, 4609, 5716, 5717, 5761, 5793, 6225, 6657, 6737, 6785, 6817, 9857, 9861, 10883, 11009, 13057, 13524, 13713, 13953, 14164, 14165, 14209, 14729, 14977, 15105, 15233, 15241, 17548, 17549, 17569, 17681, 20993, 22145, 22156, 22157, 22177, 22609, 23041, 23121, 25746, 25747, 25761, 28753, 28757] [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_3322222_0⟩ | exact ⟨_,_,wcCell_3322222_1⟩ | exact ⟨_,_,wcCell_3322222_2⟩ | exact ⟨_,_,wcCell_3322222_3⟩ | exact ⟨_,_,wcCell_3322222_4⟩ | exact ⟨_,_,wcCell_3322222_5⟩ | exact ⟨_,_,wcCell_3322222_6⟩ | exact ⟨_,_,wcCell_3322222_7⟩ | exact ⟨_,_,wcCell_3322222_8⟩ | exact ⟨_,_,wcCell_3322222_9⟩ | exact ⟨_,_,wcCell_3322222_10⟩ | exact ⟨_,_,wcCell_3322222_11⟩ | exact ⟨_,_,wcCell_3322222_12⟩ | exact ⟨_,_,wcCell_3322222_13⟩ | exact ⟨_,_,wcCell_3322222_14⟩ | exact ⟨_,_,wcCell_3322222_15⟩ | exact ⟨_,_,wcCell_3322222_16⟩ | exact ⟨_,_,wcCell_3322222_17⟩ | exact ⟨_,_,wcCell_3322222_18⟩ | exact ⟨_,_,wcCell_3322222_19⟩ | exact ⟨_,_,wcCell_3322222_20⟩ | exact ⟨_,_,wcCell_3322222_21⟩ | exact ⟨_,_,wcCell_3322222_22⟩ | exact ⟨_,_,wcCell_3322222_23⟩ | exact ⟨_,_,wcCell_3322222_24⟩ | exact ⟨_,_,wcCell_3322222_25⟩ | exact ⟨_,_,wcCell_3322222_26⟩ | exact ⟨_,_,wcCell_3322222_27⟩ | exact ⟨_,_,wcCell_3322222_28⟩ | exact ⟨_,_,wcCell_3322222_29⟩ | exact ⟨_,_,wcCell_3322222_30⟩ | exact ⟨_,_,wcCell_3322222_31⟩ | exact ⟨_,_,wcCell_3322222_32⟩ | exact ⟨_,_,wcCell_3322222_33⟩ | exact ⟨_,_,wcCell_3322222_34⟩ | exact ⟨_,_,wcCell_3322222_35⟩ | exact ⟨_,_,wcCell_3322222_36⟩ | exact ⟨_,_,wcCell_3322222_37⟩ | exact ⟨_,_,wcCell_3322222_38⟩ | exact ⟨_,_,wcCell_3322222_39⟩ | exact ⟨_,_,wcCell_3322222_40⟩ | exact ⟨_,_,wcCell_3322222_41⟩ | exact ⟨_,_,wcCell_3322222_42⟩ | exact ⟨_,_,wcCell_3322222_43⟩ | exact ⟨_,_,wcCell_3322222_44⟩ | exact ⟨_,_,wcCell_3322222_45⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3322222:wcCoverProp [3, 3, 2, 2, 2, 2, 2] [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193]:=wcCoverStep [3, 3, 2, 2, 2, 2] 2 [1185, 3308, 3668, 4609, 5716, 5717, 5761, 5793, 6225, 6657, 6737, 6785, 6817, 9857, 9861, 10883, 11009, 13057, 13524, 13713, 13953, 14164, 14165, 14209, 14729, 14977, 15105, 15233, 15241, 17548, 17549, 17569, 17681, 20993, 22145, 22156, 22157, 22177, 22609, 23041, 23121, 25746, 25747, 25761, 28753, 28757] [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193] (by decide) wcCover_332222 wcStep_3322222


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_1 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 170577 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 22, 41, 82, 104, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_2 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 174849 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 37, 49, 74, 82, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_3 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 206465 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 38, 52, 73, 81, 112] [(21,145037889,16148104)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_4 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 346627 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [14, 22, 41, 44, 81, 84, 97, 100] [(100,81084513,12530952)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_5 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 414209 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 22, 41, 42, 81, 82, 97, 98] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_6 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 432769 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 41, 49, 112] [(21,45303313,12444936),(41,45303313,12531848)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_7 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 441217 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 49, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_8 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 448593 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 22, 28, 41, 82] [(24,45295233,8345736),(28,28012625,12535432)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_9 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 449025 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 22, 41, 82] [(14,30206209,12298440),(21,30206209,12534977)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_10 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 449105 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 22, 41, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_11 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 464513 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 42, 81, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_12 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 477449 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [14, 26, 37, 44, 81, 97] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_13 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 479745 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 22, 41, 42, 81, 97] [(13,104403489,16362248)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_14 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 480897 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 42, 81] [(9,45303313,8345729),(13,27743873,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_15 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 481793 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 22, 41, 81, 97] [(5,81084513,10433864),(13,30206209,14133448),(21,30206209,14599368)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_16 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 575521 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [21, 22, 25, 26, 37, 41, 70, 74, 100, 104] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_17 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 711185 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 21, 22, 41, 104] [(12,30206209,5947144),(13,27743873,12531848)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_18 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 743945 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [14, 21, 22, 97, 104] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_19 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 747617 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [22, 26, 37, 73, 97] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_20 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 749649 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 22, 28, 73, 97] [(5,104466963,5666696),(13,28012625,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_21 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 829571 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [14, 25, 28, 49, 52, 70, 100] [(20,145037889,8316168),(28,104466963,14538888),(52,45303313,10212545)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_22 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 829697 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 25, 26, 37, 49, 70, 100] [(13,81084513,16398977)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_23 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 844950 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [3, 25, 28, 98, 100] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_24 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 844965 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [21, 25, 98, 100] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_25 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 846081 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 25, 26, 37, 70, 100] [(12,104403489,8345736),(13,30206209,16205441),(14,30206209,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_26 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 846113 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [25, 26, 37, 70, 100] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_27 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 923729 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 22, 28, 41, 56, 97] [(13,104466963,16362248),(56,30206209,7596680)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_28 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1222860 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [3, 28, 37, 52, 74, 88] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_29 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1223049 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [14, 37, 49, 74, 88] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_30 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1223425 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 37, 49, 74, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_31 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1237077 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 28, 37, 82, 88] [(20,45303313,5666696),(28,27743873,7699720)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_32 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1237153 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [21, 25, 37, 38, 74, 88] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_33 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1255041 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 14, 21, 38, 52, 73, 81] [(5,145037889,10212552),(13,45303313,16431240),(21,45295233,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_34 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1269841 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [13, 22, 28, 37, 38, 73, 88] [(12,81084513,8309896),(13,45303313,14563969),(28,30206209,10349192)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222222_35 : wcCell [3, 3, 2, 2, 2, 2, 2] 2 1836193 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] [21, 25, 38, 42, 52, 56, 69, 70] [(52,104403489,11789960)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33222222 : wcStepProp [3, 3, 2, 2, 2, 2, 2] 2 [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193] [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_33222222_0⟩
  · exact ⟨_,_,wcCell_33222222_1⟩
  · exact ⟨_,_,wcCell_33222222_2⟩
  · exact ⟨_,_,wcCell_33222222_3⟩
  · exact ⟨_,_,wcCell_33222222_4⟩
  · exact ⟨_,_,wcCell_33222222_5⟩
  · exact ⟨_,_,wcCell_33222222_6⟩
  · exact ⟨_,_,wcCell_33222222_7⟩
  · exact ⟨_,_,wcCell_33222222_8⟩
  · exact ⟨_,_,wcCell_33222222_9⟩
  · exact ⟨_,_,wcCell_33222222_10⟩
  · exact ⟨_,_,wcCell_33222222_11⟩
  · exact ⟨_,_,wcCell_33222222_12⟩
  · exact ⟨_,_,wcCell_33222222_13⟩
  · exact ⟨_,_,wcCell_33222222_14⟩
  · exact ⟨_,_,wcCell_33222222_15⟩
  · exact ⟨_,_,wcCell_33222222_16⟩
  · exact ⟨_,_,wcCell_33222222_17⟩
  · exact ⟨_,_,wcCell_33222222_18⟩
  · exact ⟨_,_,wcCell_33222222_19⟩
  · exact ⟨_,_,wcCell_33222222_20⟩
  · exact ⟨_,_,wcCell_33222222_21⟩
  · exact ⟨_,_,wcCell_33222222_22⟩
  · exact ⟨_,_,wcCell_33222222_23⟩
  · exact ⟨_,_,wcCell_33222222_24⟩
  · exact ⟨_,_,wcCell_33222222_25⟩
  · exact ⟨_,_,wcCell_33222222_26⟩
  · exact ⟨_,_,wcCell_33222222_27⟩
  · exact ⟨_,_,wcCell_33222222_28⟩
  · exact ⟨_,_,wcCell_33222222_29⟩
  · exact ⟨_,_,wcCell_33222222_30⟩
  · exact ⟨_,_,wcCell_33222222_31⟩
  · exact ⟨_,_,wcCell_33222222_32⟩
  · exact ⟨_,_,wcCell_33222222_33⟩
  · exact ⟨_,_,wcCell_33222222_34⟩
  · exact ⟨_,_,wcCell_33222222_35⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33222222:wcCoverProp [3, 3, 2, 2, 2, 2, 2, 2] [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889]:=wcCoverStep [3, 3, 2, 2, 2, 2, 2] 2 [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193] [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] (by decide) wcCover_3322222 wcStep_33222222

def wcBlow_33222222 (i:Fin 18):Fin 8:=wcRead 8 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7] i.val

def wcRows_33222222:List (Nat×List Nat):=[(27743873,[8, 6, 14, 9, 10, 11, 2, 7, 0, 1]),(28012625,[6, 8, 12, 7, 14, 15, 2, 9, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_33222222:∀ i:Fin 8,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_33222222 x=i)).card=wcW [3, 3, 2, 2, 2, 2, 2, 2] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33222222_0:wcFinalCheck 8 wcBlow_33222222 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] wcRows_33222222:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33222222:wcFinalCheck 8 wcBlow_33222222 [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] wcRows_33222222:=by
  exact wcFinal_33222222_0


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333 : wcStepProp [3, 3] 3 [0, 1] [4, 6]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_333_0⟩ | exact ⟨_,_,wcCell_333_1⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333:wcCoverProp [3, 3, 3] [4, 6]:=wcCoverStep [3, 3] 3 [0, 1] [4, 6] (by decide) wcCover_33 wcStep_333


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3332 : wcStepProp [3, 3, 3] 2 [4, 6] [12, 22, 30, 44]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_3332_0⟩ | exact ⟨_,_,wcCell_3332_1⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3332:wcCoverProp [3, 3, 3, 2] [12, 22, 30, 44]:=wcCoverStep [3, 3, 3] 2 [4, 6] [12, 22, 30, 44] (by decide) wcCover_333 wcStep_3332


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322_0 : wcCell [3, 3, 3, 2] 2 12 [86, 236, 289, 293, 357, 402, 434, 435, 598] [3, 5] [(1,289,2902),(3,402,2886),(5,402,2926)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322_1 : wcCell [3, 3, 3, 2] 2 22 [86, 236, 289, 293, 357, 402, 434, 435, 598] [3] [(1,86,2930),(2,293,2910),(3,357,2910),(9,598,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322_2 : wcCell [3, 3, 3, 2] 2 30 [86, 236, 289, 293, 357, 402, 434, 435, 598] [3] [(1,357,2402),(2,357,2410),(3,435,2886)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322_3 : wcCell [3, 3, 3, 2] 2 44 [86, 236, 289, 293, 357, 402, 434, 435, 598] [3, 5] [(1,402,2426),(3,236,2930),(5,434,2926)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33322 : wcStepProp [3, 3, 3, 2] 2 [12, 22, 30, 44] [86, 236, 289, 293, 357, 402, 434, 435, 598]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33322_0⟩ | exact ⟨_,_,wcCell_33322_1⟩ | exact ⟨_,_,wcCell_33322_2⟩ | exact ⟨_,_,wcCell_33322_3⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33322:wcCoverProp [3, 3, 3, 2, 2] [86, 236, 289, 293, 357, 402, 434, 435, 598]:=wcCoverStep [3, 3, 3, 2] 2 [12, 22, 30, 44] [86, 236, 289, 293, 357, 402, 434, 435, 598] (by decide) wcCover_3332 wcStep_33322


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_0 : wcCell [3, 3, 3, 2, 2] 2 86 [3506, 5537, 6819, 17701, 25893] [3, 28] [(9,17701,36110),(18,17701,38280)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_1 : wcCell [3, 3, 3, 2, 2] 2 236 [3506, 5537, 6819, 17701, 25893] [3, 5] [(1,5537,30710),(3,3506,36085),(5,3506,38305)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_2 : wcCell [3, 3, 3, 2, 2] 2 289 [3506, 5537, 6819, 17701, 25893] [5, 6, 25, 26] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_3 : wcCell [3, 3, 3, 2, 2] 2 293 [3506, 5537, 6819, 17701, 25893] [5, 25, 26] [(9,17701,43710),(17,17701,44790),(25,25893,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_4 : wcCell [3, 3, 3, 2, 2] 2 357 [3506, 5537, 6819, 17701, 25893] [5, 26] [(9,6819,38305)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_5 : wcCell [3, 3, 3, 2, 2] 2 402 [3506, 5537, 6819, 17701, 25893] [3, 6, 25] [(3,5537,44760)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_6 : wcCell [3, 3, 3, 2, 2] 2 434 [3506, 5537, 6819, 17701, 25893] [3, 6, 25] [(3,3506,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_7 : wcCell [3, 3, 3, 2, 2] 2 435 [3506, 5537, 6819, 17701, 25893] [6, 25] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222_8 : wcCell [3, 3, 3, 2, 2] 2 598 [3506, 5537, 6819, 17701, 25893] [3] [(1,17701,29630),(2,17701,30720),(3,6819,44725),(9,25893,36110),(18,25893,38280)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333222 : wcStepProp [3, 3, 3, 2, 2] 2 [86, 236, 289, 293, 357, 402, 434, 435, 598] [3506, 5537, 6819, 17701, 25893]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_333222_0⟩ | exact ⟨_,_,wcCell_333222_1⟩ | exact ⟨_,_,wcCell_333222_2⟩ | exact ⟨_,_,wcCell_333222_3⟩ | exact ⟨_,_,wcCell_333222_4⟩ | exact ⟨_,_,wcCell_333222_5⟩ | exact ⟨_,_,wcCell_333222_6⟩ | exact ⟨_,_,wcCell_333222_7⟩ | exact ⟨_,_,wcCell_333222_8⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333222:wcCoverProp [3, 3, 3, 2, 2, 2] [3506, 5537, 6819, 17701, 25893]:=wcCoverStep [3, 3, 3, 2, 2] 2 [86, 236, 289, 293, 357, 402, 434, 435, 598] [3506, 5537, 6819, 17701, 25893] (by decide) wcCover_33322 wcStep_333222


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332222_0 : wcCell [3, 3, 3, 2, 2, 2] 2 3506 [346403, 878883, 1396899] [3, 6, 25, 56] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332222_1 : wcCell [3, 3, 3, 2, 2, 2] 2 5537 [346403, 878883, 1396899] [5, 6, 25, 42, 56] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332222_2 : wcCell [3, 3, 3, 2, 2, 2] 2 6819 [346403, 878883, 1396899] [6, 41, 49] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332222_3 : wcCell [3, 3, 3, 2, 2, 2] 2 17701 [346403, 878883, 1396899] [5, 25, 26, 42] [(9,346403,800661),(25,1396899,786255)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332222_4 : wcCell [3, 3, 3, 2, 2, 2] 2 25893 [346403, 878883, 1396899] [5, 25, 26] [(9,1396899,580455),(17,1396899,584571),(25,878883,800661)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3332222 : wcStepProp [3, 3, 3, 2, 2, 2] 2 [3506, 5537, 6819, 17701, 25893] [346403, 878883, 1396899]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_3332222_0⟩ | exact ⟨_,_,wcCell_3332222_1⟩ | exact ⟨_,_,wcCell_3332222_2⟩ | exact ⟨_,_,wcCell_3332222_3⟩ | exact ⟨_,_,wcCell_3332222_4⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3332222:wcCoverProp [3, 3, 3, 2, 2, 2, 2] [346403, 878883, 1396899]:=wcCoverStep [3, 3, 3, 2, 2, 2] 2 [3506, 5537, 6819, 17701, 25893] [346403, 878883, 1396899] (by decide) wcCover_333222 wcStep_3332222


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322221_0 : wcCell [3, 3, 3, 2, 2, 2, 2] 1 346403 [51728547, 53825699, 203772067] [25, 26, 41, 81, 97, 100] [(41,203772067,15940232),(81,203772067,16406152)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322221_1 : wcCell [3, 3, 3, 2, 2, 2, 2] 1 878883 [51728547, 53825699, 203772067] [25, 26, 97, 100] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322221_2 : wcCell [3, 3, 3, 2, 2, 2, 2] 1 1396899 [51728547, 53825699, 203772067] [25, 41, 42, 81, 84] [(24,51728547,16434824),(25,53825699,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33322221 : wcStepProp [3, 3, 3, 2, 2, 2, 2] 1 [346403, 878883, 1396899] [51728547, 53825699, 203772067]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33322221_0⟩ | exact ⟨_,_,wcCell_33322221_1⟩ | exact ⟨_,_,wcCell_33322221_2⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33322221:wcCoverProp [3, 3, 3, 2, 2, 2, 2, 1] [51728547, 53825699, 203772067]:=wcCoverStep [3, 3, 3, 2, 2, 2, 2] 1 [346403, 878883, 1396899] [51728547, 53825699, 203772067] (by decide) wcCover_3332222 wcStep_33322221

def wcBlow_33322221 (i:Fin 18):Fin 8:=wcRead 8 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7] i.val

def wcRows_33322221:List (Nat×List Nat):=[(53825699,[13, 9, 15, 14, 11, 12, 2, 10, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_33322221:∀ i:Fin 8,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_33322221 x=i)).card=wcW [3, 3, 3, 2, 2, 2, 2, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33322221_0:wcFinalCheck 8 wcBlow_33322221 [51728547, 53825699, 203772067] wcRows_33322221:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33322221:wcFinalCheck 8 wcBlow_33322221 [51728547, 53825699, 203772067] wcRows_33322221:=by
  exact wcFinal_33322221_0


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3333 : wcStepProp [3, 3, 3] 3 [4, 6] [12, 30, 44]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_3333_0⟩ | exact ⟨_,_,wcCell_3333_1⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3333:wcCoverProp [3, 3, 3, 3] [12, 30, 44]:=wcCoverStep [3, 3, 3] 3 [4, 6] [12, 30, 44] (by decide) wcCover_333 wcStep_3333


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332_0 : wcCell [3, 3, 3, 3] 2 12 [236] [3, 5, 10, 12] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332_1 : wcCell [3, 3, 3, 3] 2 30 [236] [3, 12] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332_2 : wcCell [3, 3, 3, 3] 2 44 [236] [3, 5, 10] [(3,236,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33332 : wcStepProp [3, 3, 3, 3] 2 [12, 30, 44] [236]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33332_0⟩ | exact ⟨_,_,wcCell_33332_1⟩ | exact ⟨_,_,wcCell_33332_2⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33332:wcCoverProp [3, 3, 3, 3, 2] [236]:=wcCoverStep [3, 3, 3, 3] 2 [12, 30, 44] [236] (by decide) wcCover_3333 wcStep_33332


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333322_0 : wcCell [3, 3, 3, 3, 2] 2 236 [13069] [3, 5, 10] [(3,13069,44300)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333322 : wcStepProp [3, 3, 3, 3, 2] 2 [236] [13069]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  first | exact ⟨_,_,wcCell_333322_0⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333322:wcCoverProp [3, 3, 3, 3, 2, 2] [13069]:=wcCoverStep [3, 3, 3, 3, 2] 2 [236] [13069] (by decide) wcCover_33332 wcStep_333322


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333221_0 : wcCell [3, 3, 3, 3, 2, 2] 1 13069 [1061645, 1127181, 1585933, 1651469] [49, 50] [(16,1061645,786261),(17,1127181,785961),(18,1127181,786261),(32,1061645,800667),(33,1127181,800367),(34,1127181,800667),(48,1585933,800667),(49,1651469,800367),(50,1651469,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3333221 : wcStepProp [3, 3, 3, 3, 2, 2] 1 [13069] [1061645, 1127181, 1585933, 1651469]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  first | exact ⟨_,_,wcCell_3333221_0⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3333221:wcCoverProp [3, 3, 3, 3, 2, 2, 1] [1061645, 1127181, 1585933, 1651469]:=wcCoverStep [3, 3, 3, 3, 2, 2] 1 [13069] [1061645, 1127181, 1585933, 1651469] (by decide) wcCover_333322 wcStep_3333221


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332211_0 : wcCell [3, 3, 3, 3, 2, 2, 1] 1 1061645 [168833805, 170996493, 173028109] [49, 50, 69, 74, 76] [(80,168833805,16434824),(81,173028109,16434369),(82,173028109,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332211_1 : wcCell [3, 3, 3, 3, 2, 2, 1] 1 1127181 [168833805, 170996493, 173028109] [49, 50, 69, 76] [(80,173028109,14571144),(81,170996493,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332211_2 : wcCell [3, 3, 3, 3, 2, 2, 1] 1 1585933 [168833805, 170996493, 173028109] [49, 50, 69, 74, 76] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332211_3 : wcCell [3, 3, 3, 3, 2, 2, 1] 1 1651469 [168833805, 170996493, 173028109] [49, 50, 69, 76] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33332211 : wcStepProp [3, 3, 3, 3, 2, 2, 1] 1 [1061645, 1127181, 1585933, 1651469] [168833805, 170996493, 173028109]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33332211_0⟩ | exact ⟨_,_,wcCell_33332211_1⟩ | exact ⟨_,_,wcCell_33332211_2⟩ | exact ⟨_,_,wcCell_33332211_3⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33332211:wcCoverProp [3, 3, 3, 3, 2, 2, 1, 1] [168833805, 170996493, 173028109]:=wcCoverStep [3, 3, 3, 3, 2, 2, 1] 1 [1061645, 1127181, 1585933, 1651469] [168833805, 170996493, 173028109] (by decide) wcCover_3333221 wcStep_33332211

def wcBlow_33332211 (i:Fin 18):Fin 8:=wcRead 8 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 7] i.val

def wcRows_33332211:List (Nat×List Nat):=[(170996493,[0, 9, 17, 1, 10, 11, 8, 16, 6, 7])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_33332211:∀ i:Fin 8,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_33332211 x=i)).card=wcW [3, 3, 3, 3, 2, 2, 1, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33332211_0:wcFinalCheck 8 wcBlow_33332211 [168833805, 170996493, 173028109] wcRows_33332211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33332211:wcFinalCheck 8 wcBlow_33332211 [168833805, 170996493, 173028109] wcRows_33332211:=by
  exact wcFinal_33332211_0


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333_0 : wcCell [3, 3, 3, 3] 3 12 [236] [3, 5, 10, 12] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333_1 : wcCell [3, 3, 3, 3] 3 30 [236] [3, 12] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333_2 : wcCell [3, 3, 3, 3] 3 44 [236] [3, 5, 10] [(3,236,2930)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33333 : wcStepProp [3, 3, 3, 3] 3 [12, 30, 44] [236]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33333_0⟩ | exact ⟨_,_,wcCell_33333_1⟩ | exact ⟨_,_,wcCell_33333_2⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33333:wcCoverProp [3, 3, 3, 3, 3] [236]:=wcCoverStep [3, 3, 3, 3] 3 [12, 30, 44] [236] (by decide) wcCover_3333 wcStep_33333


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333331_0 : wcCell [3, 3, 3, 3, 3] 1 236 [236, 16620, 24812] [] [(0,236,44790),(1,16620,40300),(2,16620,40850),(3,24812,39375),(4,16620,43130),(5,24812,41625),(8,16620,43680),(10,24812,42355),(16,16620,44790),(20,24812,44605),(24,24812,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333331 : wcStepProp [3, 3, 3, 3, 3] 1 [236] [236, 16620, 24812]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  first | exact ⟨_,_,wcCell_333331_0⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333331:wcCoverProp [3, 3, 3, 3, 3, 1] [236, 16620, 24812]:=wcCoverStep [3, 3, 3, 3, 3] 1 [236] [236, 16620, 24812] (by decide) wcCover_33333 wcStep_333331


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333311_0 : wcCell [3, 3, 3, 3, 3, 1] 1 236 [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244] [35, 37, 42, 52, 56] [(32,1048812,800667),(33,1573100,792495),(34,1573100,793389),(35,1835244,790695),(36,1573100,797673),(37,1835244,794937),(40,1573100,798567),(42,1835244,796125),(48,1573100,800667),(52,1835244,800367),(56,1835244,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333311_1 : wcCell [3, 3, 3, 3, 3, 1] 1 16620 [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244] [35, 37, 42] [(3,410381,799899),(32,1573100,699825),(33,1327702,799977),(34,1327702,800289),(35,1458957,799899),(36,1327340,800367),(37,1458524,800025),(40,1327340,800667),(42,1458524,800625)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333311_2 : wcCell [3, 3, 3, 3, 3, 1] 1 24812 [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244] [35, 37] [(1,410381,697029),(3,221426,798519),(5,221426,800661),(32,1835244,699825),(33,1458957,697029),(34,1458524,694947),(35,1270002,798519),(36,1458524,697173),(37,1270002,800661)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3333311 : wcStepProp [3, 3, 3, 3, 3, 1] 1 [236, 16620, 24812] [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_3333311_0⟩ | exact ⟨_,_,wcCell_3333311_1⟩ | exact ⟨_,_,wcCell_3333311_2⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3333311:wcCoverProp [3, 3, 3, 3, 3, 1, 1] [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244]:=wcCoverStep [3, 3, 3, 3, 3, 1] 1 [236, 16620, 24812] [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244] (by decide) wcCover_333331 wcStep_3333311


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_0 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 221426 [74858844, 81527026, 93848333, 148128154] [35, 38, 73, 88] [(96,81527026,12535432),(97,74858844,12527116)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_1 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 410381 [74858844, 81527026, 93848333, 148128154] [37, 42, 44, 81, 82] [(96,93848333,12535432),(97,148128154,14598787),(98,148128154,14599256)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_2 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1048812 [74858844, 81527026, 93848333, 148128154] [35, 37, 42, 52, 56, 67, 69, 74, 84, 88] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_3 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1270002 [74858844, 81527026, 93848333, 148128154] [35, 38, 73, 88] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_4 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1327340 [74858844, 81527026, 93848333, 148128154] [35, 37, 42, 67, 69, 84] [(37,148128154,16201857),(67,148128154,16434705)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_5 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1327702 [74858844, 81527026, 93848333, 148128154] [35, 41, 44, 67, 82, 84] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_6 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1458524 [74858844, 81527026, 93848333, 148128154] [35, 37, 44, 67, 82] [(34,148128154,12530784),(35,74858844,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_7 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1458957 [74858844, 81527026, 93848333, 148128154] [37, 42, 44, 81, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_8 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1573100 [74858844, 81527026, 93848333, 148128154] [35, 37, 42, 52, 56, 67, 69, 74] [(35,93848333,16433690)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33333111_9 : wcCell [3, 3, 3, 3, 3, 1, 1] 1 1835244 [74858844, 81527026, 93848333, 148128154] [35, 37, 42, 52, 56, 67, 69] [(33,93848333,14595140),(35,81527026,16431121),(37,81527026,16434817)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33333111 : wcStepProp [3, 3, 3, 3, 3, 1, 1] 1 [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244] [74858844, 81527026, 93848333, 148128154]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  all_goals first | exact ⟨_,_,wcCell_33333111_0⟩ | exact ⟨_,_,wcCell_33333111_1⟩ | exact ⟨_,_,wcCell_33333111_2⟩ | exact ⟨_,_,wcCell_33333111_3⟩ | exact ⟨_,_,wcCell_33333111_4⟩ | exact ⟨_,_,wcCell_33333111_5⟩ | exact ⟨_,_,wcCell_33333111_6⟩ | exact ⟨_,_,wcCell_33333111_7⟩ | exact ⟨_,_,wcCell_33333111_8⟩ | exact ⟨_,_,wcCell_33333111_9⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33333111:wcCoverProp [3, 3, 3, 3, 3, 1, 1, 1] [74858844, 81527026, 93848333, 148128154]:=wcCoverStep [3, 3, 3, 3, 3, 1, 1] 1 [221426, 410381, 1048812, 1270002, 1327340, 1327702, 1458524, 1458957, 1573100, 1835244] [74858844, 81527026, 93848333, 148128154] (by decide) wcCover_3333311 wcStep_33333111

def wcBlow_33333111 (i:Fin 18):Fin 8:=wcRead 8 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 7] i.val

def wcRows_33333111:List (Nat×List Nat):=[(74858844,[6, 3, 16, 7, 4, 5, 2, 15, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_33333111:∀ i:Fin 8,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_33333111 x=i)).card=wcW [3, 3, 3, 3, 3, 1, 1, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33333111_0:wcFinalCheck 8 wcBlow_33333111 [74858844, 81527026, 93848333, 148128154] wcRows_33333111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_33333111:wcFinalCheck 8 wcBlow_33333111 [74858844, 81527026, 93848333, 148128154] wcRows_33333111:=by
  exact wcFinal_33333111_0


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_33222222:wcActualProp [3, 3, 2, 2, 2, 2, 2, 2]:=wcFinalActual [3, 3, 2, 2, 2, 2, 2, 2] [27743873, 28012625, 30206209, 45295233, 45303313, 81084513, 104403489, 104466963, 145037889] wcBlow_33222222 wcRows_33222222 wcCover_33222222 wcFinal_33222222 wcBlowCard_33222222


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_33322221:wcActualProp [3, 3, 3, 2, 2, 2, 2, 1]:=wcFinalActual [3, 3, 3, 2, 2, 2, 2, 1] [51728547, 53825699, 203772067] wcBlow_33322221 wcRows_33322221 wcCover_33322221 wcFinal_33322221 wcBlowCard_33322221


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_33332211:wcActualProp [3, 3, 3, 3, 2, 2, 1, 1]:=wcFinalActual [3, 3, 3, 3, 2, 2, 1, 1] [168833805, 170996493, 173028109] wcBlow_33332211 wcRows_33332211 wcCover_33332211 wcFinal_33332211 wcBlowCard_33332211


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_33333111:wcActualProp [3, 3, 3, 3, 3, 1, 1, 1]:=wcFinalActual [3, 3, 3, 3, 3, 1, 1, 1] [74858844, 81527026, 93848333, 148128154] wcBlow_33333111 wcRows_33333111 wcCover_33333111 wcFinal_33333111 wcBlowCard_33333111


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_2222222 :
    wcCoverProp [2,2,2,2,2,2,2] [104096,244616,255136,382624,414209,477448,747616,844964,1159504]:=by
  classical
  intro Q ht hW
  have hw:∀ i:Fin 7,wcW [2,2,2,2,2,2,2] i=2:=by decide
  have hα (A:Finset (Fin 7)) (hI:Q.IsIndepSet (A:Set (Fin 7))):A.card≤3:=by
    have H:=hW A hI
    simp only [hw,sum_const,Nat.nsmul_eq_mul] at H
    omega
  have hd (i:Fin 7):Q.degree i≤3:=by
    rw [←card_neighborFinset_eq_degree]
    apply hα
    simpa using (Q.isIndepSet_neighborSet_of_triangleFree ht i)
  obtain ⟨m,hm,e,he⟩:=tcCover 7 (by decide) Q ht hα hd
  exact ⟨m,hm,e,fun i=>by rw [hw,hw],he⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_0 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 104096 [15062688, 28012624, 104403489] [7, 11, 21, 42, 84, 104, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_1 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 244616 [15062688, 28012624, 104403489] [7, 14, 49, 112] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_2 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 255136 [15062688, 28012624, 104403489] [7, 11, 21, 25, 38, 88] [(11,28012624,12523546),(21,28012624,12534466)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_3 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 382624 [15062688, 28012624, 104403489] [7, 11, 21, 42, 84] [(6,28012624,4085144),(7,15062688,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_4 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 414209 [15062688, 28012624, 104403489] [13, 14, 21, 22, 41, 42, 81, 82, 97, 98] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_5 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 477448 [15062688, 28012624, 104403489] [7, 14, 19, 26, 37, 44, 81, 97] [(7,104403489,16360288)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_6 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 747616 [15062688, 28012624, 104403489] [7, 11, 22, 26, 37, 73, 97] [(3,104403489,3569328),(7,28012624,16204496),(11,28012624,16434768)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_7 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 844964 [15062688, 28012624, 104403489] [11, 21, 25, 98, 100] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_22222222_8 : wcCell [2, 2, 2, 2, 2, 2, 2] 2 1159504 [15062688, 28012624, 104403489] [7, 13, 35, 50, 76, 88] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_22222222 : wcStepProp [2, 2, 2, 2, 2, 2, 2] 2 [104096, 244616, 255136, 382624, 414209, 477448, 747616, 844964, 1159504] [15062688, 28012624, 104403489]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_22222222_0⟩
  · exact ⟨_,_,wcCell_22222222_1⟩
  · exact ⟨_,_,wcCell_22222222_2⟩
  · exact ⟨_,_,wcCell_22222222_3⟩
  · exact ⟨_,_,wcCell_22222222_4⟩
  · exact ⟨_,_,wcCell_22222222_5⟩
  · exact ⟨_,_,wcCell_22222222_6⟩
  · exact ⟨_,_,wcCell_22222222_7⟩
  · exact ⟨_,_,wcCell_22222222_8⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_22222222:wcCoverProp [2, 2, 2, 2, 2, 2, 2, 2] [15062688, 28012624, 104403489]:=wcCoverStep [2, 2, 2, 2, 2, 2, 2] 2 [104096, 244616, 255136, 382624, 414209, 477448, 747616, 844964, 1159504] [15062688, 28012624, 104403489] (by decide) wcCover_2222222 wcStep_22222222

def wcOneTripleCert (m:Nat) (i:Fin 8):Nat×Nat :=
  (([(120501504,15062688,16434824),(120501505,15062688,14570689),(120501506,15062688,13871641),(120501507,15062688,10056011),(120501508,15062688,9113195),(120501509,15062688,5268445),(120501510,15062688,4332797),(120501511,15062688,575407),(224100992,28012624,16434824),(224100993,28012624,14596225),(224100994,23782560,16434705),(224100995,23916674,16203985),(224100996,23916674,12519626),(224100997,23782560,9207121),(224100998,23916674,8518545),(224100999,23916674,1171338),(835227912,104403489,16434824),(835227913,104403489,14599809),(835227914,104403489,11788826),(835227915,104403489,11759706),(835227916,74621508,16419025),(835227917,74621508,16275217),(835227918,74621508,10740835),(835227919,74621508,1565788)]:List (Nat×Nat×Nat)).find? (fun r=>r.1==m*8+i.val)).getD (0,0,0) |>.2

def wcOneTripleOK (m:Nat) (i:Fin 8) : Prop :=
  (wcOneTripleCert m i).1∈([15062688,23782560,23916674,28012624,74621508,104403489]:List Nat) ∧
  Function.Injective (tcPerm 8 (wcOneTripleCert m i).2) ∧
  tcPerm 8 (wcOneTripleCert m i).2 i=0 ∧
  ∀ j k:Fin 8,tcMask m j k=tcMask (wcOneTripleCert m i).1
    (tcPerm 8 (wcOneTripleCert m i).2 j) (tcPerm 8 (wcOneTripleCert m i).2 k)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcOneTripleFinite : ∀ m∈([15062688,28012624,104403489]:List Nat),∀ i:Fin 8,wcOneTripleOK m i:=by
  intro m hm
  simp at hm
  rcases hm with rfl|rfl|rfl <;> unfold wcOneTripleOK Function.Injective <;> decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_32222222 :
    wcCoverProp [3,2,2,2,2,2,2,2] [15062688,23782560,23916674,28012624,74621508,104403489]:=by
  classical
  intro Q ht hW
  have hW2:∀ i:Fin 8,wcW [2,2,2,2,2,2,2,2] i≤wcW [3,2,2,2,2,2,2,2] i:=by decide
  have hW' (A:Finset (Fin 8)) (hI:Q.IsIndepSet (A:Set (Fin 8))):
      (∑ i∈A,wcW [2,2,2,2,2,2,2,2] i)≤7:=
    (sum_le_sum (fun i _=>hW2 i)).trans (hW A hI)
  obtain ⟨m,hm,e,_,he⟩:=wcCover_22222222 Q ht hW'
  obtain ⟨hb,hi,hz,hE⟩:=wcOneTripleFinite m hm (e 0)
  let E:Fin 8≃Fin 8:=Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  refine ⟨(wcOneTripleCert m (e 0)).1,hb,e.trans E,?_,?_⟩
  · intro i
    have hw:∀ j:Fin 8,wcW [3,2,2,2,2,2,2,2] j=if j=0 then 3 else 2:=by decide
    rw [hw,hw]
    have h0:E (e 0)=0:=hz
    have hh:E (e i)=0↔i=0:=by
      constructor
      · intro h
        exact e.injective (E.injective (h.trans h0.symm))
      · intro h;subst i;exact h0
    simp [hh]
  · intro i j
    exact (he i j).trans (by rw [hE];rfl)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_322222221_0 : wcCell [3, 2, 2, 2, 2, 2, 2, 2] 1 15062688 packedList157 [7, 11, 21] [(1,283498144,381367044),(3,34658179594,360150444),(5,34658179594,362063556),(6,51570611977,352019412),(7,51839047433,352019412),(9,34657783560,370255572),(11,51838135874,364875732),(17,34657783560,371702124),(21,51838135874,366328116)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_322222221_1 : wcCell [3, 2, 2, 2, 2, 2, 2, 2] 1 23782560 packedList157 [7, 11, 21, 25] [(1,292218016,381367044),(3,1365959840,377109612),(5,1365959840,381367044),(7,1902830752,381367044),(9,34683859272,366909444),(11,35757601096,366909444),(17,34683859272,375424236),(21,35757601096,375424236),(25,51864014152,370641996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_322222221_2 : wcCell [3, 2, 2, 2, 2, 2, 2, 2] 1 23916674 packedList157 [11, 25, 35] [(1,292352130,381367044),(3,1370286337,381366972),(9,34746469474,370636164),(10,35551843409,370636092),(11,35820278865,370636092),(14,36088646754,370636164),(17,34683871330,375424236),(25,51864407138,370641996),(33,34683151617,376170660),(35,35756893441,376170660)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_322222221_3 : wcCell [3, 2, 2, 2, 2, 2, 2, 2] 1 28012624 packedList157 [7, 13, 35, 73, 97] [(1,296448080,381367044),(3,833318992,381367044),(5,34687342672,365261652),(7,35224213584,365261652),(9,34658250888,361011420),(13,51838342280,361004940),(33,34687342672,376170732),(35,35224213584,376170732),(65,34658250888,377109684),(73,51839047432,372269124),(97,51838342280,372385764)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_322222221_4 : wcCell [3, 2, 2, 2, 2, 2, 2, 2] 1 74621508 packedList157 [11, 13, 35, 37] [(1,343056964,381367044),(3,4638412968,377108172),(5,4638412968,381359916),(9,4638032396,381361212),(11,6785646866,377103060),(13,6785646866,381354732),(33,34833868000,376169364),(35,39128843544,371911212),(37,39128843544,376162884)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_322222221_5 : wcCell [3, 2, 2, 2, 2, 2, 2, 2] 1 104403489 packedList157 [21, 41, 49, 69, 73] [(1,372838945,381367044),(5,2520322593,381313908),(9,2520322593,381367044),(17,34734736908,370815516),(21,36882351378,370815588),(33,34734736908,370868652),(41,36882351378,370869372),(49,51914606092,370868652),(65,34734641697,377115516),(69,36882125345,377062380),(73,36882125345,377115516)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_322222221 : wcStepProp [3, 2, 2, 2, 2, 2, 2, 2] 1 [15062688, 23782560, 23916674, 28012624, 74621508, 104403489] [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752, 2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330, 34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865, 36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152, 51864407138, 51914606092]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_322222221_0⟩
  · exact ⟨_,_,wcCell_322222221_1⟩
  · exact ⟨_,_,wcCell_322222221_2⟩
  · exact ⟨_,_,wcCell_322222221_3⟩
  · exact ⟨_,_,wcCell_322222221_4⟩
  · exact ⟨_,_,wcCell_322222221_5⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_322222221:wcCoverProp [3, 2, 2, 2, 2, 2, 2, 2, 1] [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752, 2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330, 34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865, 36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152, 51864407138, 51914606092]:=wcCoverStep [3, 2, 2, 2, 2, 2, 2, 2] 1 [15062688, 23782560, 23916674, 28012624, 74621508, 104403489] [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752, 2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330, 34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865, 36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152, 51864407138, 51914606092] (by decide) wcCover_32222222 wcStep_322222221

def wcBlow_322222221 (i:Fin 18):Fin 9:=wcRead 9 (by decide) [0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8] i.val

def wcRows_322222221:List (Nat×List Nat):=[(1902830752,[5, 3, 9, 6, 7, 8, 2, 4, 0, 1]),(35224213584,[3, 5, 11, 4, 7, 8, 2, 6, 0, 1]),(36088646754,[7, 3, 13, 8, 15, 16, 2, 4, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_322222221:∀ i:Fin 9,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_322222221 x=i)).card=wcW [3, 2, 2, 2, 2, 2, 2, 2, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_322222221_0:wcFinalCheck 9 wcBlow_322222221 [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752] wcRows_322222221:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_322222221_10:wcFinalCheck 9 wcBlow_322222221 [2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330] wcRows_322222221:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_322222221_20:wcFinalCheck 9 wcBlow_322222221 [34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865] wcRows_322222221:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_322222221_30:wcFinalCheck 9 wcBlow_322222221 [36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152] wcRows_322222221:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_322222221_40:wcFinalCheck 9 wcBlow_322222221 [51864407138, 51914606092] wcRows_322222221:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_322222221:wcFinalCheck 9 wcBlow_322222221 [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752, 2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330, 34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865, 36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152, 51864407138, 51914606092] wcRows_322222221:=by
  change wcFinalCheck 9 wcBlow_322222221 ([283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752]++[2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330]++[34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865]++[36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152]++[51864407138, 51914606092]) wcRows_322222221
  unfold wcFinalCheck
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨wcFinal_322222221_0,wcFinal_322222221_10⟩,wcFinal_322222221_20⟩,wcFinal_322222221_30⟩,wcFinal_322222221_40⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_0 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 104020 packedList164 [13, 50] [(3,6395476,16434824),(20,201500876,15852872),(40,201500876,15940232),(84,234985100,16373000),(104,234985100,16431240)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_1 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 170577 packedList164 [13, 22, 41, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_2 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 174849 packedList164 [13, 14, 37, 49, 74, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_3 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 206465 packedList164 [13, 14, 21, 38, 73, 81] [(5,10692225,16434824),(13,145496145,16137352),(21,145037889,16148104)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_4 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 346627 packedList164 [14, 22, 41, 81, 97] [(100,210061827,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_5 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 414209 packedList164 [13, 14, 21, 22, 41, 42, 81, 82, 97, 98] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_6 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 432769 packedList164 [13, 14, 21, 41, 49] [(5,70427025,16368968),(9,70427025,16398984),(13,104370709,16362248),(21,103455249,16373000),(41,103455249,16431240)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_7 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 441217 packedList164 [13, 14, 49] [(5,137261141,15838088),(9,137261141,15838536),(13,204370005,15838536)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_8 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 448593 packedList164 [13, 22, 41, 82] [(24,50780241,16434824),(28,59168849,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_9 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 449025 packedList164 [13, 14, 21, 22, 41, 82] [(14,55010561,16197832),(21,55010561,16434369)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_10 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 449105 packedList164 [13, 22, 41, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_11 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 464513 packedList164 [13, 14, 21, 42, 81] [(9,70459729,16398984),(13,104403469,16362248)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_12 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 477449 packedList164 [14, 26, 37, 81, 97] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_13 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 479745 packedList164 [13, 14, 21, 22, 41, 42, 81, 97] [(13,104403489,16362248)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_14 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 480897 packedList164 [13, 14, 21, 42, 81] [(9,19355265,16434824),(13,27743873,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_15 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 481793 packedList164 [13, 14, 21, 22, 41, 81, 97] [(5,36399137,16430344),(13,52914433,16197832),(21,52914433,16434376)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_16 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 575521 packedList164 [21, 22, 25, 26, 37, 41, 70, 74] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_17 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 711185 packedList164 [13, 21, 22, 41] [(5,19720453,16434376),(12,25877009,16434824),(13,27974161,16434824),(17,138028677,16147656),(21,154805893,16147656)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_18 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 743945 packedList164 [14, 21, 22, 97] [(5,19753219,16434376),(21,154806915,16147656)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_19 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 747617 packedList164 [22, 26, 37, 73, 97] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_20 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 749649 packedList164 [13, 22, 73, 97] [(5,19755077,16434376),(13,28012625,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_21 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 829571 packedList164 [14, 25, 49, 70] [(20,76843651,16406152),(28,110660115,16373896),(52,109881475,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_22 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 829697 packedList164 [13, 14, 25, 26, 37, 49, 70] [(13,81084513,16398977)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_23 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 844950 packedList164 [25, 98] [(3,7136406,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_24 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 844965 packedList164 [21, 25, 98] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_25 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 846081 packedList164 [13, 14, 25, 26, 37, 70] [(12,26011905,16434824),(13,30206209,16205441),(14,30206209,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_26 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 846113 packedList164 [25, 26, 37, 70] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_27 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 923729 packedList164 [13, 22, 41, 97] [(5,70664333,16397640),(13,104466963,16362248),(56,118364241,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_28 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1222860 packedList164 [37, 74] [(3,7514316,16434824),(12,51693654,16427208),(28,59943116,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_29 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1223049 packedList164 [14, 37, 49, 74] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_30 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1223425 packedList164 [13, 14, 37, 49, 74, 82] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_31 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1237077 packedList164 [13, 37, 82] [(20,51695701,16434376),(28,59957333,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_32 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1237153 packedList164 [21, 25, 37, 38, 74] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_33 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1255041 packedList164 [13, 14, 21, 38, 73, 81] [(5,11740801,16434824),(13,45303313,16431240),(21,45295233,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_34 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1269841 packedList164 [13, 22, 37, 38, 73] [(5,11755601,16434824),(12,43212937,16431240),(13,45310089,16431240),(28,59990097,16434824),(37,146544721,16205448)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33222221_35 : wcCell [3, 3, 2, 2, 2, 2, 2] 1 1836193 packedList164 [21, 25, 38, 42, 69, 70] [(52,110888097,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33222221 : wcStepProp [3, 3, 2, 2, 2, 2, 2] 1 [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193] [6395476, 7136406, 7514316, 10692225, 11740801, 11755601, 19355265, 19720453, 19753219, 19755077, 25877009, 26011905, 27743873, 27974161, 28012625, 30206209, 36399137, 43212937, 45295233, 45303313, 45310089, 50780241, 51693654, 51695701, 52914433, 55010561, 59168849, 59943116, 59957333, 59990097, 70427025, 70459729, 70664333, 76843651, 81084513, 103455249, 104370709, 104403469, 104403489, 104466963, 109881475, 110660115, 110888097, 118364241, 137261141, 138028677, 145037889, 145496145, 146544721, 154805893, 154806915, 201500876, 204370005, 210061827, 234985100]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_33222221_0⟩
  · exact ⟨_,_,wcCell_33222221_1⟩
  · exact ⟨_,_,wcCell_33222221_2⟩
  · exact ⟨_,_,wcCell_33222221_3⟩
  · exact ⟨_,_,wcCell_33222221_4⟩
  · exact ⟨_,_,wcCell_33222221_5⟩
  · exact ⟨_,_,wcCell_33222221_6⟩
  · exact ⟨_,_,wcCell_33222221_7⟩
  · exact ⟨_,_,wcCell_33222221_8⟩
  · exact ⟨_,_,wcCell_33222221_9⟩
  · exact ⟨_,_,wcCell_33222221_10⟩
  · exact ⟨_,_,wcCell_33222221_11⟩
  · exact ⟨_,_,wcCell_33222221_12⟩
  · exact ⟨_,_,wcCell_33222221_13⟩
  · exact ⟨_,_,wcCell_33222221_14⟩
  · exact ⟨_,_,wcCell_33222221_15⟩
  · exact ⟨_,_,wcCell_33222221_16⟩
  · exact ⟨_,_,wcCell_33222221_17⟩
  · exact ⟨_,_,wcCell_33222221_18⟩
  · exact ⟨_,_,wcCell_33222221_19⟩
  · exact ⟨_,_,wcCell_33222221_20⟩
  · exact ⟨_,_,wcCell_33222221_21⟩
  · exact ⟨_,_,wcCell_33222221_22⟩
  · exact ⟨_,_,wcCell_33222221_23⟩
  · exact ⟨_,_,wcCell_33222221_24⟩
  · exact ⟨_,_,wcCell_33222221_25⟩
  · exact ⟨_,_,wcCell_33222221_26⟩
  · exact ⟨_,_,wcCell_33222221_27⟩
  · exact ⟨_,_,wcCell_33222221_28⟩
  · exact ⟨_,_,wcCell_33222221_29⟩
  · exact ⟨_,_,wcCell_33222221_30⟩
  · exact ⟨_,_,wcCell_33222221_31⟩
  · exact ⟨_,_,wcCell_33222221_32⟩
  · exact ⟨_,_,wcCell_33222221_33⟩
  · exact ⟨_,_,wcCell_33222221_34⟩
  · exact ⟨_,_,wcCell_33222221_35⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33222221:wcCoverProp [3, 3, 2, 2, 2, 2, 2, 1] [6395476, 7136406, 7514316, 10692225, 11740801, 11755601, 19355265, 19720453, 19753219, 19755077, 25877009, 26011905, 27743873, 27974161, 28012625, 30206209, 36399137, 43212937, 45295233, 45303313, 45310089, 50780241, 51693654, 51695701, 52914433, 55010561, 59168849, 59943116, 59957333, 59990097, 70427025, 70459729, 70664333, 76843651, 81084513, 103455249, 104370709, 104403469, 104403489, 104466963, 109881475, 110660115, 110888097, 118364241, 137261141, 138028677, 145037889, 145496145, 146544721, 154805893, 154806915, 201500876, 204370005, 210061827, 234985100]:=wcCoverStep [3, 3, 2, 2, 2, 2, 2] 1 [104020, 170577, 174849, 206465, 346627, 414209, 432769, 441217, 448593, 449025, 449105, 464513, 477449, 479745, 480897, 481793, 575521, 711185, 743945, 747617, 749649, 829571, 829697, 844950, 844965, 846081, 846113, 923729, 1222860, 1223049, 1223425, 1237077, 1237153, 1255041, 1269841, 1836193] [6395476, 7136406, 7514316, 10692225, 11740801, 11755601, 19355265, 19720453, 19753219, 19755077, 25877009, 26011905, 27743873, 27974161, 28012625, 30206209, 36399137, 43212937, 45295233, 45303313, 45310089, 50780241, 51693654, 51695701, 52914433, 55010561, 59168849, 59943116, 59957333, 59990097, 70427025, 70459729, 70664333, 76843651, 81084513, 103455249, 104370709, 104403469, 104403489, 104466963, 109881475, 110660115, 110888097, 118364241, 137261141, 138028677, 145037889, 145496145, 146544721, 154805893, 154806915, 201500876, 204370005, 210061827, 234985100] (by decide) wcCover_3322222 wcStep_33222221


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_0 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 6395476 packedList186 [13, 50, 204, 212, 232, 240] [(84,30071166604,381254940),(104,30071166604,381361212),(148,35366545612,341934948),(168,35366545612,342094356),(212,64430904972,381254940),(232,64430904972,381361212)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_1 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 7136406 packedList186 [25, 98, 156, 228] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_2 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 7514316 packedList186 [37, 74, 156, 180, 216] [(12,857000022,343090980),(28,7523707084,381367044),(140,35216738390,343090980),(156,41883445452,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_3 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 10692225 packedList186 [13, 14, 21, 38, 73, 81, 240] [(21,26378150281,379726300)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_4 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 11740801 packedList186 [13, 14, 21, 38, 73, 81] [(5,4870849577,380887516),(13,7001655555,381354724),(21,7001548097,380893996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_5 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 11755601 packedList186 [13, 22, 37, 38, 73, 216] [(12,2467647619,343090980),(13,7001657413,381354724),(28,7527948369,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_6 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 19355265 packedList186 [13, 14, 21, 42, 81] [(9,17855953225,380299780),(13,18929695049,380299780)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_7 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 19720453 packedList186 [13, 25, 26, 37, 228] [(12,17591726165,341931060),(13,18929709139,379722412)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_8 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 19753219 packedList186 [14, 25, 26, 97, 228] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_9 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 19755077 packedList186 [13, 26, 69, 97] [(9,17855965283,380194804),(13,18929707107,380194804)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_10 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 25877009 packedList186 [13, 21, 22, 41] [(5,17591726165,380192220),(12,25971351921,380175372),(13,26239787377,380175372),(17,3359254149,342525276),(21,26114678869,380198700),(145,37718992517,342525276)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_11 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 26011905 packedList186 [13, 14, 25, 26, 37, 70] [(12,18397032529,380194812),(13,18933903441,379722412),(14,18933903441,380194812)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_12 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 27743873 packedList186 [13, 14, 21, 42, 81] [(9,18929695049,342036028),(13,26512609875,379124956)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_13 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 27974161 packedList186 [13, 21, 22, 41] [(5,18929709139,341456068),(12,26239787377,341911620),(13,26512384369,379702972),(17,3898222211,342052876),(21,10407010387,341462548)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_14 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 28012625 packedList186 [13, 22, 73, 97] [(5,18929707107,341928460),(13,26512372617,379597996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_15 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 30206209 packedList186 [13, 14, 25, 26, 37, 70] [(12,18933903441,341931060),(13,18669662289,380194812),(14,18938097745,380194812)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_16 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 36399137 packedList186 [21, 22, 25, 26, 37, 73, 97] [(17,17586199201,380789676),(21,19733682849,380316636),(25,19733682849,380789676)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_17 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 43212937 packedList186 [14, 21, 37, 38, 81] [(5,2467647619,381366396),(20,19478964483,380789028),(21,19747399939,380789028),(28,20544313865,380789676),(37,19647834243,380894004)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_18 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 45295233 packedList186 [13, 14, 21, 38, 73, 81] [(5,7001548097,342630244),(13,3805456961,381367036),(21,20019599937,380316628)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_19 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 45303313 packedList186 [13, 21, 22, 38, 73, 81] [(5,7001655555,343102636),(13,3805456961,343097452),(21,20020094083,380789020)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_20 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 45310089 packedList186 [14, 21, 37, 38, 81] [(5,7001657413,343102636),(20,19747399939,342525276),(21,20019995909,380789020),(28,18682042889,342525924),(37,7136224325,342630244)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_21 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 50780241 packedList186 [13, 22, 41, 82] [(24,25971444081,380200644),(28,27045185905,380200644)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_22 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 51693654 packedList186 [41, 82, 131] [(3,857000022,381367044),(131,35216738390,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_23 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 51695701 packedList186 [13, 41, 82] [(24,25971444325,380200644),(28,27045186149,380200644)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_24 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 52914433 packedList186 [13, 14, 25, 26, 37, 81, 97] [(9,19733682849,342508428),(13,18676718241,380772180),(25,26242081169,380200644)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_25 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 55010561 packedList186 [13, 14, 25, 26, 38, 81] [(13,18678815329,380772180),(26,26512613769,380200644)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_26 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 59168849 packedList186 [13, 22, 41, 82] [(24,27045185905,341936892),(28,30299826957,379610316)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_27 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 59943116 packedList186 [37, 74, 131] [(3,7523707084,343103292),(131,41883445452,343103292)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_28 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 59957333 packedList186 [13, 37, 82] [(20,27045186149,341934948),(28,30299822705,379604476)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_29 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 59990097 packedList186 [13, 22, 37, 38, 73] [(5,7527948369,343103292),(12,20544313865,342508428),(13,18682042889,380772180),(28,27053566849,380200644),(37,7662737489,342630900)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_30 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 70427025 packedList186 [13, 25, 37, 38, 49, 216] [(13,7052017763,381354724),(49,22151309891,380893996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_31 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 70459729 packedList186 [13, 37, 38, 50, 73, 216] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_32 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 70664333 packedList186 [21, 37, 42, 81, 156] [(28,7586857101,381367044),(37,22151323731,380881684),(156,41946595469,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_33 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 76843651 packedList186 [14, 41, 49, 70] [(36,21643696297,380887516),(44,23774415123,380882332),(52,23774402897,380893996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_34 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 81084513 packedList186 [22, 26, 37, 38, 41, 42, 69] [(38,22184864259,380881692)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_35 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 103455249 packedList186 [13, 21, 22, 41, 49] [(5,7052017763,343037188),(13,3863680521,381367036),(17,22151309891,342525268),(21,20037380675,380789020),(49,26512384393,380369764)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_36 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 104370709 packedList186 [13, 21, 41, 49, 50, 204] [(21,20037380675,342466300),(41,20037380675,342625060)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_37 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 104403469 packedList186 [21, 42, 49, 50, 69, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_38 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 104403489 packedList186 [21, 22, 41, 42, 49, 50, 69, 73] [(49,26512875617,380369764)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_39 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 104466963 packedList186 [22, 41, 49, 73] [(17,22151323731,342525268),(44,18707722633,342618588),(49,26512773651,380369116)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_40 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 109881475 packedList186 [14, 25, 49, 70] [(20,23774402897,342525268),(28,20578347589,380789668),(52,28135572881,380369116)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_41 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 110660115 packedList186 [22, 41, 49, 70] [(36,23774415123,342630244),(44,20578347589,342625060),(52,28135968915,380369116)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_42 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 110888097 packedList186 [21, 25, 38, 42, 69, 70] [(52,28135967009,380369124)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_43 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 118364241 packedList186 [13, 22, 41, 97] [(5,7586857101,343037196),(13,18707722633,380772180),(56,30299858593,379839060),(133,41946595469,343037196)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_44 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 137261141 packedList186 [13, 97, 98, 156] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_45 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 138028677 packedList186 [13, 21, 73, 74, 180] [(12,3359254149,381367044),(13,3898222211,381314548),(140,37718992517,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_46 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 145037889 packedList186 [13, 14, 22, 41, 69, 97] [(5,26378150281,342984700),(13,13594825229,381237436),(69,26512368009,381248452)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_47 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 145496145 packedList186 [13, 22, 41, 69, 70, 97, 184] [(13,13594825229,342442972)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_48 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 146544721 packedList186 [13, 22, 41, 69, 70, 184] [(12,19647834243,343090980),(13,7136224325,381354724),(28,7662737489,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_49 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 154805893 packedList186 [13, 21, 73, 74, 180] [(12,26114678869,343039140),(13,10407010387,381250396)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_50 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 154806915 packedList186 [14, 49, 73, 74, 180] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_51 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 201500876 packedList186 [37, 74, 131, 156] [(131,35366545612,381367044),(140,41003829334,381354732),(156,42077432012,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_52 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 204370005 packedList186 [13, 97, 98, 156] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_53 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 210061827 packedList186 [14, 22, 41, 81, 97] [(100,30299859041,381359916)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_332222211_54 : wcCell [3, 3, 2, 2, 2, 2, 2, 1] 1 234985100 packedList186 [21, 42, 131] [(3,30071166604,343103292),(131,64430904972,343103292),(140,42077432012,341911620)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_332222211 : wcStepProp [3, 3, 2, 2, 2, 2, 2, 1] 1 [6395476, 7136406, 7514316, 10692225, 11740801, 11755601, 19355265, 19720453, 19753219, 19755077, 25877009, 26011905, 27743873, 27974161, 28012625, 30206209, 36399137, 43212937, 45295233, 45303313, 45310089, 50780241, 51693654, 51695701, 52914433, 55010561, 59168849, 59943116, 59957333, 59990097, 70427025, 70459729, 70664333, 76843651, 81084513, 103455249, 104370709, 104403469, 104403489, 104466963, 109881475, 110660115, 110888097, 118364241, 137261141, 138028677, 145037889, 145496145, 146544721, 154805893, 154806915, 201500876, 204370005, 210061827, 234985100] [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413, 7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165, 17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107, 18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083, 20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921, 25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393, 26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915, 30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452, 41946595469, 42077432012, 64430904972]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_332222211_0⟩
  · exact ⟨_,_,wcCell_332222211_1⟩
  · exact ⟨_,_,wcCell_332222211_2⟩
  · exact ⟨_,_,wcCell_332222211_3⟩
  · exact ⟨_,_,wcCell_332222211_4⟩
  · exact ⟨_,_,wcCell_332222211_5⟩
  · exact ⟨_,_,wcCell_332222211_6⟩
  · exact ⟨_,_,wcCell_332222211_7⟩
  · exact ⟨_,_,wcCell_332222211_8⟩
  · exact ⟨_,_,wcCell_332222211_9⟩
  · exact ⟨_,_,wcCell_332222211_10⟩
  · exact ⟨_,_,wcCell_332222211_11⟩
  · exact ⟨_,_,wcCell_332222211_12⟩
  · exact ⟨_,_,wcCell_332222211_13⟩
  · exact ⟨_,_,wcCell_332222211_14⟩
  · exact ⟨_,_,wcCell_332222211_15⟩
  · exact ⟨_,_,wcCell_332222211_16⟩
  · exact ⟨_,_,wcCell_332222211_17⟩
  · exact ⟨_,_,wcCell_332222211_18⟩
  · exact ⟨_,_,wcCell_332222211_19⟩
  · exact ⟨_,_,wcCell_332222211_20⟩
  · exact ⟨_,_,wcCell_332222211_21⟩
  · exact ⟨_,_,wcCell_332222211_22⟩
  · exact ⟨_,_,wcCell_332222211_23⟩
  · exact ⟨_,_,wcCell_332222211_24⟩
  · exact ⟨_,_,wcCell_332222211_25⟩
  · exact ⟨_,_,wcCell_332222211_26⟩
  · exact ⟨_,_,wcCell_332222211_27⟩
  · exact ⟨_,_,wcCell_332222211_28⟩
  · exact ⟨_,_,wcCell_332222211_29⟩
  · exact ⟨_,_,wcCell_332222211_30⟩
  · exact ⟨_,_,wcCell_332222211_31⟩
  · exact ⟨_,_,wcCell_332222211_32⟩
  · exact ⟨_,_,wcCell_332222211_33⟩
  · exact ⟨_,_,wcCell_332222211_34⟩
  · exact ⟨_,_,wcCell_332222211_35⟩
  · exact ⟨_,_,wcCell_332222211_36⟩
  · exact ⟨_,_,wcCell_332222211_37⟩
  · exact ⟨_,_,wcCell_332222211_38⟩
  · exact ⟨_,_,wcCell_332222211_39⟩
  · exact ⟨_,_,wcCell_332222211_40⟩
  · exact ⟨_,_,wcCell_332222211_41⟩
  · exact ⟨_,_,wcCell_332222211_42⟩
  · exact ⟨_,_,wcCell_332222211_43⟩
  · exact ⟨_,_,wcCell_332222211_44⟩
  · exact ⟨_,_,wcCell_332222211_45⟩
  · exact ⟨_,_,wcCell_332222211_46⟩
  · exact ⟨_,_,wcCell_332222211_47⟩
  · exact ⟨_,_,wcCell_332222211_48⟩
  · exact ⟨_,_,wcCell_332222211_49⟩
  · exact ⟨_,_,wcCell_332222211_50⟩
  · exact ⟨_,_,wcCell_332222211_51⟩
  · exact ⟨_,_,wcCell_332222211_52⟩
  · exact ⟨_,_,wcCell_332222211_53⟩
  · exact ⟨_,_,wcCell_332222211_54⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_332222211:wcCoverProp [3, 3, 2, 2, 2, 2, 2, 1, 1] [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413, 7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165, 17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107, 18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083, 20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921, 25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393, 26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915, 30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452, 41946595469, 42077432012, 64430904972]:=wcCoverStep [3, 3, 2, 2, 2, 2, 2, 1] 1 [6395476, 7136406, 7514316, 10692225, 11740801, 11755601, 19355265, 19720453, 19753219, 19755077, 25877009, 26011905, 27743873, 27974161, 28012625, 30206209, 36399137, 43212937, 45295233, 45303313, 45310089, 50780241, 51693654, 51695701, 52914433, 55010561, 59168849, 59943116, 59957333, 59990097, 70427025, 70459729, 70664333, 76843651, 81084513, 103455249, 104370709, 104403469, 104403489, 104466963, 109881475, 110660115, 110888097, 118364241, 137261141, 138028677, 145037889, 145496145, 146544721, 154805893, 154806915, 201500876, 204370005, 210061827, 234985100] [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413, 7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165, 17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107, 18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083, 20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921, 25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393, 26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915, 30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452, 41946595469, 42077432012, 64430904972] (by decide) wcCover_33222221 wcStep_332222211

def wcBlow_332222211 (i:Fin 18):Fin 9:=wcRead 9 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8] i.val

def wcRows_332222211:List (Nat×List Nat):=[(3805456961,[8, 6, 16, 9, 12, 13, 2, 7, 0, 1]),(3863680521,[8, 6, 12, 9, 10, 11, 5, 7, 3, 4]),(7662737489,[12, 8, 14, 13, 6, 7, 2, 9, 0, 1]),(18669662289,[8, 6, 12, 9, 14, 15, 2, 7, 0, 1]),(18676718241,[8, 14, 10, 9, 6, 7, 2, 15, 0, 1]),(18678815329,[6, 14, 12, 7, 8, 9, 2, 15, 0, 1]),(18682042889,[10, 6, 12, 11, 14, 15, 2, 7, 0, 1]),(18707722633,[6, 14, 12, 7, 10, 11, 2, 15, 0, 1]),(20578347589,[8, 6, 16, 9, 12, 13, 2, 7, 0, 1]),(37718992517,[10, 6, 14, 11, 8, 9, 2, 7, 0, 1]),(41946595469,[12, 6, 14, 13, 10, 11, 2, 7, 0, 1]),(42077432012,[6, 3, 17, 7, 4, 5, 2, 16, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_332222211:∀ i:Fin 9,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_332222211 x=i)).card=wcW [3, 3, 2, 2, 2, 2, 2, 1, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_0:wcFinalCheck 9 wcBlow_332222211 [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_10:wcFinalCheck 9 wcBlow_332222211 [7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_20:wcFinalCheck 9 wcBlow_332222211 [17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_30:wcFinalCheck 9 wcBlow_332222211 [18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_40:wcFinalCheck 9 wcBlow_332222211 [20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_50:wcFinalCheck 9 wcBlow_332222211 [25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_60:wcFinalCheck 9 wcBlow_332222211 [26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_70:wcFinalCheck 9 wcBlow_332222211 [30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211_80:wcFinalCheck 9 wcBlow_332222211 [41946595469, 42077432012, 64430904972] wcRows_332222211:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_332222211:wcFinalCheck 9 wcBlow_332222211 [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413, 7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165, 17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107, 18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083, 20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921, 25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393, 26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915, 30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452, 41946595469, 42077432012, 64430904972] wcRows_332222211:=by
  change wcFinalCheck 9 wcBlow_332222211 ([857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413]++[7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165]++[17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107]++[18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083]++[20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921]++[25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393]++[26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915]++[30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452]++[41946595469, 42077432012, 64430904972]) wcRows_332222211
  unfold wcFinalCheck
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨wcFinal_332222211_0,wcFinal_332222211_10⟩,wcFinal_332222211_20⟩,wcFinal_332222211_30⟩,wcFinal_332222211_40⟩,wcFinal_332222211_50⟩,wcFinal_332222211_60⟩,wcFinal_332222211_70⟩,wcFinal_332222211_80⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332221_0 : wcCell [3, 3, 3, 2, 2, 2] 1 3506 packedList222 [25] [(1,36274,800667),(3,169393,800625),(8,1054962,782145),(9,1087730,782145),(16,1054962,786261),(17,1087730,786261),(24,1579418,769797),(25,1612186,769797),(40,1576370,798609),(48,1576370,800667),(56,1838514,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332221_1 : wcCell [3, 3, 3, 2, 2, 2] 1 5537 packedList222 [25, 42] [(8,267681,800667),(9,333217,786255),(10,333217,800667),(24,1316257,786255),(25,1381793,786255),(40,1316257,800667),(42,1381793,800667),(48,1578401,800667),(56,1840545,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332221_2 : wcCell [3, 3, 3, 2, 2, 2] 1 6819 packedList222 [41, 49] [(1,39587,800667),(9,1092003,782103),(17,1092003,786261),(32,1055395,800667),(33,1088163,800667),(40,1579683,798567),(41,1612451,798567),(48,1579683,800667),(49,1612451,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332221_3 : wcCell [3, 3, 3, 2, 2, 2] 1 17701 packedList222 [25, 26, 42] [(8,279845,800667),(9,346403,800661),(10,345381,800667),(18,1134693,786261),(24,1331301,786261),(25,1396899,786255),(26,1396837,786261),(40,1328421,800667),(42,1393957,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3332221_4 : wcCell [3, 3, 3, 2, 2, 2] 1 25893 packedList222 [25, 26] [(8,550181,798609),(9,616739,798603),(10,615717,798609),(16,550181,800667),(17,616739,800661),(18,615717,800667),(24,812325,800667),(25,878883,800661),(26,877861,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3332221 : wcStepProp [3, 3, 3, 2, 2, 2] 1 [3506, 5537, 6819, 17701, 25893] [36274, 39587, 169393, 267681, 279845, 333217, 345381, 346403, 550181, 615717, 616739, 812325, 877861, 878883, 1054962, 1055395, 1087730, 1088163, 1092003, 1134693, 1316257, 1328421, 1331301, 1381793, 1393957, 1396837, 1396899, 1576370, 1578401, 1579418, 1579683, 1612186, 1612451, 1838514, 1840545]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_3332221_0⟩
  · exact ⟨_,_,wcCell_3332221_1⟩
  · exact ⟨_,_,wcCell_3332221_2⟩
  · exact ⟨_,_,wcCell_3332221_3⟩
  · exact ⟨_,_,wcCell_3332221_4⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3332221:wcCoverProp [3, 3, 3, 2, 2, 2, 1] [36274, 39587, 169393, 267681, 279845, 333217, 345381, 346403, 550181, 615717, 616739, 812325, 877861, 878883, 1054962, 1055395, 1087730, 1088163, 1092003, 1134693, 1316257, 1328421, 1331301, 1381793, 1393957, 1396837, 1396899, 1576370, 1578401, 1579418, 1579683, 1612186, 1612451, 1838514, 1840545]:=wcCoverStep [3, 3, 3, 2, 2, 2] 1 [3506, 5537, 6819, 17701, 25893] [36274, 39587, 169393, 267681, 279845, 333217, 345381, 346403, 550181, 615717, 616739, 812325, 877861, 878883, 1054962, 1055395, 1087730, 1088163, 1092003, 1134693, 1316257, 1328421, 1331301, 1381793, 1393957, 1396837, 1396899, 1576370, 1578401, 1579418, 1579683, 1612186, 1612451, 1838514, 1840545] (by decide) wcCover_333222 wcStep_3332221


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_0 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 36274 packedList228 [25, 70, 120] [(72,137369842,14563976),(80,137369842,14571144),(88,234920346,16373896),(104,234917298,16431240),(112,234917298,16434824),(120,251694514,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_1 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 39587 packedList228 [41, 49, 70] [(96,137370275,14599816),(104,234920611,16431184),(112,234920611,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_2 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 169393 packedList228 [25, 120] [(8,11540849,14563976),(9,13702513,14535297),(16,11540849,14571144),(17,13702513,14538881),(24,12065193,14538888),(25,105059697,16373889),(40,12064177,14596232),(48,12064177,14599816),(56,117609905,16434824),(72,145758577,14563976),(80,145758577,14571144),(88,146282921,14538888),(104,146281905,14596232),(112,146281905,14599816),(120,251827633,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_3 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 267681 packedList228 [25, 42, 69, 70] [(112,235148705,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_4 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 279845 packedList228 [25, 26, 42, 69] [(9,72356515,16398977),(25,105394451,16373889),(82,205803621,16406152)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_5 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 333217 packedList228 [25, 42, 69] [(9,70324593,16398984),(25,103356713,16373896),(112,156767649,14599816)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_6 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 345381 packedList228 [25, 26, 42, 69] [(9,70324837,16398984),(25,103362829,16373896)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_7 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 346403 packedList228 [25, 26, 41] [(8,72356515,14563976),(9,70324837,14563969),(10,76679843,16370256),(17,20009061,14571137),(24,39334163,14538888),(25,103362835,16373896),(26,109717667,16373840),(40,39332131,14596232),(41,103360803,16431240),(81,154226789,14571137)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_8 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 550181 packedList228 [25, 26, 69] [(9,21522723,16434817),(17,72372899,16406145),(25,89150115,16406145),(72,151545125,16434824),(73,155740451,16434817),(74,155739429,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_9 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 615717 packedList228 [25, 26, 69] [(9,19490085,16434824),(17,70341221,16406152),(25,87118437,16406152),(72,155739429,14596232),(73,153707813,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_10 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 616739 packedList228 [25, 26] [(8,21522723,14596232),(9,19490085,14596225),(10,25850003,16434768),(16,72372899,14571144),(17,70341221,14571137),(18,76696339,16406096),(24,72635043,14571144),(25,87118499,16406152),(26,93473555,16406096),(72,155740451,14596232),(73,153707813,14596225)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_11 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 812325 packedList228 [25, 26, 69] [(9,72635043,16398977),(17,72635043,16406145),(25,106443539,16373889)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_12 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 877861 packedList228 [25, 26, 69] [(9,87118499,14563969),(17,87118499,14571137),(25,104411917,16373896)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_13 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 878883 packedList228 [25, 26] [(8,89150115,14563976),(9,87118437,14563969),(10,93473555,14563920),(16,89150115,14571144),(17,87118437,14571137),(18,93473555,14571088),(24,106443539,14538888),(25,104411917,14538881),(26,110766755,16373840)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_14 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1054962 packedList228 [41, 67, 70] [(3,11540849,16434768),(65,137369842,16434824),(67,145758577,16434768),(72,168827290,16431240),(73,170924442,16431240),(88,185604338,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_15 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1055395 packedList228 [41, 49, 70] [(65,137370275,16434824),(73,170924707,16431184),(81,170924707,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_16 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1087730 packedList228 [41, 70] [(3,13702513,16431121),(72,170924442,14563976),(88,154668466,14538888)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_17 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1088163 packedList228 [41, 49, 70] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_18 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1092003 packedList228 [25, 49, 70] [(80,170924707,14571144),(88,154671779,14538832)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_19 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1134693 packedList228 [26, 41, 42, 69] [(9,20009061,16434824),(41,87117925,16434824),(72,205803621,14599816),(73,154226789,16434824),(88,173294885,14571144)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_20 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1316257 packedList228 [25, 42, 69, 70] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_21 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1328421 packedList228 [25, 26, 42, 69] [(9,39332131,16431233),(25,55855395,16434817),(82,173294885,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_22 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1331301 packedList228 [26, 41, 42, 69] [(9,39334163,16431233),(41,106443027,16431233)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_23 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1381793 packedList228 [25, 42, 69] [(9,103356713,14596225),(25,53810593,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_24 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1393957 packedList228 [25, 26, 42, 69] [(9,103360803,14596225),(25,53822757,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_25 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1396837 packedList228 [26, 41, 42, 69] [(9,103362835,14596225),(41,104411405,16431240)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_26 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1396899 packedList228 [25, 41, 42] [(8,105394451,14596232),(9,103362829,14596225),(10,109717667,14596176),(24,55855395,14571144),(25,53822757,14571137),(33,87117925,14599809),(40,106443027,14596232),(41,104411405,14596225),(42,110766243,16431184)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_27 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1576370 packedList228 [25, 67, 70] [(3,12064177,16434768),(65,234917298,14599816),(67,146281905,16434768),(72,185604338,14563976),(73,154668466,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_28 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1578401 packedList228 [25, 42, 69, 70] [(72,235148705,14599816),(73,156767649,16406145),(74,156767649,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_29 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1579418 packedList228 [49, 67, 70] [(3,12065193,16434768),(65,234920346,14599816),(67,146282921,16434768)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_30 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1579683 packedList228 [41, 49, 70] [(65,234920611,14599816),(73,154671779,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_31 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1612186 packedList228 [49, 70] [(3,105059697,14599697)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_32 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1612451 packedList228 [41, 49, 70] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_33 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1838514 packedList228 [25, 67, 70] [(3,117609905,14599760),(65,251694514,14599816),(67,251827633,14599760)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33322211_34 : wcCell [3, 3, 3, 2, 2, 2, 1] 1 1840545 packedList228 [25, 42, 69, 70] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33322211 : wcStepProp [3, 3, 3, 2, 2, 2, 1] 1 [36274, 39587, 169393, 267681, 279845, 333217, 345381, 346403, 550181, 615717, 616739, 812325, 877861, 878883, 1054962, 1055395, 1087730, 1088163, 1092003, 1134693, 1316257, 1328421, 1331301, 1381793, 1393957, 1396837, 1396899, 1576370, 1578401, 1579418, 1579683, 1612186, 1612451, 1838514, 1840545] [11540849, 12064177, 12065193, 13702513, 19490085, 20009061, 21522723, 25850003, 39332131, 39334163, 53810593, 53822757, 55855395, 70324593, 70324837, 70341221, 72356515, 72372899, 72635043, 76679843, 76696339, 87117925, 87118437, 87118499, 89150115, 93473555, 103356713, 103360803, 103362829, 103362835, 104411405, 104411917, 105059697, 105394451, 106443027, 106443539, 109717667, 110766243, 110766755, 117609905, 137369842, 137370275, 145758577, 146281905, 146282921, 151545125, 153707813, 154226789, 154668466, 154671779, 155739429, 155740451, 156767649, 168827290, 170924442, 170924707, 173294885, 185604338, 205803621, 234917298, 234920346, 234920611, 235148705, 251694514, 251827633]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_33322211_0⟩
  · exact ⟨_,_,wcCell_33322211_1⟩
  · exact ⟨_,_,wcCell_33322211_2⟩
  · exact ⟨_,_,wcCell_33322211_3⟩
  · exact ⟨_,_,wcCell_33322211_4⟩
  · exact ⟨_,_,wcCell_33322211_5⟩
  · exact ⟨_,_,wcCell_33322211_6⟩
  · exact ⟨_,_,wcCell_33322211_7⟩
  · exact ⟨_,_,wcCell_33322211_8⟩
  · exact ⟨_,_,wcCell_33322211_9⟩
  · exact ⟨_,_,wcCell_33322211_10⟩
  · exact ⟨_,_,wcCell_33322211_11⟩
  · exact ⟨_,_,wcCell_33322211_12⟩
  · exact ⟨_,_,wcCell_33322211_13⟩
  · exact ⟨_,_,wcCell_33322211_14⟩
  · exact ⟨_,_,wcCell_33322211_15⟩
  · exact ⟨_,_,wcCell_33322211_16⟩
  · exact ⟨_,_,wcCell_33322211_17⟩
  · exact ⟨_,_,wcCell_33322211_18⟩
  · exact ⟨_,_,wcCell_33322211_19⟩
  · exact ⟨_,_,wcCell_33322211_20⟩
  · exact ⟨_,_,wcCell_33322211_21⟩
  · exact ⟨_,_,wcCell_33322211_22⟩
  · exact ⟨_,_,wcCell_33322211_23⟩
  · exact ⟨_,_,wcCell_33322211_24⟩
  · exact ⟨_,_,wcCell_33322211_25⟩
  · exact ⟨_,_,wcCell_33322211_26⟩
  · exact ⟨_,_,wcCell_33322211_27⟩
  · exact ⟨_,_,wcCell_33322211_28⟩
  · exact ⟨_,_,wcCell_33322211_29⟩
  · exact ⟨_,_,wcCell_33322211_30⟩
  · exact ⟨_,_,wcCell_33322211_31⟩
  · exact ⟨_,_,wcCell_33322211_32⟩
  · exact ⟨_,_,wcCell_33322211_33⟩
  · exact ⟨_,_,wcCell_33322211_34⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33322211:wcCoverProp [3, 3, 3, 2, 2, 2, 1, 1] [11540849, 12064177, 12065193, 13702513, 19490085, 20009061, 21522723, 25850003, 39332131, 39334163, 53810593, 53822757, 55855395, 70324593, 70324837, 70341221, 72356515, 72372899, 72635043, 76679843, 76696339, 87117925, 87118437, 87118499, 89150115, 93473555, 103356713, 103360803, 103362829, 103362835, 104411405, 104411917, 105059697, 105394451, 106443027, 106443539, 109717667, 110766243, 110766755, 117609905, 137369842, 137370275, 145758577, 146281905, 146282921, 151545125, 153707813, 154226789, 154668466, 154671779, 155739429, 155740451, 156767649, 168827290, 170924442, 170924707, 173294885, 185604338, 205803621, 234917298, 234920346, 234920611, 235148705, 251694514, 251827633]:=wcCoverStep [3, 3, 3, 2, 2, 2, 1] 1 [36274, 39587, 169393, 267681, 279845, 333217, 345381, 346403, 550181, 615717, 616739, 812325, 877861, 878883, 1054962, 1055395, 1087730, 1088163, 1092003, 1134693, 1316257, 1328421, 1331301, 1381793, 1393957, 1396837, 1396899, 1576370, 1578401, 1579418, 1579683, 1612186, 1612451, 1838514, 1840545] [11540849, 12064177, 12065193, 13702513, 19490085, 20009061, 21522723, 25850003, 39332131, 39334163, 53810593, 53822757, 55855395, 70324593, 70324837, 70341221, 72356515, 72372899, 72635043, 76679843, 76696339, 87117925, 87118437, 87118499, 89150115, 93473555, 103356713, 103360803, 103362829, 103362835, 104411405, 104411917, 105059697, 105394451, 106443027, 106443539, 109717667, 110766243, 110766755, 117609905, 137369842, 137370275, 145758577, 146281905, 146282921, 151545125, 153707813, 154226789, 154668466, 154671779, 155739429, 155740451, 156767649, 168827290, 170924442, 170924707, 173294885, 185604338, 205803621, 234917298, 234920346, 234920611, 235148705, 251694514, 251827633] (by decide) wcCover_3332221 wcStep_33322211


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_0 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 11540849 packedList246 [41, 69, 70, 184, 210] [(72,1511004585,343097460),(73,22025344369,381361204),(88,23633860977,381367044),(200,35870742953,343097460),(216,57993599345,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_1 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 12064177 packedList246 [25, 69, 70, 184] [(72,23633860977,296272332),(73,37144958377,377063020),(200,18707650929,300523860)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_2 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 12065193 packedList246 [49, 69, 70, 184, 202] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_3 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 13702513 packedList246 [50, 69, 184, 201] [(80,22025344369,296283996),(88,37144958377,334489428),(208,18963502449,300535524),(216,57995761009,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_4 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 19490085 packedList246 [25, 26, 69, 228] [(72,19668161187,296272324),(73,36852353811,334535996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_5 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 20009061 packedList246 [26, 41, 42, 69, 212] [(72,21815628563,296272324),(73,38999820963,334535996),(88,36876921123,334489420)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_6 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 21522723 packedList246 [25, 26, 70, 225, 228] [(72,9278870179,300523860),(73,26109825699,381302892),(74,26919324435,381302820)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_7 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 25850003 packedList246 [25, 28, 225, 226] [(72,20477659923,296272332),(73,37651368723,334536084),(144,20477659923,300535524),(145,37651368723,343050804)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_8 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 39332131 packedList246 [25, 26, 49, 70, 201] [(26,11888233235,381314484),(73,36876921123,377115516),(201,53994858787,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_9 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 39334163 packedList246 [25, 49, 50, 70, 201, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_10 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 53810593 packedList246 [25, 42, 69, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_11 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 53822757 packedList246 [25, 26, 42, 69] [(9,11116087971,296219756),(25,6821652643,334489340)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_12 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 55855395 packedList246 [25, 26, 41, 70] [(10,11888233235,343039068),(26,14068492451,381256164),(81,11191537765,300535516)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_13 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 70324593 packedList246 [41, 50, 69, 134] [(216,58052383089,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_14 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 70324837 packedList246 [41, 42, 50, 69, 212] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_15 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 70341221 packedList246 [41, 42, 69, 212] [(72,26109825699,296336476),(73,37651368723,377115428),(200,26244043365,300588012)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_16 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 72356515 packedList246 [41, 42, 49, 70, 201, 209, 212] [(73,21815628563,381361212),(201,56175366931,381361212)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_17 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 72372899 packedList246 [41, 42, 70, 201, 209, 212] [(72,9278870179,343103292),(73,19668161187,381367044),(74,20477659923,381366972),(200,43638608547,343103292),(201,54027899555,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_18 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 72635043 packedList246 [41, 42, 70, 209, 212] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_19 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 76679843 packedList246 [41, 49, 52, 201, 202, 209] [(41,13230017299,381361212),(81,38999820963,377115516),(145,38999820963,381367044),(209,56179690147,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_20 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 76696339 packedList246 [41, 44, 201, 209, 210] [(72,26919324435,296336484),(73,36852353811,377115516),(136,26919324435,300588012),(137,36852353811,381367044),(200,27053542163,300588012),(201,54032222995,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_21 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 87117925 packedList246 [26, 41, 42, 69, 212] [(72,13359395085,300582180),(73,14135896227,343097372),(88,11191537765,343103292)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_22 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 87118437 packedList246 [41, 42, 69, 212] [(72,13326365453,300523860),(73,14129703587,300523772)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_23 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 87118499 packedList246 [41, 42, 134, 212] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_24 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 89150115 packedList246 [41, 42, 70, 209, 212] [(72,13590606611,343097460),(73,13326365453,343097452),(74,14135863971,343097388)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_25 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 93473555 packedList246 [41, 44, 209, 210] [(72,14135863971,300523860),(73,14129703587,343097460)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_26 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 103356713 packedList246 [26, 49, 69, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_27 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 103360803 packedList246 [25, 26, 49, 134] [(18,13230017299,343050732),(26,11116087971,342992412)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_28 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 103362829 packedList246 [26, 49, 50, 69, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_29 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 103362835 packedList246 [25, 49, 50, 134, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_30 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 104411405 packedList246 [26, 49, 50, 69, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_31 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 104411917 packedList246 [49, 50, 69, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_32 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 105059697 packedList246 [50, 120, 133, 201] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_33 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 105394451 packedList246 [25, 49, 50, 70, 201, 204] [(97,13359395085,343103284)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_34 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 106443027 packedList246 [25, 49, 50, 70, 201, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_35 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 106443539 packedList246 [49, 50, 70, 201, 204] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_36 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 109717667 packedList246 [25, 49, 52, 201, 202] [(24,11888233235,300477204),(25,11116087971,381314556),(97,14135896227,300588012)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_37 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 110766243 packedList246 [25, 49, 52, 201, 202] [(24,14068492451,300588012),(25,6821652643,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_38 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 110766755 packedList246 [49, 52, 201, 202] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_39 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 117609905 packedList246 [25, 120, 133, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_40 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 137369842 packedList246 [41, 67, 70, 134, 184] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_41 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 137370275 packedList246 [41, 49, 70, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_42 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 145758577 packedList246 [41, 69, 70, 184] [(72,35870742953,300523860),(73,18963502449,343097452),(88,18707650929,343103292)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_43 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 146281905 packedList246 [25, 69, 70, 184] [(72,57993599345,296272332),(73,57995761009,296219836)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_44 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 146282921 packedList246 [49, 69, 70, 184] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_45 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 151545125 packedList246 [25, 26, 69, 133] [(9,9278870179,377051356),(17,9278870179,381314548),(25,13590606611,381256228),(73,43638608547,377051356),(145,43638608547,381314548)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_46 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 153707813 packedList246 [25, 26, 69] [(9,36852353811,296272244),(17,37651368723,300535436),(25,14129703587,376998788),(72,54027899555,296272324),(73,54032222995,334535996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_47 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 154226789 packedList246 [26, 41, 42, 69] [(9,38999820963,296272244),(41,14135896227,381361124),(72,56175366931,296272324),(73,56179690147,334535996),(88,53994858787,296225668)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_48 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 154668466 packedList246 [25, 67, 70, 134] [(3,37144958377,300535372),(67,57995761009,334483444)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_49 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 154671779 packedList246 [41, 49, 70, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_50 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 155739429 packedList246 [25, 26, 69, 133] [(9,26109825699,343039132),(17,19668161187,343050796),(25,13326365453,381256236),(73,26244043365,381302892),(145,54027899555,343050796)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_51 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 155740451 packedList246 [25, 26, 70] [(10,26919324435,343039068),(18,20477659923,343050732),(26,14135863971,381256164),(72,43638608547,300523860),(73,26244043365,343039132),(74,27053542163,381302820)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_52 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 156767649 packedList246 [25, 42, 69, 70, 133] [(73,58052383089,334536084)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_53 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 168827290 packedList246 [49, 67, 70, 131, 134] [(3,1511004585,381366972),(67,35870742953,377062956),(131,35870742953,381366972)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_54 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 170924442 packedList246 [49, 67, 70, 134] [(3,22025344369,343103140),(67,18963502449,381366892)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_55 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 170924707 packedList246 [41, 49, 70, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_56 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 173294885 packedList246 [25, 26, 42, 69, 133] [(9,36876921123,300582172),(25,11191537765,377063028),(137,53994858787,343097452)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_57 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 185604338 packedList246 [41, 67, 70, 131, 134] [(3,23633860977,343103220),(67,18707650929,381366972),(131,57993599345,343103220)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_58 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 205803621 packedList246 [26, 41, 42, 69, 133] [(9,21815628563,343039132),(41,13359395085,381361212),(137,56175366931,343039132)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_59 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 234917298 packedList246 [25, 70, 120, 131, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_60 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 234920346 packedList246 [49, 70, 120, 131, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_61 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 234920611 packedList246 [41, 49, 70, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_62 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 235148705 packedList246 [25, 42, 69, 70, 133, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_63 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 251694514 packedList246 [25, 70, 120, 131, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333222111_64 : wcCell [3, 3, 3, 2, 2, 2, 1, 1] 1 251827633 packedList246 [25, 120, 133, 134] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333222111 : wcStepProp [3, 3, 3, 2, 2, 2, 1, 1] 1 [11540849, 12064177, 12065193, 13702513, 19490085, 20009061, 21522723, 25850003, 39332131, 39334163, 53810593, 53822757, 55855395, 70324593, 70324837, 70341221, 72356515, 72372899, 72635043, 76679843, 76696339, 87117925, 87118437, 87118499, 89150115, 93473555, 103356713, 103360803, 103362829, 103362835, 104411405, 104411917, 105059697, 105394451, 106443027, 106443539, 109717667, 110766243, 110766755, 117609905, 137369842, 137370275, 145758577, 146281905, 146282921, 151545125, 153707813, 154226789, 154668466, 154671779, 155739429, 155740451, 156767649, 168827290, 170924442, 170924707, 173294885, 185604338, 205803621, 234917298, 234920346, 234920611, 235148705, 251694514, 251827633] [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611, 14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369, 23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723, 38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_333222111_0⟩
  · exact ⟨_,_,wcCell_333222111_1⟩
  · exact ⟨_,_,wcCell_333222111_2⟩
  · exact ⟨_,_,wcCell_333222111_3⟩
  · exact ⟨_,_,wcCell_333222111_4⟩
  · exact ⟨_,_,wcCell_333222111_5⟩
  · exact ⟨_,_,wcCell_333222111_6⟩
  · exact ⟨_,_,wcCell_333222111_7⟩
  · exact ⟨_,_,wcCell_333222111_8⟩
  · exact ⟨_,_,wcCell_333222111_9⟩
  · exact ⟨_,_,wcCell_333222111_10⟩
  · exact ⟨_,_,wcCell_333222111_11⟩
  · exact ⟨_,_,wcCell_333222111_12⟩
  · exact ⟨_,_,wcCell_333222111_13⟩
  · exact ⟨_,_,wcCell_333222111_14⟩
  · exact ⟨_,_,wcCell_333222111_15⟩
  · exact ⟨_,_,wcCell_333222111_16⟩
  · exact ⟨_,_,wcCell_333222111_17⟩
  · exact ⟨_,_,wcCell_333222111_18⟩
  · exact ⟨_,_,wcCell_333222111_19⟩
  · exact ⟨_,_,wcCell_333222111_20⟩
  · exact ⟨_,_,wcCell_333222111_21⟩
  · exact ⟨_,_,wcCell_333222111_22⟩
  · exact ⟨_,_,wcCell_333222111_23⟩
  · exact ⟨_,_,wcCell_333222111_24⟩
  · exact ⟨_,_,wcCell_333222111_25⟩
  · exact ⟨_,_,wcCell_333222111_26⟩
  · exact ⟨_,_,wcCell_333222111_27⟩
  · exact ⟨_,_,wcCell_333222111_28⟩
  · exact ⟨_,_,wcCell_333222111_29⟩
  · exact ⟨_,_,wcCell_333222111_30⟩
  · exact ⟨_,_,wcCell_333222111_31⟩
  · exact ⟨_,_,wcCell_333222111_32⟩
  · exact ⟨_,_,wcCell_333222111_33⟩
  · exact ⟨_,_,wcCell_333222111_34⟩
  · exact ⟨_,_,wcCell_333222111_35⟩
  · exact ⟨_,_,wcCell_333222111_36⟩
  · exact ⟨_,_,wcCell_333222111_37⟩
  · exact ⟨_,_,wcCell_333222111_38⟩
  · exact ⟨_,_,wcCell_333222111_39⟩
  · exact ⟨_,_,wcCell_333222111_40⟩
  · exact ⟨_,_,wcCell_333222111_41⟩
  · exact ⟨_,_,wcCell_333222111_42⟩
  · exact ⟨_,_,wcCell_333222111_43⟩
  · exact ⟨_,_,wcCell_333222111_44⟩
  · exact ⟨_,_,wcCell_333222111_45⟩
  · exact ⟨_,_,wcCell_333222111_46⟩
  · exact ⟨_,_,wcCell_333222111_47⟩
  · exact ⟨_,_,wcCell_333222111_48⟩
  · exact ⟨_,_,wcCell_333222111_49⟩
  · exact ⟨_,_,wcCell_333222111_50⟩
  · exact ⟨_,_,wcCell_333222111_51⟩
  · exact ⟨_,_,wcCell_333222111_52⟩
  · exact ⟨_,_,wcCell_333222111_53⟩
  · exact ⟨_,_,wcCell_333222111_54⟩
  · exact ⟨_,_,wcCell_333222111_55⟩
  · exact ⟨_,_,wcCell_333222111_56⟩
  · exact ⟨_,_,wcCell_333222111_57⟩
  · exact ⟨_,_,wcCell_333222111_58⟩
  · exact ⟨_,_,wcCell_333222111_59⟩
  · exact ⟨_,_,wcCell_333222111_60⟩
  · exact ⟨_,_,wcCell_333222111_61⟩
  · exact ⟨_,_,wcCell_333222111_62⟩
  · exact ⟨_,_,wcCell_333222111_63⟩
  · exact ⟨_,_,wcCell_333222111_64⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333222111:wcCoverProp [3, 3, 3, 2, 2, 2, 1, 1, 1] [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611, 14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369, 23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723, 38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089]:=wcCoverStep [3, 3, 3, 2, 2, 2, 1, 1] 1 [11540849, 12064177, 12065193, 13702513, 19490085, 20009061, 21522723, 25850003, 39332131, 39334163, 53810593, 53822757, 55855395, 70324593, 70324837, 70341221, 72356515, 72372899, 72635043, 76679843, 76696339, 87117925, 87118437, 87118499, 89150115, 93473555, 103356713, 103360803, 103362829, 103362835, 104411405, 104411917, 105059697, 105394451, 106443027, 106443539, 109717667, 110766243, 110766755, 117609905, 137369842, 137370275, 145758577, 146281905, 146282921, 151545125, 153707813, 154226789, 154668466, 154671779, 155739429, 155740451, 156767649, 168827290, 170924442, 170924707, 173294885, 185604338, 205803621, 234917298, 234920346, 234920611, 235148705, 251694514, 251827633] [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611, 14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369, 23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723, 38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089] (by decide) wcCover_33322211 wcStep_333222111

def wcBlow_333222111 (i:Fin 18):Fin 9:=wcRead 9 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8] i.val

def wcRows_333222111:List (Nat×List Nat):=[(11191537765,[9, 6, 16, 10, 7, 8, 2, 15, 0, 1]),(18707650929,[9, 6, 16, 10, 7, 8, 2, 15, 0, 1]),(26244043365,[9, 6, 15, 10, 7, 8, 2, 16, 0, 1]),(53994858787,[13, 11, 15, 14, 9, 10, 2, 12, 0, 1]),(58052383089,[9, 6, 17, 10, 7, 8, 2, 15, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_333222111:∀ i:Fin 9,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_333222111 x=i)).card=wcW [3, 3, 3, 2, 2, 2, 1, 1, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333222111_0:wcFinalCheck 9 wcBlow_333222111 [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611] wcRows_333222111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333222111_10:wcFinalCheck 9 wcBlow_333222111 [14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369] wcRows_333222111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333222111_20:wcFinalCheck 9 wcBlow_333222111 [23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723] wcRows_333222111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333222111_30:wcFinalCheck 9 wcBlow_333222111 [38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089] wcRows_333222111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333222111:wcFinalCheck 9 wcBlow_333222111 [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611, 14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369, 23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723, 38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089] wcRows_333222111:=by
  change wcFinalCheck 9 wcBlow_333222111 ([1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611]++[14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369]++[23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723]++[38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089]) wcRows_333222111
  unfold wcFinalCheck
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨wcFinal_333222111_0,wcFinal_333222111_10⟩,wcFinal_333222111_20⟩,wcFinal_333222111_30⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321_0 : wcCell [3, 3, 3, 3, 2] 1 236 [236, 8428, 8790, 12636, 13069, 16620, 24812] [] [(0,236,44790),(1,8790,44355),(2,8790,44550),(3,13069,44300),(4,8428,44605),(5,12636,44390),(8,8428,44790),(10,12636,44760),(16,16620,44790),(20,24812,44605),(24,24812,44790)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333321 : wcStepProp [3, 3, 3, 3, 2] 1 [236] [236, 8428, 8790, 12636, 13069, 16620, 24812]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  first | exact ⟨_,_,wcCell_333321_0⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333321:wcCoverProp [3, 3, 3, 3, 2, 1] [236, 8428, 8790, 12636, 13069, 16620, 24812]:=wcCoverStep [3, 3, 3, 3, 2] 1 [236] [236, 8428, 8790, 12636, 13069, 16620, 24812] (by decide) wcCover_33332 wcStep_333321


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_0 : wcCell [3, 3, 3, 3, 2, 1] 1 236 packedList297 [35, 37, 42] [(3,393997,799899),(32,1048812,800667),(33,1311318,799977),(34,1311318,800289),(35,1442573,799899),(36,1310956,800367),(37,1442140,800025),(40,1310956,800667),(42,1442140,800625),(48,1573100,800667),(52,1835244,800367),(56,1835244,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_1 : wcCell [3, 3, 3, 3, 2, 1] 1 8428 packedList297 [35, 37] [(1,139633,800613),(3,205210,800577),(5,205042,800661),(32,1310956,699825),(33,1188209,800613),(34,1188188,800625),(35,1253786,800577),(36,1188076,800667),(37,1253618,800661),(48,1327340,699825),(52,1712364,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_2 : wcCell [3, 3, 3, 3, 2, 1] 1 8790 packedList297 [35] [(1,140045,800613),(2,139633,699447),(3,205475,800577),(9,402189,800613),(18,664165,800625),(32,1311318,699825),(33,1188621,800613),(34,1188209,699447),(35,1254051,800577),(36,1188188,699531),(48,1327702,699825),(50,1712741,800625),(52,1712726,800667)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_3 : wcCell [3, 3, 3, 3, 2, 1] 1 12636 packedList297 [35] [(1,205475,699429),(2,205042,699447),(3,110940,800667),(5,340622,800367),(18,221426,699447),(32,1442140,699825),(33,1254051,699429),(34,1253618,699447),(35,1159516,800667),(48,1458524,699825),(50,1270002,699447)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_4 : wcCell [3, 3, 3, 3, 2, 1] 1 13069 packedList297 [] [(0,393997,699825),(1,205210,699135),(2,205210,699447),(4,402189,699525),(5,340622,699183),(8,402189,699825),(10,340622,699783),(12,406285,800667),(16,410381,699825),(17,221594,699135),(18,221594,699447),(32,1442573,699825),(33,1253786,699135),(34,1253786,699447),(48,1458957,699825),(49,1270170,699135),(50,1270170,699447)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_5 : wcCell [3, 3, 3, 3, 2, 1] 1 16620 packedList297 [35, 37, 42] [(3,410381,799899),(32,1573100,699825),(33,1327702,799977),(34,1327702,800289),(35,1458957,799899),(36,1327340,800367),(37,1458524,800025),(40,1327340,800667),(42,1458524,800625)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_3333211_6 : wcCell [3, 3, 3, 3, 2, 1] 1 24812 packedList297 [35, 37] [(1,664165,699429),(3,221594,800577),(5,221426,800661),(32,1835244,699825),(33,1712741,699429),(34,1712726,699447),(35,1270170,800577),(36,1712364,699525),(37,1270002,800661)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_3333211 : wcStepProp [3, 3, 3, 3, 2, 1] 1 [236, 8428, 8790, 12636, 13069, 16620, 24812] [110940, 139633, 140045, 205042, 205210, 205475, 221426, 221594, 340622, 393997, 402189, 406285, 410381, 664165, 1048812, 1159516, 1188076, 1188188, 1188209, 1188621, 1253618, 1253786, 1254051, 1270002, 1270170, 1310956, 1311318, 1327340, 1327702, 1442140, 1442573, 1458524, 1458957, 1573100, 1712364, 1712726, 1712741, 1835244]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_3333211_0⟩
  · exact ⟨_,_,wcCell_3333211_1⟩
  · exact ⟨_,_,wcCell_3333211_2⟩
  · exact ⟨_,_,wcCell_3333211_3⟩
  · exact ⟨_,_,wcCell_3333211_4⟩
  · exact ⟨_,_,wcCell_3333211_5⟩
  · exact ⟨_,_,wcCell_3333211_6⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_3333211:wcCoverProp [3, 3, 3, 3, 2, 1, 1] [110940, 139633, 140045, 205042, 205210, 205475, 221426, 221594, 340622, 393997, 402189, 406285, 410381, 664165, 1048812, 1159516, 1188076, 1188188, 1188209, 1188621, 1253618, 1253786, 1254051, 1270002, 1270170, 1310956, 1311318, 1327340, 1327702, 1442140, 1442573, 1458524, 1458957, 1573100, 1712364, 1712726, 1712741, 1835244]:=wcCoverStep [3, 3, 3, 3, 2, 1] 1 [236, 8428, 8790, 12636, 13069, 16620, 24812] [110940, 139633, 140045, 205042, 205210, 205475, 221426, 221594, 340622, 393997, 402189, 406285, 410381, 664165, 1048812, 1159516, 1188076, 1188188, 1188209, 1188621, 1253618, 1253786, 1254051, 1270002, 1270170, 1310956, 1311318, 1327340, 1327702, 1442140, 1442573, 1458524, 1458957, 1573100, 1712364, 1712726, 1712741, 1835244] (by decide) wcCover_333321 wcStep_3333211


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_0 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 110940 packedList299 [35, 76] [(5,10826509,12534466),(96,74842460,12535432),(112,74858844,12535432)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_1 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 139633 packedList299 [37, 38, 73, 114] [(33,138551971,16204993),(37,155329187,16204993),(96,76808561,12535432),(97,205660585,16434817),(98,205660529,16434824),(112,235020657,16434824),(114,239214961,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_2 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 140045 packedList299 [37, 74, 113, 114] [(34,138551971,14140112),(50,172106515,16205000),(65,138551971,14599746),(81,172106515,16434817),(96,76808973,12535432),(97,205660941,16204993),(98,205660941,16434824),(112,235021069,16434824),(113,239215373,16204993),(114,239215373,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_3 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 205042 packedList299 [35, 38, 73] [(3,19206757,16434264),(33,7479644,14599746),(35,86315621,16434264),(96,81002738,12535432),(97,141697372,14599746),(112,148381938,14599816)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_4 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 205210 packedList299 [35, 38, 113] [(3,19206757,14599193),(32,13894042,12535432),(33,7479532,14599746),(34,22160035,12534872),(35,86315683,16434264),(36,22160014,12534984),(38,92670733,16433872),(48,13910426,12535432),(49,102965658,16434824),(96,81002906,12535432),(97,141697260,14599746),(112,148382106,14599816),(113,237183386,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_5 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 205475 packedList299 [38, 73, 113] [(33,7479644,12534851),(49,102965923,16434824),(96,81003171,12535432),(97,141697622,14599746),(112,148382371,14599816),(113,237183651,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_6 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 221426 packedList299 [35, 38, 73] [(3,19223141,16434264),(33,102965923,12304523),(35,153694806,16204440),(96,81527026,12535432),(97,75113046,12534851)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_7 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 221594 packedList299 [35, 38] [(2,21635747,12534872),(3,19223141,14599193),(6,25578253,16433872),(32,105251597,12305104),(33,102965658,12304467),(34,105259795,12305048),(35,153694995,16204440),(36,105259789,12305104),(38,159986445,16204496),(96,81527194,12535432),(97,75112684,12534795)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_8 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 340622 packedList299 [35, 113] [(1,19206757,12535362),(3,10826509,16205392),(17,19223141,12535362),(32,88474381,12306000),(33,86315683,12305930),(34,80093971,12305496),(35,145044237,16205392),(48,88490765,12306000),(49,153694995,14140945),(65,86315621,12535362),(81,153694806,14599809),(96,89522830,12535432),(97,87364197,12535362),(112,89539214,12535432),(113,237318798,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_9 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 393997 packedList299 [37, 42, 44, 113, 114] [(32,26215181,14599816),(33,13894042,14598787),(34,13894042,14599256),(36,26477325,14599361),(37,88474381,16434369),(40,26477325,14599816),(42,88474381,16434824),(44,92668685,16434824),(48,26739469,14599816),(49,105251597,16434369),(50,105251597,16434824),(96,160432909,14599816),(97,148111770,14598787),(98,148111770,14599256),(112,160957197,14599816),(113,239469325,16434369),(114,239469325,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_10 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 402189 packedList299 [37, 113, 114] [(17,21635747,14599746),(32,26477325,12535432),(33,22160035,14599746),(34,22160014,14599760),(36,26354445,14599816),(37,80093971,16434817),(48,26493709,12535432),(49,105259795,16434817),(50,105259789,16434824),(65,155329187,14599746),(81,155853475,14599746),(96,93586189,12535432),(97,156377763,14599746),(98,156377742,14599760),(112,160965389,14599816),(113,239477523,16434817),(114,239477517,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_11 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 406285 packedList299 [113, 114] [(16,25576205,12535432),(17,25578253,12534977),(18,25578253,12535432),(32,92668685,12306056),(33,92670733,12305601),(34,92670733,12306056),(48,92685069,12306056),(49,159986445,14140609),(50,159986445,14141064),(64,92668685,12535432),(65,92670733,12534977),(66,92670733,12535432),(80,92685069,12535432),(81,159986445,14599361),(82,159986445,14599816),(96,93717261,12535432),(97,93719309,12534977),(98,93719309,12535432),(112,93733645,12535432),(113,239481613,16434369),(114,239481613,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_12 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 410381 packedList299 [37, 42, 44] [(12,25576205,16434824),(32,26739469,12535432),(33,13910426,14598787),(34,13910426,14599256),(36,26493709,14599361),(37,88490765,16434369),(40,26493709,14599816),(42,88490765,16434824),(44,92685069,16434824),(96,93848333,12535432),(97,148128154,14598787),(98,148128154,14599256)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_13 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 664165 packedList299 [37, 73, 74] [(9,21635747,16434817),(65,172106515,14599746),(73,155853475,16434817),(96,110363237,12535432),(97,173155091,14599746),(98,173154902,14599760)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_14 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1048812 packedList299 [35, 37, 42, 67, 69, 74] [(3,26215181,16433690),(35,160432909,16204314),(67,160432909,16433690)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_15 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1159516 packedList299 [35, 76] [(5,145044237,12534466)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_16 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1188076 packedList299 [35, 37, 67, 74] [(3,7479532,16434824),(34,205660529,14140112),(35,141697260,16204993),(65,205660529,14599746),(67,141697260,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_17 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1188188 packedList299 [35, 37, 67] [(1,138551971,12534851),(3,7479644,16434824),(5,22160014,16204993),(33,205660941,14140098),(34,205660529,12305048),(35,141697622,16205000),(37,156377742,16204993),(50,173154902,16205000),(65,205660585,14599746),(67,141697372,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_18 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1188209 packedList299 [37, 38, 73] [(5,22160035,16204993),(33,205660941,12305027),(37,156377763,16204993)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_19 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1188621 packedList299 [37, 74] [(12,26354445,16434824),(34,205660585,12305048),(50,173155091,16205000),(65,205660585,12534851),(81,173155091,16434817)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_20 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1253618 packedList299 [35, 38, 73] [(3,86315683,14599193),(33,141697622,12534851),(35,87364197,16434264)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_21 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1253786 packedList299 [35, 38] [(2,155329187,12534872),(3,86315621,14599193),(6,92670733,14598864),(32,148111770,12535432),(33,141697260,12534795),(34,156377763,12534872),(35,87364197,14599193),(36,156377742,12534984),(38,93719309,16433872),(48,148128154,12535432),(49,75112684,14599746)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_22 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1254051 packedList299 [38, 73] [(10,80093971,14599760),(33,141697372,12534851),(49,75113046,14599746)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_23 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1270002 packedList299 [35, 38, 73] [(3,153694995,12534298),(33,237183651,12304523),(35,237318798,14139545)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_24 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1270170 packedList299 [35, 38] [(2,155853475,12534872),(3,153694806,12534298),(6,159986445,12534480),(32,239469325,12305104),(33,237183386,12304467),(34,239477523,12305048),(35,237318798,12304474),(36,239477517,12305104),(38,239481613,14140112)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_25 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1310956 packedList299 [35, 37, 42, 67, 69] [(3,13894042,16434705),(33,76808561,16434754),(35,81002906,16434705),(37,81002738,16434817),(67,148111770,16434705)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_26 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1311318 packedList299 [35, 41, 44, 67] [(9,26477325,16434754),(33,76808973,16434754),(34,76808561,14599256),(35,81003171,16434705),(41,93586189,16434754),(50,110363237,16434768)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_27 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1327340 packedList299 [35, 37, 42, 67, 69] [(3,13910426,16434705),(33,235020657,14140994),(35,148382106,16205329),(37,148381938,16205441),(67,148128154,16434705)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_28 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1327702 packedList299 [35, 41, 44, 67] [(9,26493709,16434754),(33,235021069,14140994),(34,235020657,12305496),(35,148382371,16205329),(41,160965389,16205378)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_29 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1442140 packedList299 [35, 37, 44, 67] [(5,88474381,14598850),(33,81003171,14599235),(34,81002738,14599256),(35,74842460,16434824),(37,89522830,16434369),(50,81527026,14599256)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_30 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1442573 packedList299 [37, 42, 44] [(12,92668685,14599816),(32,160432909,12535432),(33,81002906,14598787),(34,81002906,14599256),(36,93586189,14599361),(37,89522830,14598850),(40,93586189,14599816),(42,89522830,14599760),(44,93717261,16434824),(48,93848333,14599816),(49,81527194,14598787),(50,81527194,14599256)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_31 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1458524 packedList299 [35, 37, 44, 67] [(5,88490765,14598850),(33,148382371,12534851),(34,148381938,12534872),(35,74858844,16434824),(37,89539214,16434369)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_32 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1458957 packedList299 [37, 42, 44] [(12,92685069,14599816),(32,160957197,12535432),(33,148382106,12534403),(34,148382106,12534872),(36,160965389,12534977),(37,89539214,14598850),(40,160965389,12535432),(42,89539214,14599760),(44,93733645,16434824)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_33 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1573100 packedList299 [35, 37, 42, 67, 69, 74] [(3,26739469,16433690),(35,93848333,16433690),(67,160957197,16433690)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_34 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1712364 packedList299 [35, 37, 67, 74] [(3,102965658,14599697),(34,173154902,12534872),(35,75112684,16434824),(65,239214961,14599746),(67,237183386,14599697)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_35 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1712726 packedList299 [35, 67, 73] [(1,172106515,12534851),(3,102965923,14599697),(9,105259789,14599746),(33,173155091,12534851),(35,75113046,16434824),(65,239215373,14599746),(66,239214961,12534872),(67,237183651,14599697),(73,239477517,14599746)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_36 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1712741 packedList299 [37, 73, 74] [(9,105259795,14599746),(65,239215373,12534851),(73,239477523,14599746)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_33332111_37 : wcCell [3, 3, 3, 3, 2, 1, 1] 1 1835244 packedList299 [35, 37, 42, 67, 69] [(3,105251597,14598682),(33,110363237,14599235),(35,81527194,16434705),(37,81527026,16434817),(67,239469325,14598682)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_33332111 : wcStepProp [3, 3, 3, 3, 2, 1, 1] 1 [110940, 139633, 140045, 205042, 205210, 205475, 221426, 221594, 340622, 393997, 402189, 406285, 410381, 664165, 1048812, 1159516, 1188076, 1188188, 1188209, 1188621, 1253618, 1253786, 1254051, 1270002, 1270170, 1310956, 1311318, 1327340, 1327702, 1442140, 1442573, 1458524, 1458957, 1573100, 1712364, 1712726, 1712741, 1835244] [7479532, 7479644, 10826509, 13894042, 13910426, 19206757, 19223141, 21635747, 22160014, 22160035, 25576205, 25578253, 26215181, 26354445, 26477325, 26493709, 26739469, 74842460, 74858844, 75112684, 75113046, 76808561, 76808973, 80093971, 81002738, 81002906, 81003171, 81527026, 81527194, 86315621, 86315683, 87364197, 88474381, 88490765, 89522830, 89539214, 92668685, 92670733, 92685069, 93586189, 93717261, 93719309, 93733645, 93848333, 102965658, 102965923, 105251597, 105259789, 105259795, 110363237, 138551971, 141697260, 141697372, 141697622, 145044237, 148111770, 148128154, 148381938, 148382106, 148382371, 153694806, 153694995, 155329187, 155853475, 156377742, 156377763, 159986445, 160432909, 160957197, 160965389, 172106515, 173154902, 173155091, 205660529, 205660585, 205660941, 235020657, 235021069, 237183386, 237183651, 237318798, 239214961, 239215373, 239469325, 239477517, 239477523, 239481613]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_33332111_0⟩
  · exact ⟨_,_,wcCell_33332111_1⟩
  · exact ⟨_,_,wcCell_33332111_2⟩
  · exact ⟨_,_,wcCell_33332111_3⟩
  · exact ⟨_,_,wcCell_33332111_4⟩
  · exact ⟨_,_,wcCell_33332111_5⟩
  · exact ⟨_,_,wcCell_33332111_6⟩
  · exact ⟨_,_,wcCell_33332111_7⟩
  · exact ⟨_,_,wcCell_33332111_8⟩
  · exact ⟨_,_,wcCell_33332111_9⟩
  · exact ⟨_,_,wcCell_33332111_10⟩
  · exact ⟨_,_,wcCell_33332111_11⟩
  · exact ⟨_,_,wcCell_33332111_12⟩
  · exact ⟨_,_,wcCell_33332111_13⟩
  · exact ⟨_,_,wcCell_33332111_14⟩
  · exact ⟨_,_,wcCell_33332111_15⟩
  · exact ⟨_,_,wcCell_33332111_16⟩
  · exact ⟨_,_,wcCell_33332111_17⟩
  · exact ⟨_,_,wcCell_33332111_18⟩
  · exact ⟨_,_,wcCell_33332111_19⟩
  · exact ⟨_,_,wcCell_33332111_20⟩
  · exact ⟨_,_,wcCell_33332111_21⟩
  · exact ⟨_,_,wcCell_33332111_22⟩
  · exact ⟨_,_,wcCell_33332111_23⟩
  · exact ⟨_,_,wcCell_33332111_24⟩
  · exact ⟨_,_,wcCell_33332111_25⟩
  · exact ⟨_,_,wcCell_33332111_26⟩
  · exact ⟨_,_,wcCell_33332111_27⟩
  · exact ⟨_,_,wcCell_33332111_28⟩
  · exact ⟨_,_,wcCell_33332111_29⟩
  · exact ⟨_,_,wcCell_33332111_30⟩
  · exact ⟨_,_,wcCell_33332111_31⟩
  · exact ⟨_,_,wcCell_33332111_32⟩
  · exact ⟨_,_,wcCell_33332111_33⟩
  · exact ⟨_,_,wcCell_33332111_34⟩
  · exact ⟨_,_,wcCell_33332111_35⟩
  · exact ⟨_,_,wcCell_33332111_36⟩
  · exact ⟨_,_,wcCell_33332111_37⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_33332111:wcCoverProp [3, 3, 3, 3, 2, 1, 1, 1] [7479532, 7479644, 10826509, 13894042, 13910426, 19206757, 19223141, 21635747, 22160014, 22160035, 25576205, 25578253, 26215181, 26354445, 26477325, 26493709, 26739469, 74842460, 74858844, 75112684, 75113046, 76808561, 76808973, 80093971, 81002738, 81002906, 81003171, 81527026, 81527194, 86315621, 86315683, 87364197, 88474381, 88490765, 89522830, 89539214, 92668685, 92670733, 92685069, 93586189, 93717261, 93719309, 93733645, 93848333, 102965658, 102965923, 105251597, 105259789, 105259795, 110363237, 138551971, 141697260, 141697372, 141697622, 145044237, 148111770, 148128154, 148381938, 148382106, 148382371, 153694806, 153694995, 155329187, 155853475, 156377742, 156377763, 159986445, 160432909, 160957197, 160965389, 172106515, 173154902, 173155091, 205660529, 205660585, 205660941, 235020657, 235021069, 237183386, 237183651, 237318798, 239214961, 239215373, 239469325, 239477517, 239477523, 239481613]:=wcCoverStep [3, 3, 3, 3, 2, 1, 1] 1 [110940, 139633, 140045, 205042, 205210, 205475, 221426, 221594, 340622, 393997, 402189, 406285, 410381, 664165, 1048812, 1159516, 1188076, 1188188, 1188209, 1188621, 1253618, 1253786, 1254051, 1270002, 1270170, 1310956, 1311318, 1327340, 1327702, 1442140, 1442573, 1458524, 1458957, 1573100, 1712364, 1712726, 1712741, 1835244] [7479532, 7479644, 10826509, 13894042, 13910426, 19206757, 19223141, 21635747, 22160014, 22160035, 25576205, 25578253, 26215181, 26354445, 26477325, 26493709, 26739469, 74842460, 74858844, 75112684, 75113046, 76808561, 76808973, 80093971, 81002738, 81002906, 81003171, 81527026, 81527194, 86315621, 86315683, 87364197, 88474381, 88490765, 89522830, 89539214, 92668685, 92670733, 92685069, 93586189, 93717261, 93719309, 93733645, 93848333, 102965658, 102965923, 105251597, 105259789, 105259795, 110363237, 138551971, 141697260, 141697372, 141697622, 145044237, 148111770, 148128154, 148381938, 148382106, 148382371, 153694806, 153694995, 155329187, 155853475, 156377742, 156377763, 159986445, 160432909, 160957197, 160965389, 172106515, 173154902, 173155091, 205660529, 205660585, 205660941, 235020657, 235021069, 237183386, 237183651, 237318798, 239214961, 239215373, 239469325, 239477517, 239477523, 239481613] (by decide) wcCover_3333211 wcStep_33332111


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_0 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 7479532 packedList323 [35, 37, 67, 74, 180, 216] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_1 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 7479644 packedList323 [35, 37, 67, 140, 216] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_2 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 10826509 packedList323 [69, 113, 138, 178] [(192,10020586253,257600340),(208,18677773069,300588012),(224,10021634829,257600340),(240,64435335949,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_3 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 13894042 packedList323 [35, 38, 44, 67, 70, 177, 184, 209] [(35,11028005539,381366252)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_4 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 13910426 packedList323 [35, 38, 44, 67, 70, 209] [(35,36876653219,376169940),(70,37652677389,377114148)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_5 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 19206757 packedList323 [41, 42, 69, 178, 212] [(96,11028005539,253348804),(97,35786197773,334599420),(112,36876653219,334600228),(224,19752030821,300588012),(240,64443716197,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_6 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 19223141 packedList323 [41, 42, 69, 212] [(96,11111105299,248624804),(97,18694288141,286887828),(224,11095638629,257600340)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_7 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 21635747 packedList323 [38, 73, 74, 177, 180] [(96,13448250131,253348740),(97,38994846477,334600084),(98,39267476243,334600164),(224,20041441955,300588012),(225,60419613347,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_8 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 22160014 packedList323 [35, 67, 74, 177, 180, 209] [(35,35786197773,376170660),(81,38994846477,377115444),(193,19801449061,300587924),(209,56125170318,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_9 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 22160035 packedList323 [38, 73, 74, 177, 180, 209] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_10 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 25576205 packedList323 [37, 42, 44, 209, 210] [(96,11837899533,253348812),(97,37652677389,334599580),(98,37652677389,334600236),(160,11837899533,257600340),(161,37652677389,343102636),(162,37652677389,343103292),(224,20561543949,300588012),(225,60691989261,381366388),(226,60691989261,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_11 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 25578253 packedList323 [37, 44, 209, 210] [(96,11916411661,248624892),(97,20571042573,286887988),(160,11916411661,257127948),(161,20571042573,299642572),(224,11905073933,257600340),(225,60423555853,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_12 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 26215181 packedList323 [37, 42, 44, 69, 74, 76, 177, 178, 209, 210] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_13 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 26354445 packedList323 [37, 74, 177, 178, 209, 210] [(50,39267476243,376170084),(81,39267476243,377115508),(162,20610884371,299642580),(178,56397800211,380894004),(193,20610884371,300588004),(209,56397800211,381367036)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_14 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 26477325 packedList323 [37, 42, 44, 69, 177, 178, 209, 210] [(49,13448250131,381367036),(161,37120901795,343103204),(177,47807988499,381367036)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_15 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 26493709 packedList323 [37, 42, 44, 69, 209, 210] [(161,20099244707,299643140)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_16 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 26739469 packedList323 [37, 42, 44, 69, 74, 76, 177, 178] [(44,11837899533,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_17 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 74842460 packedList323 [35, 37, 44, 67, 140] [(5,10020586253,300586628),(37,10021634829,300586628)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_18 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 74858844 packedList323 [35, 37, 44, 67, 140] [(5,18677773069,257598956),(37,64435335949,252402644)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_19 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 75112684 packedList323 [35, 37, 67, 74] [(3,20571042573,257598740),(34,60419613347,252401860),(35,60423555853,333180804),(65,30488535715,253347924),(67,30425877261,296334884)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_20 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 75113046 packedList323 [35, 67, 73, 140] [(9,18694288141,257600252),(73,30413300499,296336324)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_21 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 76808561 packedList323 [37, 38, 41, 69, 70, 137, 210] [(69,37120901795,377114860)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_22 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 76808973 packedList323 [37, 42, 44, 69, 138, 209, 210] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_23 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 80093971 packedList323 [38, 113, 114, 137, 209] [(33,35786197773,257127940),(49,18694288141,342630892),(97,10092618509,300588004),(113,30413300499,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_24 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 81002738 packedList323 [35, 38, 41, 67, 70, 137] [(3,11028005539,343102420),(35,19752030821,380893860),(67,11162223267,343102420)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_25 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 81002906 packedList323 [35, 38, 44, 67, 70, 209] [(35,19752030821,342630028),(70,11971658509,343101924)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_26 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 81003171 packedList323 [38, 41, 42, 70, 137, 209] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_27 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 81527026 packedList323 [35, 38, 41, 67, 70, 137] [(3,11111105299,300586412),(35,11095638629,381366252),(67,30421680909,296334236)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_28 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 81527194 packedList323 [35, 38, 44, 67, 70] [(6,11916411661,300586644),(34,20041441955,257599548),(35,11095638629,343102420),(38,11905073933,381365676),(70,30694310669,296335116)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_29 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 86315621 packedList323 [41, 42, 69, 212] [(96,11162223267,253348804),(97,10092618509,253347996),(112,11162239651,253348804)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_30 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 86315683 packedList323 [41, 42, 113, 134, 212] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_31 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 87364197 packedList323 [41, 42, 69, 212] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_32 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 88474381 packedList323 [37, 42, 44, 113, 114, 133, 209] [(33,11028005539,300587924),(37,10020586253,381367044),(49,11111105299,343103284),(97,11162223267,300587924),(113,30421680909,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_33 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 88490765 packedList323 [37, 42, 44, 133, 209] [(33,36876653219,257127860),(37,18677773069,380894652),(97,11162239651,300587924)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_34 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 89522830 packedList323 [35, 42, 44, 67, 209] [(33,19752030821,257600252),(35,10021634829,377115444),(49,11095638629,300587924)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_35 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 89539214 packedList323 [35, 42, 44, 67, 209] [(33,64443716197,252403940),(35,64435335949,328931460)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_36 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 92668685 packedList323 [37, 42, 44, 113, 114, 209, 210] [(48,11837899533,300588012),(49,11916411661,343102636),(50,11916411661,343103292),(96,11971592973,300588012),(97,11971658509,300587356),(98,11971658509,300588012),(112,11972117261,300588012),(113,30694310669,381366388),(114,30694310669,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_37 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 92670733 packedList323 [37, 44, 113, 209, 210] [(48,37652677389,257127948),(49,20571042573,342630900),(96,11971658509,253348812),(97,11971627789,300588012),(112,11971674893,253348812),(113,30425877261,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_38 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 92685069 packedList323 [37, 42, 44, 209, 210] [(96,11972117261,253348812),(97,11971674893,300587356),(98,11971674893,300588012)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_39 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 93586189 packedList323 [37, 42, 44, 69, 209, 210] [(49,20041441955,342630812)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_40 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 93717261 packedList323 [37, 42, 44, 209, 210] [(48,20561543949,257600340),(49,11905073933,300587356),(50,11905073933,300588012)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_41 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 93719309 packedList323 [37, 44, 209, 210] [(48,60691989261,252404028),(49,60423555853,252403372)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_42 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 93733645 packedList323 [37, 42, 44, 209, 210] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_43 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 93848333 packedList323 [37, 42, 44, 69, 74, 76] [(12,11837899533,343103292),(44,20561543949,380894652),(76,11972117261,343103292)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_44 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 102965658 packedList323 [35, 38, 113, 134, 140] [(36,38994846477,257126580),(38,20571042573,380893284)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_45 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 102965923 packedList323 [38, 73, 113, 134, 138] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_46 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 105251597 packedList323 [37, 42, 44, 113, 114, 133, 140] [(36,13448250131,300587364),(37,11111105299,381366396),(44,11916411661,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_47 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 105259789 packedList323 [37, 113, 114, 133, 140] [(36,39267476243,257127300),(37,18694288141,380894652),(193,30488535715,300587924)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_48 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 105259795 packedList323 [38, 113, 114, 137, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_49 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 110363237 packedList323 [37, 41, 42, 69, 137, 138] [(9,13448250131,343103204),(41,20041441955,380894644),(137,47807988499,343103204)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_50 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 138551971 packedList323 [38, 73, 74, 113, 137, 177, 180] [(97,43356660499,377115444),(113,47651627795,377115444)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_51 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 141697260 packedList323 [35, 37, 67, 74, 180] [(34,19801449061,257126508),(35,11971627789,381365444)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_52 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 141697372 packedList323 [35, 37, 67, 140] [(5,35786197773,300586628),(37,10092618509,342629516)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_53 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 141697622 packedList323 [35, 67, 73, 140, 180] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_54 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 145044237 packedList323 [69, 113, 138, 178] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_55 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 148111770 packedList323 [35, 38, 44, 67, 70, 177, 184] [(34,37120901795,300587220),(35,11162223267,381366252),(38,11971658509,381365676)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_56 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 148128154 packedList323 [35, 38, 44, 67, 70] [(6,37652677389,300586644),(34,20099244707,257127156),(35,11162239651,381366252),(38,11971674893,381365676),(70,60691989261,334598868)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_57 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 148381938 packedList323 [35, 38, 67, 70, 73, 137] [(3,36876653219,300587140),(35,11162239651,342630028),(67,64443716197,334599444)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_58 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 148382106 packedList323 [35, 38, 67, 70, 76, 177] [(38,11971674893,342629532),(67,64443716197,296335612)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_59 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 148382371 packedList323 [38, 70, 73, 74, 137, 177] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_60 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 153694806 packedList323 [35, 73, 76, 178] [(96,30421680909,248624804),(97,30413300499,248624076)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_61 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 153694995 packedList323 [73, 76, 134, 178] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_62 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 155329187 packedList323 [38, 73, 74, 113, 177, 180] [(96,37120901795,257600340),(97,19801449061,343103284),(98,20610884371,343103220),(112,20099244707,343103292),(113,30488535715,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_63 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 155853475 packedList323 [38, 73, 74, 177, 180] [(96,47807988499,253348740),(97,56125170318,296336324),(98,56397800211,296336412)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_64 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 156377742 packedList323 [35, 67, 74, 177, 180] [(34,20610884371,257127156),(35,10092618509,381366972),(81,60419613347,296336324)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_65 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 156377763 packedList323 [38, 73, 74, 177, 180] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_66 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 159986445 packedList323 [69, 76, 177, 178] [(96,30694310669,248624892),(97,30425877261,248624236)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_67 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 160432909 packedList323 [37, 42, 44, 69, 74, 76, 177, 178] [(44,11971592973,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_68 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 160957197 packedList323 [37, 42, 44, 69, 74, 76, 177, 178] [(44,11972117261,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_69 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 160965389 packedList323 [37, 69, 74, 76, 177, 178] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_70 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 172106515 packedList323 [38, 73, 113, 114, 137, 140] [(161,47651627795,342630244)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_71 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 173154902 packedList323 [35, 67, 73, 137, 140] [(9,38994846477,300587924),(73,60419613347,334600084),(129,47651627795,257599524),(137,56125170318,343103284),(161,30538867113,299641844)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_72 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 173155091 packedList323 [38, 73, 137, 140] [(12,39267476243,300588012),(140,56397800211,343103292),(161,30538867113,257126484)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_73 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 205660529 packedList323 [37, 38, 73, 114, 133, 137] [(33,43356660499,299641844),(37,19801449061,380894004),(97,26243899761,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_74 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 205660585 packedList323 [37, 38, 74, 113, 133] [(38,20610884371,380893284),(97,26243899761,343103284),(113,30538867113,381367044)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_75 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 205660941 packedList323 [37, 74, 113, 114, 133, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_76 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 235020657 packedList323 [37, 38, 73, 114, 133, 134, 137] [(37,20099244707,380893996)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_77 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 235021069 packedList323 [37, 74, 113, 114, 133, 138, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_78 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 237183386 packedList323 [35, 38, 113, 134, 140] [(36,56125170318,257599692),(38,30425877261,343101924)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_79 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 237183651 packedList323 [38, 73, 113, 134, 138] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_80 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 237318798 packedList323 [35, 113, 138, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_81 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 239214961 packedList323 [37, 38, 73, 114, 133, 137] [(33,47651627795,299641844),(37,30488535715,342630244),(97,30538867113,343103284)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_82 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 239215373 packedList323 [37, 74, 113, 114, 133, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_83 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 239469325 packedList323 [37, 42, 44, 113, 114, 133, 140] [(36,47807988499,300587364),(37,30421680909,343102636),(44,30694310669,343103292)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_84 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 239477517 packedList323 [37, 113, 114, 133, 140] [(36,56397800211,257599692),(37,30413300499,343103284)]:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_85 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 239477523 packedList323 [38, 113, 114, 137, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCell_333321111_86 : wcCell [3, 3, 3, 3, 2, 1, 1, 1] 1 239481613 packedList323 [113, 114, 133, 140] []:=by unfold wcCell;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcStep_333321111 : wcStepProp [3, 3, 3, 3, 2, 1, 1, 1] 1 [7479532, 7479644, 10826509, 13894042, 13910426, 19206757, 19223141, 21635747, 22160014, 22160035, 25576205, 25578253, 26215181, 26354445, 26477325, 26493709, 26739469, 74842460, 74858844, 75112684, 75113046, 76808561, 76808973, 80093971, 81002738, 81002906, 81003171, 81527026, 81527194, 86315621, 86315683, 87364197, 88474381, 88490765, 89522830, 89539214, 92668685, 92670733, 92685069, 93586189, 93717261, 93719309, 93733645, 93848333, 102965658, 102965923, 105251597, 105259789, 105259795, 110363237, 138551971, 141697260, 141697372, 141697622, 145044237, 148111770, 148128154, 148381938, 148382106, 148382371, 153694806, 153694995, 155329187, 155853475, 156377742, 156377763, 159986445, 160432909, 160957197, 160965389, 172106515, 173154902, 173155091, 205660529, 205660585, 205660941, 235020657, 235021069, 237183386, 237183651, 237318798, 239214961, 239215373, 239469325, 239477517, 239477523, 239481613] [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933, 11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821, 19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261, 30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499, 47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197]:=by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst m
  · exact ⟨_,_,wcCell_333321111_0⟩
  · exact ⟨_,_,wcCell_333321111_1⟩
  · exact ⟨_,_,wcCell_333321111_2⟩
  · exact ⟨_,_,wcCell_333321111_3⟩
  · exact ⟨_,_,wcCell_333321111_4⟩
  · exact ⟨_,_,wcCell_333321111_5⟩
  · exact ⟨_,_,wcCell_333321111_6⟩
  · exact ⟨_,_,wcCell_333321111_7⟩
  · exact ⟨_,_,wcCell_333321111_8⟩
  · exact ⟨_,_,wcCell_333321111_9⟩
  · exact ⟨_,_,wcCell_333321111_10⟩
  · exact ⟨_,_,wcCell_333321111_11⟩
  · exact ⟨_,_,wcCell_333321111_12⟩
  · exact ⟨_,_,wcCell_333321111_13⟩
  · exact ⟨_,_,wcCell_333321111_14⟩
  · exact ⟨_,_,wcCell_333321111_15⟩
  · exact ⟨_,_,wcCell_333321111_16⟩
  · exact ⟨_,_,wcCell_333321111_17⟩
  · exact ⟨_,_,wcCell_333321111_18⟩
  · exact ⟨_,_,wcCell_333321111_19⟩
  · exact ⟨_,_,wcCell_333321111_20⟩
  · exact ⟨_,_,wcCell_333321111_21⟩
  · exact ⟨_,_,wcCell_333321111_22⟩
  · exact ⟨_,_,wcCell_333321111_23⟩
  · exact ⟨_,_,wcCell_333321111_24⟩
  · exact ⟨_,_,wcCell_333321111_25⟩
  · exact ⟨_,_,wcCell_333321111_26⟩
  · exact ⟨_,_,wcCell_333321111_27⟩
  · exact ⟨_,_,wcCell_333321111_28⟩
  · exact ⟨_,_,wcCell_333321111_29⟩
  · exact ⟨_,_,wcCell_333321111_30⟩
  · exact ⟨_,_,wcCell_333321111_31⟩
  · exact ⟨_,_,wcCell_333321111_32⟩
  · exact ⟨_,_,wcCell_333321111_33⟩
  · exact ⟨_,_,wcCell_333321111_34⟩
  · exact ⟨_,_,wcCell_333321111_35⟩
  · exact ⟨_,_,wcCell_333321111_36⟩
  · exact ⟨_,_,wcCell_333321111_37⟩
  · exact ⟨_,_,wcCell_333321111_38⟩
  · exact ⟨_,_,wcCell_333321111_39⟩
  · exact ⟨_,_,wcCell_333321111_40⟩
  · exact ⟨_,_,wcCell_333321111_41⟩
  · exact ⟨_,_,wcCell_333321111_42⟩
  · exact ⟨_,_,wcCell_333321111_43⟩
  · exact ⟨_,_,wcCell_333321111_44⟩
  · exact ⟨_,_,wcCell_333321111_45⟩
  · exact ⟨_,_,wcCell_333321111_46⟩
  · exact ⟨_,_,wcCell_333321111_47⟩
  · exact ⟨_,_,wcCell_333321111_48⟩
  · exact ⟨_,_,wcCell_333321111_49⟩
  · exact ⟨_,_,wcCell_333321111_50⟩
  · exact ⟨_,_,wcCell_333321111_51⟩
  · exact ⟨_,_,wcCell_333321111_52⟩
  · exact ⟨_,_,wcCell_333321111_53⟩
  · exact ⟨_,_,wcCell_333321111_54⟩
  · exact ⟨_,_,wcCell_333321111_55⟩
  · exact ⟨_,_,wcCell_333321111_56⟩
  · exact ⟨_,_,wcCell_333321111_57⟩
  · exact ⟨_,_,wcCell_333321111_58⟩
  · exact ⟨_,_,wcCell_333321111_59⟩
  · exact ⟨_,_,wcCell_333321111_60⟩
  · exact ⟨_,_,wcCell_333321111_61⟩
  · exact ⟨_,_,wcCell_333321111_62⟩
  · exact ⟨_,_,wcCell_333321111_63⟩
  · exact ⟨_,_,wcCell_333321111_64⟩
  · exact ⟨_,_,wcCell_333321111_65⟩
  · exact ⟨_,_,wcCell_333321111_66⟩
  · exact ⟨_,_,wcCell_333321111_67⟩
  · exact ⟨_,_,wcCell_333321111_68⟩
  · exact ⟨_,_,wcCell_333321111_69⟩
  · exact ⟨_,_,wcCell_333321111_70⟩
  · exact ⟨_,_,wcCell_333321111_71⟩
  · exact ⟨_,_,wcCell_333321111_72⟩
  · exact ⟨_,_,wcCell_333321111_73⟩
  · exact ⟨_,_,wcCell_333321111_74⟩
  · exact ⟨_,_,wcCell_333321111_75⟩
  · exact ⟨_,_,wcCell_333321111_76⟩
  · exact ⟨_,_,wcCell_333321111_77⟩
  · exact ⟨_,_,wcCell_333321111_78⟩
  · exact ⟨_,_,wcCell_333321111_79⟩
  · exact ⟨_,_,wcCell_333321111_80⟩
  · exact ⟨_,_,wcCell_333321111_81⟩
  · exact ⟨_,_,wcCell_333321111_82⟩
  · exact ⟨_,_,wcCell_333321111_83⟩
  · exact ⟨_,_,wcCell_333321111_84⟩
  · exact ⟨_,_,wcCell_333321111_85⟩
  · exact ⟨_,_,wcCell_333321111_86⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcCover_333321111:wcCoverProp [3, 3, 3, 3, 2, 1, 1, 1, 1] [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933, 11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821, 19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261, 30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499, 47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197]:=wcCoverStep [3, 3, 3, 3, 2, 1, 1, 1] 1 [7479532, 7479644, 10826509, 13894042, 13910426, 19206757, 19223141, 21635747, 22160014, 22160035, 25576205, 25578253, 26215181, 26354445, 26477325, 26493709, 26739469, 74842460, 74858844, 75112684, 75113046, 76808561, 76808973, 80093971, 81002738, 81002906, 81003171, 81527026, 81527194, 86315621, 86315683, 87364197, 88474381, 88490765, 89522830, 89539214, 92668685, 92670733, 92685069, 93586189, 93717261, 93719309, 93733645, 93848333, 102965658, 102965923, 105251597, 105259789, 105259795, 110363237, 138551971, 141697260, 141697372, 141697622, 145044237, 148111770, 148128154, 148381938, 148382106, 148382371, 153694806, 153694995, 155329187, 155853475, 156377742, 156377763, 159986445, 160432909, 160957197, 160965389, 172106515, 173154902, 173155091, 205660529, 205660585, 205660941, 235020657, 235021069, 237183386, 237183651, 237318798, 239214961, 239215373, 239469325, 239477517, 239477523, 239481613] [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933, 11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821, 19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261, 30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499, 47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197] (by decide) wcCover_33332111 wcStep_333321111

def wcBlow_333321111 (i:Fin 18):Fin 9:=wcRead 9 (by decide) [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 6, 7, 8] i.val

def wcRows_333321111:List (Nat×List Nat):=[(11095638629,[9, 6, 16, 10, 7, 8, 2, 14, 0, 1]),(11162239651,[12, 9, 14, 13, 10, 11, 2, 15, 0, 1]),(30538867113,[12, 6, 7, 13, 8, 14, 16, 2, 0, 1])]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcBlowCard_333321111:∀ i:Fin 9,((univ:Finset (Fin 18)).filter (fun x=>wcBlow_333321111 x=i)).card=wcW [3, 3, 3, 3, 2, 1, 1, 1, 1] i:=by decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333321111_0:wcFinalCheck 9 wcBlow_333321111 [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933] wcRows_333321111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333321111_10:wcFinalCheck 9 wcBlow_333321111 [11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821] wcRows_333321111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333321111_20:wcFinalCheck 9 wcBlow_333321111 [19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261] wcRows_333321111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333321111_30:wcFinalCheck 9 wcBlow_333321111 [30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499] wcRows_333321111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333321111_40:wcFinalCheck 9 wcBlow_333321111 [47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197] wcRows_333321111:=by unfold wcFinalCheck;decide


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcFinal_333321111:wcFinalCheck 9 wcBlow_333321111 [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933, 11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821, 19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261, 30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499, 47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197] wcRows_333321111:=by
  change wcFinalCheck 9 wcBlow_333321111 ([10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933]++[11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821]++[19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261]++[30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499]++[47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197]) wcRows_333321111
  unfold wcFinalCheck
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨wcFinal_333321111_0,wcFinal_333321111_10⟩,wcFinal_333321111_20⟩,wcFinal_333321111_30⟩,wcFinal_333321111_40⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_322222221:wcActualProp [3, 2, 2, 2, 2, 2, 2, 2, 1]:=wcFinalActual [3, 2, 2, 2, 2, 2, 2, 2, 1] [283498144, 292218016, 292352130, 296448080, 343056964, 372838945, 833318992, 1365959840, 1370286337, 1902830752, 2520322593, 4638032396, 4638412968, 6785646866, 34657783560, 34658179594, 34658250888, 34683151617, 34683859272, 34683871330, 34687342672, 34734641697, 34734736908, 34746469474, 34833868000, 35224213584, 35551843409, 35756893441, 35757601096, 35820278865, 36088646754, 36882125345, 36882351378, 39128843544, 51570611977, 51838135874, 51838342280, 51839047432, 51839047433, 51864014152, 51864407138, 51914606092] wcBlow_322222221 wcRows_322222221 wcCover_322222221 wcFinal_322222221 wcBlowCard_322222221


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_332222211:wcActualProp [3, 3, 2, 2, 2, 2, 2, 1, 1]:=wcFinalActual [3, 3, 2, 2, 2, 2, 2, 1, 1] [857000022, 2467647619, 3359254149, 3805456961, 3863680521, 3898222211, 4870849577, 7001548097, 7001655555, 7001657413, 7052017763, 7136224325, 7523707084, 7527948369, 7586857101, 7662737489, 10407010387, 13594825229, 17586199201, 17591726165, 17855953225, 17855965283, 18397032529, 18669662289, 18676718241, 18678815329, 18682042889, 18707722633, 18929695049, 18929707107, 18929709139, 18933903441, 18938097745, 19478964483, 19647834243, 19733682849, 19747399939, 20019599937, 20019995909, 20020094083, 20037380675, 20544313865, 20578347589, 21643696297, 22151309891, 22151323731, 22184864259, 23774402897, 23774415123, 25971351921, 25971444081, 25971444325, 26114678869, 26239787377, 26242081169, 26378150281, 26512368009, 26512372617, 26512384369, 26512384393, 26512609875, 26512613769, 26512773651, 26512875617, 27045185905, 27045186149, 27053566849, 28135572881, 28135967009, 28135968915, 30071166604, 30299822705, 30299826957, 30299858593, 30299859041, 35216738390, 35366545612, 37718992517, 41003829334, 41883445452, 41946595469, 42077432012, 64430904972] wcBlow_332222211 wcRows_332222211 wcCover_332222211 wcFinal_332222211 wcBlowCard_332222211


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_333222111:wcActualProp [3, 3, 3, 2, 2, 2, 1, 1, 1]:=wcFinalActual [3, 3, 3, 2, 2, 2, 1, 1, 1] [1511004585, 6821652643, 9278870179, 11116087971, 11191537765, 11888233235, 13230017299, 13326365453, 13359395085, 13590606611, 14068492451, 14129703587, 14135863971, 14135896227, 18707650929, 18963502449, 19668161187, 20477659923, 21815628563, 22025344369, 23633860977, 26109825699, 26244043365, 26919324435, 27053542163, 35870742953, 36852353811, 36876921123, 37144958377, 37651368723, 38999820963, 43638608547, 53994858787, 54027899555, 54032222995, 56175366931, 56179690147, 57993599345, 57995761009, 58052383089] wcBlow_333222111 wcRows_333222111 wcCover_333222111 wcFinal_333222111 wcBlowCard_333222111


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem wcActualProp_333321111:wcActualProp [3, 3, 3, 3, 2, 1, 1, 1, 1]:=wcFinalActual [3, 3, 3, 3, 2, 1, 1, 1, 1] [10020586253, 10021634829, 10092618509, 11028005539, 11095638629, 11111105299, 11162223267, 11162239651, 11837899533, 11905073933, 11916411661, 11971592973, 11971627789, 11971658509, 11971674893, 11972117261, 13448250131, 18677773069, 18694288141, 19752030821, 19801449061, 20041441955, 20099244707, 20561543949, 20571042573, 20610884371, 26243899761, 30413300499, 30421680909, 30425877261, 30488535715, 30538867113, 30694310669, 35786197773, 36876653219, 37120901795, 37652677389, 38994846477, 39267476243, 43356660499, 47651627795, 47807988499, 56125170318, 56397800211, 60419613347, 60423555853, 60691989261, 64435335949, 64443716197] wcBlow_333321111 wcRows_333321111 wcCover_333321111 wcFinal_333321111 wcBlowCard_333321111

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H3
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H3
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro W hW Q hm htf hα
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
  rcases hW with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst W
  · have h:=sevenCoreLowerEight 6 Q hm.1 (wcW [3, 3, 3, 3, 3, 3]) (by decide) (by decide) (by
      intro A hA
      simpa [wcW] using hα A hA)
    omega
  · have h:=sevenCoreLowerEight 7 Q hm.1 (wcW [3, 3, 3, 3, 2, 2, 2]) (by decide) (by decide) (by
      intro A hA
      simpa [wcW] using hα A hA)
    omega
  · have h:=sevenCoreLowerEight 7 Q hm.1 (wcW [3, 3, 3, 3, 3, 2, 1]) (by decide) (by decide) (by
      intro A hA
      simpa [wcW] using hα A hA)
    omega
  · refine ⟨wcBlow_33222222,wcBlowCard_33222222,wcActualProp_33222222 Q hm htf _ wcBlowCard_33222222 ?_⟩
    intro A hA
    simpa only [wcBlowCard_33222222,wcW] using hα A hA
  · refine ⟨wcBlow_33322221,wcBlowCard_33322221,wcActualProp_33322221 Q hm htf _ wcBlowCard_33322221 ?_⟩
    intro A hA
    simpa only [wcBlowCard_33322221,wcW] using hα A hA
  · refine ⟨wcBlow_33332211,wcBlowCard_33332211,wcActualProp_33332211 Q hm htf _ wcBlowCard_33332211 ?_⟩
    intro A hA
    simpa only [wcBlowCard_33332211,wcW] using hα A hA
  · refine ⟨wcBlow_33333111,wcBlowCard_33333111,wcActualProp_33333111 Q hm htf _ wcBlowCard_33333111 ?_⟩
    intro A hA
    simpa only [wcBlowCard_33333111,wcW] using hα A hA
  · let b (x:Fin 18):Fin 9:=⟨x.val/2,by have h:=x.isLt;omega⟩
    have hB:∀ i:Fin 9,((univ:Finset (Fin 18)).filter (fun x=>b x=i)).card=wcW [2,2,2,2,2,2,2,2,2] i:=by decide
    refine ⟨b,hB,wcActualAllDoubleNine Q hm htf b hB ?_⟩
    intro A hA
    simpa only [hB,wcW] using hα A hA
  · refine ⟨wcBlow_322222221,wcBlowCard_322222221,wcActualProp_322222221 Q hm htf _ wcBlowCard_322222221 ?_⟩
    intro A hA
    simpa only [wcBlowCard_322222221,wcW] using hα A hA
  · refine ⟨wcBlow_332222211,wcBlowCard_332222211,wcActualProp_332222211 Q hm htf _ wcBlowCard_332222211 ?_⟩
    intro A hA
    simpa only [wcBlowCard_332222211,wcW] using hα A hA
  · refine ⟨wcBlow_333222111,wcBlowCard_333222111,wcActualProp_333222111 Q hm htf _ wcBlowCard_333222111 ?_⟩
    intro A hA
    simpa only [wcBlowCard_333222111,wcW] using hα A hA
  · refine ⟨wcBlow_333321111,wcBlowCard_333321111,wcActualProp_333321111 Q hm htf _ wcBlowCard_333321111 ?_⟩
    intro A hA
    simpa only [wcBlowCard_333321111,wcW] using hα A hA
