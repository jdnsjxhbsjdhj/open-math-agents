import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Five singleton attachments to an independent seven-set suffice
for each of the last two masks. For the first two masks the only
triangle-free exterior obstructions have all degrees two; six
singleton attachments would make these local degree conditions inconsistent. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 0 (0+a) || valid 0 (0+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 0 (0+a) || valid 0 (0+a) (row a))=true:=by
    let rs:List Nat:=[115812622041456, 115812622008711, 114713110315671, 116911996375431, 114713092490151, 115812501463431, 114712989770391, 6960860796801, 114708529087671, 115807954841991, 114708443148951, 6956315219841, 114703879746471, 6951751886721, 6947188483986, 38916888099096, 113613598626456, 116911997423736, 116911981691001, 0, 107016401453991, 42145222338951, 24553036359831, 0, 107011838051511, 42140675717511, 24548489738391, 0, 77320442362746, 2633951192961, 1534439499666, 0, 113613580800936, 115812502511736, 107016419279511, 59737391602311, 115812471046266, 0, 24553019644071, 0, 107007292474551, 59728298359431, 77325005761401, 3733446104961, 24543926401191, 0, 1534422718371, 0, 113613479125656, 24553046841456, 6960851363736, 0, 6960834647976, 0, 24553036359831, 0, 59737365359241, 22424874358896, 77324999494521, 0, 77320437140346, 0, 1534439499666, 0, 113609017398456, 115807955890296, 107011873702551, 77325014244231, 107007310300071, 77320467622791, 59737383119481, 4832688314241, 115807908692091, 0, 24548456306871, 0, 24543909685431, 0, 1534153234356, 0, 113608932504216, 24548501264496, 6956304742296, 0, 77324988001161, 21325632149616, 59737376852601, 0, 6956271310776, 0, 24548489738391, 0, 59728252144251, 0, 1534438455186, 0, 113604369101736, 24543937931376, 77320424602506, 20226137237616, 6951741405096, 0, 42145191856506, 0, 6951724689336, 0, 42140629502331, 0, 24543926401191, 0, 1534420629411, 0, 24534811125906, 38917156538631, 18027113851026, 0, 18027097069731, 0, 18027113851026, 0, 18026827585716, 0, 18027112806546, 0, 18027094980771, 0, 1534439499666, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 0 (128+a) || valid 0 (128+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 0 (128+a) || valid 0 (128+a) (row a))=true:=by
    let rs:List Nat:=[113613562979241, 108115930972551, 114712991867001, 59737374886551, 114712976134266, 42145188907431, 0, 0, 108102240765111, 77325023583096, 59723735022231, 3733429323666, 42131549043111, 2633917630371, 0, 0, 113613480173961, 59737359153816, 42145232816496, 0, 6960818915241, 42145222338951, 0, 0, 59737365420696, 77325015227256, 40017043622256, 0, 77315890518906, 2633951192961, 0, 0, 113613464441226, 42145173174696, 24552988178601, 59737391602311, 59737401035376, 0, 0, 0, 42145179441576, 77320468605816, 77315906251641, 3733446104961, 57608960182896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108097677366456, 77325023644551, 59737383242391, 77325014244231, 42145197263271, 77320467622791, 0, 0, 24548465707191, 0, 59723735022231, 0, 42131549043111, 0, 0, 0, 59719172668056, 21325598587026, 40017026840961, 0, 77311342914441, 21325632149616, 0, 0, 59719172668056, 0, 40017043622256, 0, 0, 0, 0, 0, 42126986688936, 20226086893731, 77311327181706, 20226137237616, 57608943401601, 0, 0, 0, 42126986688936, 0, 0, 0, 57608960182896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 0 (256+a) || valid 0 (256+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 0 (256+a) || valid 0 (256+a) (row a))=true:=by
    let rs:List Nat:=[113608999576761, 108111385395591, 114708445245561, 77324997528471, 108102258590631, 59737400941176, 77315904285591, 4832671532946, 114708413780091, 42140625570231, 0, 0, 42131532327351, 2633648146356, 0, 0, 113608933552521, 77324981795736, 42140687239536, 0, 77324988062616, 59737392585336, 38917801412976, 0, 6956255578041, 42140675717511, 0, 0, 59723705522811, 2633950148481, 0, 0, 108097695191976, 59737401002631, 77325005884311, 59737391602311, 24553029044391, 0, 77315904285591, 0, 42140633926071, 59728298359431, 0, 0, 24543926401191, 0, 0, 0, 77311341931416, 22424840796306, 38917784631681, 0, 77311341931416, 0, 38917801412976, 0, 59719173651081, 22424874358896, 0, 0, 0, 0, 0, 0, 113608902087051, 42140609837496, 24548424841401, 77325014244231, 42140616104376, 59728299342456, 59723736988281, 4832688314241, 77325023677296, 0, 0, 0, 74101634534256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42126969973176, 20225817409716, 59719142185611, 20226136193136, 6951741405096, 0, 0, 0, 74101617752961, 0, 0, 0, 74101634534256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 0 (384+a) || valid 0 (384+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 0 (384+a) || valid 0 (384+a) (row a))=true:=by
    let rs:List Nat:=[113599806747561, 77315861265306, 42131560573296, 36718811588976, 6947179050921, 24553022593146, 0, 0, 6947162335161, 24548460238971, 0, 0, 42131549043111, 2633914496931, 0, 0, 42126997170561, 35619299895681, 21325238933511, 0, 35619266333091, 35619299895681, 0, 0, 35618996849076, 35619298851201, 0, 0, 35619263199651, 2633951192961, 0, 0, 24534801692841, 6960836614026, 36718761245091, 36718811588976, 57608673917586, 0, 0, 0, 24534801692841, 0, 0, 0, 57608959138416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24534784977081, 6956274259851, 36718491761076, 36718810544496, 6947179050921, 0, 0, 0, 74101348268946, 0, 0, 0, 74101633489776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42126986688936, 20226082715811, 36718757067171, 20226137237616, 57608941312641, 0, 0, 0, 74101615664001, 0, 0, 0, 57608960182896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 0 (512+a) || valid 0 (512+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 0 (512+a) || valid 0 (512+a) (row a))=true:=by
    let rs:List Nat:=[113604436178106, 109206333686151, 109201770283671, 42145232722296, 114703882891386, 77320434191271, 77315887569831, 4832402048931, 114703867158651, 59728248212151, 59723701590711, 3732890355636, 0, 0, 0, 0, 109197206885016, 42145232783751, 24553046804631, 0, 77320442547111, 42145222338951, 24553036359831, 0, 59728256567991, 42140675717511, 24548489738391, 0, 0, 0, 0, 0, 113604371198346, 77320418458536, 77320424725416, 42145223321976, 59728309881456, 0, 55410475764336, 0, 6951693223866, 59728298359431, 42131536259451, 3733444016001, 0, 0, 0, 0, 77311325215656, 22424571312291, 6960851363736, 0, 55410458983041, 0, 55410475764336, 0, 42126988654986, 22424873314416, 0, 0, 0, 0, 0, 0, 113604355465611, 59728232479416, 59728238746296, 42140676700536, 24543862487226, 77320467622791, 42131551992186, 4832687269761, 77320478100336, 0, 73002392324976, 0, 0, 0, 0, 0, 59719139236536, 21325059618996, 6956304742296, 0, 42126972922251, 21325630060656, 0, 0, 73002375543681, 0, 73002392324976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 0 (640+a) || valid 0 (640+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 0 (640+a) || valid 0 (640+a) (row a))=true:=by
    let rs:List Nat:=[113599807795866, 77315861326761, 77315856104361, 24553038325881, 59723746548336, 54310980852336, 0, 0, 6947146602426, 24543913617531, 59723735022231, 3733426190226, 0, 0, 0, 0, 77311309482921, 6960852346761, 40016487872931, 0, 54310947289746, 54310980852336, 0, 0, 24534802675866, 0, 40017041533296, 0, 0, 0, 0, 0, 59719183145601, 53211469159041, 53211452377746, 53211469159041, 20225995679751, 0, 0, 0, 53210913409716, 53211467070081, 53211449244306, 3733446104961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24534769244346, 6951727638411, 6947180033946, 0, 54310408321716, 54310978763376, 0, 0, 73001836575651, 0, 73002390236016, 0, 0, 0, 0, 0, 59719172668056, 21325594409106, 40017023707521, 0, 54310943111826, 21325632149616, 0, 0, 73002372410241, 0, 40017043622256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 0 (768+a) || valid 0 (768+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 0 (768+a) || valid 0 (768+a) (row a))=true:=by
    let rs:List Nat:=[113599792063131, 59723675347641, 59723670125241, 24548491704441, 42131485129146, 24543929350266, 77315904285591, 4832669443986, 77315914767216, 71902897412976, 0, 0, 0, 0, 0, 0, 59719123503801, 6956305725321, 38916976179636, 0, 24534786943131, 0, 38917798279536, 0, 71902863850386, 71902897412976, 0, 0, 0, 0, 0, 0, 42126938507706, 6951743371146, 6947164301211, 0, 55409650530996, 0, 55410472630896, 0, 71902594366371, 71902896368496, 0, 0, 0, 0, 0, 0, 77311341931416, 22424837662866, 38917780453761, 0, 55410454805121, 0, 38917801412976, 0, 71902860716946, 22424874358896, 0, 0, 0, 0, 0, 0, 77311351364481, 70803385719681, 70803368938386, 70803385719681, 70803099454371, 70803384675201, 70803366849426, 4832688314241, 20226246293511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked0_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 0 (896+a) || valid 0 (896+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 0 (896+a) || valid 0 (896+a) (row a))=true:=by
    let rs:List Nat:=[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked0_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 1 (0+a) || valid 1 (0+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 1 (0+a) || valid 1 (0+a) (row a))=true:=by
    let rs:List Nat:=[111620734394736, 111689453404551, 111620733862551, 111208416942456, 111620716037031, 111277118593656, 111277100771961, 88599594968961, 111616152634551, 111341274667896, 111341256846201, 88595048347521, 111336693447546, 88659204487041, 88654641084306, 106194202175361, 111552014324376, 111208417003911, 111139697592471, 0, 111139570058151, 111139569547386, 111208271198586, 0, 111135006655671, 111135006148731, 111203707799931, 0, 111336583347066, 107774750599041, 106675238905746, 0, 111551996498856, 111277118655111, 111139587883671, 111139587369081, 111139679832231, 0, 111276990671481, 0, 111130461078711, 111130460571771, 111341146745721, 108874245511041, 111267863874171, 0, 106675222124451, 0, 111277083011721, 89699106596976, 111208253438346, 0, 111276972911241, 0, 91417060477296, 0, 111276972911241, 110042207197296, 110110516676976, 0, 110179218328176, 0, 106675238905746, 0, 111547433096376, 111341274729351, 111135042306711, 111135041792121, 111130478904231, 111130478393466, 111276990671481, 109973487720321, 111135116495031, 0, 111341146745721, 0, 111336583347066, 0, 106674952640436, 0, 111341239085961, 89694559975536, 111203690039691, 0, 111341128985481, 108942964988016, 109011022809456, 0, 111341128985481, 0, 92512008767856, 0, 110179218262896, 0, 106674986203026, 0, 111336675687306, 89758716115056, 111336565586826, 107843470076016, 111267846113931, 0, 109011022744176, 0, 111336565586826, 0, 110110516546416, 0, 92576164842096, 0, 106674716719011, 0, 89749589309586, 107293713803376, 106675238840466, 0, 106675222059171, 0, 106675238840466, 0, 106674952575156, 0, 106674986137746, 0, 106674716653731, 0, 106675238905746, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 1 (128+a) || valid 1 (128+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 1 (128+a) || valid 1 (128+a) (row a))=true:=by
    let rs:List Nat:=[111551978677161, 111208307425671, 111277100894871, 111208306841976, 111208381483431, 111277008493176, 0, 0, 111194617218231, 111341164567416, 111194616646011, 108874228729746, 111263318297211, 107774717036451, 0, 0, 111277083073176, 111208306903431, 90729898682736, 0, 111276972972696, 91348357781616, 0, 0, 111276972972696, 110042065639536, 110110909892976, 0, 110179468941936, 107774750599041, 0, 0, 111208363661736, 111277008554631, 111276990794391, 90248862869616, 91829393529456, 0, 0, 0, 111208253561256, 110042316253296, 110111017904496, 108874245511041, 110179359885936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111190053819576, 111341164628871, 111276990794391, 107843470076016, 111208271382951, 108942964988016, 0, 0, 111135006394551, 0, 110110909892976, 0, 110179359885936, 0, 0, 0, 111190053308811, 108942931425426, 110110893111681, 0, 110111000078721, 108942964988016, 0, 0, 110110893111681, 0, 110110909892976, 0, 0, 0, 0, 0, 111258754960011, 107843419732131, 110179451116161, 107843470076016, 110179343104641, 0, 0, 0, 110179343104641, 0, 0, 0, 110179359885936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 1 (256+a) || valid 1 (256+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 1 (256+a) || valid 1 (256+a) (row a))=true:=by
    let rs:List Nat:=[111547415274681, 111203761848711, 111341256969111, 111203761265016, 111194635043751, 111277008493176, 111194634467706, 109973470939026, 111203818146231, 111341164567416, 0, 0, 111332037770106, 107774447552436, 0, 0, 111341239147416, 111203761326471, 90725352061296, 0, 111341129046936, 108942571772016, 109011667683696, 0, 111341129046936, 92443306072176, 0, 0, 110179468876656, 107774497896321, 0, 0, 111190071645096, 111277008554631, 111341146868631, 107843470076016, 111139569731751, 0, 109011667683696, 0, 111203708045751, 110042207197296, 0, 0, 110179359885936, 0, 0, 0, 111190071130506, 110042173634706, 109011650902401, 0, 109011650902401, 0, 109011667683696, 0, 109011756824961, 110042207197296, 0, 0, 0, 0, 0, 0, 111203800324536, 111341164628871, 111341146868631, 90244316248176, 111203690224056, 108943072999536, 109011774650736, 109973487720321, 92924341754736, 0, 0, 0, 110179359820656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111327474432906, 107843150248116, 110179451050881, 107843217373296, 110179343104641, 0, 0, 0, 110179343039361, 0, 0, 0, 110179359820656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 1 (384+a) || valid 1 (384+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 1 (384+a) || valid 1 (384+a) (row a))=true:=by
    let rs:List Nat:=[111332112350106, 111332002249626, 90853664340336, 107843470010736, 111263282776731, 108942571641456, 0, 0, 111332002249626, 110042065443696, 0, 0, 92571618220656, 107773958928291, 0, 0, 90849100937601, 107774750468481, 108324505889136, 0, 107774716905891, 107774750468481, 0, 0, 107774447421876, 107774497765761, 0, 0, 107773958797731, 107774750599041, 0, 0, 111258737199771, 108873852099201, 107843419666851, 107843470010736, 110179073620626, 0, 0, 0, 110179073620626, 0, 0, 0, 110179107183216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111327456672666, 109973345901441, 107843150182836, 107843217308016, 110179073620626, 0, 0, 0, 110179073555346, 0, 0, 0, 110179107117936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92567054817921, 107842408921251, 107842408855971, 107843470076016, 110178837699201, 0, 0, 0, 110178837633921, 0, 0, 0, 110179359885936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 1 (512+a) || valid 1 (512+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 1 (512+a) || valid 1 (512+a) (row a))=true:=by
    let rs:List Nat:=[111542851876026, 111267917988231, 111263354585751, 111208306841976, 111336693631911, 111267917339256, 111263353940601, 109973201455011, 111267974220471, 111336618990456, 111332055591801, 108873689761716, 0, 0, 0, 0, 111258791187096, 111208306903431, 111139587491991, 0, 111336583531431, 108942964988016, 109011667683696, 0, 111267864119991, 110042207197296, 110110909892976, 0, 0, 0, 0, 0, 111336675810216, 111267917400711, 111336565709736, 107843328518256, 91820300286576, 0, 109011667618416, 0, 111336565709736, 92438759450736, 110111017773936, 108873740105601, 0, 0, 0, 0, 111258790603401, 110041904150691, 109011650902401, 0, 109011650837121, 0, 109011667618416, 0, 109011756759681, 110041954494576, 0, 0, 0, 0, 0, 0, 111267956398776, 111336619051911, 111267846298296, 107843579132016, 111336583531431, 91339264538736, 109011774585456, 109973235017601, 92919795133296, 0, 110110909762416, 0, 0, 0, 0, 0, 111327492254601, 108942392457396, 110110893111681, 0, 110110999948161, 108942459582576, 0, 0, 110110892981121, 0, 110110909762416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 1 (640+a) || valid 1 (640+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 1 (640+a) || valid 1 (640+a) (row a))=true:=by
    let rs:List Nat:=[111332112411561, 111332002311081, 111263354063511, 107843328452976, 91884456426096, 108942964857456, 0, 0, 111332002311081, 110042316057456, 92502915524976, 108873470621586, 0, 0, 0, 0, 111258790664856, 107774608910721, 110110354143651, 0, 108942931294866, 108942964857456, 0, 0, 108943037217426, 0, 110110404487536, 0, 0, 0, 0, 0, 91879893023361, 108874245315201, 108874228533906, 108874245315201, 109424000735856, 0, 0, 0, 108873689565876, 108873739909761, 108873470425746, 108874245511041, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111327456734121, 109973596515201, 108874335500946, 0, 108942392326836, 108942459452016, 0, 0, 110110354013091, 0, 110110404356976, 0, 0, 0, 0, 0, 92498352122241, 108941920614546, 110110135003521, 0, 108941920483986, 108942964988016, 0, 0, 110110134872961, 0, 110110909892976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 1 (768+a) || valid 1 (768+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 1 (768+a) || valid 1 (768+a) (row a))=true:=by
    let rs:List Nat:=[111263393000121, 111263282899641, 111332055714711, 107843579066736, 111332037954471, 108943072868976, 91403420612976, 109972965533586, 92983951272816, 110042207001456, 0, 0, 0, 0, 0, 0, 111327492316056, 107774859524481, 109010842450356, 0, 110042280405906, 0, 109010909575536, 0, 110042173438866, 110042207001456, 0, 0, 0, 0, 0, 0, 111327474555816, 108874353326721, 109973578689426, 0, 109010842385076, 0, 109010909510256, 0, 110041903954851, 110041954298736, 0, 0, 0, 0, 0, 0, 91398857210241, 110041415526546, 109010640091521, 0, 109010640026241, 0, 109011667683696, 0, 110041415330706, 110042207197296, 0, 0, 0, 0, 0, 0, 92979387870081, 109973487459201, 109973470677906, 109973487459201, 109973201193891, 109973234756481, 109972965272466, 109973487720321, 110523242879856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked1_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 1 (896+a) || valid 1 (896+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked1_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 1 (896+a) || valid 1 (896+a) (row a))=true:=by
    let rs:List Nat:=[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked1_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 2 (0+a) || valid 2 (0+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 2 (0+a) || valid 2 (0+a) (row a))=true:=by
    let rs:List Nat:=[111616346104176, 111676475060871, 111612050551191, 111195438725511, 111616344465831, 111264157149831, 111268451064471, 111195428895111, 111620354220471, 111332591414151, 111336885328791, 111195143752071, 111340895083431, 111263578016391, 111267587771031, 111192487639431, 111543331139736, 111191143823736, 111122424412281, 0, 111135300819111, 111298509544071, 111294213532311, 0, 111139310573751, 111366943808391, 111362647796631, 0, 111338748677031, 111298509544071, 111294213532311, 0, 111547625054376, 111259862248056, 111131006904471, 111234086082951, 111122423425146, 0, 111225494059431, 0, 111139026413751, 111370954611591, 111334471535511, 111234086082951, 111362362588071, 0, 111225494059431, 0, 111268450077336, 111191134976376, 111289917581976, 0, 111221198109096, 0, 111268443753111, 0, 111265501510296, 111238096947576, 111128867809431, 0, 111132894337191, 0, 111265769884311, 0, 111551634809016, 111328296512376, 111130722744471, 111238096886151, 111134732499111, 111306531150471, 111265769884311, 111238096886151, 111122138278011, 0, 111225208850871, 0, 111293643115191, 0, 111225208850871, 0, 111336884341656, 111190849833336, 111358351846296, 0, 111334203161496, 111234086144376, 111129118423191, 0, 111220912900536, 0, 111336878017431, 0, 111137171478711, 0, 111334471535511, 0, 111340894096296, 111259284097656, 111338480303016, 111298509605496, 111358066637736, 0, 111133395564711, 0, 111289347164856, 0, 111137422092471, 0, 111340887772071, 0, 111338748677031, 0, 111267303606936, 111188461107576, 111289917581976, 0, 111221198109096, 0, 111265769880216, 0, 111220912900536, 0, 111334471531416, 0, 111338748672936, 0, 111265769884311, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 2 (128+a) || valid 2 (128+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 2 (128+a) || valid 2 (128+a) (row a))=true:=by
    let rs:List Nat:=[111547624067241, 111195431414151, 111259861260921, 111165366610071, 111191141849466, 111161070598311, 0, 0, 111207460678071, 111330445007751, 111370669403031, 111165366610071, 111366373391271, 111161070598311, 0, 0, 111264155175561, 111096647198616, 111122416547961, 0, 111152478697641, 111264149838471, 0, 0, 111261206608521, 111193292319111, 111169377536121, 0, 111201345374631, 111261743356551, 0, 0, 111195435764106, 111092351186856, 111088055236521, 111195431414151, 111122417526906, 0, 0, 0, 111192487197066, 111261743356551, 111265769884311, 111193292319111, 111169092388986, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111207175530936, 111326150105976, 111257180080761, 111236335278471, 111188460669306, 111304769542791, 0, 0, 111119991871611, 0, 111368907795351, 0, 111364611783591, 0, 0, 0, 111370384255896, 111096647198616, 111100658063241, 0, 111265769880216, 111188997417336, 0, 0, 111368622648216, 0, 111120528619641, 0, 111201345374631, 0, 0, 0, 111366088244136, 111092351186856, 111201345370536, 111257448454776, 111100372916106, 0, 0, 0, 111364326636456, 0, 111265769884311, 0, 111120510859386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 2 (256+a) || valid 2 (256+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 2 (256+a) || valid 2 (256+a) (row a))=true:=by
    let rs:List Nat:=[111551633821881, 111195147254151, 111328295525241, 111169377413271, 111203166763431, 111261743356551, 111306245941911, 111169377413271, 111190856702331, 111160785389751, 0, 0, 111297653918391, 111160785389751, 0, 0, 111332589439881, 111100658001816, 111122131404921, 0, 111329908259721, 111193542932871, 111165366732921, 0, 111152193489081, 111332584102791, 0, 0, 111205622516151, 111330445007751, 0, 0, 111202881616296, 111257448454776, 111325881731961, 111232324475271, 111120009631866, 0, 111304484334231, 0, 111188442909051, 111369193003911, 0, 0, 111360600980391, 0, 0, 0, 111305960794776, 111100658001816, 111096647260041, 0, 111304199187096, 0, 111120278005881, 0, 111334471531416, 111189248031096, 0, 0, 111132894337191, 0, 0, 0, 111195150616971, 111092065978296, 111087770027961, 111195147254151, 111192469436811, 111330445007751, 111334471535511, 111193542932871, 111122133362811, 0, 0, 0, 111164796438651, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111297368771256, 111092065978296, 111205622512056, 111326150105976, 111356305030056, 0, 111334471535511, 0, 111096076965771, 0, 0, 0, 111120510855291, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 2 (384+a) || valid 2 (384+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 2 (384+a) || valid 2 (384+a) (row a))=true:=by
    let rs:List Nat:=[111340608949161, 111338462542761, 111258999933561, 111294213655161, 111357781490601, 111202097215911, 0, 0, 111289062017721, 111206123743671, 0, 0, 111340603612071, 111338999290791, 0, 0, 111263009688201, 111289917643401, 111120010066041, 0, 111152478697641, 111261743348361, 0, 0, 111152193489081, 111330444999561, 0, 0, 111338999282601, 111261743356551, 0, 0, 111361792293801, 111202079455656, 111088055236521, 111257448450681, 111100087707546, 0, 0, 0, 111360030686121, 111261743356551, 0, 0, 111189212510586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111293072820921, 111206105983416, 111087770027961, 111326150101881, 111356019882921, 111330445007751, 0, 0, 111095791757211, 0, 0, 0, 111189212506491, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111340318464936, 111338981530536, 111338981526441, 111257448454776, 111193489652106, 0, 0, 0, 111193489648011, 0, 0, 0, 111120510859386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 2 (512+a) || valid 2 (512+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 2 (512+a) || valid 2 (512+a) (row a))=true:=by
    let rs:List Nat:=[111551348674746, 111263581518471, 111267591273111, 111193292319111, 111328010378106, 111169092204711, 111237526469031, 111169092204711, 111259290966651, 111164796192951, 111233230457271, 111164796192951, 0, 0, 0, 0, 111267306125976, 111188997417336, 111120278005881, 0, 111325863971706, 111296747936391, 111292451924631, 0, 111257144560251, 111365182200711, 111360886188951, 0, 0, 0, 0, 0, 111332304292746, 111100372793256, 111329890499466, 111262244584071, 111121847240826, 0, 111161070782586, 0, 111151908341946, 111332299942791, 111274324167351, 111330695621511, 0, 0, 0, 0, 111237241321896, 111100372793256, 111288155974296, 0, 111092351309706, 0, 111120278001786, 0, 111338748672936, 111257949682296, 111128867809431, 0, 0, 0, 0, 0, 111263584881291, 111096076781496, 111261171088011, 111330695621511, 111087484880826, 111263581518471, 111338748677031, 111262244584071, 111121848219771, 0, 111160785635451, 0, 0, 0, 0, 0, 111232945310136, 111096076781496, 111356590238616, 0, 111274324163256, 111326400719736, 111129118423191, 0, 111092066162571, 0, 111120528611451, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 2 (640+a) || valid 2 (640+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 2 (640+a) || valid 2 (640+a) (row a))=true:=by
    let rs:List Nat:=[111336314047386, 111334167640986, 111100087646121, 111266521725591, 111190281505146, 111225494243706, 0, 0, 111220342606266, 111274574781111, 111336309697431, 111334972763031, 0, 0, 0, 0, 111168521910441, 111266503965336, 111100087646121, 0, 111088055297946, 111188997409146, 0, 0, 111338999282601, 111193292319111, 111257931922041, 0, 0, 0, 0, 0, 111194291259786, 111221198231946, 111152478759066, 111193292306826, 111120278431866, 0, 0, 0, 111151908341946, 111330695609226, 111334972750746, 111193292319111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111224353409466, 111274557020856, 111338981526441, 111330695621511, 111087484880826, 111326400711546, 0, 0, 111091495745451, 0, 111257931913851, 0, 0, 0, 0, 0, 111336024550296, 111334955002776, 111262209063561, 0, 111334954994586, 111188997417336, 0, 0, 111262209055371, 0, 111120528619641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 2 (768+a) || valid 2 (768+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 2 (768+a) || valid 2 (768+a) (row a))=true:=by
    let rs:List Nat:=[111267594635931, 111265448229531, 111095791634361, 111334972763031, 111091495684026, 111338999290791, 111267591273111, 111266521725591, 111190282484091, 111225209096571, 0, 0, 0, 0, 0, 0, 111164225898681, 111334955002776, 111095791634361, 0, 111274574772921, 111193542932871, 111326382959481, 0, 111087770150811, 111189248018811, 0, 0, 0, 0, 0, 0, 111159929948346, 111338981530536, 111274557016761, 111262244584071, 111091495684026, 0, 111326382955386, 0, 111087484942251, 111257949670011, 0, 0, 0, 0, 0, 0, 111267306125976, 111266503965336, 111330660101001, 0, 111330660096906, 0, 111120278005881, 0, 111266503953051, 111189248031096, 0, 0, 0, 0, 0, 0, 111194292238731, 111220913084811, 111152193611931, 111193542916491, 111151908403371, 111262244567691, 111266521709211, 111193542932871, 111120529041531, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked2_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 2 (896+a) || valid 2 (896+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked2_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 2 (896+a) || valid 2 (896+a) (row a))=true:=by
    let rs:List Nat:=[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked2_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_0 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 3 (0+a) || valid 3 (0+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 3 (0+a) || valid 3 (0+a) (row a))=true:=by
    let rs:List Nat:=[99730811158896, 99730811129991, 99730810019991, 99730802616711, 98631281619111, 98631274216071, 97531746859671, 41456645673336, 98558267179191, 98558259776391, 97458732419991, 41383632343416, 97385719024551, 58902803947896, 58829789504121, 59735126681976, 99730808906136, 99730801633656, 99730801694841, 0, 90934810783911, 90934810262151, 89835282905751, 0, 90861796343991, 90861795822471, 89762268466071, 0, 90264797465511, 59735126681976, 59734858311801, 0, 98631280505256, 98631273233016, 92034339184791, 92034338662791, 98631273355386, 0, 89835283949991, 0, 91888310304951, 91888309783431, 91364324821911, 42143209069176, 89689255070631, 0, 42142672328826, 0, 96432218520216, 41456662450311, 88735754566296, 0, 88735755610536, 0, 23863746398871, 0, 92390838844056, 42139166743431, 89310764215191, 0, 89237749775271, 0, 59734858311801, 0, 98558266065336, 98558258793336, 93060853145751, 93060852623751, 92987838705831, 92987838184071, 92463853222551, 42139165760376, 98558258976891, 0, 89762270554551, 0, 89689256114871, 0, 42138360649851, 0, 96359204080536, 41383649120391, 88662740126616, 0, 91291310443416, 42143210052231, 89383510223511, 0, 88662742215096, 0, 23791000390551, 0, 89238284548791, 0, 77322732615801, 0, 96286190685096, 58902820724871, 90191783087016, 59735127665031, 88589726731176, 0, 89384312383911, 0, 88589727775416, 0, 89311298988471, 0, 23717986995111, 0, 77318420936826, 0, 58756791837321, 59735127665031, 59734590924681, 0, 42142404941706, 0, 59734590924681, 0, 42138093262731, 0, 77322465228681, 0, 77318153549706, 0, 59735128189296, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_1 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 3 (128+a) || valid 3 (128+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 3 (128+a) || valid 3 (128+a) (row a))=true:=by
    let rs:List Nat:=[97531752100521, 92034340294791, 97531744893561, 92034339707031, 97531744954746, 90934812350631, 0, 0, 91815296975031, 91437338217351, 91815296387991, 24551023086201, 90715769031591, 24550754716026, 0, 0, 96432217537161, 92034339768216, 23864493179031, 0, 88735755671721, 41455931398791, 0, 0, 92390837861001, 90410292616071, 24546981743511, 0, 90264263736231, 59735126681976, 0, 0, 96432217598346, 90934812411816, 89835284072361, 59047849011591, 23864508842151, 0, 0, 0, 92390837922186, 91436806577031, 91363792137111, 42143209069176, 24542671047591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91742282531256, 91437337234296, 92463851256441, 59735127665031, 92463851317626, 42143210052231, 0, 0, 91437337417851, 0, 24546981743511, 0, 24542671047591, 0, 0, 0, 91742282009496, 6958838086281, 6954795760536, 0, 91290777758616, 42143210052231, 0, 0, 6954795760536, 0, 24546981743511, 0, 42143210576496, 0, 0, 0, 90642754653096, 6958569716106, 90191249357736, 59735127665031, 6950485064616, 0, 0, 0, 6950485064616, 0, 59735128189296, 0, 24542671047591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_2 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 3 (256+a) || valid 3 (256+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 3 (256+a) || valid 3 (256+a) (row a))=true:=by
    let rs:List Nat:=[97458737660601, 93060854255751, 97458730453881, 93060853667991, 92914825375911, 92536866617991, 92914824788631, 24546979777401, 97458730576251, 90861798955191, 0, 0, 90715770075831, 24546443037051, 0, 0, 96359203097481, 93060853729176, 23791479849111, 0, 91291309460361, 90483038624391, 24551025052311, 0, 88662742276281, 41383185390471, 0, 0, 90264798509751, 77323000985976, 0, 0, 92841810932136, 92536865634936, 91364322855801, 77323001969031, 92536865757306, 0, 24551025052311, 0, 91364322978171, 42139166743431, 0, 0, 42130545351591, 0, 0, 0, 92841810410136, 6954794777481, 6958839069336, 0, 6958839069336, 0, 24551025052311, 0, 92390037727896, 42139166743431, 0, 0, 24551025642096, 0, 0, 0, 96359203219851, 90861799016376, 89762270676921, 76567020616071, 91291309582731, 92536066546311, 92463052106391, 42139165760376, 23791511175351, 0, 0, 0, 24542403660471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90642755697336, 6954258037131, 90191784131256, 77323001969031, 42126233672616, 0, 77323002493296, 0, 6950217677496, 0, 0, 0, 24542403660471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_3 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 3 (384+a) || valid 3 (384+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 3 (384+a) || valid 3 (384+a) (row a))=true:=by
    let rs:List Nat:=[96213176306601, 89092254747561, 58829823058071, 59734860277911, 88516712352681, 90483840784551, 0, 0, 88516713396921, 90410827389111, 0, 0, 41237158599591, 77314377628026, 0, 0, 58756808614296, 59734591907736, 59734860277911, 0, 24550219941786, 59734591907736, 0, 0, 24545908262811, 77322466211736, 0, 0, 77313842853786, 59734860867696, 0, 0, 89543226313641, 90483840845736, 6958302328986, 59734860277911, 6946173385641, 0, 0, 0, 6946173385641, 59734860867696, 0, 0, 42130545351591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89543227357881, 90410827450296, 6953990650011, 77322734581911, 24534047689641, 77322735171696, 0, 0, 6945905998521, 0, 0, 0, 42130277964471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41164144221096, 77310066932106, 77309799544986, 59734592432001, 42126233672616, 0, 0, 0, 42125966285496, 0, 0, 0, 24541599074211, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_3

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_4 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 3 (512+a) || valid 3 (512+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 3 (512+a) || valid 3 (512+a) (row a))=true:=by
    let rs:List Nat:=[97385723216826, 92987840925831, 92914826485911, 92609881057671, 97385716075386, 92987840272551, 92914825832871, 24542668098426, 97385716136571, 91888312916151, 91815298476471, 24542399728251, 0, 0, 0, 0, 92841812042136, 92609880074616, 92609880135801, 0, 90264794516346, 77318958660231, 77314647964311, 0, 90264794577531, 59727041047431, 59722730351511, 0, 0, 0, 0, 0, 96286188718986, 92987840333736, 90191781120906, 91582298593671, 23718482182311, 0, 24550757665191, 0, 88589727897786, 58902356994951, 91364326910391, 77318957677176, 0, 0, 0, 0, 92841811454376, 6950483098506, 77310336285336, 0, 6958571682216, 0, 24550757665191, 0, 92390839888296, 59727041047431, 24550758320496, 0, 0, 0, 0, 0, 96286188780171, 91888312977336, 90191781182091, 92608812554631, 89689256298426, 76494274607751, 92463854266791, 59727040064376, 23718497845431, 0, 24546446969271, 0, 0, 0, 0, 0, 91742284097976, 6950214728331, 59718418672536, 0, 91291312531896, 77318958660231, 24546447690096, 0, 6954260986296, 0, 24546446969271, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_4

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_5 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 3 (640+a) || valid 3 (640+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 3 (640+a) || valid 3 (640+a) (row a))=true:=by
    let rs:List Nat:=[96213175323546, 89092253764506, 92914825955241, 91583368140951, 41237653786791, 42142675277991, 0, 0, 88516713458106, 91437341350071, 58829343599511, 77314645998201, 0, 0, 0, 0, 92841811515561, 91583368202136, 6946172402586, 0, 6958303312041, 42142675277991, 0, 0, 92390839949481, 42142675933296, 59722730351511, 0, 0, 0, 0, 0, 41164639343016, 42142406907816, 24550220924841, 42142406907816, 42142675277991, 0, 0, 0, 24541597566891, 77318155515816, 77313843836841, 42142675933296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89543227419066, 91437341411256, 92463854389161, 77318424541296, 6949679954091, 77318423885991, 0, 0, 6945637628346, 0, 59722195577271, 0, 0, 0, 0, 0, 58756329221016, 77310335302281, 59718418672536, 0, 77309800528041, 42142407497601, 0, 0, 59717883898296, 0, 24545910818706, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_5

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_6 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 3 (768+a) || valid 3 (768+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 3 (768+a) || valid 3 (768+a) (row a))=true:=by
    let rs:List Nat:=[96213175384731, 89092253825691, 91815298598841, 92609882101911, 90715770259386, 92536868706471, 76421261212311, 59722728385401, 41237669449911, 42138364582071, 0, 0, 0, 0, 0, 0, 91742284159161, 92609882163096, 6945904032411, 0, 91291312593081, 42138365302896, 77314647964311, 0, 6953992616121, 42138364582071, 0, 0, 0, 0, 0, 0, 90642755819706, 92536868767656, 91364327032761, 59726239606896, 6945636645291, 0, 77314380577191, 0, 6949680937146, 59726238886071, 0, 0, 0, 0, 0, 0, 76348246833816, 59718417689481, 77310336285336, 0, 77310068898216, 0, 24550221449106, 0, 59717615528121, 42138096867201, 0, 0, 0, 0, 0, 0, 41164655006136, 42138096211896, 24545910228921, 42138096211896, 24541598549946, 59725970515896, 59721658836921, 42138365302896, 42138364582071, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_6

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_checked3_7 :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 3 (896+a) || valid 3 (896+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked3_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 3 (896+a) || valid 3 (896+a) (row a))=true:=by
    let rs:List Nat:=[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    exact ⟨fun a=>rs[a]!,by decide⟩
  exact @checked3_7

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_groups :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∀ (m:Fin 4) (b:Fin 8), ∃ row:Nat→Nat,(List.range 128).all (fun a=> !(triFree (128*b.val+a)) || bad m (128*b.val+a) || valid m (128*b.val+a) (row a))=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have checked0_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 0 (0+a) || valid 0 (0+a) (row a))=true := @packed_checked0_0
  have checked0_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 0 (128+a) || valid 0 (128+a) (row a))=true := @packed_checked0_1
  have checked0_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 0 (256+a) || valid 0 (256+a) (row a))=true := @packed_checked0_2
  have checked0_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 0 (384+a) || valid 0 (384+a) (row a))=true := @packed_checked0_3
  have checked0_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 0 (512+a) || valid 0 (512+a) (row a))=true := @packed_checked0_4
  have checked0_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 0 (640+a) || valid 0 (640+a) (row a))=true := @packed_checked0_5
  have checked0_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 0 (768+a) || valid 0 (768+a) (row a))=true := @packed_checked0_6
  have checked0_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 0 (896+a) || valid 0 (896+a) (row a))=true := @packed_checked0_7
  have checked1_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 1 (0+a) || valid 1 (0+a) (row a))=true := @packed_checked1_0
  have checked1_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 1 (128+a) || valid 1 (128+a) (row a))=true := @packed_checked1_1
  have checked1_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 1 (256+a) || valid 1 (256+a) (row a))=true := @packed_checked1_2
  have checked1_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 1 (384+a) || valid 1 (384+a) (row a))=true := @packed_checked1_3
  have checked1_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 1 (512+a) || valid 1 (512+a) (row a))=true := @packed_checked1_4
  have checked1_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 1 (640+a) || valid 1 (640+a) (row a))=true := @packed_checked1_5
  have checked1_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 1 (768+a) || valid 1 (768+a) (row a))=true := @packed_checked1_6
  have checked1_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 1 (896+a) || valid 1 (896+a) (row a))=true := @packed_checked1_7
  have checked2_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 2 (0+a) || valid 2 (0+a) (row a))=true := @packed_checked2_0
  have checked2_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 2 (128+a) || valid 2 (128+a) (row a))=true := @packed_checked2_1
  have checked2_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 2 (256+a) || valid 2 (256+a) (row a))=true := @packed_checked2_2
  have checked2_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 2 (384+a) || valid 2 (384+a) (row a))=true := @packed_checked2_3
  have checked2_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 2 (512+a) || valid 2 (512+a) (row a))=true := @packed_checked2_4
  have checked2_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 2 (640+a) || valid 2 (640+a) (row a))=true := @packed_checked2_5
  have checked2_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 2 (768+a) || valid 2 (768+a) (row a))=true := @packed_checked2_6
  have checked2_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 2 (896+a) || valid 2 (896+a) (row a))=true := @packed_checked2_7
  have checked3_0 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (0+a)) || bad 3 (0+a) || valid 3 (0+a) (row a))=true := @packed_checked3_0
  have checked3_1 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (128+a)) || bad 3 (128+a) || valid 3 (128+a) (row a))=true := @packed_checked3_1
  have checked3_2 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (256+a)) || bad 3 (256+a) || valid 3 (256+a) (row a))=true := @packed_checked3_2
  have checked3_3 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (384+a)) || bad 3 (384+a) || valid 3 (384+a) (row a))=true := @packed_checked3_3
  have checked3_4 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (512+a)) || bad 3 (512+a) || valid 3 (512+a) (row a))=true := @packed_checked3_4
  have checked3_5 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (640+a)) || bad 3 (640+a) || valid 3 (640+a) (row a))=true := @packed_checked3_5
  have checked3_6 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (768+a)) || bad 3 (768+a) || valid 3 (768+a) (row a))=true := @packed_checked3_6
  have checked3_7 : ∃ row:Nat→Nat, (List.range 128).all (fun a=> !(triFree (896+a)) || bad 3 (896+a) || valid 3 (896+a) (row a))=true := @packed_checked3_7
  have groups (m:Fin 4) (b:Fin 8) : ∃ row:Nat→Nat,(List.range 128).all (fun a=> !(triFree (128*b.val+a)) || bad m (128*b.val+a) || valid m (128*b.val+a) (row a))=true:=by
    fin_cases m <;> fin_cases b
    · exact checked0_0
    · exact checked0_1
    · exact checked0_2
    · exact checked0_3
    · exact checked0_4
    · exact checked0_5
    · exact checked0_6
    · exact checked0_7
    · exact checked1_0
    · exact checked1_1
    · exact checked1_2
    · exact checked1_3
    · exact checked1_4
    · exact checked1_5
    · exact checked1_6
    · exact checked1_7
    · exact checked2_0
    · exact checked2_1
    · exact checked2_2
    · exact checked2_3
    · exact checked2_4
    · exact checked2_5
    · exact checked2_6
    · exact checked2_7
    · exact checked3_0
    · exact checked3_1
    · exact checked3_2
    · exact checked3_3
    · exact checked3_4
    · exact checked3_5
    · exact checked3_6
    · exact checked3_7
  exact @groups

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_cover :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∀ (m:Fin 4) (e:Fin 1024) (ht:triFree e.val=true), (∃ n,valid m e.val n=true) ∨ bad m e.val=true := by
  intro targetMask pairBit eadj triFree cycle bad adjB decode valid
  have groups : ∀ (m:Fin 4) (b:Fin 8), ∃ row:Nat→Nat,(List.range 128).all (fun a=> !(triFree (128*b.val+a)) || bad m (128*b.val+a) || valid m (128*b.val+a) (row a))=true := @packed_groups
  have cover (m:Fin 4) (e:Fin 1024) (ht:triFree e.val=true) :
      (∃ n,valid m e.val n=true) ∨ bad m e.val=true:=by
    let b:Fin 8:=⟨e.val/128,by omega⟩
    let a:=e.val%128
    have he:e.val=128*b.val+a:=by dsimp [a,b];omega
    have h:=groups m b
    obtain ⟨row,hr⟩:=h
    have hh:=List.all_eq_true.mp hr a (List.mem_range.mpr (by dsimp [a];omega))
    rw [←he,ht] at hh
    by_cases hb:bad m e.val=true
    · exact Or.inr hb
    · exact Or.inl ⟨row a,by simpa [Bool.eq_false_iff.mpr hb] using hh⟩
  exact @cover

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_hall_exchange :
  ∀ (C : SimpleGraph (Fin 23))
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7)
    (S : Finset (Fin 23)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 23)))
    (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
    (hUS : Disjoint U S) (hR : R⊆S)
    (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := by
  have hall_exchange (C : SimpleGraph (Fin 23))
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7)
      (S : Finset (Fin 23)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R) : U.card≤R.card := by
    classical
    let W := (S\R)∪U
    have hdis : Disjoint (S\R) U := hUS.symm.mono_left sdiff_subset
    have hWI : C.IsIndepSet (W : Set (Fin 23)) := by
      intro a ha b hb hne hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hI (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hne hab
      · exact (mem_sdiff.mp ha).2 (hN b hb a (mem_sdiff.mp ha).1 hab.symm)
      · exact (mem_sdiff.mp hb).2 (hN a ha b (mem_sdiff.mp hb).1 hab)
      · exact hU ha hb hne hab
    have hWc := hα W hWI
    rw [card_union_of_disjoint hdis,card_sdiff_of_subset hR,hS] at hWc
    have hr := card_le_card hR
    omega
  exact @hall_exchange

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_singleton_distinct :
  ∀ (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7)
    (S : Finset (Fin 23)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 23)))
    (u v p q : Fin 23) (hu : u∉S) (hv : v∉S) (huv : u≠v)
    (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}), p≠q := by
  have hall_exchange : ∀ (C : SimpleGraph (Fin 23))
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7)
      (S : Finset (Fin 23)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (U R : Finset (Fin 23)) (hU : C.IsIndepSet (U : Set (Fin 23)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R), U.card≤R.card := @packed_hall_exchange
  have singleton_distinct (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7)
      (S : Finset (Fin 23)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (u v p q : Fin 23) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}) : p≠q := by
    classical
    intro h
    subst q
    have hp' : p∈S.filter (C.Adj u) := by rw [hp]; simp
    have hq' : p∈S.filter (C.Adj v) := by rw [hq]; simp
    have hup := (mem_filter.mp hp').2
    have hvp := (mem_filter.mp hq').2
    have hnp : ¬C.Adj u v := (C.isIndepSet_neighborSet_of_triangleFree ht p) hup.symm hvp.symm huv
    let U : Finset (Fin 23) := {u,v}
    let R : Finset (Fin 23) := {p}
    have hUI : C.IsIndepSet (U : Set (Fin 23)) := by
      intro a ha b hb hne hab
      simp only [U,Finset.mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact hne rfl
      · exact hnp hab
      · exact hnp hab.symm
      · exact hne rfl
    have hUS : Disjoint U S := by simp [U,hu,hv]
    have hRS : R⊆S := by simpa [R] using (mem_filter.mp hp').1
    have hN : ∀ a∈U, ∀ s∈S, C.Adj a s → s∈R := by
      intro a ha s hs had
      simp only [U,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · change s∈({p}:Finset (Fin 23)); exact hp ▸ mem_filter.mpr ⟨hs,had⟩
      · change s∈({p}:Finset (Fin 23)); exact hq ▸ mem_filter.mpr ⟨hs,had⟩
    have hh:=hall_exchange C hα S hS hI U R hUI hUS hRS hN
    simp [U,R,huv] at hh
  exact @singleton_distinct

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag10_bound :
  let tag10 (p:Fin 10→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  ∀ (p:Fin 10→Bool), tag10 p<1024 := by
  intro tag10
  have tag10_bound (p:Fin 10→Bool):tag10 p<1024:=by decide +revert
  exact @tag10_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_tag10_bit :
  let tag10 (p:Fin 10→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  ∀ (p:Fin 10→Bool) (i:Fin 10), (tag10 p).testBit i.val=p i := by
  intro tag10
  have tag10_bit (p:Fin 10→Bool) (i:Fin 10):(tag10 p).testBit i.val=p i:=by decide +revert
  exact @tag10_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_bound :
  let tag10 (p:Fin 10→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23):Nat:=
    tag10 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
  ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23), edge C x<1024 := by
  intro tag10 edge
  have tag10_bound : ∀ (p:Fin 10→Bool), tag10 p<1024 := @packed_tag10_bound
  have edge_bound (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23):edge C x<1024:=by exact tag10_bound ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
  exact @edge_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_edge_bit :
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let tag10 (p:Fin 10→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23):Nat:=
    tag10 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
  ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (i j:Fin 5), eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := by
  intro pairBit eadj tag10 edge
  have tag10_bit : ∀ (p:Fin 10→Bool) (i:Fin 10), (tag10 p).testBit i.val=p i := @packed_tag10_bit
  have edge_bit (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (i j:Fin 5):
      eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := by
    classical
    fin_cases i <;> fin_cases j
    · simp [eadj]
    · change (edge C x).testBit 0=decide (C.Adj (x 0) (x 1))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 0
    · change (edge C x).testBit 1=decide (C.Adj (x 0) (x 2))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 1
    · change (edge C x).testBit 2=decide (C.Adj (x 0) (x 3))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 2
    · change (edge C x).testBit 3=decide (C.Adj (x 0) (x 4))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 3
    · change (edge C x).testBit 0=decide (C.Adj (x 1) (x 0))
      rw [C.adj_comm (x 1) (x 0)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 0
    · simp [eadj]
    · change (edge C x).testBit 4=decide (C.Adj (x 1) (x 2))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 4
    · change (edge C x).testBit 5=decide (C.Adj (x 1) (x 3))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 5
    · change (edge C x).testBit 6=decide (C.Adj (x 1) (x 4))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 6
    · change (edge C x).testBit 1=decide (C.Adj (x 2) (x 0))
      rw [C.adj_comm (x 2) (x 0)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 1
    · change (edge C x).testBit 4=decide (C.Adj (x 2) (x 1))
      rw [C.adj_comm (x 2) (x 1)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 4
    · simp [eadj]
    · change (edge C x).testBit 7=decide (C.Adj (x 2) (x 3))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 7
    · change (edge C x).testBit 8=decide (C.Adj (x 2) (x 4))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 8
    · change (edge C x).testBit 2=decide (C.Adj (x 3) (x 0))
      rw [C.adj_comm (x 3) (x 0)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 2
    · change (edge C x).testBit 5=decide (C.Adj (x 3) (x 1))
      rw [C.adj_comm (x 3) (x 1)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 5
    · change (edge C x).testBit 7=decide (C.Adj (x 3) (x 2))
      rw [C.adj_comm (x 3) (x 2)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 7
    · simp [eadj]
    · change (edge C x).testBit 9=decide (C.Adj (x 3) (x 4))
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 9
    · change (edge C x).testBit 3=decide (C.Adj (x 4) (x 0))
      rw [C.adj_comm (x 4) (x 0)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 3
    · change (edge C x).testBit 6=decide (C.Adj (x 4) (x 1))
      rw [C.adj_comm (x 4) (x 1)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 6
    · change (edge C x).testBit 8=decide (C.Adj (x 4) (x 2))
      rw [C.adj_comm (x 4) (x 2)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 8
    · change (edge C x).testBit 9=decide (C.Adj (x 4) (x 3))
      rw [C.adj_comm (x 4) (x 3)]
      exact tag10_bit ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))] 9
    · simp [eadj]
  exact @edge_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_graph_embed :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  ∀ (k:Fin 4) (C:SimpleGraph (Fin 23)) (g:Fin 12↪Fin 23)
    (e n:Nat) (hs:∀ i j,C.Adj (g i) (g j)→adjB e i.val j.val=true)
    (hf:valid k e n=true), targetGraph k ⊑ Cᶜ := by
  intro targetMask targetGraph pairBit eadj adjB decode valid
  have graph_embed (k:Fin 4) (C:SimpleGraph (Fin 23)) (g:Fin 12↪Fin 23)
      (e n:Nat) (hs:∀ i j,C.Adj (g i) (g j)→adjB e i.val j.val=true)
      (hf:valid k e n=true): targetGraph k ⊑ Cᶜ := by
    classical
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    obtain ⟨⟨hfn,hfr⟩,hcheck⟩:=hf
    let idx (i:Fin 12):Fin 12 := ⟨decode n i.val,hfr _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)⟩
    have idxInj:Function.Injective idx:=by
      intro i j h
      apply Fin.ext
      have hh:=congrArg Fin.val h
      change decode n i.val=decode n j.val at hh
      have hfn':((List.range 12).map (decode n)).Nodup:=hfn
      have hg:((List.range 12).map (decode n))[i.val]'(by simp) = ((List.range 12).map (decode n))[j.val]'(by simp):=by simpa only [List.getElem_map,List.getElem_range] using hh
      exact hfn'.getElem_inj_iff.mp hg
    let F := g ∘ idx
    refine ⟨⟨⟨F,?_⟩,g.injective.comp idxInj⟩⟩
    intro i j h
    apply (compl_adj C _ _).mpr
    refine ⟨fun he=>h.1 (idxInj (g.injective he)),?_⟩
    intro ha
    have hs' := hs _ _ ha
    have hc := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have hn' : i.val≠j.val := fun he=>h.1 (Fin.ext he)
    change adjB e (decode n i.val) (decode n j.val) = true at hs'
    have htb : (targetMask k).testBit (min i.val j.val*12+max i.val j.val) =false := by simpa using h.2
    rw [htb,hs'] at hc
    simp [hn'] at hc
  exact @graph_embed

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_cycle_degree :
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let tag10 (p:Fin 10→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23):Nat:=
    tag10 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
  ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (h:cycle (edge C x)=true) (i:Fin 5), (((univ:Finset (Fin 5)).filter (fun j=> C.Adj (x i) (x j))).card=2) := by
  intro pairBit eadj cycle tag10 edge
  have edge_bit : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (i j:Fin 5), eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := @packed_edge_bit
  have cycle_degree (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (h:cycle (edge C x)=true) (i:Fin 5):
      (((univ:Finset (Fin 5)).filter (fun j=> C.Adj (x i) (x j))).card=2) := by
    classical
    have hh:=List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
    simp only [decide_eq_true_eq] at hh
    have hc : (fun j:Fin 5=>eadj (edge C x) i.val j.val)=(fun j=>decide (C.Adj (x i) (x j))) := by
      funext j; exact edge_bit C x i j
    have hmap : (List.range 5).filter (eadj (edge C x) i.val) =
        ((List.finRange 5).filter (fun j=>decide (C.Adj (x i) (x j)))).map Fin.val := by
      have hm:(List.finRange 5).map Fin.val=List.range 5:=by decide
      rw [←hm,List.filter_map]
      change (List.finRange 5 |>.filter (fun j=>eadj (edge C x) i.val j.val) |>.map Fin.val)=_
      rw [hc]
    rw [hmap,List.length_map] at hh
    have hp:(List.finRange 5).toFinset=(univ:Finset (Fin 5)):=by ext j;simp
    have hcard:((List.finRange 5).filter (fun j=>decide (C.Adj (x i) (x j)))).toFinset.card=2:=by
      rw [List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      exact hh
    rw [List.toFinset_filter,hp] at hcard
    simpa using hcard
  exact @cycle_degree

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_five_single :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  ∀ (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤7)
    (S:Finset (Fin 23)) (hS:S.card=7) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (x:Fin 5↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=1), targetGraph k ⊑ Cᶜ ∨ (k.val<2 ∧ ∀ i:Fin 5,((univ:Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=2) := by
  intro targetMask targetGraph
  let pairBit (i j:Nat):Nat :=
    if min i j=0 then max i j-1 else if min i j=1 then max i j+2 else
    if min i j=2 then max i j+4 else 9
  let eadj (e i j:Nat):Bool:=decide (i≠j) && e.testBit (pairBit i j)
  let triFree (e:Nat):Bool :=
    !(eadj e 0 1 && eadj e 0 2 && eadj e 1 2) &&
    !(eadj e 0 1 && eadj e 0 3 && eadj e 1 3) &&
    !(eadj e 0 1 && eadj e 0 4 && eadj e 1 4) &&
    !(eadj e 0 2 && eadj e 0 3 && eadj e 2 3) &&
    !(eadj e 0 2 && eadj e 0 4 && eadj e 2 4) &&
    !(eadj e 0 3 && eadj e 0 4 && eadj e 3 4) &&
    !(eadj e 1 2 && eadj e 1 3 && eadj e 2 3) &&
    !(eadj e 1 2 && eadj e 1 4 && eadj e 2 4) &&
    !(eadj e 1 3 && eadj e 1 4 && eadj e 3 4) &&
    !(eadj e 2 3 && eadj e 2 4 && eadj e 3 4)
  let cycle (e:Nat):Bool:=(List.range 5).all fun i=>decide (((List.range 5).filter (eadj e i)).length=2)
  let bad (m:Fin 4) (e:Nat):Bool:=decide (m.val<2) && cycle e
  let adjB (e i j:Nat):Bool:=
    if i<7 then if j<7 then false else decide (i=j-7) else
      if j<7 then decide (j=i-7) else eadj e (i-7) (j-7)
  let decode (n i:Nat):Nat:=n/16^i%16
  let valid (m:Fin 4) (e n:Nat):Bool:=
    let f:=(List.range 12).map (decode n)
    decide f.Nodup && f.all (fun i=>decide (i<12)) &&
    (List.range 12).all fun i=>(List.range 12).all fun j=>
      !(decide (i≠j) && !(targetMask m).testBit (min i j*12+max i j)) || !adjB e (decode n i) (decode n j)
  let tag10 (p:Fin 10→Bool):Nat:=(if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0)
  let edge (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23):Nat:=
    tag10 ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
  have cover : ∀ (m:Fin 4) (e:Fin 1024) (ht:triFree e.val=true), (∃ n,valid m e.val n=true) ∨ bad m e.val=true := @packed_cover
  have singleton_distinct : ∀ (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7)
      (S : Finset (Fin 23)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 23)))
      (u v p q : Fin 23) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}), p≠q := @packed_singleton_distinct
  have edge_bound : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23), edge C x<1024 := @packed_edge_bound
  have edge_bit : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (i j:Fin 5), eadj (edge C x) i.val j.val=decide (C.Adj (x i) (x j)) := @packed_edge_bit
  have graph_embed : ∀ (k:Fin 4) (C:SimpleGraph (Fin 23)) (g:Fin 12↪Fin 23)
      (e n:Nat) (hs:∀ i j,C.Adj (g i) (g j)→adjB e i.val j.val=true)
      (hf:valid k e n=true), targetGraph k ⊑ Cᶜ := @packed_graph_embed
  have cycle_degree : ∀ (C:SimpleGraph (Fin 23)) (x:Fin 5↪Fin 23) (h:cycle (edge C x)=true) (i:Fin 5), (((univ:Finset (Fin 5)).filter (fun j=> C.Adj (x i) (x j))).card=2) := @packed_cycle_degree
  have five_single (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤7)
      (S:Finset (Fin 23)) (hS:S.card=7) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 5↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=1):
      targetGraph k ⊑ Cᶜ ∨ (k.val<2 ∧ ∀ i:Fin 5,((univ:Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=2) := by
    classical
    have hsingle (i:Fin 5):∃ p,S.filter (C.Adj (x i))={p}:=card_eq_one.mp (hd i)
    choose p hp using hsingle
    have hpinj:Function.Injective p:=by
      intro i j he
      by_contra hn
      exact (singleton_distinct C ht hα S hS hi (x i) (x j) (p i) (p j) (hx i) (hx j) (x.injective.ne hn) (hp i) (hp j)) he
    have hps (i:Fin 5):p i∈S:=by
      have hh:p i∈S.filter (C.Adj (x i)):=by rw [hp i];simp
      exact (mem_filter.mp hh).1
    let A:Finset (Fin 23):=univ.image p
    have hA:A.card=5:=by simp [A,card_image_of_injective _ hpinj]
    have hAS:A⊆S:=by intro u hu;obtain ⟨i,_,rfl⟩:=mem_image.mp hu;exact hps i
    let R:=S\A
    have hR:R.card=2:=by rw [card_sdiff_of_subset hAS,hS,hA]
    let r:Fin 2≃R:=Fintype.equivOfCardEq (by simp [hR])
    let y (i:Fin 7):Fin 23:=if h:i.val<5 then p ⟨i.val,h⟩ else (r ⟨i.val-5,by omega⟩).val
    have yp (i:Fin 7) (h:i.val<5):y i=p ⟨i.val,h⟩:=by simp [y,h]
    have yr (i:Fin 7) (h:¬i.val<5):y i∈R:=by simp [y,h,(r ⟨i.val-5,by omega⟩).property]
    have hy (i:Fin 7):y i∈S:=by
      by_cases h:i.val<5
      · rw [yp i h];exact hps _
      · exact (mem_sdiff.mp (yr i h)).1
    have hyinj:Function.Injective y:=by
      intro i j he
      by_cases h:i.val<5 <;> by_cases h':j.val<5
      · rw [yp i h,yp j h'] at he
        exact Fin.ext (congrArg (fun u:Fin 5=>u.val) (hpinj he))
      · have hpA:y i∈A:=by rw [yp i h]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
        exact ((mem_sdiff.mp (yr j h')).2 (he ▸ hpA)).elim
      · have hpA:y j∈A:=by rw [yp j h']; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
        exact ((mem_sdiff.mp (yr i h)).2 (he.symm ▸ hpA)).elim
      · simp only [y,dif_neg h,dif_neg h'] at he
        have heq:=congrArg Fin.val (r.injective (Subtype.ext he))
        change i.val-5=j.val-5 at heq
        exact Fin.ext (by omega)
    let g₀ (i:Fin 12):Fin 23:=if h:i.val<7 then y ⟨i.val,h⟩ else x ⟨i.val-7,by omega⟩
    have gs (i:Fin 12) (h:i.val<7):g₀ i∈S:=by simp only [g₀,dif_pos h];exact hy _
    have gx (i:Fin 12) (h:¬i.val<7):g₀ i=x ⟨i.val-7,by omega⟩:=by simp [g₀,h]
    have ginj:Function.Injective g₀:=by
      intro i j he
      by_cases h:i.val<7 <;> by_cases h':j.val<7
      · simp only [g₀,dif_pos h,dif_pos h'] at he
        exact Fin.ext (congrArg (fun u:Fin 7=>u.val) (hyinj he))
      · exact (hx _ ((gx j h') ▸ (he ▸ gs i h))).elim
      · exact (hx _ ((gx i h) ▸ (he.symm ▸ gs j h'))).elim
      · rw [gx i h,gx j h'] at he
        have heq:=congrArg Fin.val (x.injective he)
        change i.val-7=j.val-7 at heq
        exact Fin.ext (by omega)
    let g:Fin 12↪Fin 23:=⟨g₀,ginj⟩
    have lowHigh (i j:Fin 12) (hil:i.val<7) (hjl:¬j.val<7) (ha:C.Adj (g₀ i) (g₀ j)):i.val=j.val-7:=by
      rw [gx j hjl] at ha
      have hm:g₀ i∈S.filter (C.Adj (x ⟨j.val-7,by omega⟩)):=mem_filter.mpr ⟨gs i hil,ha.symm⟩
      rw [hp] at hm
      have hgi:g₀ i=p ⟨j.val-7,by omega⟩:=mem_singleton.mp hm
      simp only [g₀,dif_pos hil] at hgi
      have hj5:j.val-7<5:=by omega
      have hother:y ⟨j.val-7,by omega⟩=p ⟨j.val-7,hj5⟩:=yp _ hj5
      exact congrArg Fin.val (hyinj (hgi.trans hother.symm))
    let e:Fin 1024:=⟨edge C x,edge_bound C x⟩
    have sound (i j:Fin 12) (ha:C.Adj (g i) (g j)):adjB e.val i.val j.val=true:=by
      change C.Adj (g₀ i) (g₀ j) at ha
      by_cases hil:i.val<7 <;> by_cases hjl:j.val<7
      · exact (hi (gs i hil) (gs j hjl) ha.ne ha).elim
      · simp only [adjB,if_pos hil,if_neg hjl]
        exact decide_eq_true (lowHigh i j hil hjl ha)
      · simp only [adjB,if_neg hil,if_pos hjl]
        exact decide_eq_true (lowHigh j i hjl hil ha.symm)
      · rw [gx i hil,gx j hjl] at ha
        have he:=edge_bit C x ⟨i.val-7,by omega⟩ ⟨j.val-7,by omega⟩
        simp [adjB,hil,hjl,e,he,ha]
    have notT (i j r:Fin 5) (hij:i≠j) (hir:i≠r) (hjr:j≠r): Bool.not (eadj e.val i.val j.val && eadj e.val i.val r.val && eadj e.val j.val r.val)=true:=by
      change Bool.not (eadj (edge C x) i.val j.val && eadj (edge C x) i.val r.val && eadj (edge C x) j.val r.val)=true
      rw [edge_bit C x i j,edge_bit C x i r,edge_bit C x j r]
      by_contra h
      simp at h
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (x i)) h.1.1 h.1.2 (x.injective.ne hjr) h.2
    have htE:triFree e.val=true:=by
      unfold triFree
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨notT 0 1 2 (by decide) (by decide) (by decide),notT 0 1 3 (by decide) (by decide) (by decide)⟩,notT 0 1 4 (by decide) (by decide) (by decide)⟩,notT 0 2 3 (by decide) (by decide) (by decide)⟩,notT 0 2 4 (by decide) (by decide) (by decide)⟩,notT 0 3 4 (by decide) (by decide) (by decide)⟩,notT 1 2 3 (by decide) (by decide) (by decide)⟩,notT 1 2 4 (by decide) (by decide) (by decide)⟩,notT 1 3 4 (by decide) (by decide) (by decide)⟩,notT 2 3 4 (by decide) (by decide) (by decide)⟩
    rcases cover k e htE with ⟨n,hn⟩|hb
    · exact Or.inl (graph_embed k C g e.val n sound hn)
    · right
      simp only [bad,Bool.and_eq_true,decide_eq_true_eq] at hb
      exact ⟨hb.1,fun i=>cycle_degree C x hb.2 i⟩
  exact @five_single

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_drop_inj :
  let drop (j i:Fin 5):Fin 6:=⟨if i.val≤j.val then i.val else i.val+1,by split <;> omega⟩
  ∀ (j:Fin 5), Function.Injective (drop j) := by
  intro drop
  have drop_inj (j:Fin 5):Function.Injective (drop j):=by decide +revert
  exact @drop_inj

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_drop_zero :
  let drop (j i:Fin 5):Fin 6:=⟨if i.val≤j.val then i.val else i.val+1,by split <;> omega⟩
  ∀ (j:Fin 5), drop j 0=0 := by
  intro drop
  have drop_zero (j:Fin 5):drop j 0=0:=by decide +revert
  exact @drop_zero

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_six_impossible :
  let drop (j i:Fin 5):Fin 6:=⟨if i.val≤j.val then i.val else i.val+1,by split <;> omega⟩
  ∀ b:Fin 6→Bool,b 0=false →
    (∀ j:Fin 5,((univ:Finset (Fin 5)).filter fun i=>b (drop j i)=true).card=2)→False := by
  intro drop
  have six_impossible : ∀ b:Fin 6→Bool,b 0=false →
      (∀ j:Fin 5,((univ:Finset (Fin 5)).filter fun i=>b (drop j i)=true).card=2)→False:=by decide
  exact @six_impossible

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_at_most_five :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  ∀ (m:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤7)
    (S:Finset (Fin 23)) (hS:S.card=7) (hi:C.IsIndepSet (S:Set (Fin 23)))
    (hNo:¬targetGraph m ⊑ Cᶜ), (((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤5 := by
  intro targetMask targetGraph
  let drop (j i:Fin 5):Fin 6:=⟨if i.val≤j.val then i.val else i.val+1,by split <;> omega⟩
  have five_single : ∀ (k:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤7)
      (S:Finset (Fin 23)) (hS:S.card=7) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (x:Fin 5↪Fin 23) (hx:∀ i,x i∉S) (hd:∀ i,(S.filter (C.Adj (x i))).card=1), targetGraph k ⊑ Cᶜ ∨ (k.val<2 ∧ ∀ i:Fin 5,((univ:Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=2) := @packed_five_single
  have drop_inj : ∀ (j:Fin 5), Function.Injective (drop j) := @packed_drop_inj
  have drop_zero : ∀ (j:Fin 5), drop j 0=0 := @packed_drop_zero
  have six_impossible : ∀ b:Fin 6→Bool,b 0=false →
      (∀ j:Fin 5,((univ:Finset (Fin 5)).filter fun i=>b (drop j i)=true).card=2)→False := @packed_six_impossible
  have at_most_five (m:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
      (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤7)
      (S:Finset (Fin 23)) (hS:S.card=7) (hi:C.IsIndepSet (S:Set (Fin 23)))
      (hNo:¬targetGraph m ⊑ Cᶜ) :
      (((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤5 := by
    classical
    by_contra! hn
    obtain ⟨U,hU,hUc⟩:=exists_subset_card_eq (show 6≤(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card by omega)
    let e:Fin 6≃U:=Fintype.equivOfCardEq (by simp [hUc])
    let x:Fin 6↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hx (i:Fin 6):x i∉S:=(mem_sdiff.mp (mem_filter.mp (hU (e i).property)).1).2
    have hd (i:Fin 6):(S.filter (C.Adj (x i))).card=1:=(mem_filter.mp (hU (e i).property)).2
    let b (i:Fin 6):Bool:=decide (C.Adj (x 0) (x i))
    apply six_impossible b
    · simp [b]
    · intro j
      let y:Fin 5↪Fin 23:=(⟨drop j,drop_inj j⟩:Fin 5↪Fin 6).trans x
      have hh:=(five_single m C ht hα S hS hi y (fun i=>hx (drop j i)) (fun i=>hd (drop j i))).resolve_left hNo
      have hg:=hh.2 0
      simpa [b,y,drop_zero] using hg
  exact @at_most_five
def H1 : Prop :=
  ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7) →
    (∀ S : Finset (Fin 23), S.card=7 → C.IsIndepSet (S : Set (Fin 23)) →
      (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤5) →
    (∀ S : Finset (Fin 23), S.card=7 → C.IsIndepSet (S : Set (Fin 23)) →
      ∀ x : Fin 5 ↪ Fin 23, (∀ i,x i∉S) → (∀ i,(S.filter (C.Adj (x i))).card=1) →
      ∀ i : Fin 5, ((univ : Finset (Fin 5)).filter (fun j=>C.Adj (x i) (x j))).card=2) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Last two masks: every independent seven-set has at most four singleton attachments. -/
def H2 : Prop :=
  ∀ m : Fin 4, 2 ≤ m.val → ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤7) →
    (∀ S : Finset (Fin 23), S.card=7 → C.IsIndepSet (S : Set (Fin 23)) →
      (((univ : Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card≤4) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  classical
  intro h1 h2 m C ht hα
  change targetGraph m ⊑ Cᶜ
  by_contra hNo
  by_cases hm:m.val<2
  · apply hNo
    apply h1 m hm C ht hα
    · intro S hS hi
      exact packed_at_most_five m C ht hα S hS hi hNo
    · intro S hS hi x hx hd
      exact ((packed_five_single m C ht hα S hS hi x hx hd).resolve_left hNo).2
  · apply hNo
    apply h2 m (by omega) C ht hα
    intro S hS hi
    by_contra! hn
    obtain ⟨U,hU,hUc⟩:=exists_subset_card_eq (show 5≤(((univ:Finset (Fin 23))\S).filter (fun u=>(S.filter (C.Adj u)).card=1)).card by omega)
    let e:Fin 5≃U:=Fintype.equivOfCardEq (by simp [hUc])
    let x:Fin 5↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hx (i:Fin 5):x i∉S:=(mem_sdiff.mp (mem_filter.mp (hU (e i).property)).1).2
    have hd (i:Fin 5):(S.filter (C.Adj (x i))).card=1:=(mem_filter.mp (hU (e i).property)).2
    exact hm ((packed_five_single m C ht hα S hS hi x hx hd).resolve_left hNo).1
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
