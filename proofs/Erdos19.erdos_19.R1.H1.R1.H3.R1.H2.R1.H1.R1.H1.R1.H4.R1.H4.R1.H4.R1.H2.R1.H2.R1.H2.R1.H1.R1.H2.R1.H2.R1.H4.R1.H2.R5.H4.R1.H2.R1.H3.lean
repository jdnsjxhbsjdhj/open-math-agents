import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1

private def range1 : List (List Nat) := [[10, 20, 160, 576, 6912], [10, 36, 144, 576, 4290], [10, 36, 144, 2560, 4768], [10, 48, 192, 768, 5408], [10, 160, 576, 1280, 4432]]
private def range2 : List (List Nat) := [[10, 36, 80, 640, 4264], [10, 36, 144, 768, 4628], [10, 36, 144, 2560, 4674]]

private def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
private def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1.H3
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 576, 6912], [10, 36, 80, 640, 4264], [10, 36, 144, 576, 4290], [10, 36, 144, 768, 4628], [10, 36, 144, 2560, 4674], [10, 36, 144, 2560, 4768], [10, 48, 192, 768, 5408], [10, 160, 576, 1280, 4432]] : List (List Nat)).all
      (fun key => (range1 ++ range2).contains key) = true := by
    decide +kernel
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp h xs hxs)
  simp only [List.mem_append,or_assoc] at hc
  rcases hc with h1m | h2m
  · unfold H1 at h1
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h1
    exact h1 xs h1m
  · unfold H2 at h2
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h2
    exact h2 xs h2m

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1

namespace RangeProof1

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart35

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 6912] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 6912] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 6912] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart35

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart181

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(62956084830208, [(30,0x2024230008a00012221000850100212141083000415008005040009220810450000912201044404010c00084280021088104414001104810040c0080c080042a05040a104002304000850040212800054100014808105112001280040452000112), (8,0x803400040a800402880100a1084028200809400042482000910)]),
(4437274363267, [(30,0x822804908880402140100540000948000450810014110004a01001212800450003112200043002010a0080422800105200841200110310003204200c400043040010c088002a00020a20800230008054002414408004a0400122220044801010c), (11,0x8d000803200800c400803080080a80a012880010a1010028200089400012480408908)]),
(13275134696452, [(30,0x100a22200085004021204008300801480202510080142001050400414082004a0080122004045008010c0220428208108880041202010320003200020c080102a02000a208022844000850020212008052020013008004a20001225000450002112), (10,0x1003100020c20000b021000a208082840820940200248080091020024201008a0)]),
(44376510540678, [(30,0x20024800808a0800222000c850200a0a0008520200144001050400094081004a0002122008048410411404004481001110010422001104900040c1000c406003081000c104003020010a800842300800848100150280052200014484004c0008122), (9,0x2d000803200200c400023041010c080102c00020a200082840080940)]),
(23654955625224, [(30,0x4121200088304001481000510480142004050440014080104a0100122004048400111409004480101110200414040104a0003200080c200103040100c082002a00080a2200028402008c210021208005200041441000488020114200044820010c), (13,0x20d000083200800c400403040002b001002880100a10100282004092020024418408a04002220010850)]),
(3183731804681, [(30,0x2a880400a1000228208009403002440800908100214040083002020a00405100141410040502040121008044800090a000442208010504003200800c410103080800c104002a040008c0002214004054000414400204c0010122002044940010c), (6,0x803200004c200803040002c080802c0000ca80)]),
(17732863925643, [(30,0x800222004085020020c0800540020148040050800094080404a020012200404844001140004448020108a000414200104802040c1000c402003040040a820002880040a108002140010848100150020052040014400204a0010122060045004010c), (9,0x20d000803200004c400803080080b000042a02000a108012820020940)]),
(79255766604302, [(30,0xa4402009080302280108848000a0c008082800a14800825080801280040450012111102043000090a100041440010480403200180c400403040010c080102a00080a210002840200848020150400052001014440004a0002122001044810010c), (9,0x200d008003200040c404003040008c080102c01004a800202882000a08)]),
(80972381989265, [(30,0x124420008a080821200208280801500010510001142020050400094080404a00011220008450002111100043000410a000440c2000c804003101000c200023040110c090002a00800a2004028402008c0200212020852002014400084c0800122), (9,0x88c401203040400c081002c00100a800402882000a100022821000920)]),
(67406036221080, [(30,0x8222200085008021200048301001500400520800144040050800094120025020049220080450010112004044402010c00104281000c800403101000c200023040008c080402a00008a20080284002085000814810004a0840114010044800810c), (12,0x103100200c20000b040200b000042a00010a20000a840040a080202500080920000a4400088a0)]),
(83597555449248, [(28,0x43100002a08010250010092002024400408a0000a22002085000420a00085400081280800488040121011044400810c0010428080104840040c2000c800043080400c0802028800408500102120100520400130000844800410c)]),
(55271935351971, [(30,0x4250001092000822200028500802120024828200150008050801014080204a0002112000844404810c0010422040105082041280010304003080800c088002880040a11080214001084a000150400052010014400084c00a0114a00044900010c), (8,0x2003401804c802003100200c200083020080a200012840008a08)]),
(90336064120357, [(30,0x42a00020920020242000884820020a200054001014101005020011221020484010112000243000110a002042200410508003100200c104002a08000a2008028400108c00022140010848100150004052001014410004a0200122400045010010c), (3,0x40c200013020100b00)]),
(22897019399206, [(20,0x2003401000c80100304000290800420a040052000414104004880101210200450020112200042810010300403202000c10100230008085100015010004a2000114)]),
(5091837674024, [(20,0x803400200c20010302010091004024220008a000221220008302001440080484020114004042840010500203082000a2008023000204c0020128200045020010c)]),
(55619829343404, [(24,0x43400040c100023020100a80400242002054008014080204a080012200084440081088080414040104808040c0200c800103082000c100042880080a1000215000084c08801280008450800112)]),
(17773566988339, [(18,0x1003200200c204002c02000910020212004082801015000025100009420100484001104900040c0100c10800288100051008013000104a3000112)]),
(4550745588277, [(11,0x800c10020302000485000220c0100540040142020048400210308003208000c20800130)]),
(48527942129719, [(14,0x803040008a80010244004090802020a00025400081480400510000942002044820011120004220400c20008214)]),
(89688719433913, [(11,0x400d002003080800c100402c00020a808002120100444010108880030810008c0008122)]),
(103361663273672, [(6,0x4030800109080009111000308100048a000114)]),
(67487644109387, [(6,0x200242008052020014400104a00081220100128)]),
(55150789693909, [(5,0x20c1002020a0010520800122200040c)]),
(20727969587200, [(3,0x405200020c20010114)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inr [.inr [(39,0x37c37c000)], .inr [(40,0x37c000000000)], .inr [(37,0x37c37c000000)], .inr [(39,0x37c37c000000)], .inr [(38,0x37c)], .inr [(39,0x37c37c)], .inl 879, .inl 879, .inr [(34,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x37c00037c000)], .inr [(40,0x37c37c00037c), (1,0x0)], .inr [(39,0x37c37c00037c)], .inl 879, .inr [(39,0x37c37c)], .inl 879, .inl 879, .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x37c00037c000)], .inr [(37,0x37c00037c)], .inr [(39,0x37c37c00037c)], .inl 879, .inr [(39,0x37c)], .inl 879, .inl 879, .inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x37c00000037c), (1,0x0)], .inr [(39,0x37c00000037c)], .inr [(39,0x37c00000037c)], .inl 879, .inr [(39,0x37c)], .inr [(37,0x37c00000000000000000000037c)], .inl 879, .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x37c00000037c)], .inr [(37,0x37c00000037c)], .inl 879, .inr [(35,0x0)], .inr [(35,0x37c)], .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x37c37c00000037c)], .inr [(37,0x37c37c00000037c)], .inl 879, .inr [(37,0x37c)], .inr [(37,0x37c37c)], .inl 879, .inl 879, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4420, 4424, 4432, 4620, 4626, 4628],[.inr [.inl 879, .inr [(39,0x37c)], .inr [(40,0x37c37c)], .inl 879, .inl 879, .inr [(35,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(37,0x37c)], .inr [(37,0x37c37c)], .inl 879, .inl 879, .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(38,0x37c)], .inr [(38,0x37c37c)], .inl 879, .inl 879, .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(19,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inr [.inl 879, .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inl 879, .inr [(35,0x0)], .inl 879, .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(19,0x0)], .inl 879, .inr [(17,0x0)], .inr [(17,0x0)], .inl 879, .inl 879, .inr [(9,0x0)], .inr [(11,0x0)], .inl 879, .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inr [(5,0x0)], .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4740, 4744, 4768],[.inl 879,
  .inl 879,
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 5132],[.inr [.inr [(27,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5188],[.inr [.inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5252, 5256, 5280, 5378],[.inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6408],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 4290] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 4290] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 4290] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 4290] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 576, 4290] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 576, 4290] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 576, 4290] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 576, 4290] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 576, 4290] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 576, 4290] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 576, 4290] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 4290] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 4290] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10

end E19InsideThirteenFourCheckedPart181

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart325

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(23251647038979, [(12,0x8250010085040021201005400009480400504200130040048420011400024420011030004340)]),
(27028693898244, [(11,0x400c4000825000108500402120010504001121000444420011080404140201030200340)]),
(9121271393414, [(13,0x8094020024810008c000121400208480021480010504020121001045010011200084424001030010304)]),
(102378112625546, [(9,0x2000c4010025000808c0001212010052000813008004444001030008304)]),
(29826686360971, [(12,0x13100020920010214080054002014800404840011120020442800105002040c4000d00200304)]),
(101780722588174, [(9,0x10940080248000884800814800404c000211110004140040d00040304)]),
(99183860267792, [(6,0x10230100085000113000104420801050010304)]),
(102412858730897, [(10,0x10230002084808015002005048001210008450002111000440c0400d00002304)]),
(88228367718815, [(6,0x800230002085000211200084440009050200304)]),
(59099777216801, [(7,0x200940010230000254002014100084480401050200340)]),
(45371532575907, [(3,0x20008c00021108080340)])]

private def part0 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4928, 5132],[.inl 463,
  .inr [.inr [(26,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc0001dc0000001dc1dc1dc)], .inl 463, .inr [(26,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc0001dc1dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(20,0x1dc1dc1dc1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc000)], .inr [(21,0x1dc1dc1dc1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc1dc1dc)], .inr [(18,0x1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inr [(19,0x1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc1dc0001dc)], .inl 463, .inr [(20,0x1dc0001dc1dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc1dc1dc1dc0000001dc1dc1dc0000001dc1dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc0000001dc1dc)], .inr [(13,0x1dc1dc1dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc0001dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inr [(24,0x1dc1dc0001dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc0001dc0000001dc1dc1dc)], .inl 463, .inr [(24,0x1dc1dc0001dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc0001dc1dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(20,0x1dc1dc1dc1dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc0001dc000)], .inr [(20,0x1dc1dc1dc1dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc1dc1dc1dc)], .inr [(18,0x1dc1dc1dc1dc0001dc1dc0001dc0001dc1dc0001dc0001dc0001dc)], .inr [(19,0x1dc1dc1dc1dc1dc1dc1dc0001dc0001dc1dc0001dc0001dc1dc0001dc)], .inl 463, .inr [(18,0x1dc0001dc1dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc1dc)], .inl 463, .inr [(17,0x1dc1dc1dc1dc0001dc1dc1dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc1dc1dc1dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc1dc1dc1dc1dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc0001dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inr [(7,0x1dc1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inr [(16,0x1dc1dc1dc1dc0000001dc1dc0001dc0000001dc1dc1dc1dc)], .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inl 463, .inr [(15,0x1dc1dc1dc0001dc1dc1dc1dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc0001dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463]])
private def part1 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5186],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [(17,0x1dc1dc1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(15,0x1dc1dc1dc0000001dc1dc1dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc0001dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inr [(17,0x1dc1dc1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inl 463, .inr [(14,0x1dc1dc1dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inl 463, .inr [(12,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc1dc1dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463])
private def part4 : List Nat × StartCommands :=
  ([5440, 6184, 6192, 6216, 6224, 6280],[.inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 7176],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part6 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4768] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4768] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4768] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6

end E19InsideThirteenFourCheckedPart325

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart411

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6184, 6216, 6224, 6280, 6288, 6304],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part1 : List Nat × StartCommands :=
  ([6408, 6416, 6464, 6664, 6672, 6688],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5408] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5408] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5408] tables part2 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5408] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5408] tables [part0, part1, part2] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2

end E19InsideThirteenFourCheckedPart411

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart443

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27807945069065, [(3,0x8004c00080c80004290)]),
(83357851550611, [(3,0x8004300010c80100290)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4644, 4648],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([4656, 4738, 4740, 4744, 4752, 4866],[.inl 17,
  .inl 75,
  .inl 75,
  .inl 75,
  .inr [.inl 75, .inl 75, .inl 75, .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c00003403403401e01e01e00001e01e01e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(19,0x1e01e01e04201e01e03403418c03401e18c01e01e01e01e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inl 93, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 93, .inl 383, .inl 93, .inl 383, .inl 93, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93],
  .inl 75])
private def part2 : List Nat × StartCommands :=
  ([4868, 4872, 4896, 5132, 5138, 5140],[.inl 75,
  .inl 75,
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 39, .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inl 39, .inr [(12,0x3403403418c18c18c03403403418c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 17,
  .inl 17,
  .inl 17])
private def part3 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5168, 5186, 5188],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 39,
  .inl 17,
  .inl 17])
private def part4 : List Nat × StartCommands :=
  ([5192, 5250, 5252, 5256, 5264, 5312],[.inl 17,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39])
private def part5 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6280, 6288, 6336],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 39,
  .inl 39,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6408, 6432, 6664, 6672, 6688, 6784],[.inl 39,
  .inl 39,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inl 383,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4432] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4432] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4432] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7

end E19InsideThirteenFourCheckedPart443

set_option maxHeartbeats 4000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 6912], [10, 36, 144, 576, 4290], [10, 36, 144, 2560, 4768], [10, 48, 192, 768, 5408], [10, 160, 576, 1280, 4432]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart35.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart181.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart325.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart411.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart443.tail

end RangeProof1

namespace RangeProof2

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart98

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(108066496938499, [(30,0x2002880010a1010028200089400012480008908200224100084804120c01205400409480104508100141100049010012100104820009108020430800105200041200110300043404000c800803100800c210003020080520400122001045001010c), (5,0x1000c802003100200c204002c02000a40)]),
(19631403214341, [(30,0xb020100a20010250008092001024400409080402240040848804148200051080014210005040081300080482002111009844210010c008042202410304003200020c410003080008c0a00024802088c004014800805102001420020450008112), (2,0x203400010c10)]),
(52963853501192, [(30,0x1212000883040015010005204001441200508400141100050220013000044901001210008482200112020044200210c000242201210300103408000c800203080010c1100024840008c010014800105108001300080488020114300044820010c), (11,0x20d000023200800c400083082008a401002840404a08000a4801009104002300010890)]),
(18332349630985, [(30,0x802c01000a40010282080092030024400108c008422404008300101480050504010140802049004012104004820201120010444080110800442200410504003400040c2001024804008c0020148001051010014280004c0010122002044940010c), (4,0x8003200004c208003040002c08)]),
(61973207784330, [(30,0x8023020050b000042880800a10002282001092002024400808c00102240004848040150020051000614100204c010012400104840081208400430100105000841240010300503200100c200083040100c080202480040508200130080045008010c), (3,0x200c808003102000c10)]),
(97592682978699, [(30,0x1248002091000124200108c0800224000284820020c00025401001420002502018124010048200111200044440081108080422200104a02040c4000d004003100800c10010302800092002223020005200101420040488100114001044820410c), (7,0x20d000013100200c200803022010a400042880002a08)]),
(30944602933649, [(23,0x8c400203041400b000102900100a208002840008a081002300040848080150001051008114200025021001302000484002111100043000110300023040010c0a0802300200520802130)]),
(47614013422744, [(30,0x413200040c400803080200b000012900010a202002820002910020242000289028021200028301001482000510100142000450220013008004904101110004430020105008041200110304003200100c404003082000c10040114010044800810c)]),
(53547506477209, [(29,0x400d000083200010c400202c00040a40010288040090801023000208908001482000508020141200050204013001004900801208010448004111001044200210c020042200810302003404000c40040304040092001023000084c0100112)]),
(54772108137882, [(30,0x403102000c208013042000c080082880080a100012820100940040230002089004021200085400401420100502010130090048404012080104480021108040430040108840041401010311003102000c20008304400092010023008004c000210c), (2,0x83400800c80)]),
(62127438202907, [(30,0x83200008c100022c01000a401002841000a0804025004008c008022400045404001480008510000942000450400114080104c001012110004480041110800430100108804041440010480023080800c0802023000205200101300440450800112)]),
(38078589862434, [(17,0x200c200803020002a40084284000894000224202008c00041440010502002121000444880010c0040414080103000230408008c0004112)]),
(109577949530281, [(23,0x2010d000803080200c100803020810b008002900800a200042840080940100230001051080014100084c000412100044480401110020414008104801031008008c0800114002044804010c)]),
(83932287306924, [(17,0x10d000103040008c080012880080a104002500800908020230020083008014800025100821408008490020105010041200084c010010c)]),
(54701384157613, [(16,0x803200200c20040288010090804020c00025408001300040484004112010044200210488003400400c2002030200404c2000112)]),
(102512321710642, [(11,0x1000d00000b082000c1040029008009084001440004484008112001030201004c0004114)]),
(88873116916916, [(12,0x2003400200c100082900200a1000420c200049000090482003400400c2001030200404c0020114)]),
(53200866547767, [(6,0x80304040094008020c00204902000c10040112)]),
(94128001825592, [(8,0x403400040940000940840049010010504003101000c08040230)]),
(108042188373305, [(6,0x2302000494000814408004900040d00004230)]),
(13831138588223, [(3,0x8a204002500200890)]),
(81390758103752, [(6,0x4020c080052020014421004480401049000302)]),
(21227151342419, [(6,0x103400040c2080022400105100011050002230)]),
(62794793923159, [(3,0x2005200401048002230)])]

private def part0 : List Nat × StartCommands :=
  ([4290, 4292, 4364, 4370, 4372, 4386],[.inl 863,
  .inl 863,
  .inr [.inr [(37,0x37c37c00001c01c)], .inr [(37,0x36c36c00001c01c)], .inr [(36,0x37c37c01c01c01c000)], .inr [(37,0x37c00001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(34,0x37c37c)], .inl 879, .inl 879, .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x36c00001c01c01c)], .inr [(35,0x37c37c00001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(35,0x37c37c)], .inl 879, .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 863, .inr [(37,0x36c00001c01c01c)], .inr [(35,0x37c37c00001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(35,0x37c37c)], .inl 879, .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4420, 4424, 4620, 4626],[.inr [.inl 863, .inl 863, .inr [(33,0x36c36c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inl 863,
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4656, 4674, 4676, 4680],[.inl 15,
  .inl 15,
  .inr [.inl 863, .inl 863, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inl 863])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863])
private def part4 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5168, 5186],[.inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 863, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inl 863, .inl 863, .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part5 : List Nat × StartCommands :=
  ([5188, 5192, 5250, 5252, 5264, 5312],[.inl 863,
  .inl 863,
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part6 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inr [.inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863])
private def part7 : List Nat × StartCommands :=
  ([6192, 6216, 6288, 6336, 6408, 6416],[.inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inl 863,
  .inl 863,
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863])
private def part9 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inr [.inr [], .inr [], .inl 863, .inl 863, .inr []],
  .inr [],
  .inr [],
  .inl 863,
  .inl 863,
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4264] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4264] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4264] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4264] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4264] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4264] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4264] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4264] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4264] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 640, 4264] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 640, 4264] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4264] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4264] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10

end E19InsideThirteenFourCheckedPart98

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart239

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(101370138302464, [(30,0x8250001092080024400809088102280004888008214042084810020c001054005014801005100401420900504040128012048804012100204822001140010444044110810043004010a000441204010300022c00010a800102821000920804222), (5,0x200c100102a00020a400402882100a08)]),
(90541271484929, [(30,0x803020010a200822820008940800248009091080024200508c0000a22020084800220c0008540080148040050400813020004a08001222200484802120802045000210c010042820410882404120050b000402a00200a220002488000908040222), (3,0x4c800013100800c20)]),
(102066411149827, [(30,0x23401000c802003100200c100242a00010a40204288000c92000224200108c00042280400888040214100084800120c012054080014400045080081280400484404120801044200210a0010422802104800440c0840b000182a00020a20100242)]),
(100902070572036, [(30,0x208250100092000423001008a010022200108500402120400830000a0a0200520004144008050800414101004a002012200044841001140100448001111080044200810c0220428008108810041202010328002c00040a8020024800208a0080222), (6,0x1003100020c200023040004a800012900020a08)]),
(73350690054277, [(30,0x1002900100a201002500100908400230200088801021400408289001440004508400141200050200213001404820101140004448002111000844210010c0044428040104808040c0008b000042a00020a20008282400092200024200208a0008222), (2,0x8203400002c08)]),
(86155719354374, [(30,0xc03201010c080082a01000a400082880100a08020250080092004024400808a0800222000485002020c0800828100150000251000414100804840041140400448800111040044280010c1000428004108800441240010300022c00200a80002228)]),
(98416282938120, [(30,0x83400800c400083042008a401002880400a0801024809009102102281000888004214010084800220c1200508010141100050200412804004881901210040444080110800843000410a001042200210302002a00200a200402820020908002228)]),
(44411365886473, [(30,0x32a01000a400022880008a0820024806009100802420200888010212040083002020a0040540080144020050800414100405022001300200488400121040048202011200804440801108800430101108800240c1000b002002880010a08200242), (5,0xa00d000803200004c200803040002c08)]),
(94148116473227, [(30,0x83400004c402803080200c080042a02000a40000a82200092080022800408502001500080520100142200050400094080c04a020012200404844001140004448048110808042200810320002c00040a20200282040092200024208008a0040222)]),
(110585241482253, [(28,0x13100002c100023020100a08200248001091002023000208a020020c00108280401440008508200940a0024a040412120004820801140002444400108880041200210302002c00800a20090282400092010024200408a0080222)]),
(44071391894030, [(30,0x103100800c100023020004a800202882000a08800250200091008024200808a08002140008848000a0c008082800a148008050880013002004a00041208200450002111002043000090a100041208010300102a00200a218002822000920008242), (2,0x2803402800c80)]),
(50735812229521, [(26,0x1003400008c400203040002a80002282000491010024200408c0800228002084800820a02005400041440004508080141000250210013000404a0001122000845040010c00104280800a200042820008920080222)]),
(19848219609620, [(25,0x4d000103100040c102003020200a802002900400a200202440080908000a22000283004020a000452002013000204a0000922001048400412080804480201110400422004092004024202108a0080222)]),
(22231557809304, [(24,0x13200200c200012900040a08000a4400408a0000a1402008489001482400510100142000450220013004004a0100122004044801011100404420100a804002884000a0810024290008a0020222)]),
(108549209496988, [(18,0x43400020c808002480200850800212080082810014800104c04001281000488800120810044800090880044120040b0000228810008a0200222)]),
(14982005370272, [(14,0x13080010c10010250010090801022800108500101500200510100122200048200411080104120008a08010228)]),
(106756567093537, [(24,0xa003200200a400012820800940000a440040908010230008085000420a000254004014400105022001210100450002112020042808010308002a00400a20100282100092100024200408a0800222)]),
(97588402783395, [(9,0x804c800803080002a40004242000482800094800805080800922000228)]),
(725883328037, [(14,0x103080400c100042a000209400082440020908002230000483000214080084c040012200404480801108400282)]),
(63242273245738, [(3,0x8008a01001302000422)]),
(93003258246316, [(5,0x1000940000a2800085024001280004288)]),
(91971508634542, [(8,0x800302008090808023000088a010014801004482001088002282)]),
(72587809770034, [(3,0x8009080801280020448)]),
(73333289091891, [(7,0x200c2004025000028a001013000084820201120004412)]),
(75548912769848, [(6,0x20025000088c01001282000448000908a000282)]),
(12666399757241, [(3,0x4c800101108080248)]),
(33062812624445, [(3,0x4008480041500040228)]),
(20498741893719, [(3,0x800a8040021420004c0)])]

private def part0 : List Nat × StartCommands :=
  ([4642, 4648, 4674, 4680, 4738, 4744],[.inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4768, 4800, 5132, 5138, 5154, 5160],[.inr [.inr [(28,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5168, 5186, 5188, 5192, 5200, 5250],[.inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5380],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5384, 5392, 5408, 5440, 6184, 6192],[.inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6336, 6408],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6688, 6720],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7200, 7232, 7296],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4628] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4628] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4628] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4628] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4628] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4628] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4628] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4628] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4628] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4628] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4628] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8

end E19InsideThirteenFourCheckedPart239

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart320

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(23476745510912, [(16,0x202500010920810228040084800415000405202001410100484004114201044400210a1800422001105010040c0010a80010284)]),
(12186360650756, [(23,0x400c40008308082094040024800108c00402280100848080150020052000414112004c00801280004484180114020044808010c0020428008108804041402010322003201000c102102a0)]),
(29812509453194, [(16,0x200310040094008023002408a0001212010052000214100204c00009280800450020108840041402010300403204000a82002284)]),
(108991523448203, [(14,0x8030800209400402280040850200150008052001012800404844001140004448020108802040c0800c10002284)]),
(22630917741070, [(14,0x10310001094000123000048a0040212000852001013002004a001011100204300100c800403040040a80002284)]),
(66679547771664, [(18,0xb08000492001023020008a0400214100084800094800044c080012804004841001110008428800108820041480010320003200080c100802a0)]),
(14366020349073, [(18,0x2310010094040024800108c08002282000848002150002050410013000404a0002111140043010010a200040c1000c800023044000a80040284)]),
(32542217708574, [(11,0x40920002230008085000414800204c0000928040044800090c080041440010300022a0)]),
(80530637609375, [(17,0x40c20000a5020008c0000a28002085010014100084c00041280080484002112000844410010c02004144000c802003042000a80040284)]),
(54174067884963, [(12,0x80308001092010021400208482001500002484002112000844404010c00104220008c80002284)]),
(89615612647465, [(6,0x1002140010540800141000443000810501002a0)]),
(72034448345131, [(12,0x82482000850200150000450440013020004a0800112020043000090a00404140020c80800284)])]

private def part0 : List Nat × StartCommands :=
  ([4740, 4744, 4768, 4868, 4872, 4880],[.inr [.inl 463, .inl 463, .inr [(34,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0001dc0000001dc1dc0000000000000000000001dc000)], .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc1dc000000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc000000000)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc0001dc000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc0001dc1dc000000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc0001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc1dc0001dc0001dc0000000000000000000001dc000)], .inl 463, .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc0001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc0001dc1dc000000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0000001dc000000000000)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0001dc0000001dc0001dc0001dc0000001dc000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0001dc0000001dc0001dc0001dc0001dc0001dc000000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc1dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0001dc0001dc1dc0001dc0001dc0001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0001dc0001dc1dc0001dc0001dc1dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc1dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc0000001dc1dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0001dc1dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc1dc000000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc0001dc000000000000)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc1dc0001dc0001dc000000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0001dc0001dc)], .inl 463, .inr [(21,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5140, 5154, 5160],[.inr [.inr [(25,0x1dc1dc0000001dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc1dc000000000)], .inr [(25,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc000000000000)], .inr [(22,0x1dc1dc0001dc0001dc1dc0000001dc0000001dc0001dc0001dc0000001dc000000)], .inr [(23,0x1dc1dc0001dc0001dc1dc0000001dc0000001dc0001dc0001dc0001dc0001dc000000)], .inr [(21,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc1dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0001dc1dc0000001dc0001dc1dc1dc0001dc0000001dc)], .inr [(20,0x1dc1dc0001dc0001dc1dc0000001dc0001dc1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inr [(17,0x1dc0001dc1dc0001dc1dc0001dc0000001dc1dc1dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc0001dc1dc000)], .inr [(7,0x1dc1dc0001dc1dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(6,0x1dc0001dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc1dc0001dc000000)], .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0000001dc0001dc0001dc)], .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0001dc1dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc0001dc1dc0000001dc0000001dc1dc)], .inr [(13,0x1dc0001dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(7,0x1dc1dc0000001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc1dc0001dc0001dc000)], .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0000001dc0001dc0001dc)], .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0001dc1dc0001dc0001dc)], .inl 463, .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc0001dc1dc0000001dc0000001dc1dc)], .inr [(13,0x1dc0001dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc0000001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(18,0x1dc1dc1dc1dc0000001dc1dc0000001dc0000001dc1dc1dc1dc1dc)], .inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc1dc000000)], .inr [(17,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc1dc0001dc000)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc)], .inl 463, .inr [(16,0x1dc1dc1dc0000001dc1dc0001dc0000001dc1dc1dc1dc000)], .inr [(15,0x1dc0001dc1dc0000001dc1dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0000001dc1dc1dc1dc)], .inr [(15,0x1dc1dc0000001dc1dc0000001dc0001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0000001dc0001dc1dc)], .inr [(14,0x1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(5,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463]])
private def part2 : List Nat × StartCommands :=
  ([5168, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(17,0x1dc1dc1dc0000001dc1dc0000001dc0000001dc1dc1dc1dc1dc)], .inr [(15,0x1dc1dc0000001dc1dc0000001dc0001dc0001dc0001dc)], .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0000001dc0001dc1dc)], .inl 463, .inr [(14,0x1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc000)], .inr [(7,0x1dc1dc1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(5,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(16,0x1dc1dc1dc0000001dc1dc0001dc0000001dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc1dc)], .inr [(14,0x1dc1dc0000001dc1dc0001dc0001dc1dc1dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0000001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc1dc)], .inl 463, .inr [(14,0x1dc1dc0000001dc1dc0001dc0001dc1dc1dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc0000001dc000)], .inl 463, .inr [(5,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inr [(13,0x1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463]])
private def part3 : List Nat × StartCommands :=
  ([5256, 5280, 5312, 5378, 5380, 5384],[.inl 463,
  .inr [.inl 463, .inr [(13,0x1dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(11,0x1dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc0001dc1dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inr [(13,0x1dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(11,0x1dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inl 463])
private def part4 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6192, 6216],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [(4,0x1dc1dc1dc000)], .inr [(5,0x1dc1dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inr [(6,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inr [(3,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463]])
private def part5 : List Nat × StartCommands :=
  ([6224, 6280, 6304, 6336, 6408, 6416],[.inr [.inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463])
private def part6 : List Nat × StartCommands :=
  ([6432, 6464, 7176, 7184, 7200, 7232],[.inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4674] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4674] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4674] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7

end E19InsideThirteenFourCheckedPart320

set_option maxHeartbeats 4000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 36, 80, 640, 4264], [10, 36, 144, 768, 4628], [10, 36, 144, 2560, 4674]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart98.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart239.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart320.tail

end RangeProof2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H3_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2
