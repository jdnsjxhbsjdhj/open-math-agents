import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1

private def range1 : List (List Nat) := [[10, 20, 160, 576, 6432], [10, 20, 160, 2112, 4896], [10, 36, 80, 640, 4244], [10, 36, 144, 576, 5384], [10, 36, 144, 768, 7176]]
private def range2 : List (List Nat) := [[10, 36, 144, 320, 4236], [10, 36, 144, 320, 4688], [10, 160, 576, 1280, 4290]]

private def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
private def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1.H3
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 576, 6432], [10, 20, 160, 2112, 4896], [10, 36, 80, 640, 4244], [10, 36, 144, 320, 4236], [10, 36, 144, 320, 4688], [10, 36, 144, 576, 5384], [10, 36, 144, 768, 7176], [10, 160, 576, 1280, 4290]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1

namespace RangeProof1

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart32

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6664, 6672, 6784, 7176, 7184, 7232],[.inl 17,
  .inl 17,
  .inr [.inl 17, .inl 17, .inr []],
  .inl 17,
  .inl 17,
  .inr []])
private def part1 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 6432] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 6432] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 6432] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 6432] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart32

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart57

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(37424517521408, [(12,0x803400800c200803040040a800402840004a080202440080908400224080088800420a0010540)]),
(98409013707395, [(5,0x1000c8008030800089080202220100540)]),
(85439350351878, [(6,0xc03200020a10040282000891020020a0008540)]),
(71254936652297, [(9,0x2000c808003080002c080022a00002a1010024410009080102220040540)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5154, 5156, 5160, 5168],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5256, 5264, 5312, 5378, 5380, 5384],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part3 : List Nat × StartCommands :=
  ([5392, 5440, 6184, 6192, 6280, 6288],[.inl 7,
  .inr [.inr [(6,0x0)], .inl 768, .inr [(4,0x0)], .inl 768, .inr [(5,0x0)], .inl 768, .inr [(3,0x0)], .inl 768, .inr [(3,0x0)], .inr [], .inl 768, .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inl 768,
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inl 768])
private def part4 : List Nat × StartCommands :=
  ([6408, 6416, 6664, 6672, 6784, 7176],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inl 768,
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inl 768,
  .inr [.inr [], .inl 768, .inr [], .inr []],
  .inr []])
private def part5 : List Nat × StartCommands :=
  ([7184, 7200, 7296, 7424],[.inl 768,
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 4896] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 4896] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2112, 4896] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2112, 4896] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2112, 4896] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2112, 4896] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 4896] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 4896] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart57

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart97

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(63436986947584, [(30,0x2024210008c0c002280004888108212140083000415008005042081221020482004111001044220010c010042840010890044120080c400203081080c0a400248200090840023008008a1000148001051000414248004a200011210003208000a8), (6,0x803400200c100402882100a080042482000910)]),
(39976319592454, [(30,0x804222001084820020a0008520000944001050400413010084880011208400448100111040844240010a0010422001104900040c1000c404003081040c11400302200090808423000088a00201488040512000130002048820010c00203204000a8), (11,0x100c800023041010c080082c00020a200202840110a08020250010091000123010808a0)]),
(70549597178632, [(30,0x41212010883001020a1000510480142100050440014084004c0004128200048800212088004480801108008430000904a04840c0040d020003200080c20014304002090808023004005200041441000508100130100048882011200803088800a8), (12,0x83400008c802003100020c109022900400a200012820100920040a4420008c02002280004888)]),
(106293279853065, [(30,0x2002480c00910004230020088810020c0080828014141004050204013002004881001208080448044111020044204010a000442200090304003400800c402103080040921000230001051010014200204c0010122002044940010c08003081080a8), (9,0x200c800013080200c10080b020200b004002900008a20000a840048a08)]),
(105953672897418, [(30,0x2222000484801020c0010828040150010052008014400085040081301000488008120800841240010300403200140c400403080020c1004030200c090810023000408a0400144104050820013080404a008012202004301000c800403080500a8), (10,0x803202000c408023020050b000082880810a10002282009091002023002408a0)]),
(26665590318475, [(30,0x20148040050800094100025020301280800488001112012044202010c0080422200104802040c4000d004003100800c10010302040092200024200808c020022802005204001442000508040128100048808011201004300800c800803090000a8), (13,0x20d000013100a00c200803020080b008002900080a100052820020910800228000284820020c0802540)]),
(47348449319438, [(30,0x4002280008888040212008082800a148008050880013002004a00041208200448080110802043048010480203400100c808003104000c20004302800092100224220008c18001480040511000128200048800411204004308000c810003082000a8), (15,0xa00d00a003200040c402003081000c100023020040b004002901000a20000a842000a08080250020091048024210008c0)]),
(55683614550417, [(30,0x10023020008a000822200208280801500010510001142020050400094084004c00011220800482002111100043000410a040041200110308003201000c404003080008c104043022000908082148040051080213020004886000c810003080100a8), (9,0x88c401003040400c085002c00100a200402840008a084002480004910)]),
(839667822745, [(30,0x1002440400908400228004088801420c10005088201412000502040130100048800411200104440041108008430100108802040c4000c40240304040092004024200408c00081480100510080142020048810011220004300400c802003080400a8), (8,0x1003400120c800043100080b0003029000c0a200102841000920)]),
(76545179559322, [(30,0x124200148a02002120080830002150000451000814080404c0004122008044201010c0100428020108801040c2000d008003100010c2008c3040040c080042420008520080144001050800813000084a020012200084300800c801003080800a8), (8,0x83400800c800403102004c108003020800b000042880080a10)]),
(62127706638363, [(30,0x8020c020082800115010005200021440002508001141000450202013000024a04001221000448004111080043020010a100041240010302003200800c400023080800c0800824800808c0008148020051002014240084a080011240003202000a8), (12,0x83200008c100122c01000a401002841000a08040250004091010023002008a02802220008848)]),
(106378609447201, [(30,0x8003102000c080402880010a10200250040092011024200408c0001212000254008014200105020801220800482002112000443008010a010041208010320003404000c80002302002092010024200208c000414240004c004012800104480080c8), (2,0x43400800c80)]),
(35498461627941, [(30,0x10228001088801020c0080828800150000252001014101005024001220040448200111010044200110a000242204010480103402000c404003082000c0a00024800108c10002280040520400128080048800811214004300080c820003088000a8), (9,0x20d001003200440c200013020020b000402900004a10000a5000088c0)]),
(29563615978918, [(30,0x102500002908020230010088801021200108280041500400520004142204050400414080084a00401208020444008110a000428040104804040c0800c10200302104092001024204008c100022801004c044012801004880c011200103200080c2), (8,0x8003200800c402003080200c100203020020b000042880002a10)]),
(4574586749097, [(17,0x200d000043080010a4002025000208a000420c00084c0004111000844200110c00204120400c08020248008090800214210004c00040c8)]),
(63447459318314, [(19,0x10d000043040002a102002420020508002141000850210013008004a080012081004480080d010003108000c10040228004051001014200104c0010112)]),
(23350303083058, [(30,0x22480800908040228000484840020c10005400041481000510080142040050200813002104a0020122010048200811200104280010c40010302001092000224200808c20282280040520010144020050804013008404300100c880003080200a8), (6,0x13200200c40000b041000a404002881000a10)]),
(35601701181495, [(30,0x10248004091001023010008a0100212004083002020a0002540100144000250800412800804820081120800444800108840041208010300083401000c800043102000c10400228020051000814201004c0020122400044810010c40003200800a8), (5,0x10c800803040080a100012820400940)]),
(23974945479480, [(19,0x100d008003101000c201003020010a40004284084094020020a00404c01001280080488004111000443008010a00024221000c1000a2280080520002130)]),
(1939718934713, [(30,0x2003080100b000102900020a1010024200808c0040222200084820020c1020510008141004048200411204004440101108400430010108801040c4000c80100302020092080024210008c0080228004051001012220004310000c8002030a0000a8), (3,0x20d000023200100c40)]),
(5020042399295, [(13,0x20c400103080008c0800424200808300009408008488400111040044204010c10004280100d00800320)]),
(57913543089479, [(12,0xb020004a40008250000890802015001004c0040120840044201010881003200800522000130)]),
(19811664497352, [(18,0x403082000c0880029002009200042420004540200144004048800810a00084220800c810003080010c1010024801008a0040148020050801010c)]),
(6740994755401, [(6,0x4302000292020013008004a04000c10100248)]),
(59413105592907, [(10,0x43080004a08800242080051020014080024c00040d0010032004004a000210c)]),
(35408678635853, [(3,0x2c080102900008510)]),
(79580186712665, [(3,0x10094000814400100c2)]),
(64691130611034, [(3,0x8094000104c20000c2)]),
(17713268983907, [(7,0x1000c20004302000c94004020c00805102001280004320)])]

private def part0 : List Nat × StartCommands :=
  ([4258, 4264, 4290, 4296, 4364, 4370],[.inl 863,
  .inr [.inr [(40,0x36c00036c01c01c000000000000000000), (7,0x0)], .inr [(40,0x37c00000037c01c000000000000), (3,0x0)], .inr [(40,0x37c00000037c01c000000), (1,0x0)], .inr [(40,0x37c00000001c01c000000), (1,0x0)], .inr [(40,0x37c00037c01c01c000000000)], .inr [(39,0x37c00037c01c01c)], .inr [(39,0x37c01c01c)], .inr [(37,0x37c00000037c01c01c)], .inl 15, .inl 15, .inl 879, .inr [(36,0x37c000)], .inr [(35,0x0)], .inl 879, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x37c00000037c01c000000000), (4,0x0)], .inr [(40,0x37c00000037c01c000000000), (4,0x0)], .inl 863, .inr [(40,0x36c00036c01c01c000)], .inr [(40,0x37c00037c01c01c000000), (1,0x0)], .inl 863, .inl 863, .inl 15, .inl 15, .inl 863, .inr [(36,0x36c)], .inr [(37,0x36c)], .inl 863, .inl 863, .inr [(33,0x0)], .inl 863, .inr [(31,0x0)], .inr [(31,0x0)], .inl 863, .inl 863, .inr [(27,0x0)], .inr [(28,0x0)], .inl 863, .inr [(22,0x0)], .inr [(24,0x0)], .inl 863, .inl 863, .inr [(22,0x0)], .inl 863, .inr [(19,0x0)], .inl 863, .inr [(17,0x0)], .inr [(17,0x0)], .inl 863, .inl 863, .inr [(9,0x0)], .inr [(11,0x0)], .inl 863, .inr [(11,0x0)], .inl 863, .inr [(7,0x0)], .inr [(7,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [(5,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr [], .inr []],
  .inr [.inr [(40,0x37c00000000037c01c000000000000), (3,0x0)], .inr [(40,0x37c00000000037c01c000000), (1,0x0)], .inr [(40,0x37c00000000001c01c000)], .inr [(39,0x37c00000037c01c01c000000)], .inr [(39,0x37c00000037c01c01c000000)], .inr [(39,0x37c00000037c01c01c)], .inr [(39,0x37c01c01c)], .inl 15, .inl 15, .inl 879, .inr [(35,0x37c000)], .inr [(35,0x37c000)], .inr [(35,0x0)], .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x37c00000000037c)], .inr [(39,0x37c00000000001c)], .inr [(38,0x37c00000037c01c000)], .inr [(39,0x37c00000037c01c)], .inl 15, .inl 879, .inr [(36,0x37c000)], .inr [(36,0x37c000)], .inr [(35,0x0)], .inl 879, .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x37c00000037c01c000)], .inr [(39,0x37c01c)], .inr [(37,0x37c00000000037c01c)], .inl 15, .inl 879, .inr [(35,0x37c000)], .inr [(37,0x37c000)], .inr [(36,0x0)], .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4386, 4392, 4400, 4418, 4420, 4424],[.inr [.inr [(39,0x1c01c)], .inr [(37,0x37c00000000001c01c)], .inl 15, .inl 15, .inr [(36,0x37c000)], .inr [(37,0x37c000)], .inr [(36,0x0)], .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x37c00037c01c01c)], .inr [(37,0x37c01c01c)], .inl 15, .inl 15, .inl 879, .inr [(35,0x37c000)], .inr [(33,0x0)], .inl 879, .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x37c00037c01c01c)], .inr [(37,0x37c01c01c)], .inr [(35,0x37c00000037c01c01c)], .inl 15, .inl 15, .inl 879, .inr [(34,0x37c000)], .inr [(33,0x0)], .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 879, .inr [(34,0x37c)], .inr [(35,0x37c)], .inl 879, .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 879, .inr [(34,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 879, .inr [(34,0x37c000)], .inr [(33,0x37c000)], .inr [(34,0x0)], .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4626, 4642, 4648, 4656, 4674],[.inl 15,
  .inl 15,
  .inl 879,
  .inr [.inl 879, .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(19,0x0)], .inl 879, .inr [(17,0x0)], .inr [(17,0x0)], .inl 879, .inl 879, .inr [(9,0x0)], .inr [(11,0x0)], .inl 879, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inl 879, .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4866, 4868, 4872, 4880],[.inl 879,
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4896, 4928, 5132, 5138, 5154, 5160],[.inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5168, 5186, 5188, 5192, 5250, 5256],[.inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5380, 5384, 5392],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6280],[.inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6304, 6336, 6408, 6416, 6432, 6464],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6720, 6912, 7176],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4244] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4244] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4244] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4244] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4244] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4244] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4244] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4244] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4244] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 640, 4244] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 640, 4244] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4244] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4244] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart97

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart202

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(9694314333571, [(13,0x800c400803080100c100202a02800a200042840400a08002250010091000822800908880402140004830)]),
(74846432664580, [(11,0x10c400083081000a208082840010940200248080091000423004008880402121000828)]),
(79304709483915, [(13,0x4c400803080080b000042a00004a0801025020008c08002282000888800214200084820020c2000828)]),
(2289950562830, [(14,0x2003200040c404003040040b000012a00080a20000a842000a0840025010009200102280008848000a0c0080828)]),
(10602966722961, [(9,0x80c101002c00100a20002282020092001023020008a00082120020828)]),
(84379746966680, [(13,0x2c100802c00010a800102820080940002248000291000123000408a000822220008500802120008828)]),
(22142934254133, [(5,0x4c80000a880100a080802441000828)]),
(28121839587513, [(6,0x2003200100b0001028800209108002142000848)]),
(61799547610048, [(4,0x100b2000809200022140002828)]),
(90976208640851, [(3,0x2000c800022820400850)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part3 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 5384] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 5384] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 5384] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 5384] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 5384] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 5384] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart202

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart289

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 7176] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 7176] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart289

set_option maxHeartbeats 4000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 6432], [10, 20, 160, 2112, 4896], [10, 36, 80, 640, 4244], [10, 36, 144, 576, 5384], [10, 36, 144, 768, 7176]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart32.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart57.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart97.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart202.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart289.tail

end RangeProof1

namespace RangeProof2

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart150

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(62509274011648, [(30,0x8214042084810020c0100520040144004050801014108004a00081208800450004111011044204010c080042840010880044140080c400203081080c080042a00040a0a4002480020910400230001088804021204004c120012880004480800a2), (11,0x200d000803040100b001102a00100a200402842000a08004248200091002024220008a0)]),
(112498651530627, [(30,0x482140004830000948000450804014110004a00041208808448200111000244280010c008042802010890003204200c402003080820b0010028200109400842440400908800228080088820021408004a0400122009045008011200083084000a2), (10,0x23400800c400803080080a80a002880010a10001248002091010224200208a0)]),
(24071979968005, [(30,0x800148200450801014100a04c00201280140482010114008044400211080404280020c404003080800c104023020008b001002a00010a0808025080009202002440080908182230002088828021400204c0010128001045020811200403082000a2), (10,0x303400002c080012a00100a20020248030090810023000408501802120040828)]),
(29153494935816, [(30,0x4214018484802020a1000510082142100050440014084004a0001114020044200210c001042208010520003200080c200103020030b002002a00100a0808025000209200022440a008c0022228020085008021200204c042012200804500200c2), (11,0x20d002003100020c20000ac02000a401002880080a10100282010091080023008408a0)]),
(81794786396681, [(30,0x100244004084810020c00808280101440002508004141004050204013010004820201120100444080110810042800110882003100040c200042c00080a80006282040094100023000808a010221400204c0010122000845000811208003080480a2), (10,0x803200004c200803040202c08080ac0000ca804002900008a200022820800920)]),
(14442116011403, [(30,0x10214000284880020c2000828100142000250400094088004824001140020442020108a0004141000c402003048008b002022828800940100248000891200224200088c0220228010084a00013080004a0400122040045000411200083082000a2), (11,0x20d000013100a00c200803020010a808002900002a08801248200091080824208008a0)]),
(50668324822414, [(30,0x8024200808a0042212000283002020a0028520020142001050200812800104820101140008444004110802043000090a00503200100c400443020080b000102a000809400a024400209080042142200849000128008045000411210003082000a2), (11,0x200d002003200040c400083080008c080102c00004a800082900080a208002820020910)]),
(5819819243791, [(30,0x1244100090804023000048a000421420008280201440010508004141001050201213001004a0010111004044208010a20004228000c820203081000c100102a0002094020024200408a0010222008085002021200084c00081280008488002112), (9,0x10d000083200800c200803040800c088202c00020a800012900410a20)]),
(38195324608016, [(30,0x22440400908008214080084800820c0002520020144002050200113000024a0800114000242800810882004148400c820003082000c084002c00200a80010282040092010024414009080042300200888004214200084802013004004a0002112), (7,0x100c400023020002b00000aa00400a40000a820004920)]),
(71076777535889, [(30,0x80024200408c0800228002084800120c0020828004144200050400094084004c0200120800845000211110004302000c804003101000c200023041100c080102c04200a800042822000940080230021088800213020004a080012204004504800c2), (9,0x80c800023100480c101003020500b000102902000a100022821000920)]),
(2420622565529, [(30,0x43100080b000202900040a20010282040091010024200608a0000a14001083001020a0008510020141200050204013000104440120c120002c00100a8004028204009204002448000908040228008088900021400084c008012804004480400a2), (1,0x20c80)]),
(15476253600797, [(30,0x10228000285004021200108280801480200510008142004050202012080024441001108c0043020010508003082020c108003024000b000022a00400a08040244040090a00023000408a0002222400085011021204004c008011220083080200a2), (9,0x8d001003200010c408003080008c080082c00020a800102900020a10)]),
(109677140662561, [(30,0x100248040091011024200408c0020214080084804420a020050820414088004c00011280800482000912000843004010508003208000c408002a0102092100024200208c0800228200088801021200204c0040128080048802011420003084000a2), (8,0x43400800c808003040800c080802c00200a400802880010a10)]),
(67356127888547, [(24,0x13201000c400803080004b000012840800a080042480010908000a3000025200010c404003080410c08200248001091008024200108a20002220010848004128008045200411200803080200a2)]),
(37010826987045, [(18,0x1103080100b000012840100a08000a300080828000948010050208013000404480008c100023021000a82000248020091000423040008a0010222)]),
(23996531551270, [(24,0x4003200400c10000a841000a08010230100083000420a0400520004140820045004011082003202000c100802c01000920400244800090810023040008a0020214820084a00011402004480020a2)]),
(54739937401001, [(10,0x43200200c100042280020510002130000244800809100022300008888200130)]),
(88668427223342, [(13,0x100c100012840400a0802024202008c000820a010051000211208003100400c100402420800888100214)]),
(28195026192946, [(20,0x80030400049100402281000830400148100051020014104004c002811200043100080c2008030400109200802440008908008228001088820021408008480080c2)]),
(30260372452532, [(12,0x803040020a8040028220008c000420c080052000211200103020010b001002280020850008212)]),
(29839513125429, [(6,0x20308000445000211200804220800888010212)]),
(89209872357431, [(3,0x200c100081480080250)]),
(19474150562616, [(3,0x204c000110c0200214)])]

private def part0 : List Nat × StartCommands :=
  ([4258, 4290, 4370, 4372, 4386, 4392],[.inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x14000000000000000000000000000000000000), (2,0x0)], .inr [(39,0x14000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000)], .inr [(39,0x0)], .inr [(39,0x14000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(36,0x14000000000000)], .inr [(36,0x14000000000000)], .inr [(34,0x14000000000000)], .inr [(34,0x14000000000000)], .inr [(35,0x14000000000000000)], .inr [(32,0x14000000000000000014)], .inr [(32,0x14000000000000000014)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(30,0x14000000000000000000000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x14000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000), (1,0x0)], .inr [(39,0x14000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000)], .inr [(39,0x0)], .inr [(39,0x14000000000000000000000)], .inr [(38,0x14000000000000000000)], .inr [(35,0x14000000000000000)], .inr [(35,0x14000000000000000)], .inr [(37,0x14000000000000000)], .inr [(35,0x14000000000000000)], .inr [(35,0x14000000000000000)], .inr [(34,0x14000000000000)], .inr [(32,0x14000000000014000014)], .inr [(32,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(39,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(32,0x14000000000000000000)], .inr [(30,0x0)], .inr [(30,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inl 867, .inr [(39,0x14000000000000000000000000000000000)], .inr [(39,0x0)], .inr [(37,0x14000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(35,0x14000000000)], .inr [(37,0x14000000000000000)], .inr [(34,0x14000000000000)], .inr [(35,0x14000000000000000)], .inr [(34,0x14000000)], .inr [(32,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000000000014014)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(39,0x0)], .inr [(39,0x14000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inl 867, .inl 867, .inl 867, .inr [(34,0x14000000000000)], .inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inl 867, .inl 867, .inl 867, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(11,0x0)], .inr [(11,0x0)], .inl 867, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inl 867, .inl 867, .inr [(5,0x0)], .inr [(5,0x0)], .inl 867, .inl 867, .inr [(5,0x0)], .inl 867, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(35,0x0)], .inr [(37,0x14000000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(33,0x14000000000)], .inr [(34,0x14000000000000)], .inr [(33,0x14000000000000000)], .inr [(32,0x14000000000000)], .inr [(32,0x14000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14000000000000000014)], .inr [(30,0x14000000000000000014)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4626, 4628, 4642, 4648, 4656],[.inr [.inr [(37,0x0)], .inr [(39,0x14000000000000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(33,0x14000000000)], .inr [(34,0x14000000000000)], .inr [(32,0x14000000000000)], .inr [(33,0x14000000000000000)], .inr [(32,0x14000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14000000000000000014)], .inr [(30,0x14000000000000000014)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(35,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x14000000000)], .inr [(36,0x14000000000000)], .inr [(37,0x14000000000)], .inr [(36,0x14000000000000)], .inr [(36,0x14000000)], .inr [(34,0x14000000)], .inr [(35,0x14000000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x14000000)], .inr [(34,0x14000000)], .inr [(34,0x14014000000)], .inr [(35,0x14000000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000)], .inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(34,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000014)], .inr [(32,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000)], .inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(34,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4688, 4738, 4768],[.inr [.inr [(35,0x14000000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x14000000000)], .inr [(35,0x14000000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14)], .inr [(32,0x14000000000014)], .inr [(30,0x14)], .inr [(30,0x14000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000000000014000014)], .inr [(32,0x14000000000000000014014)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000000000000000014)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14)], .inr [(32,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4800, 4866, 4868, 4872, 4880, 4896],[.inr [.inr [(32,0x14)], .inr [(32,0x14000000000000000000014)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5186],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part5 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5280, 5312],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 6184],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7]])
private def part7 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6304, 6336, 6408],[.inr [.inr [(4,0x0)], .inr [(5,0x14000000000000)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7]])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6664, 6672, 6688, 6720],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7184, 7200, 7232],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part10 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4236] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4236] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4236] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4236] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4236] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4236] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4236] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 320, 4236] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 320, 4236] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 320, 4236] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 320, 4236] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4236] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4236] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart150

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart161

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(89465378891009, [(22,0x13200020c400013022400b000042880208a0800424400508c0000a22020084802220c0020828280148040050480013008004a008012100084820200c800803020500a80200284)]),
(47383207558530, [(25,0x800d000103080002c100043020400b001002a00400a08004248042091010024200048c000222200205200041420140504040140b0004c081012208004840010c800023080020c114002880400a10104282)]),
(15501110117763, [(23,0x8d002003100200c200202a02800a200042820004920008244040890800822800808881002120002520001142040050420013010004a010012110003200800c208002a00020a20002284)]),
(39662340035588, [(24,0x1003100020c20000b020004a80200248002090801423001008a0100222010084810020c1000828008148001251000414102004a00801220004484000920a0003200020c080102a00800a20800284)]),
(55540832316168, [(25,0x20d002023100020c20000ac00400a0804024410008c0210228100088800121200088304001481000510080142100050440014080104a010012202404848000c800203080040c102002a08000a10040282)]),
(64202600352265, [(26,0x803200004c200803040002c08080ac00004a800022880008a0820024804009100042300200888010212040083002020a00405100009420010504010140820048804012114004821000c800103081000a80006282)]),
(64172231043978, [(21,0x200c808003102000c100023020040b000802a00020a2000424400808c0090228000484800420a010052018014400024a0008122001048400812084003080100c08002284)]),
(76014764825995, [(21,0x20d000013100200c080202c00010a80000a822000910800242000284820020c0004828020148040050800094080804a020012220004840040a820002880008a12000282)]),
(41872371259918, [(27,0x200d008003200040c402003040008c080102c00004a800202882000a08000a4402009080302280008848000a0c0080828002148000250800414080404c008012800104820040c800403044040a800802884000a11000282)]),
(88668963580305, [(17,0x8c400203040400c08002282100092080024220008a000120c002082800414404104c001012800044881000c230002a00100a10004282)]),
(93038401043608, [(16,0x403200002c100042c00008a2002024800048c001022800208888001440010508000941000250210012800402a01000a20080284)]),
(44622996003100, [(4,0x832008008284001300002288)]),
(50625058006045, [(8,0x23400008c10800288040088800120a00204880201209000288)]),
(83117067100449, [(9,0x810d002003020200a2001024200408c000420a08004882001208100288)]),
(40776422362284, [(3,0x28c04001280400288)]),
(79872334201134, [(3,0x1005100021280800288)]),
(76597464269619, [(3,0x200c200022420008482)]),
(56820425055412, [(6,0x103080020a80200222080051000413020002a0)]),
(3451234073141, [(4,0x230220005100011300080288)])]

private def part0 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4866, 4868],[.inr [.inr [(34,0x14014014014014014014014014)], .inr [(32,0x14014014014014014014014014)], .inr [(32,0x14014014014014014014014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x370000000000000000000000000000000000000000000000000000000370000000000000000014014014014014014014014014)], .inr [(32,0x14014014014014014014014014)], .inr [(32,0x14014014014014014014014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 867, .inl 867, .inr [(30,0x14014014014014014014014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 867, .inl 867, .inr [(30,0x14014014014014014014014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 867,
  .inl 867])
private def part1 : List Nat × StartCommands :=
  ([4872, 4896, 5132, 5138, 5140, 5154],[.inl 867,
  .inl 867,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5250],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5380],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 867, .inl 867, .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 867, .inl 867, .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 867, .inl 867, .inl 867, .inr [(13,0x370000370000000000000000370000000)], .inl 867, .inr [(5,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 867,
  .inl 867])
private def part4 : List Nat × StartCommands :=
  ([5384, 5392, 5408, 6184, 6192, 6216],[.inl 867,
  .inl 867,
  .inl 867,
  .inr [.inr [(4,0x0)], .inl 867, .inr [(3,0x0)], .inl 867, .inr [], .inl 867, .inr [], .inl 867],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 867])
private def part5 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 867, .inr [(4,0x0)], .inl 867, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 867,
  .inl 867,
  .inl 867])
private def part6 : List Nat × StartCommands :=
  ([6664, 6688, 6784, 6912, 7176, 7184],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 867,
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 867,
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inl 867,
  .inl 867,
  .inr [],
  .inl 867])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4688] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4688] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4688] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4688] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4688] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4688] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4688] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 320, 4688] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4688] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4688] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart161

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart436

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(3030939207043, [(21,0x200c802003100200c208002c00080a800012881000490140121000444804010a00084244000c810803100400c08008288100088840015000805200101440c004a0400122)]),
(10736809024516, [(23,0x8c801003100020c204002880820940080124004045001010c0220428008108a0003200020c400083022000a408002880008a10040228004089001022200805202001281000492040122)]),
(55955267035781, [(24,0xb200002c408003080004a800402882000488002112100044490010c080042480010884003200020c404003081008c0800a28802088c0040228002089020015000805120001300040491000122)]),
(21840330906504, [(27,0x1020c802003100002b001002880080940080124048048800111408004480101110090424400108a0003200080c200103040408a400202888000a1010023000088a0200224080088820014800105100081304000490400122)]),
(46734697040393, [(21,0x2000c800013080200b000012a008009400801240100484020112000844400090a00044221000c810103080200c1008028401008c004022400405400041448000490010122)]),
(81708583879571, [(25,0x2c400022a008004900101210010448080111090043004410a040042400210880043201000c400403084800c101002900010a2100022800408900202224600540080148000851004013040004a0080122)]),
(28214585498389, [(25,0x40c800803080400b000402a02000a2002012400204880401210080450100112002844405010c080042801010880083108000c100043020200a20c0028410008c040022800408920081480400510040130)]),
(61908209646744, [(17,0x20c800803080210b000201140040448010111040043000410a20003082000c100082900100a10040228010089001014401004c0400128)]),
(99381699281049, [(13,0x12c400202c00010a8000092100084300010c404002900008a1040022202005400081480100490002122)]),
(46473831568794, [(9,0x44b0000828802004840200a2000428400808a200015000204a0080124)]),
(108311592884639, [(14,0xb080008a8010012200044840801140800424000908a0003101000c1080028400108880041502000512000124)]),
(46411844737959, [(18,0x212400804840401140002448080111000842400090881003200100c200403040820c082002900400a20200230004054020013002004a0008124)]),
(57372176000172, [(8,0x211100204240200c804003100800a104002300008540080128)]),
(47971774988590, [(5,0x2004504000c808002302000510040128)]),
(111618188987826, [(10,0x20122040044410010900043100040c0802029040008c00202240010888040128)]),
(105743372556343, [(10,0x400122080045001010904003202000c100103020200a401002840240510100128)]),
(9458227059023, [(5,0x100048808010880082904000540008128)]),
(37167341619541, [(3,0x10048800110c0008320)]),
(58413713215970, [(3,0x1003020040a42000130)]),
(9466185522278, [(3,0x10048840010c0080290)]),
(71694513478637, [(3,0x448840010c0080128)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 39,
  .inl 39,
  .inl 39,
  .inr [.inr [(40,0x3403400000000019e19e03403403403418c18c18c18c00000000003400000000000003403403400000000000000000000000001e01e01e)], .inr [(38,0x3403400000000018c18c03403403418c18c18c00000000000000000000000003403403400000000000000000000000001e01e01e)], .inr [(38,0x3403418c00000018c18c03403403418c18c18c00000000000000000000000003403403400000000000000000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inr [(33,0x1b41b400000018c18c00018c18c18c18c18c18c18c18c000000000000000000000000034034034000000000000)], .inr [(31,0x18c18c18c00018c00018c18c18c18c18c18c18c000000000000000000000000034034034000000000000)], .inr [(31,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000034034034000000000000)], .inr [(31,0x1b41b400000018c18c00018c18c18c18c18c18c18c18c000000000000000000000000034034034000000)], .inr [(29,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000034034034000000)], .inr [(29,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000034034034000000)], .inr [(30,0x1b41b400018c18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000034034034)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000000034034034)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000000034034034)], .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 383, .inl 383, .inl 383, .inl 383, .inl 39, .inl 39, .inl 39, .inl 39, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39],
  .inr [.inr [(38,0x1c21c200000000019e19e18c18c18c18c18c18c00000000000000000000000004204204200000000000000000000000001e01e01e)], .inr [(38,0x1c21c200000000019e19e18c18c18c18c18c18c00000000000000000000000004204204200000000000000000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inr [(34,0x19e19e00000019e19e00018c18c18c18c18c18c18c18c00000000000000000000000001e01e01e000000000000000)], .inr [(31,0x1c21c200000019e00018c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(31,0x1c21c200000019e00018c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(32,0x1c21c200000019e19e00018c18c18c18c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(29,0x1c21c200000019e00018c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(29,0x1c21c200000019e00018c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(30,0x1c21c200000019e19e00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200000019e00018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200000019e00018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(24,0x1c21c200000000019e19e00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x1c200000000019e19e00018c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c200000000019e19e00018c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c21c200000000019e19e00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c200000000019e19e00018c18c18c18c18c18c18c000000)], .inr [(18,0x1c200000000019e19e00018c18c18c18c18c18c18c000000)], .inr [(18,0x1c21c200000000019e19e00018c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000000019e19e00018c18c18c18c18c18c18c)], .inr [(16,0x1c200000000019e19e00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x1c21c200000019e19e)], .inl 401, .inl 401, .inr [(4,0x1c21c2)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1c21c200000000019e19e18c18c18c18c18c18c00000000000000000000000004204204200000000000000000000000001e01e01e)], .inr [(36,0x18c18c00000000018c18c18c18c18c18c00000000000000000000000004204204200000000000000000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inr [(32,0x18c18c00000018c18c00018c18c18c18c18c18c00000000000000000000000001e01e01e000000000000000)], .inr [(31,0x1c21c200000018c18c00018c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(29,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(29,0x1c21c200000018c18c00018c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(27,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000042042042000000)], .inr [(28,0x18c18c00000018c18c00018c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c18c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c18c00000018c18c00018c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c18c00018c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c00018c18c00018c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4420, 4424, 4432, 4620, 4626],[.inr [.inr [(38,0x1c21c200000000019e19e18c18c18c18c18c18c00000000000000000000000004204204200000000000000000000000001e01e01e)], .inr [(36,0x18c18c00000000018c18c18c18c18c18c00000000000000000000000004204204200000000000000000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inr [(32,0x18c18c18c00000018c18c00018c18c18c18c18c18c00000000000000000000000001e01e01e000000000000000)], .inr [(31,0x1c21c200000018c18c00018c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(29,0x18c18c18c00018c00018c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(29,0x1c21c200000018c18c00018c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(27,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000042042042000000)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200000018c18c00018c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c00000000018c18c00018c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c00000000018c18c00018c18c18c18c18c18c000000000000)], .inr [(18,0x18c00000000018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000000018c18c00018c18c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 17, .inl 17, .inl 17, .inr [(34,0x19e19e00000019e19e18c18c18c18c18c18c18c18c18c00000000000000000000000001e01e01e000000000000000)], .inr [(34,0x1c21c200000019e19e18c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000000)], .inr [(31,0x1c21c200000019e18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(31,0x1c21c200000019e18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(33,0x1c21c200000019e19e18c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(30,0x1c21c200000019e18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(30,0x1c21c200000019e18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(30,0x1c21c200000019e19e18c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200000019e18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200000019e18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200019e19e18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(23,0x1c21c200000000019e19e18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x1c21c200000000019e19e18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x1c200000000019e19e18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x1c200000000019e19e18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x1c200000000019e19e18c18c18c18c18c00618c18c000000)], .inr [(18,0x1c200000000019e19e18c18c18c18c18c00618c18c000000)], .inr [(18,0x1c21c200000000019e19e18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000000019e19e18c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000000019e19e18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 401, .inl 401, .inr [(4,0x1c21c2)], .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inr [(32,0x18c18c00000018c18c18c18c18c18c18c18c18c00000000000000000000000001e01e01e000000000000000)], .inr [(31,0x1c21c200000018c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(30,0x18c18c18c00018c18c18c18c18c18c18c000000000000000000000000042042042000000000000000)], .inr [(29,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(30,0x1c21c200000018c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(29,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200000018c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(21,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c00000000018c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c00000000018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000000018c18c18c18c18c18c00618c18c000000)], .inr [(16,0x18c00000000018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 17, .inl 17, .inl 17, .inr [(32,0x18c18c00000018c18c18c18c18c18c18c18c18c00000000000000000000000001e01e01e000000000000000)], .inr [(31,0x1c21c200000018c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(29,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(30,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000000000000)], .inr [(30,0x1c21c200000018c18c18c18c18c18c18c18c18c00000000000000000000000004204204200000006a)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000000)], .inr [(29,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000042042042000000000000)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c18c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(21,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000000018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000000018c18c18c18c18c18c00618c18c000000)], .inr [(16,0x18c00000000018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 17,
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4644, 4648, 4656, 4740],[.inl 17,
  .inr [.inr [(31,0x1e01e00001e01e00018c18c18c18c18c01e01e18c18c00000000000000000000000001e01e01e000000)], .inr [(29,0x1e01e00001e00018c18c18c18c01e01e18c18c00000000000000000000000001e01e01e000000)], .inr [(29,0x1e01e00001e00018c18c18c18c01e01e18c18c00000000000000000000000001e01e01e000000)], .inr [(30,0x19e19e00018c18c00018c18c18c18c18c18c18c18c18c00000000000000000000000000001e01e01e)], .inr [(28,0x18c18c18c00018c00018c18c18c18c18c18c18c18c00000000000000000000000000001e01e01e)], .inr [(28,0x18c18c00018c00018c18c18c18c18c18c18c18c00000000000000000000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 383, .inl 383, .inl 17, .inl 17, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 17, .inl 17, .inl 383, .inl 383, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inr [(29,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(29,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(30,0x1c21c200018c18c00018c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(24,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000018c18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000018c18c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x1c21c2)], .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(27,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(28,0x18c18c00018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c18c00018c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c00018c00018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00000018c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c00018c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(29,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(27,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000042042042000000)], .inr [(28,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c18c00000018c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 93, .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(28,0x1c21c218c18c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(23,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000000)], .inr [(19,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000000)], .inr [(20,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000)], .inr [(17,0x1c200000018c18c00018c18c18c18c18c18c18c18c000)], .inr [(17,0x1c200000018c18c00018c18c18c18c18c18c18c18c000)], .inr [(16,0x1c200000018c18c00018c18c18c00718c18c18c18c)], .inr [(16,0x1c200000018c18c00018c18c18c00718c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x1c21c2)], .inl 437, .inl 437, .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4744, 4752, 4866, 4868, 4872, 4880],[.inr [.inl 93, .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(21,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c00000018c00018c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c00000018c00018c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00000018c00018c18c18c18c18c18c18c18c000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(15,0x18c00000018c00018c18c18c18c18c18c18c000)], .inr [(16,0x18c18c00000018c18c18c18c18c00718c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 93, .inr [(28,0x1c21c200018c00018c18c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c000000000000000000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(21,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c00018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c00000018c00018c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c00000018c00018c18c18c18c18c18c18c18c000)], .inr [(15,0x18c00000018c00018c18c18c18c18c18c18c000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c00718c18c18c18c)], .inr [(14,0x18c18c00000018c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(24,0x6a06a00000006a06a00018c06a06a18c18c18c18c18c18c000000000000000000)], .inr [(22,0x6a06a00000006a06a18c18c06a06a18c18c18c18c18c18c000000000000)], .inr [(20,0x6a00000006a06a00018c06a06a18c18c18c18c18c000000000000)], .inr [(20,0x6a00000006a06a00018c06a06a18c18c18c18c18c000000000000)], .inl 93, .inl 93, .inl 93, .inl 93, .inl 93, .inl 93, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 93, .inl 93, .inl 383, .inl 383, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(24,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c200018c18c18c00018c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c200018c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x1c21c200000018c18c00018c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c200000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1c21c200018c18c18c00018c18c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000018c18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x1c200000018c18c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 437, .inl 437, .inr [], .inr [], .inr []],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00018c18c00018c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00000018c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00018c18c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c00000018c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c00000018c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00000018c00018c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00000018c00018c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00000018c18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5140, 5154, 5156],[.inr [.inl 53, .inl 53, .inl 53, .inr [(22,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00018c18c00018c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00018c18c00018c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00018c18c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 53,
  .inl 53,
  .inl 53,
  .inr [.inr [(20,0x18c18c00000000018c18c00018c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c00000000018c18c00018c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c00000000018c18c00018c18c18c18c18c18c18c18c000)], .inr [(17,0x18c00000000018c18c00018c18c18c18c18c18c18c18c000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5160, 5168, 5188, 5192, 5200, 5252],[.inr [.inr [(17,0x18c00000000018c18c00018c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c00018c18c18c18c18c18c18c000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c00000000018c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c00000000018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000000018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5256, 5264, 6184, 6192, 6216, 6224],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6280, 6288, 6408, 6416, 6432, 6464],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6784, 6912, 7176],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 160, 576, 1280, 4290] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4290] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4290] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end E19InsideThirteenFourCheckedPart436

set_option maxHeartbeats 4000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 36, 144, 320, 4236], [10, 36, 144, 320, 4688], [10, 160, 576, 1280, 4290]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart150.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart161.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart436.tail

end RangeProof2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H3_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2
