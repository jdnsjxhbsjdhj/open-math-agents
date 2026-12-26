import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart10

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7232, 7296, 7424],[.inl 7,
  .inl 7,
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 320, 6688] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 320, 6688] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 320, 6688] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart10

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart115

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 7184, 7200, 7232],[.inl 15,
  .inl 15,
  .inl 15,
  .inr [],
  .inr [],
  .inr []])
private def part1 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 6408] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 6408] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 6408] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 6408] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart115

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart125

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(29489565442048, [(30,0x6002482000910500212041083040020a080052040014081004a004112409004880401210020482800111011044204010c010042840010880044143080c080042a00040a404002840040a0a40024800209104002302010888040212001050a000112), (7,0x200d002003080200c100402880100a108402820080940)]),
(77359711792262, [(30,0x2025008009200402440014848200a0a0010540002148081051000094090084880201210400448004111000844240010a001042200410504003106000c080102c04000a800902904040a10048244200090808023000108a020021280004c0018122), (6,0xb400008c104043020020a200082840100a08)]),
(40394347862800, [(30,0x4150000252080113020004a0a0012420004888001210020482800112001044400c110a00043080010a002042208010524003400400c82000310c000c090002a00040a10010282100092040024200108c000421420008484001300400488002112), (12,0x13402000c408003082000c100423022002b004002900004920002244004084880820c2000828)]),
(10239742875034, [(30,0x120244000284802020c000854002014080404c040012808004882001210010448002110804043004010a008042210010500803400200c810003100840b000802884000920280244080090a000222040085010021200405082001300820488002112), (10,0x83400100c408003080004c108003020800b000082880080a100102820002940)]),
(10136839893408, [(30,0xc020a0010540080144200050200413000204a040012408004884001213000482100112080044400810c00104280800d008003200048c400802c08000a800102900080a200802840008a08200248080090810022240008510002121000488020112), (9,0x4c200013040800b001002901000a10400a8200409400802482000910)]),
(54701697685793, [(30,0x8282080094001024800229100012120040828200950010051000414088004884001210820482002112000c43008010a20003404000c800023020400b008002a00080a20100284102092100024200208c080022820008880102122010508004112), (3,0x2000c40a003020200a20)]),
(102403061122211, [(30,0x128401009400042482010910880212002482800094800044900201220002484001120800844404010c00104220200d004003100800c080802c08000a812002900100a20200248001091008024280108a010022200408500042120008488800112), (4,0x400b100200c200403042000a20)]),
(70925234123304, [(30,0x4003040040c080402c01000a4002028800089400102442000830008150080051002014088004c00101220080484004120802044800110a02002c00c00a810002880100a1050024410009088002284000888040214804084809014200204c0040112), (2,0x203100200c20)]),
(97552024610857, [(30,0x83040200c082002c00020a400102880108a080242500010920002244001083000820a0040540002130002049000111200404440100d000043020080b001002a00200a420082880100a080202480080910020242020085080014200404c0008112), (3,0x2000d000023100040c20)]),
(73233539682858, [(25,0xc00d000403100200c20000a880002a100202500400920020244010082800214084004c02001282000482040112010044404011080203400080b0010029000408a0500222002084804014200104c0080112)]),
(61925680188588, [(20,0x43400008c08060284000492001021208008280009440208502400128000849004012080084440200c800042c04010a0800224400089084002300010508002130)]),
(110544977363246, [(30,0x2002840200940010244002084840020a0400540100148020851010014090084a00c012401004880101210008448004111008043020010880403400100b000022840208a08080244010090840023010008a040022204008504002120080508002122), (4,0x403040100c080012c00200a20)]),
(29947372849714, [(26,0x4003400200c408002880200940012248000484840020c0100828400148300051010014084004c0004128000448400811220003200810c400202900040a0800424800208a0004222080085008014201004c0800112)]),
(9946301399605, [(22,0x2003040010b00080284000292001020a2000510008128020044401011080204300008d000203100020c080802880200a0800224410008c0010228001088840021400204c0800122)]),
(63096470149175, [(19,0x800c402002c00080a10001282020083000814800104a000812402004881000c800043100008b000022884000a1000428240009100082220020850008142)]),
(102545031844025, [(21,0x20d004003040008c080402c02040a40800212020052000814402004a0004112040044401011084004300400c401003028000a800202900800a080802280040888040130)]),
(98108221240515, [(14,0x803401000c400403020010830080148040049001011084003400400c800803024000a4002024400108a0800212)]),
(38490477464264, [(15,0x400d000403082000c08200284010083020014400104c001412402003200040c080022880800910040228004084a000130)]),
(92125656245328, [(16,0x22900008a088002500004920400144001050208013000804900100d00010290000891020023000088a04002220040508004122)]),
(5103438435153, [(15,0x1000c20200302000283040014802004c0004124100044420010c00042880800a0810024400808a200022240004c0008122)]),
(24058850363605, [(10,0x43400008c40000b080020a4000814400204a001012400042880080910008230)]),
(44721662665174, [(6,0x200290008082802014800103200008a20100142)]),
(100966419805530, [(9,0x8a4000820c02004c00100c400802a08000a200022301000888002142)]),
(31620517777627, [(3,0x2005200010a20008230)]),
(3097498496481, [(3,0x28300040a40040122)]),
(84299775327074, [(3,0x2b002000a40004142)]),
(13272290645226, [(4,0x40030800024481000b00010230)])]

private def part0 : List Nat × StartCommands :=
  ([4370, 4386, 4400, 4418, 4626, 4628],[.inr [.inr [(38,0x0)], .inr [(35,0x0)], .inr [(33,0x14000000000000000000000)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000000)], .inl 863, .inl 863, .inl 863, .inr [(31,0x14000000)], .inl 863, .inr [(30,0x14000000)], .inr [(29,0x14000)], .inl 863, .inl 863, .inr [(26,0x14)], .inl 863, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inl 863, .inr [(6,0x0)], .inl 863, .inr [(4,0x0)], .inr [(4,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x14000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(36,0x14000000000000000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(32,0x14000000000000000000000000)], .inr [(30,0x14000000000000)], .inr [(31,0x14000000000000000)], .inr [(29,0x14000000000000000)], .inr [(28,0x14000)], .inr [(29,0x14000000)], .inr [(28,0x14000000)], .inr [(28,0x14000000)], .inr [(28,0x14000000)], .inr [(27,0x14000)], .inr [(26,0x14)], .inr [(24,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(32,0x14014000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(31,0x14000000)], .inr [(31,0x14000000)], .inr [(30,0x14000000)], .inr [(29,0x14000)], .inr [(29,0x14000)], .inr [(30,0x14000000)], .inr [(26,0x14000014000000000000014)], .inr [(26,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x14000)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000000000)], .inr [(33,0x14000000000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000000000)], .inr [(33,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000)], .inr [(32,0x14000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4674, 4676, 4680],[.inr [.inr [(33,0x14000000000)], .inr [(31,0x14000000000)], .inr [(33,0x14000000)], .inr [(32,0x14000000)], .inr [(31,0x14000)], .inr [(31,0x14000)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14000000000)], .inr [(32,0x14000000000000)], .inr [(31,0x14014000000)], .inr [(32,0x14000000000)], .inr [(30,0x14000000)], .inr [(30,0x14000000)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14014)], .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14000000)], .inr [(31,0x14000000000)], .inr [(29,0x14000000000)], .inr [(30,0x14000)], .inr [(31,0x14000000)], .inr [(30,0x14014014000000)], .inr [(29,0x14000)], .inr [(28,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000)], .inr [(32,0x14000000)], .inr [(31,0x14000)], .inr [(31,0x14000)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000)], .inr [(32,0x14000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14000000)], .inr [(32,0x14000000000)], .inr [(30,0x14000000)], .inr [(30,0x14000000)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4752, 4768, 4800],[.inr [.inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14014)], .inr [(28,0x14)], .inr [(28,0x14000000014014014)], .inr [(28,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14014014)], .inr [(28,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14000000000000000000000000000000000014)], .inr [(28,0x14)], .inr [(28,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4866, 4880, 4896, 4928, 5138, 5140],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7,
  .inl 7])
private def part4 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5188, 5192],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part5 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5264, 5280, 5312],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5378, 5392, 5408, 5440, 6184, 6192],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7]])
private def part7 : List Nat × StartCommands :=
  ([6216, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6688, 6720, 6912, 7176, 7184, 7200],[.inr [.inl 7, .inl 7, .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7])
private def part9 : List Nat × StartCommands :=
  ([7232, 7424],[.inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 2176, 4364] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4364] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4364] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart125

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart139

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(38285658462208, [(13,0x200d002003080200c108002900100a2004028400809404042482000910500212040083040020a0010540)]),
(88330987949313, [(12,0x83100004c081002900010a200202840008940024244020084802220c00208280801481000510)]),
(77359711792262, [(6,0x43020020a2000828408009200402440400540)]),
(48779202483082, [(8,0x8003100400c100082880002a1002024400108280401480200510)]),
(37022050300428, [(12,0x803100040c200013040044c080022901000940200248000491004021200805400201480004510)]),
(19038726664593, [(7,0x80c400083022000a1010024800028300801500010510)]),
(89404580074906, [(3,0x2000c200202840004510)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5250, 5252, 5256],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5264, 5280, 5312, 5378, 5380, 5392],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6416],[.inr [.inr [(6,0x0)], .inr [(5,0x0)], .inl 871, .inr [(4,0x0)], .inl 871, .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inl 871, .inl 871, .inl 871],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6432, 6464, 6672, 6688, 6720, 7176],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part5 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4872] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4872] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4872] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4872] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4872] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4872] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4872] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4872] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart139

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart170

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(28936036255107, [(3,0x800c408002880080910)]),
(35926765193617, [(3,0x8c408002841000920)])]

private def part0 : List Nat × StartCommands :=
  ([6416, 6432, 6672, 6688, 6720, 6912],[.inr [.inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inr [.inr [(1,0x0)], .inl 867, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7424],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 6280] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 6280] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 6280] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 6280] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart170

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart218

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(58094300792195, [(30,0x800144000450840013010004a04001220400484004120a0004500009108008428020108a0084120800b000082a00020a2000a284401094010024240008c08002280800888200214008054200014240004c1200128001045008011200083084000a2), (16,0x23400800c400803080080a808002900800a2000428400209400032480008908008228041088804021400048300401500002520)]),
(67916780459012, [(30,0x414110804880011210002482100114080044200810a002042201010528002c00040a80080284022094000824200408c0008228120088800821410a0848080150008050800213008004a2080122100045010011280103084000a80208288008052), (17,0x408c400083080008c10000b020004a800012902020a1020825000108c004022804008880042140400830400a0a02005200049440280508)]),
(28052907469576, [(30,0x400222010085000220c1000510480142104050440014080104a01001220240484000910800843000410882004140800a820002840100a080402420a008c000222840008530002120400540420122008045080011204803080800a82000288200052), (12,0x83400800c400083081000a808022900400a201002820102940010248010091004024208408a0)]),
(18023095208457, [(30,0x2020a0040540010144005050415014088004c0440121140048220010c010042810110888004143000b000402a00010a0814025081009098002302100850040212004054030014200204c2400128004048800811208003084000a80120288240052), (13,0x800d008003100004c20000b020004a804002900008a20010282080092038024402009080802220400830)]),
(2324701981578, [(30,0x902280010828040148020051000614100204c00009280020488008120880045010010504084120100b010402a00100a10040282014090810023000408a1040222800084805014288004c0010128030048828011401003081000a81100289000052), (13,0x200c808003102000c108023020040a800102900040a20000a840040940010248008091002024200c08c0)]),
(52867484916238, [(30,0x48024200808a0001222004283000214820004c00801280010482090114102043000090a100041440010490102a04000a11000282008094000824201008c0044214020084880014240004a2000122800045000411210003082000a80800288200052), (10,0x803400800c802103101000c100023020004a800102880040a108002822000940)]),
(59532722191888, [(30,0x4002140400830000948008051000814080044c080012820004881001212000450004110800842808010504002c00200a801002840040a0810024200108c008022200108508002122000540008130050048804011400084490000a80020288002052), (10,0x13400100c400023020002a40008282000492000224404209080102300040888)]),
(29193464457364, [(30,0x4020a0004540001148200051008094100804c02009222010482020110800243080010a040042208010504004122000b000802a00400a2010028420009400042284200888008214080084802015000084c00101221000450a0011280003080400a2), (14,0xb400040c402003020200a806002900400a200042840400a08008248008090800822800028880082140002830)]),
(9930968998939, [(30,0x20a140400828400148000250800114080804c04001210002450000910880043020010a000841440090482022c00880a802402880008a0804025008008c02002280180888400214080054002014208004c0600128004045080011201002a0042052), (12,0x83200002c40002b040002a800012880400a10400282010094001024800029080402300800888)]),
(75016570708383, [(30,0x10144200050810014100084c000412804004880201210040450040110820043080010a02004122000a80c102880100a10820282001094100024280008c00042220100850400212010054000214240004c1000128800048800211480003080020a8), (14,0x103081400c104003020008a800082900100a20100284000ca080102480002908000a28040088821020c0040540)]),
(58962025987488, [(30,0x4023000408a0002222200085000420a0200510002142010050440012804004880401212000482804110801042808010480042c08000a808002880008a080102500c0090800423080008a0104222001085000421200104a040012220004480040c2), (7,0x10c400013080004c101002840002a080502500080910)]),
(62947902773537, [(30,0x420a0002540040144020050800414100105020021300808488400121080048200210c020042810010501004122000a800042840400a080142504000908800228200088a0102140040848a0014201004a020012200804500100c200402a04000a2), (14,0x43400800c808003042800c080802900200a200042840004a082002500500920100a4400409080142300080850)]),
(71204418683043, [(30,0x4244001090880023000808a01002140020828000948004050820014100044c0000921010043000410881004140200b004002a00100a20002284100094008024280008a00102141000540002122008045280011200803081000a81080288400052), (6,0x2003401800c800803080002a401002820080920)]),
(79904992563748, [(30,0x13020800a402002880800a10002250040091084023010008a02002140900830000a0a0020540088144000250800094108004a0040122000248280010880104120400b020002880020a10020230040050801013000404a08001148000448080052), (3,0x40d000013200002c20)]),
(54709470370089, [(6,0x4308200054000092200044308000b00002222)]),
(50647364514988, [(24,0x43400802c800103040100a102002440004828080150000251000214090004a004010480802c00800a800042880010a0800224210008c0040222008054080012800084480800c20080288004052)]),
(41389427228974, [(22,0x403400100c800403042000c080012840400a08010244008090808023010008280011420400502002128020045020010882004141000a2000228202009400802140200308400052)]),
(12801863436850, [(17,0x4c808003041000a10040228002054050014084004c0020122200045000410a100028800208a0004222080084804013000804a0008052)]),
(56806766315059, [(19,0x400c800803080020c084002900010a1000224404008c0000a28000250420014080404428000b000042840010a0820025000408884002124000540080122)]),
(44339711578297, [(9,0x8c80000b080010910008144001050804011400024420101088100212)]),
(65428509723336, [(17,0x10c800403080200c1080028801008300011500200450001110800842208010500202888000a08040228400088840021201005420000a2)]),
(110540480877131, [(10,0x23200100c1010020c000254020014080024c020012810004220401050008142)]),
(61616509769810, [(4,0x803080008a400081408800288)]),
(41890239353683, [(3,0x10008300021408080288)]),
(12493087320669, [(7,0x1000c20000b04001092000094088004500011089000142)]),
(67970141428838, [(3,0x45201001108040282)]),
(9475868077415, [(3,0x200c200022820800450)])]

private def part0 : List Nat × StartCommands :=
  ([4178, 4258, 4264, 4290, 4370, 4372],[.inr [.inr [(40,0x0)], .inr [(38,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4386, 4392, 4400, 4418, 4432, 4626],[.inr [.inr [(39,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(36,0x0)], .inr [(38,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4648, 4656, 4674, 4688],[.inr [.inr [(37,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4800, 5138],[.inr [.inr [(28,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(30,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5140, 5154, 5160, 5168, 5186, 5200],[.inr [.inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5280, 5312, 5378],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6192, 6224, 6280, 6304, 6336, 6408],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4172] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4172] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4172] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4172] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4172] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4172] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4172] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4172] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4172] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4172] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 768, 4172] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4172] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4172] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart218

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart224

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66357564905472, [(30,0x41500140520040144010050824014100024882001140002448804111010043004010a0104414001104810040c0010a804102840008942400248002091040023020108880602120100832000150001051010013004004a0100114808044810010c), (16,0x803200200c100102a00020a400402880100a1084028200a0940004248200091002024220408a000122200208500082120400830)]),
(5008505013635, [(30,0x822800908880402140100540000948200051000114210004a0100121280045002210a0080422802104800c40c0020a800082880020a11000248021091180023008008882002140100830020150480052002014440004c0200128220044801010c), (11,0x8d000803200a00c400803080080a808002900800a2000428400209400032480008908)]),
(10193495825412, [(30,0x402120400830000a0a020052000094402005080041410010502000928040045008810a0022422010105080041202010300102a02000a2000228402009402002481240889000214108084a04020c008052000213008004a20001225000450002112), (14,0x23200400c400083080008c10000b021000a208082840820940400248080091020024201008a0100a222000850)]),
(28053980982024, [(30,0x480142104050440014084004a01001220040484080114004044400210c0010428080105020041200210302002a00080a220002844000941000248400891008023040088a0200222400085300021240008303001481000488020114040044820010c), (16,0x83400020c802003101000a808022900400a20100282004092024024408408a0400222010084800220c10005404001481000510)]),
(88395865917961, [(30,0x18024408009080802280200850010212060083002020a004054001014400505040501408002488040121008044804010a00044220100a8014025001009110002300100850040212020083021015008005102081300040488200114002044840010c), (9,0x800d000013080002c080032a01000a400022880008a080802500200920)]),
(28261472611210, [(30,0x1022802008880012120010828040148020051000214100024a040012208004502001110010414002104900040c4100a80002284000892004024404008c10402220080852000212001083044014480004c08001280100488020114080044808010c), (9,0x200c808003102000c108023020840a800182880002a100202500020920)]),
(23780177601931, [(30,0x2014804005088001410002502010128080048801012110004500011120080422200104802040c0800a800102880008a1020025004009200022300080888800214001084810020c240054008014810005100081289000488180114004044804010c), (13,0x20d000803200004c400803080010a808002900006a080082502000920800228004085020020c0800540)]),
(79255763950094, [(30,0x8024200048a0002212004083002020a002852002014202004a0090114004844400810c100041440010480102a00200a2100028400109420002480200910004230010085088021200108308001480040511000128001048a000114001044810010c), (10,0x2803400800c800103101000c100023021004a800102880040a108002822000940)]),
(40204552153489, [(30,0x1214200084800820a0208540004144020050400094080404a01001220400484001112000844440010c0010428100105040041290010310002a00800a20040284200094020024402008c0080222080084800820c04085200021300020488020114), (14,0x1003200008c401203040400c080402a00040a400402882000a10042282200094040024820009088002280400888)]),
(27357764682517, [(30,0x28021408008300401500040520018144000850401014082004a000812201004840201140c00448008111010043000210308002a00200a20c002840100940080248400091040023010008a0002222002084a0001480400510800122008044820010c), (9,0x1000c400803080100a80000a900008a10900248001091000624200488a0)]),
(66383821618328, [(30,0x120c04005201001440400508c00141200450210012804004884001210040448010111040443000410a008041400110304002880200a1000825010008c242022800808880082148000831000150002052080014410004c1400128210045000810c), (12,0x13200040c400803080004a400042880010a1001028200029100022280020888000a140a00848)]),
(106257493842335, [(19,0x40c201003040020a40000a50020088800814820005080081408400488001121000844800211101004120040a2020024802009101002300100850800144)]),
(35858985092259, [(30,0x800222004085001020c0004828010150004252002014200405020801280080488000921000844404010c0100414200104a00040c2000a20202284100094020024880008a0100222480085001020c10005401001440008488020114080044900010c), (11,0x800d002013200002c400803080200a80000a900200a10200250008092000424200808a0)]),
(20697996143654, [(30,0x202900002a10400250000290804021200108281001480200510004142001050400414090004a001012120004500201120200430040104840040c0840a20010284100092040024440008a002021402008491001504000510400128100048a000114), (3,0x800d001003040880c08)]),
(6191349301800, [(26,0x803400200c204203040040c080012a000089400402440100908800228100088800221220008300011480080502020121100045001010a1000414040104810024402008a001021200204c0020128020044820810c)]),
(55619866571948, [(14,0x43400040c10002302080091000120a040054000214090004a00021110100412004092080021400084c0800128)]),
(67777572208942, [(30,0x402420400888100214010083004020a000851000114200084a001012100084480041110080430200108820041408010480082a01000a200022841000940008248020091080023008008881002140400830200148200051010013001004a220010c), (10,0x403402000c800403080100c108403020400a800012840400a080402480040910)]),
(39674175047983, [(30,0x1002a00002a2080028400049200012280002888000a14001084802020c001082800215000045080009410004488040121000444810011104804220081050004284004094000424400408c000822800408500102120008540400144001044808010c), (4,0x1003400200c800403101000c10)]),
(109558886386226, [(8,0x8003040800828008150020050800412800202280040520040130)]),
(64164891656757, [(14,0x2003040008c08800250000292000121400204a00801110080414002103001022808008880401500800520800130)]),
(28270582274872, [(12,0x1003020800940800244040090800214404004504001110002422080094000a2280080520100114)]),
(17951432511673, [(9,0x2c2001029020008480401500840422000905200040c02008a0040130)]),
(100612881812168, [(8,0x803042000c08200290000454000091100084220401050040228)]),
(70755529078866, [(3,0x8054000410c2000128)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4420, 4424, 4432, 4620, 4626, 4628],[.inr [.inr [(38,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(31,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(19,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4676, 4680, 4688],[.inr [.inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4740, 4744, 4768, 5132, 5138, 5140],[.inr [.inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5188, 5192, 5200],[.inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5378, 5380, 5384],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6192, 6216],[.inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6224, 6280, 6304, 6408, 6416, 6432],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6720, 6784],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4290] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4290] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4290] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4290] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4290] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4290] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4290] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4290] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4290] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4290] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4290] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4290] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart224

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart251

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(22239661367296, [(24,0x803040010a20840282002094080224400809080102280004888100212041083000420a0008520040142090050400092200204822041140002448004111001044204010a0004414001104810040c)]),
(63777095040386, [(23,0x800d000103100040c200103040010c080102880440a1020024400809080022220040850020212005083005014100085028101220200484010114004044201010c08104280101088004412)]),
(71286544499203, [(27,0x1000c802003100200c20a002881010a101002820008920400244000890810422201008504002120004830048150000252080014404005040081280400484004120a000450001112000244280010c2000414800104800440c)]),
(94305059525636, [(27,0x400c400083080008c10000b022020a1000825001008a010022220108500402120400830000a0a02005400801480012510020142001050402012200044840009208400450080112000444400810a0020422010105008040c)]),
(30256319015688, [(24,0x83100020c200403040004a08002250004092000424408408a0001222010084804220c00105204001441200508410141100050210012200404840401208900448010111020044204010c0100414)]),
(79595746363913, [(27,0x800d000013080002c080022880008a0820025008009200802440200908080222004084810020c00808280101500040510004141004050200112809004844001208800450020112080044420010c01004280011088800414)]),
(55101276892042, [(24,0x203402000c408203042008c080102880002a10002282004092002024400408a0002222000484800420a01005200201440008504000928002048800812088004500201088400414002104908040c)]),
(32575465594251, [(25,0x20d000013100200c200803022000a10000a8220009108002422000888002214080083020015000805201001420002502010128080048801012110004500011120120442020108a000414200104a02040c)]),
(31408459131281, [(28,0x1003200008c400203040400c080402882000a10042282100092080024220008a0001214002084800820a0008540004144020050400094080404a010012204004843001208004448002111100043000410a0400414100104a40040c)]),
(52906226629784, [(22,0x403200040c40000b040010a20210282008092001024400088a0800214020084800120c0200520100144001050810012800084820101120040444002110808043000410a0080414)]),
(57209679035808, [(15,0x410a100102500100920010228002085000420a0008508008128010048408011400104440041108020430080104840040c)]),
(53451171136675, [(19,0x800d006013200200c2001028408009400042422000888008212004083000120a000252002014202004a0001120800844404010c0100414200104a00040c)]),
(79341487785509, [(13,0x20d000012480020910002214000884802020a2000540400122004044808011080044280009088010414)]),
(73521679336359, [(22,0x400b400480c8002025002009200802440200908000a28004085000420c0080828080141200048802012108004820021120004444001110800843001010a1000422002105020040c)]),
(71062669558312, [(16,0x803400200c200103020080a20100284000894004024401009088002280040850100150080051002014090004500009110100412)]),
(107503610894633, [(8,0x803400200c08040282008094001020a00205100041108004430)]),
(59443155543212, [(14,0x2003200040c10001288100094000120a002054000214090004a0800122004045040010a0080414040104a00040c)]),
(50185520251182, [(17,0x100d000403200100c100012840400a08030244008090800214400045080101410400502080114000844800411100804302001088200412)]),
(46492551942832, [(9,0x100d000403020008a2080024800088a001014200024840011108040430)]),
(4005771987506, [(6,0x13200200c4000224408009080402280020540)]),
(73819978138165, [(6,0x213200100a0880025010008480401440004450)]),
(57844116347704, [(6,0x403400004a2040022800088500021420002422)]),
(35543618621625, [(5,0x8c8020028820008480401500040422)]),
(54048749325258, [(3,0x20c8040020c0004502)]),
(38297103145559, [(3,0x109200021420004422)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5256, 5280, 5378, 5380, 5384, 5392],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6280, 6304, 6408, 6416, 6432, 6464],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part6 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4800] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4800] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4800] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4800] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4800] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4800] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4800] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4800] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4800] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart251

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart265

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66357548128256, [(16,0x203400008c100102a00100a100402820020940004248200091002024200208c0001222002085000821200088300041500800504)]),
(40500252475907, [(18,0x23400800c404003041000a808002902800a20404284000c92040024400089081042220100850400212000483004015010005100011421000502)]),
(76500274697220, [(17,0x8d001003100022c080012a00004a40808284082094020024800108c010022200108500402120400830000a0a00205400009440010504)]),
(80830539082504, [(16,0x2003100010c104002a00008a40100282004092024024410008c0400222010084800220c100054040014402005080101411000502)]),
(70793227667977, [(19,0x1000c40000b020004a804002900008a20080284080092008024402009084002300040888010212040083002020a004054001014410005080011410040502)]),
(3419364993930, [(7,0x2080c100102a00040a20020230000484800420a0008504)]),
(50167651474827, [(10,0x13100200c080202880002a08010214200082820015004005088001410002502)]),
(70459670960654, [(13,0x800d004003040008c080012a00040a200102842000940800230000283002020a20005400081440080508)]),
(40213197924753, [(6,0x203040040a4004028804008280011420002502)]),
(37423150189076, [(3,0x40c100202420004502)]),
(79535078390936, [(13,0x2c102003020040a800042880010a100102820080940008222000483001020a20005102001410004502)]),
(54151902015777, [(3,0x80094000120a0200508)]),
(20367166069671, [(3,0x2009402002220002508)]),
(23797257863470, [(3,0x400a080402500004508)]),
(37647763571253, [(3,0x100a080012142000510)])]

private def part0 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5440, 6184],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6336, 6408],[.inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7232, 7424],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5280] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5280] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5280] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5280] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5280] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5280] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart265

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart317

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(14680526624768, [(14,0x424801408a0008214002084800415000405202001410800450804111001044200110500102841000920008244)]),
(50681776848258, [(20,0x10310020094000424800048c00022280040850040150002052005014110004c0020128020048401011400104280800d000083040008b001002840080920080244)]),
(79790891768580, [(18,0x1003100020c20008250080092000423001008a004021200044841001140004444200110820043000810a0040414a000b008002840200940200244)]),
(35578269936774, [(15,0x8094020024800048c00202280004850008212000852000414100804841041140400448002110900040c0800a10048244)]),
(47418872292747, [(19,0x4c4000824801008a0010214080054002014800804a00101211000450001112012044210010a002040c4000d002003048000b000022840800940100248)]),
(90369245207312, [(17,0x100c40000b0800408c0010228200085000094800044c0800128001044200210a020041480010304002c00400a101002500200920002244)]),
(58417092798865, [(19,0x8c4004025010009200102300020848080150020050410013000404a0002114000844250010c040041400110301003400008c100102c00010a10200244)]),
(57780766787604, [(17,0x40c4000824800208a0008214000452002013000104840201120002430080105020040c0100d008002c00400a108002500040922000244)]),
(35343599949210, [(16,0x403102000c2010024800408c0001228008085000215008004c0400128000248402011080044140030c102002504000920200244)]),
(6153804423582, [(13,0x4092002021400048480041480200504008130000244400410a080040c0040d002002848000940004248)]),
(10162967173535, [(15,0x1000c4001030820008c0000a2800208500081480400504004128000844800211102004141800c100402841000940080244)]),
(12782537489568, [(9,0x4094008024801005044001280010444004110a0003044040940200248)]),
(62970161136803, [(12,0x4025008008c000821200025202001300002484002112000844404010500803400200b00200248)]),
(39222892108068, [(7,0x8085080012804004440009030c003040800b00080250)]),
(32612243605029, [(4,0xa5000404480100c10100250)]),
(35328573670696, [(6,0x100141000244400210c00403048000920100244)]),
(1654682491049, [(10,0xa5000105408001410004448002110800443000090310002c00080920020244)]),
(3310557542954, [(5,0x294008014801004c00009030010250)]),
(21723954301357, [(11,0x208c020022800048480009500002504800128002044800410c08003404000941000248)]),
(32196759163568, [(3,0x404300080c10002250)]),
(11908235854902, [(5,0x484800414800044840020c11000250)]),
(18374308125496, [(3,0x88480041110100304)])]

private def part0 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4740, 4744, 4800],[.inr [.inl 463, .inl 463, .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc1dc000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc0000001dc000000)], .inr [(24,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc0001dc0001dc000000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc0000001dc)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(21,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(35,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0000000000000000001dc000009)], .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc1dc0000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc1dc000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0000001dc000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc000)], .inr [(22,0x1dc1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(21,0x1dc1dc1dc1dc0000001dc1dc0000001dc1dc1dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0001dc1dc1dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0001dc1dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(35,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0000000000000000001dc000009)], .inl 463, .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc1dc0000001dc0001dc0000000000001dc0001dc000)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inr [(24,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc000000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc1dc1dc0001dc0001dc0000001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0001dc1dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(34,0x1dc1dc0001dc1dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0001dc0000001dc1dc0000000000000000000001dc000)], .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inl 463, .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc0001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inr [(14,0x1dc1dc1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(34,0x1dc1dc0001dc1dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc1dc0001dc0001dc0000000000000000000001dc000)], .inl 463, .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc0001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc0001dc1dc000000000)], .inl 463, .inl 463, .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc0000001dc000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0001dc0001dc1dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc1dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0001dc1dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc0000001dc1dc)], .inr [(13,0x1dc1dc1dc1dc0001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc0001dc0001dc1dc)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463]])
private def part1 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4928, 5132, 5138],[.inr [.inr [(27,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc0000001dc1dc0000001dc)], .inl 463, .inl 463, .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc0001dc000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc)], .inr [(21,0x1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0001dc0001dc)], .inl 463, .inr [(21,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc1dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inr [(25,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc1dc0000001dc)], .inl 463, .inl 463, .inr [(22,0x1dc1dc1dc1dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc0000001dc000)], .inr [(22,0x1dc1dc1dc1dc1dc0001dc1dc0001dc1dc0000001dc1dc0001dc1dc1dc1dc1dc1dc)], .inr [(20,0x1dc1dc1dc1dc0001dc1dc0000001dc0001dc1dc0001dc0001dc0000001dc)], .inr [(21,0x1dc1dc1dc1dc0001dc1dc0000001dc0001dc1dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0001dc1dc1dc0001dc1dc0000001dc0000001dc1dc0001dc1dc1dc)], .inl 463, .inl 463, .inr [(18,0x1dc1dc1dc1dc0001dc1dc0001dc0000001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0001dc1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inr [(8,0x1dc1dc1dc1dc0001dc0001dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(18,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc1dc0001dc000)], .inr [(17,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc)], .inl 463, .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inr [(7,0x1dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([5140, 5160, 5168, 5186, 5188, 5192],[.inr [.inl 463, .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc1dc0001dc0001dc)], .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0001dc1dc0001dc0001dc)], .inl 463, .inl 463, .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc0001dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inr [(18,0x1dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(15,0x1dc1dc1dc1dc0000001dc1dc0000001dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part3 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5280, 5312],[.inr [.inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc0001dc1dc0000001dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inr [(13,0x1dc1dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part4 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part5 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part6 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 7176],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part7 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4642] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4642] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4642] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart317

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart391

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(10454270384128, [(14,0x803400100510040142080050404012400204880081210020482200114001044400411080084244001088004412)]),
(75394680717827, [(13,0x1000c80080310012054000094800045084001240020488100121001048280011400024428001052000412)]),
(32781800330244, [(16,0x1003100020c20002304020052000494400805080041410200490020122000448400092080404500011110020428008108808040c)]),
(782922450437, [(15,0xc0d00000b10040051041014100204900011220040482002112100044400211080404282001090180422400105008040c)]),
(99184805481354, [(15,0x200c808003102000c1004015001005200011408400490008122000448220011102004240011088010414002104900040c)]),
(26713281567246, [(8,0x2003200800c20020142020048808012080024280801089000414)]),
(82078402349842, [(9,0x4d00001308001050202012200404840209140800424008104800240c)]),
(72370204907673, [(9,0x100c8020030800205400801408080484004110840042202010500a040c)]),
(62235156451743, [(8,0x8014404005040101408004484080114204044880010a0100412)]),
(59619871469857, [(9,0x25400041409000490002112000244408010a04004240401050100412)]),
(46462366093858, [(11,0x200d0004032010005208001440010502008122000848400111400044480201108200424)]),
(44914923865251, [(13,0x800d000013200002c40000948008050800112400044820021140008444004110a000424200104a00040c)]),
(107583071557801, [(11,0x2000d000043080200c108001500110484001112000844200090a0010422040105000240c)]),
(24068092592430, [(3,0x100c800011120200414)]),
(92142660111794, [(6,0x13200020540040120880044400410a0200424)]),
(4204179555123, [(3,0x805200101108008414)]),
(111738046635188, [(4,0x20014802004820021122000412)]),
(11274516890165, [(7,0x80c8004014820005108001240008448020105000840c)]),
(110205919863744, [(3,0x2c800401441000444)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5160],[.inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00018c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c00018c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5256, 5264, 5378, 5380, 5384, 5392],[.inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c00018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6216, 6224, 6280],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([6288, 6408, 6416, 6432, 6464, 6664],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part5 : List Nat × StartCommands :=
  ([6672, 6720, 7176, 7184, 7200, 7232],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4768] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4768] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4768] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4768] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4768] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4768] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4768] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4768] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4768] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart391

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart402

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383])
private def part1 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6288, 6304, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7200, 7232],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([7424],[.inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5250] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5250] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5250] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5250] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 5250] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5250] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5250] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart402

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart414

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(63586515852292, [(30,0x9208040450200110802042800810880044140820d020003200020c410003080020c10008302020094100024201008a001222400408890002140180508200128800049004012240004500080d000203080080a800082880080940030248008052), (18,0x23200408c400083082008c10000b021000a208092840820940400248080091020024200108c0050228040088880013002004904001220004484)]),
(90770674583045, [(30,0x202480100908400230111089001021400884c00a01280020490008122008048400211080804248000d004003200020c404003080008c080c025001008a0008224080054020014200404a001012400084881000d000403080880a40800288100094), (4,0xb080004c080402880080940)]),
(59075267279119, [(30,0x8224101088800421400084c00021220200484004114004044208010a0100424800108a0103200080c204003040800c0800825010009080102244040889000214004054000214200204a040011440003404000c202002890000940008248010052), (12,0x83200800c402003080200c102003020080b000012900090a20400282020491080023004048a0)]),
(55647974604304, [(30,0x18222100085000113020004a002012420004881001210020482800114001044200210a00024240200c800203108080c2002030414009080082240100888004214200054010012200804520000d040002a10000a400202880200940200248002052), (11,0x100c400023020002b00100a900020a10008282000492000a24404209080102300020890)]),
(27198452148372, [(30,0xa4400809080082280a00890080a2200208500201300800488004120808044280010a00024240100d000103200800c402003080100c1004230220009400042280008888020150008849001012200103420000c200082a00600a40100288080094), (8,0x103100102c20000b040800c086002900010a101002820022920)]),
(81411108378777, [(30,0x82240020888000a140100490400122200048480012080404500041108004428110108a0003400040c810003100140c1001030201009420002420020890004150040050a0001280040490010122400030a0400a800402900080a20008250040052), (11,0x100c800043100040c208003040410b000202900050a20020282101092080024400108a0)]),
(54097975514528, [(25,0x10c400013040010a10000a82004094002024400208c0800224010088800821410204a000810902003402000c101003020040941000228400054100012810004900040d000103080020a20080250400092)]),
(19487123593633, [(21,0x800c800802c00800a200802840004a082002500100920010242008085010010901004148000c2000230220008a0020150040050800212400082a04000a2a000250200092)]),
(63540825264674, [(26,0x403200210a10004282000894001024202008c00012240004888002128000445040010a040042210010500203400800c400403084000c11000302010094100024240005090000c280002900100940008248040052)]),
(81454768558628, [(16,0x2003200400c100202c00800a400402840008940000a48020090804022424004a00008c4000422801003400800a80040250080052)]),
(54703436339369, [(15,0x2000c200803040800b000042900010a200022440100414004090a008228200050880012800804900080a4000824a000052)]),
(56959857998126, [(3,0x4b0000212801000c2)]),
(111480996416459, [(12,0x43080400a2000828400209400041280040482010114001030400088a01001282000290004092)]),
(64013103945810, [(12,0x1003200008a401002880200908020128004032010408a001012201003402000c20020290004092)]),
(63585434538453, [(7,0x20c1000228810008c000105090000d000402a00200a4)]),
(81472235708632, [(3,0x1000c10000a5008000a4)]),
(47920200684644, [(3,0x800c800200d002000d0)]),
(48765223593207, [(3,0x894002003084000a8)])]

private def part0 : List Nat × StartCommands :=
  ([4178, 4242, 4244, 4258, 4260, 4264],[.inr [.inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(28,0x18c000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000018000000)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 11],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000)], .inr [(33,0x18c000000000000000000000000000000000000000000000)], .inr [(31,0x0)], .inr [(31,0x18c000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000)], .inr [(24,0x18c000000000000000000)], .inr [(22,0x18c000000000000)], .inr [(22,0x18c000000000000)], .inr [(20,0x0)], .inr [(21,0x18c000000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c00000000000000000002800000000000000000000000000000001c000000000000018), (1,0x0)], .inr [(40,0x2800000000000000000000000000000001c000000000000018000)], .inr [(40,0x18c00000000000000000002800000000000000000000000000000001c000000000000018), (1,0x0)], .inl 11, .inr [(37,0x18c00000000000000000000000002800000000000000000000000001c000)], .inr [(38,0x18c00000000000000000000000002800000000000000000000000001c000000)], .inr [(36,0x2800000000000000000000000001c000000)], .inr [(36,0x18c00000000000000000000000002800000000000000000000000001c)], .inr [(34,0x18c00000000000000000000000002800000000000000000000000001c)], .inl 15, .inr [(32,0x18c000000000000000000000000028000000000000000)], .inr [(33,0x18c000000000000000000000000028000000000000000000)], .inr [(31,0x28000000000000000000)], .inr [(31,0x18c000000000000000000000000028000000000000)], .inr [(29,0x18c000000000000000000000000028000000000000)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inl 27, .inr [(21,0x18c000000000)], .inr [(23,0x18c000000000000000)], .inr [(20,0x0)], .inr [(20,0x18c000000)], .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x18c00000000000000000002800000000000000000000000000000001c000000000000018)], .inl 11, .inl 11, .inr [(38,0x18c00000000000000000000000002800000000000000000000000001c000000)], .inr [(36,0x2800000000000000000000000001c000000)], .inr [(36,0x18c00000000000000000000000002800000000000000000000000001c)], .inr [(34,0x18c00000000000000000000000002800000000000000000000000001c)], .inl 15, .inl 15, .inr [(33,0x18c000000000000000000000000028000000000000000000)], .inr [(31,0x28000000000000000000)], .inr [(31,0x18c000000000000000000000000028000000000000)], .inr [(29,0x18c000000000000000000000000028000000000000)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inl 27, .inl 27, .inr [(23,0x18c000000000000000)], .inr [(21,0x0)], .inr [(21,0x18c000000000)], .inr [(18,0x18c000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c00000000000000000002800000000000000000000000000001c01c000000000018018), (1,0x0)], .inr [(39,0x18c00000000000002802802800000000000000000000000000000001c000000000000018)], .inl 11, .inl 11, .inl 11, .inr [(36,0x2800000000000000000001c01c01c000000)], .inr [(36,0x18c00000000000000000000000002800000000000000000001c01c01c)], .inr [(34,0x18c00000000000000000000002802800000000000000000000000001c)], .inl 15, .inl 15, .inl 15, .inr [(31,0x28000028000000000000000000)], .inr [(31,0x18c000000000000000000000000028000000000000)], .inr [(29,0x18c000000000000000000000000028000000000000)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000028028028)], .inr [(26,0x18c000000000000000000000000000028)], .inl 27, .inl 27, .inl 27, .inr [(21,0x0)], .inr [(20,0x18c000000)], .inr [(18,0x18c000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x2800002802800000000000000000000000001c01c01c000000000018018)], .inr [(37,0x2802802800000000000000000000000000000001c000000000000018)], .inl 11, .inl 11, .inl 11, .inl 11, .inr [(34,0x2800000000000000000000000001c)], .inr [(32,0x2800000000000000000000000001c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x28000000000000)], .inr [(27,0x28000000028000000000000)], .inr [(26,0x28)], .inr [(26,0x28)], .inr [(24,0x28)], .inr [(24,0x28)], .inr [(24,0x28)], .inr [(24,0x28000000028)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4290, 4304, 4370, 4372, 4386, 4388],[.inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(34,0x18c00000000000000000000002802800000000000000000000000001c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x18c000000000000000000000000028000000000000)], .inr [(28,0x18c000000000000000000000000028028)], .inr [(28,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c000000000)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(26,0x18c000000000000000000000000000028)], .inr [(26,0x18c000000000000000000000000000028)], .inr [(24,0x18c000000000000000000000000000028)], .inr [(24,0x18c000000000000000000000028028028)], .inr [(24,0x18c000000000000000000000000000028)], .inr [(24,0x18c000000000000000000000000000028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part2 : List Nat × StartCommands :=
  ([4392, 4418, 4432, 4626, 4628, 4642],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4644, 4648, 4674, 4688, 4866, 4868],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(18,0x18c)], .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x2800000000000000000000000000000000018c)], .inr [(16,0x18c)], .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(18,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inr [(16,0x18c)], .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4872, 4880, 4896, 4928, 5138, 5140],[.inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(14,0x3)], .inr [(14,0x18c)], .inr [(14,0x2800000000000000000000000000000000018c)], .inr [(14,0x18c)], .inl 383, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(14,0x18c)], .inr [(14,0x18c)], .inr [(14,0x18c)], .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(14,0x1800000000000000000000000000000000018c)], .inr [(14,0x18c)], .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x28)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(14,0x18c)], .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inl 11,
  .inl 11])
private def part5 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5186, 5200, 5250],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part6 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5280, 5312, 6184],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6304, 6336, 6408],[.inr [.inr [(4,0x0)], .inr [(4,0x18)], .inl 11, .inl 11, .inl 15, .inl 15, .inr [(3,0x0)], .inl 11, .inl 11, .inl 11],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 27, .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inr [(4,0x1c)], .inl 15, .inl 15, .inr [(2,0x0)], .inr [(3,0x0)], .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inr [(3,0x0)], .inl 27, .inl 27, .inl 27],
  .inl 11])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 15,
  .inl 15,
  .inl 15])
private def part9 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inl 15,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inr []],
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part10 : List Nat × StartCommands :=
  ([7296],[.inl 11])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 640, 1280, 4172] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4172] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4172] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart414

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart435

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(38154687131648, [(30,0x424820009108002301000890002214000449020812220804840081208800450004112201044404411090804220800c400203080080c0a0102880040a1001028288008a08042228000541000148080051000414248004a040012240003420000c2), (4,0x803040100b000102a00008a10)]),
(92086751222788, [(30,0x1284082094040024800408c0004214020049002012210004840009208040450001111080044208810a00204220020c410803040020c088002880600a100402281200888080150009052006014208004a00c012202003401000c800203120000c2), (6,0x23200010c400083080008c100402a01100a20)]),
(108732630630533, [(29,0x2c2004028810008c0044224004085000a13000204900081220080482003112100844400211080044281000c800083104000c200023020210a400082880020a1004828201208a00082220810540020144080050801012840084880100c2)]),
(35370769328134, [(30,0x4002880080a10021250080092004024410008c0800224000885010013000084881041140020448100111040844240010a00104220010c804003101800c204003041000c0820028400088a0080148800051008014200204880020d000203208000c4), (3,0x300c800023041000a80)]),
(36683779758856, [(30,0x4003200800c40000ac00008a801002880008a100402480902910006224001085008012400804880009208004450200112004044408011090004228000c800203080040c1000a2908000a1000828200088a0100148001051040012200483100200c2)]),
(2768462055945, [(30,0x22880400a10200248040091008022404008500801240100484400120808044800211102004420c010a00044220800c802103080800c100402900100a100442824000888010150001051010014240004a001012220003408000c800203108000c2), (4,0x8003200204c200802c0000ca80)]),
(91949530418058, [(30,0x103082000c100102c00200a80000a840004940020230004289000812400204880081210020482080112020044208010a02004220100c802003100010c100023021000a200102284800888200150100051040014280004a10000d004083220000c4), (2,0x803202000c40)]),
(64116263387667, [(27,0x2c40200304010094002024400808c001012400404840101208010448080111020044200410a00084220010c804003100100c202003040010a2040028240008a040015040004a008012202003400200c800203104000c2)]),
(10632465824149, [(22,0x103201000c400803080080c101002c00080920100244002048802011408004280020c400082900800a08410228008088a000148040051010014201004880100d000403200800c2)]),
(112462382441624, [(19,0x200c200013040010b000102a00004a10000a4408404c000410a00403102000c100402880100a1004028201008a0020222000851000214204004a0002122)]),
(72992975100057, [(21,0x10c400103082000c101202c00010a8000424801004c0040121004045001010880043100100c104002900100a2001028204008a0040222020054000814880004a08000c4)]),
(10690756745513, [(23,0x4c808003100200c20004288208094080024800804c00401210004482001112200042802010880203040010c080802908000a20200228000888a00014820004a010012200103200100c4)]),
(39780023295148, [(19,0x2c800053080100a20040284180094020024400808c008022408004c000111400803200008c400103080010a20004282080088802014802004a00800c2)]),
(100748333121838, [(3,0x20c200012c002008c0)]),
(73366168091312, [(10,0x202c00008920001230080048400811400044222000c800203040080c08040290)]),
(61996722914099, [(6,0x2250004045001011088003080200a400020c2)]),
(20916718469685, [(10,0x13202000940010230020048400211202004442000c800802900200a20200148)]),
(88090404341945, [(3,0x100c400400c80002284)]),
(108580276558654, [(4,0x425001004880100a40010282)]),
(75938180641101, [(3,0x809400401300002290)]),
(109786497287649, [(7,0x800c4000428400024c01000c200022222000540080142)])]

private def part0 : List Nat × StartCommands :=
  ([4172, 4178, 4236, 4242, 4290, 4292],[.inl 17,
  .inl 17,
  .inl 39,
  .inl 39,
  .inr [.inl 75, .inl 75, .inr [(39,0x1ea0000000000001c20000001d80001b400019e18c00000000000000000000006a06a000000000000000000000042042000000000)], .inr [(36,0x1ea0000000000001c20000000001b400019e00000000000000000000006a06a000000000000000000000042042000000)], .inr [(38,0x1ea0000000000001c20000001d80001b400019e18c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20000000001b400018c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20001d80001b419e18c00000000000000000000006a06a000000000000000000000000000042042)], .inl 53, .inl 53, .inr [(33,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000006a06a000000000000000000)], .inr [(30,0x1ea0000000000000000001d80001b400019e00000000000000000000006a06a000000000000000)], .inr [(31,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000006a06a000000000000)], .inr [(29,0x1ea0000000000000000001d800000019e18c00000000000000000000006a06a000000000000)], .inr [(29,0x1ea0000001c20000000001d81b400019e18c00000000000000000000006a06a000000000000)], .inr [(28,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000000006a06a)], .inr [(28,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000000000000000000001b400019e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(24,0x1ea0000000000001c20000000001d80001b400019e18c000000000000000000)], .inr [(20,0x1c20000000001d80001b400019e000000000000)], .inr [(20,0x1ea0000000000001c20000000001d80001b400019e18c000000)], .inr [(18,0x1c20000000001d80001b400018c000000)], .inr [(18,0x1ea0000000000001c20000000001d80001b419e18c000000)], .inr [(18,0x1ea0000000000001c20000000001d80001b400019e18c)], .inr [(16,0x1c20000000001d800000019e18c)], .inr [(16,0x1ea0000000000001c20000000001d81b400019e18c)], .inl 383, .inl 401, .inr [(10,0x1ea00000000019e0001d81b4)], .inl 423, .inr [(9,0x1ea0000001c20000001b4)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 75, .inl 75, .inr [(38,0x1ea0000000000001c20000001d80001b400019e18c00000000000000000000006a06a000000000000000000000042042000000)], .inr [(36,0x1ea0000000000001c20000000001b400019e00000000000000000000006a06a000000000000000000000042042000000)], .inr [(38,0x1ea0000000000001c20000001d80001b400019e18c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20000000001b400018c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20001d80001b419e18c00000000000000000000006a06a000000000000000000000000000042042)], .inl 53, .inl 53, .inr [(32,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000006a06a000000000000000)], .inr [(30,0x1ea0000000000000000001d80001b400019e00000000000000000000006a06a000000000000000)], .inr [(31,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000006a06a000000000000)], .inr [(29,0x1ea0000000000000000001d800000019e18c00000000000000000000006a06a000000000000)], .inr [(29,0x1ea0000001c20000000001d81b400019e18c00000000000000000000006a06a000000000000)], .inr [(28,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000000006a06a)], .inr [(28,0x1ea0000000001c20000000001d80001b400019e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000000000000000000001b400019e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(22,0x1ea0000000000001c20000000001d80001b400019e18c000000000000)], .inr [(20,0x1c20000000001d80001b400019e000000000000)], .inr [(20,0x1ea0000000000001c20000000001d80001b400019e18c000000)], .inr [(18,0x1c20000000001d80001b400018c000000)], .inr [(18,0x1ea0000000000001c20000000001d80001b419e18c000000)], .inr [(18,0x1ea0000000000001c20000000001d80001b400019e18c)], .inr [(16,0x1c20000000001d800000019e18c)], .inr [(16,0x1ea0000000000001c20000000001d81b400019e18c)], .inl 383, .inl 401, .inr [(10,0x1ea00000000019e0001d81b4)], .inl 423, .inr [(9,0x1ea0000001c20000001b4)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4296, 4304, 4364, 4370, 4386, 4392],[.inr [.inl 75, .inl 75, .inr [(36,0x1ea0000000000001c20000001d800000018c00000000000000000000006a06a000000000000000000000042042000000)], .inr [(35,0x1ea0000000000001c200000000000000000000000000000000006a06a000000000000000000000042042000000000)], .inr [(36,0x1ea0000000000001c20000001d800000018c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20000001d800000018c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(34,0x1ea0000000000001c20001d800018c00000000000000000000006a06a000000000000000000000000000042042)], .inl 53, .inl 53, .inr [(30,0x1ea0000000001c20000000001d800000018c00000000000000000000006a06a000000000000000)], .inr [(29,0x1ea0000000000000000001d800000000000000000000000000006a06a000000000000000000)], .inr [(29,0x1ea0000000001c20000000001d800000018c00000000000000000000006a06a000000000000)], .inr [(29,0x1ea0000000001c20000000001d800000018c00000000000000000000006a06a000000000000)], .inr [(27,0x1ea0000001c20000000001d800018c00000000000000000000006a06a000000000000)], .inr [(26,0x1ea0000000001c20000000001d800000018c00000000000000000000000006a06a)], .inr [(26,0x1ea0000000001c20000000001d800000018c00000000000000000000000006a06a)], .inr [(24,0x1ea00000000000000000000000018c00000000000000000000000006a06a)], .inr [(24,0x1ea0000001c20000001d800000018c00000000000000000000000006a06a)], .inr [(24,0x1ea0000001c20000001d800000018c00000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(20,0x1ea0000000000001c20000000001d800000018c000000000000)], .inr [(20,0x1c20000000001d8000000000000000000000000)], .inr [(18,0x1ea0000000000001c20000000001d800000018c000000)], .inr [(18,0x1ea0000000000001c20000000001d800000018c000000)], .inr [(16,0x1ea0000000000001c20000000001d800018c000000)], .inr [(16,0x1ea0000000000001c20000000001d800000018c)], .inr [(16,0x1ea0000000000001c20000000001d800000018c)], .inr [(14,0x1ea0000000000001c20000000001d800018c)], .inl 383, .inr [(9,0x1ea00000000019e0001d8)], .inr [(9,0x1ea0000001c20000001b4)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 75, .inl 75, .inr [(36,0x1ea0000000000001c20000001d81b419e18c00000000000000000000006a06a000000000000000000000042042000000)], .inr [(34,0x1ea0000000000001c20000001b419e00000000000000000000006a06a000000000000000000000042042000000)], .inr [(36,0x1ea0000000000001c20000001d81b419e18c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20000001d81b419e18c00000000000000000000006a06a000000000000000000000000000042042)], .inr [(34,0x1ea0000000000001c20000001b418c00000000000000000000006a06a000000000000000000000000000042042)], .inl 53, .inl 53, .inr [(30,0x1ea0000000001c20000000001d81b419e18c00000000000000000000006a06a000000000000000)], .inr [(28,0x1ea0000000000000000001d81b419e00000000000000000000006a06a000000000000000)], .inr [(29,0x1ea0000000001c20000000001d81b419e18c00000000000000000000006a06a000000000000)], .inr [(29,0x1ea0000000001c20000000001d81b419e18c00000000000000000000006a06a000000000000)], .inr [(27,0x1ea0000000000000000001d819e18c00000000000000000000006a06a000000000000)], .inr [(26,0x1ea0000000001c20000000001d81b419e18c00000000000000000000000006a06a)], .inr [(26,0x1ea0000000001c20000000001d81b419e18c00000000000000000000000006a06a)], .inr [(24,0x1ea0000000000000000001b419e18c00000000000000000000000006a06a)], .inr [(24,0x1ea0000001c20000001d81b419e18c00000000000000000000000006a06a)], .inr [(24,0x1ea0000001c20000001d81b419e18c00000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(20,0x1ea0000000000001c20000000001d81b419e18c000000000000)], .inr [(18,0x1c20000000001d81b419e000000000000)], .inr [(18,0x1ea0000000000001c20000000001d81b419e18c000000)], .inr [(18,0x1ea0000000000001c20000000001d81b419e18c000000)], .inr [(16,0x1c20000000001d81b418c000000)], .inr [(16,0x1ea0000000000001c20000000001d81b419e18c)], .inr [(16,0x1ea0000000000001c20000000001d81b419e18c)], .inr [(14,0x1c20000000001d819e18c)], .inl 383, .inl 401, .inl 423, .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inl 75,
  .inl 75,
  .inr [.inr [(38,0x1ea0000000000001c20001d80000001b400019e18c00000000000000000000000000006a06a000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20000000001b400018c00000000000000000000000000006a06a000000000000000000000042042)], .inr [(36,0x1ea0000000000001c21d80000001b419e18c00000000000000000000000000006a06a000000000000000000000042042)], .inl 53, .inl 53, .inr [(32,0x1ea0000000000000001d80000001b400019e00000000000000000000000000006a06a000000000000000)], .inr [(32,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000)], .inr [(31,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000)], .inr [(29,0x1ea0000000000000001d800000000019e18c00000000000000000000000000006a06a000000)], .inr [(29,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000000006a06a000000)], .inr [(30,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000001c20001d80000001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(23,0x1c20000001d80000001b400019e000000000000000000000)], .inr [(21,0x1ea0000000000001c20000001d80000001b400019e18c000000000)], .inr [(21,0x1ea0000000000001c20000001d80000001b400019e18c000000000)], .inr [(19,0x1c20000001d80000001b400018c000000000)], .inr [(19,0x1ea0000000000001c20000001d80000001b419e18c000000000)], .inr [(18,0x1ea0000000000001c20000001d80000001b400019e18c)], .inr [(18,0x1ea0000000000001c20000001d80000001b400019e18c)], .inr [(16,0x1c20000001d800000000019e18c)], .inr [(16,0x1ea0000000000001c20000001d80001b400019e18c)], .inr [(16,0x1ea0000000000001c20000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000000019e1d81b4)], .inl 423, .inl 423, .inr [(9,0x1ea0000000001c20001d8)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1ea0000000000001c20000000001b400019e00000000000000000000000000006a06a000000000000000000000042042)], .inr [(36,0x1ea0000000000001c20000000001b400019e00000000000000000000000000006a06a000000000000000000000042042)], .inr [(34,0x1ea0000000000001c20000001b419e00000000000000000000000000006a06a000000000000000000000042042)], .inl 53, .inl 53, .inr [(32,0x1ea0000000001c20000000000001b400019e00000000000000000000000000006a06a000000000000000)], .inr [(29,0x1ea0000000001c20000000000001b400019e00000000000000000000000000006a06a000000)], .inr [(29,0x1ea0000000001c20000000000001b400019e00000000000000000000000000006a06a000000)], .inr [(28,0x1ea00000000000000000000000019e00000000000000000000000000006a06a000000000)], .inr [(27,0x1ea0000001c20000000001b400019e00000000000000000000000000006a06a000000)], .inr [(28,0x1ea0000000001c20000000000001b400019e00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000001c20000000000001b400019e00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000000001b400019e00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(23,0x1ea0000000000001c20000000000001b400019e000000000000000000000)], .inr [(19,0x1ea0000000000001c20000000000001b400019e000000000)], .inr [(19,0x1ea0000000000001c20000000000001b400019e000000000)], .inr [(17,0x1c20000000000001b4000000000000)], .inr [(17,0x1ea0000000000001c20000000000001b419e000000000)], .inr [(16,0x1ea0000000000001c20000000000001b400019e)], .inr [(16,0x1ea0000000000001c20000000000001b400019e)], .inr [(14,0x1c200000000000000019e)], .inr [(14,0x1ea0000000000001c20000000001b400019e)], .inr [(14,0x1ea0000000000001c20000000001b400019e)], .inl 401, .inr [(8,0x19e00000000019e1b4)], .inl 423, .inl 423, .inr [(8,0x1ea0000000001c2000)], .inr [(7,0x1d80000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4418, 4420, 4424, 4432, 4620, 4626],[.inr [.inl 53, .inl 53, .inr [(35,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000000000000)], .inr [(32,0x1ea0000000000000001d80000001b400019e00000000000000000000000000006a06a000000000000000)], .inr [(33,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000000)], .inr [(32,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000000000000001d800000000019e18c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000001c20001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000001c20001d80000001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(25,0x1ea0000000000001c20000001d80000001b400019e18c000000000000000000000)], .inr [(22,0x1c20000001d80000001b400019e000000000000000000)], .inr [(21,0x1ea0000000000001c20000001d80000001b400019e18c000000000)], .inr [(19,0x1c20000001d80000001b400018c000000000)], .inr [(19,0x1ea0000000000001c20000001d80000001b419e18c000000000)], .inr [(18,0x1ea0000000000001c20000001d80000001b400019e18c)], .inr [(18,0x1ea0000000000001c20000001d80000001b400019e18c)], .inr [(16,0x1c20000001d800000000019e18c)], .inr [(16,0x1ea0000000000001c20000001d80001b400019e18c)], .inr [(16,0x1ea0000000000001c20000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(10,0x19e00000000019e0001d81b4)], .inl 423, .inr [(8,0x1b40000001b40001b4)], .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 53, .inl 53, .inr [(34,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000000000)], .inr [(32,0x1ea0000000000000001d80000001b400019e00000000000000000000000000006a06a000000000000000)], .inr [(32,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000)], .inr [(33,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000006a06a000000000000)], .inr [(30,0x1ea0000000000000001d800000000019e18c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000001c20000001d80001b400019e18c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000000001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000001c20001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000001c20001d80000001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(24,0x1ea0000000000001c20000001d80000001b400019e18c000000000000000000)], .inr [(22,0x1c20000001d80000001b400019e000000000000000000)], .inr [(21,0x1ea0000000000001c20000001d80000001b400019e18c000000000)], .inr [(19,0x1c20000001d80000001b400018c000000000)], .inr [(19,0x1ea0000000000001c20000001d80000001b419e18c000000000)], .inr [(18,0x1ea0000000000001c20000001d80000001b400019e18c)], .inr [(18,0x1ea0000000000001c20000001d80000001b400019e18c)], .inr [(16,0x1c20000001d800000000019e18c)], .inr [(16,0x1ea0000000000001c20000001d80001b400019e18c)], .inr [(16,0x1ea0000000000001c20000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(10,0x19e00000000019e0001d81b4)], .inl 423, .inr [(8,0x1ea0000001c20001b4)], .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 53, .inl 53, .inr [(32,0x1ea0000000001c20000000000001b400018c00000000000000000000000000006a06a000000000000000)], .inr [(31,0x1ea0000000000000000000001b400000000000000000000000000000006a06a000000000000000000)], .inr [(30,0x1ea0000000001c20000000000001b400018c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000000001c20000000000001b400018c00000000000000000000000000006a06a000000000)], .inr [(29,0x1ea00000000000000000000000018c00000000000000000000000000006a06a000000000000)], .inr [(28,0x1ea0000001c20000000001b400018c00000000000000000000000000006a06a000000000)], .inr [(28,0x1ea0000000001c20000000000001b400018c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000001c20000000000001b400018c00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000000001b400018c00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000001c20000000001b400018c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(22,0x1ea0000000000001c20000000000001b400018c000000000000000000)], .inr [(21,0x1c20000000000001b4000000000000000000000000)], .inr [(19,0x1ea0000000000001c20000000000001b400018c000000000)], .inr [(19,0x1ea0000000000001c20000000000001b400018c000000000)], .inr [(17,0x1ea0000000000001c20000000000001b418c000000000)], .inr [(16,0x1ea0000000000001c20000000000001b400018c)], .inr [(16,0x1ea0000000000001c20000000000001b400018c)], .inr [(14,0x1c200000000000000018c)], .inr [(14,0x1ea0000000000001c20000000001b400018c)], .inr [(14,0x1ea0000000000001c20000000001b400018c)], .inl 383, .inr [(9,0x19e00000000019e0001b4)], .inl 423, .inr [(7,0x1b40000001b4000)], .inr [(9,0x1ea0000000001c2000000)], .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 53, .inl 53, .inr [(32,0x1ea0000000001c20001d80000001b419e18c00000000000000000000000000006a06a000000000000000)], .inr [(30,0x1ea0000000000001d80000001b419e00000000000000000000000000006a06a000000000000000)], .inr [(30,0x1ea0000000001c20001d80000001b419e18c00000000000000000000000000006a06a000000000)], .inr [(30,0x1ea0000000001c20001d80000001b419e18c00000000000000000000000000006a06a000000000)], .inr [(28,0x1ea0000000000001d800000019e18c00000000000000000000000000006a06a000000000)], .inr [(29,0x1ea0000001c20001d80001b419e18c00000000000000000000000000006a06a000000000000)], .inr [(28,0x1ea0000000001c20001d80000001b419e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000001c20001d80000001b419e18c00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000000000000000001b419e18c00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000001c21d80000001b419e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(22,0x1ea0000000000001c20001d80000001b419e18c000000000000000000)], .inr [(20,0x1c20001d80000001b419e000000000000000000)], .inr [(19,0x1ea0000000000001c20001d80000001b419e18c000000000)], .inr [(19,0x1ea0000000000001c20001d80000001b419e18c000000000)], .inr [(17,0x1c20001d80000001b418c000000000)], .inr [(16,0x1ea0000000000001c20001d80000001b419e18c)], .inr [(16,0x1ea0000000000001c20001d80000001b419e18c)], .inr [(14,0x1c20001d800000019e18c)], .inr [(14,0x1ea0000000000001c20001d80001b419e18c)], .inr [(14,0x1ea0000000000001c20001d80001b419e18c)], .inl 383, .inl 401, .inl 423, .inr [(8,0x1b40000001b40001b4)], .inr [(9,0x1ea0000000001c20001d8)], .inl 459, .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inl 53,
  .inl 53])
private def part3 : List Nat × StartCommands :=
  ([4642, 4648, 4738, 4740, 4744, 4752],[.inr [.inr [(31,0x1ea0000001c20000000001d80000001b400019e18c00000000000000000000000000006a06a000000)], .inr [(29,0x1ea0000000000000001d800000000019e18c00000000000000000000000000006a06a000000)], .inr [(29,0x1ea0001c20000000001d80001b400019e18c00000000000000000000000000006a06a000000)], .inr [(30,0x1ea0000001c20000000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(23,0x1c20000000001d80000001b400019e000000000000000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(19,0x1c20000000001d80000001b400018c000000000)], .inr [(19,0x1ea0000000001c20000000001d80000001b419e18c000000000)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inl 401, .inl 423, .inr [(8,0x1b40001c20000001b4)], .inr [(9,0x1ea0000001c20000001d8)], .inl 459, .inr [(6,0x1d80001c2)], .inr [(7,0x1ea0000001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inl 437, .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x1ea0000000000000001d80000001b400019e00000000000000000000000000006a06a000000)], .inr [(29,0x1ea0000000000000001d80000001b400019e00000000000000000000000000006a06a000000)], .inr [(27,0x1ea0000000000001d80001b400019e00000000000000000000000000006a06a000000)], .inr [(28,0x1ea0000000000000001d80000001b400019e00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000001d80000001b400019e00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000000001d80000001b400019e00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(23,0x1ea0000000000000000001d80000001b400019e000000000000000000000)], .inr [(19,0x1ea0000000000000000001d80000001b400019e000000000)], .inr [(19,0x1ea0000000000000000001d80000001b400019e000000000)], .inr [(17,0x1d80000001b4000000000000)], .inr [(17,0x1ea0000000000000000001d80000001b419e000000000)], .inr [(16,0x1ea0000000000000000001d80000001b400019e)], .inr [(16,0x1ea0000000000000000001d80000001b400019e)], .inr [(14,0x1d800000000019e)], .inr [(14,0x1ea0000000000000000001d80001b400019e)], .inr [(14,0x1ea0000000000000000001d80001b400019e)], .inl 401, .inl 401, .inl 423, .inr [(7,0x1b40000000001b4)], .inr [(8,0x1ea0000000000001d8)], .inl 459, .inr [(5,0x1d8000)], .inr [(6,0x1ea000000)], .inr [(6,0x1ea000000)], .inl 437, .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x1ea0000001c20000000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(25,0x1ea0000000001c20000000001d80000001b400019e18c000000000000000000000)], .inr [(22,0x1c20000000001d80000001b400019e000000000000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(20,0x1ea0000000001c20000000001d80000001b400019e18c000000)], .inr [(18,0x1c20000000001d80000001b400018c000000)], .inr [(18,0x1ea0000000001c20000000001d80000001b419e18c000000)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000019e00019e19e)], .inl 423, .inr [(9,0x1b40000001c20000001b4)], .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inl 459, .inr [(6,0x1ea0001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1c20001c2)], .inr [(4,0x1ea1ea)], .inr [(5,0x1ea)], .inl 477, .inl 477, .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x1ea0000001c20000000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0001c20000001d80000001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(24,0x1ea0000000001c20000000001d80000001b400019e18c000000000000000000)], .inr [(22,0x1c20000000001d80000001b400019e000000000000000000)], .inr [(20,0x1ea0000000001c20000000001d80000001b400019e18c000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(18,0x1c20000000001d80000001b400018c000000)], .inr [(18,0x1ea0000000001c20000000001d80000001b419e18c000000)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000019e0001d819e)], .inl 423, .inr [(9,0x1b40000001c20000001b4)], .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(6,0x1d80001c2)], .inr [(6,0x1ea0001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x1ea0000000000000001d800000000019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0000000000000001d800000000019e18c00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000000001d800000000019e18c00000000000000000000000000000006a06a)], .inr [(26,0x1ea0000000001d800000000019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(22,0x1ea0000000000000000001d800000000019e18c000000000000000000)], .inr [(21,0x1d800000000019e000000000000000000000)], .inr [(18,0x1ea0000000000000000001d800000000019e18c000000)], .inr [(18,0x1ea0000000000000000001d800000000019e18c000000)], .inr [(17,0x1d800000000018c000000000)], .inr [(16,0x1ea0000000000000000001d800000019e18c000000)], .inr [(16,0x1ea0000000000000000001d800000000019e18c)], .inr [(16,0x1ea0000000000000000001d800000000019e18c)], .inr [(14,0x1ea0000000000000000001d800000019e18c)], .inr [(14,0x1ea0000000000000000001d800000019e18c)], .inl 383, .inl 401, .inr [(7,0x19e00000000019e)], .inr [(8,0x1b40000000000001b4)], .inr [(9,0x1ea0000000000000001d8)], .inl 459, .inl 459, .inr [(5,0x1ea000)], .inr [(6,0x1ea000000)], .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(5,0x1ea)], .inl 477, .inl 477, .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x1ea1ea0001c20000001d81d80001b400019e18c00000000000000000000000000000006a06a)], .inr [(28,0x1ea0001c20000000001d80001b400019e18c00000000000000000000000000000006a06a)], .inr [(26,0x1ea1ea0000000000000001b400019e18c00000000000000000000000000000006a06a)], .inr [(26,0x1ea1ea1c20000001d80001b400019e18c00000000000000000000000000000006a06a)], .inl 93, .inl 93, .inr [(22,0x1ea0000001c20000000001d80001b400019e18c000000000000000000)], .inr [(20,0x1c20000000001d80001b400019e000000000000000000)], .inr [(18,0x1ea1ea0000001c20000000001d80001b400019e18c000000)], .inr [(18,0x1ea1ea0000001c20000000001d80001b400019e18c000000)], .inr [(16,0x1ea0000001c20000000001d80001b400018c000000)], .inr [(17,0x1ea0000001c20000000001d80001b419e18c000000000)], .inr [(16,0x1ea1ea0000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000001c20000000001d80001b400019e18c)], .inr [(14,0x1c20000000001d800000019e18c)], .inr [(14,0x1ea0000001c20000001d81d81b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000019e00019e19e)], .inl 423, .inr [(9,0x1ea1ea0000001c20001d81d8)], .inl 459, .inl 459, .inr [(5,0x1ea1c2)], .inr [(6,0x1ea1ea0001c2)], .inl 437, .inr [(4,0x1ea1ea)], .inr [(5,0x1ea)], .inl 477, .inl 477, .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 5132],[.inr [.inl 93, .inl 93, .inr [(25,0x1ea0000000001c20000000001d80000001b400019e18c000000000000000000000)], .inr [(23,0x1c20000000001d80000001b400019e000000000000000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(19,0x1c20000000001d80000001b400018c000000000)], .inr [(19,0x1ea0000000001c20000000001d80000001b419e18c000000000)], .inr [(18,0x1ea0000000001c20000001d81d80000001b400019e18c)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000019e0001d819e)], .inl 423, .inr [(8,0x1b40001c20000001b4)], .inr [(9,0x1ea0000001c20000001d8)], .inl 459, .inl 459, .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inl 477, .inr [], .inr [], .inr []],
  .inr [.inl 93, .inl 93, .inr [(25,0x1ea0000000001c20000000001d80000001b400019e18c000000000000000000000)], .inr [(23,0x1c20000000001d80000001b400019e000000000000000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(21,0x1ea0000000001c20000000001d80000001b400019e18c000000000)], .inr [(19,0x1c20000000001d80000001b400018c000000000)], .inr [(19,0x1ea0000000001c20000000001d80000001b419e18c000000000)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(18,0x1ea0000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000019e0001d819e)], .inl 423, .inr [(8,0x1b40001c20000001b4)], .inr [(9,0x1ea0000001c20000001d8)], .inl 459, .inr [(7,0x1d80000001c2)], .inr [(7,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(4,0x1c2)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 93, .inl 93, .inr [(23,0x1ea0000000000000000000000001b400019e18c000000000000000000000)], .inr [(21,0x1b400019e000000000000000000000)], .inr [(19,0x1ea0000000000000000000000001b400019e18c000000000)], .inr [(19,0x1ea0000000000000000000000001b400019e18c000000000)], .inr [(17,0x1b400018c000000000)], .inr [(17,0x1ea0000000000000000000000001b419e18c000000000)], .inr [(16,0x1ea0000000000000000000000001b400019e18c)], .inr [(16,0x1ea0000000000000000000000001b400019e18c)], .inr [(14,0x19e18c)], .inr [(14,0x1ea0000000000000000000001b400019e18c)], .inr [(14,0x1ea0000000000000000000001b400019e18c)], .inl 383, .inl 401, .inr [(7,0x19e00000000019e)], .inl 423, .inr [(6,0x1b4000000000)], .inr [(7,0x1ea000000000000)], .inl 459, .inr [(6,0x1ea000000)], .inr [(7,0x1ea000000000)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inl 477, .inr [], .inr [], .inr []],
  .inr [.inl 93, .inl 93, .inr [(23,0x1ea0000001c20000001d80000001b400019e18c000000000000000000000)], .inr [(21,0x1c20000001d80000001b400019e000000000000000000000)], .inr [(19,0x1ea0000001c20000001d80000001b400019e18c000000000)], .inr [(19,0x1ea0000001c20000001d80000001b400019e18c000000000)], .inr [(17,0x1c20000001d80000001b400018c000000000)], .inr [(17,0x1ea0000001c20000001d80000001b419e18c000000000)], .inr [(16,0x1ea0000001c20000001d80000001b400019e18c)], .inr [(16,0x1ea0000001c20000001d80000001b400019e18c)], .inr [(14,0x1c20000001d800000000019e18c)], .inr [(14,0x1ea0000001c20000001d80001b400019e18c)], .inr [(14,0x1ea0000001c20000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(9,0x19e00000019e0001d819e)], .inl 423, .inr [(8,0x1b40001c20000001b4)], .inr [(7,0x1ea0001c20001d8)], .inl 459, .inr [(6,0x1ea0001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inl 477, .inr [], .inr [], .inr []],
  .inr [.inl 93, .inl 93, .inr [(23,0x1ea0000001c20000001d80000001b400019e005000000000000000000000)], .inr [(21,0x1c20000001d80000001b400019e000000000000000000000)], .inr [(19,0x1ea0000001c20000001d80000001b400019e18c000000000)], .inr [(19,0x1ea0000001c20000001d80000001b400019e18c000000000)], .inr [(17,0x1c20000001d80000001b400018c000000000)], .inr [(17,0x1ea0000001c20000001d80000001b419e18c000000000)], .inr [(16,0x1ea0000001c20000001d80000001b400019e18c)], .inr [(16,0x1ea0000001c20000001d80000001b400019e18c)], .inr [(14,0x1c20000001d800000000019e18c)], .inr [(14,0x1ea0000001c20000001d80001b400019e18c)], .inr [(14,0x1ea0000001c20000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(7,0x19e00019e1d819e)], .inl 423, .inr [(6,0x1b41c20001b4)], .inr [(7,0x1ea0001c20001d8)], .inl 459, .inr [(6,0x1d80001c2)], .inr [(7,0x1ea0000001c2)], .inl 437, .inl 437, .inr [(4,0x1ea)], .inl 477, .inr [], .inr [], .inr [], .inr []],
  .inl 93])
private def part5 : List Nat × StartCommands :=
  ([5138, 5154, 5160, 5186, 5188, 5192],[.inl 93,
  .inr [.inr [(20,0x1ea0000000000001c20000000001d80000001b400019e18c000000)], .inr [(18,0x1c20000000001d80000001b400018c000000)], .inr [(18,0x1ea0000000000001c20000000001d80000001b419e18c000000)], .inr [(18,0x1ea0000000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000000001c20000000001d80001b400019e18c)], .inr [(16,0x1ea0000000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inl 401, .inl 423, .inl 423, .inr [(9,0x1ea0000000001c20000001d8)], .inl 459, .inl 459, .inr [(7,0x1ea0000001c2)], .inr [(7,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(4,0x1ea)], .inr [(3,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x1c20000000001d80000001b400019e000000)], .inr [(18,0x1c20000000001d80000001b400019e000000)], .inr [(16,0x1c20000000001d80000001b419e000000)], .inr [(16,0x1c20000000001d80000001b400019e)], .inr [(16,0x1c20000000001d80000001b400019e)], .inr [(14,0x1c20000000001d80001b400019e)], .inr [(14,0x1c20000000001d80001b400019e)], .inl 401, .inl 401, .inl 423, .inl 423, .inr [(8,0x1c20000001d8)], .inl 459, .inl 459, .inr [(6,0x1c2)], .inr [(6,0x1c2)], .inl 437, .inl 437, .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x1ea0000000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inl 401, .inl 423, .inl 423, .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(6,0x1d80000001c2)], .inr [(6,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(3,0x1ea)], .inr [(3,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inl 477, .inr [], .inr []],
  .inr [.inr [(18,0x1ea0000000000001c20000000001d80000001b400019e18c)], .inr [(16,0x1c20000000001d800000000019e18c)], .inr [(16,0x1ea0000000000001c20000000001d80001b400019e18c)], .inl 383, .inl 401, .inr [(10,0x19e00000000019e00019e19e)], .inl 423, .inr [(8,0x1b40000001b40000001b4)], .inr [(10,0x1ea0000000001c20000001d8)], .inl 459, .inr [(6,0x1d80000001c2)], .inr [(6,0x1ea0000001c2)], .inr [(8,0x1ea0000000001c2)], .inl 437, .inr [(3,0x1c2)], .inr [(3,0x1ea)], .inr [(3,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x1c20000000001d80000001b400018c)], .inr [(16,0x1c20000000001d80000001b400018c)], .inr [(14,0x1c20000000001d80001b400018c)], .inl 383, .inl 401, .inl 423, .inl 423, .inr [(9,0x1c20000001d8)], .inl 459, .inr [(5,0x1c2)], .inr [(5,0x1c2)], .inr [(7,0x1c2)], .inl 437, .inl 437, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 477, .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5264, 5312],[.inr [.inr [(16,0x1ea0000000000001c20000000001d80000001b419e18c)], .inr [(16,0x1ea0000000000001c20000000001d80000001b419e18c)], .inr [(14,0x1c20000000001d800000019e18c)], .inl 383, .inl 401, .inl 423, .inl 423, .inr [(9,0x1ea0000000001c20000001d8)], .inl 459, .inr [(6,0x1d80000001c2)], .inr [(5,0x1ea0000001c2)], .inr [(7,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(2,0x1ea)], .inr [(2,0x1ea)], .inr [(3,0x1ea)], .inl 477, .inr [], .inr []],
  .inr [.inl 383, .inl 401, .inl 401, .inl 423, .inl 423, .inr [(10,0x1ea0000000001c20001d81d8)], .inl 459, .inl 459, .inr [(6,0x1ea0000001c2)], .inr [(7,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(3,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inl 477, .inr [], .inr []],
  .inr [.inl 383, .inl 401, .inr [(9,0x19e00000000019e00019e19e)], .inl 423, .inr [(9,0x1b40000001b40000001b4)], .inr [(10,0x1ea0000000001c20001d81d8)], .inl 459, .inr [(6,0x1d80000001c2)], .inr [(6,0x1ea0000001c2)], .inr [(7,0x1ea0000000001c2)], .inl 437, .inr [(3,0x1c2)], .inr [(3,0x1ea)], .inr [(4,0x1ea)], .inr [(4,0x1ea)], .inl 477, .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 401, .inl 401, .inl 423, .inr [(9,0x1c20000001d8)], .inl 459, .inl 459, .inr [(5,0x1c2)], .inr [(6,0x1c2)], .inl 437, .inl 437, .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 477, .inr [], .inr []],
  .inr [.inl 383, .inl 401, .inl 401, .inl 423, .inr [(9,0x1ea0000000001c20001d81d8)], .inl 459, .inl 459, .inr [(5,0x1ea0000001c2)], .inr [(6,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(2,0x1ea)], .inr [(3,0x1ea)], .inr [(3,0x1ea)], .inl 477, .inr [], .inr []],
  .inr [.inl 383, .inl 401, .inl 401, .inl 423, .inl 423, .inl 459, .inr [(5,0x1d80000001c2)], .inr [(5,0x1ea0000001c2)], .inr [(7,0x1ea0000000001c2)], .inl 437, .inl 437, .inr [(2,0x1ea)], .inr [(3,0x1ea)], .inr [(3,0x1ea)], .inl 477, .inl 477, .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6184, 6216, 6224, 6280, 6288, 6336],[.inl 383,
  .inl 401,
  .inr [.inl 401, .inl 401, .inl 401, .inl 401, .inl 401, .inl 401, .inl 401, .inl 401, .inl 401, .inl 401],
  .inl 423,
  .inr [.inl 423, .inl 423, .inl 423, .inl 423, .inl 423, .inl 423, .inl 423, .inl 423, .inl 423],
  .inr [.inl 459, .inl 459, .inr [(4,0x1ea0001c2)], .inl 437, .inl 437, .inr [(2,0x1ea)], .inr [(3,0x1ea)], .inl 477, .inl 477, .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inl 459,
  .inr [.inl 437, .inl 459, .inl 459, .inl 459, .inl 459, .inl 459, .inl 459],
  .inr [.inl 437, .inl 437, .inr [(3,0x1ea)], .inl 477, .inl 477, .inr [], .inr []],
  .inr [.inl 437, .inl 437, .inr [(3,0x1ea)], .inr [(3,0x1ea)], .inl 477, .inl 477, .inr [], .inr []],
  .inl 437,
  .inl 437])
private def part9 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7176, 7184, 7200],[.inr [.inl 477, .inl 477, .inr [], .inr []],
  .inr [.inl 477, .inl 477, .inr [], .inr []],
  .inr [.inl 477, .inl 477, .inr [], .inr [], .inr []],
  .inl 477,
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7232, 7296],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 160, 576, 1280, 4148] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4148] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4148] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart435

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 320, 6688], [10, 36, 80, 640, 6408], [10, 36, 80, 2176, 4364], [10, 36, 80, 2176, 4872], [10, 36, 144, 320, 6280], [10, 36, 144, 768, 4172], [10, 36, 144, 768, 4290], [10, 36, 144, 768, 4800], [10, 36, 144, 768, 5280], [10, 36, 144, 2560, 4642], [10, 48, 192, 768, 4768], [10, 48, 192, 768, 5250], [10, 48, 640, 1280, 4172], [10, 160, 576, 1280, 4148]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart10.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart115.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart125.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart139.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart170.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart218.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart224.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart251.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart265.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart317.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart391.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart402.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart414.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart435.tail
