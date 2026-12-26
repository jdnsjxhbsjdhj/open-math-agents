import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1

private def range1 : List (List Nat) := [[10, 20, 160, 576, 4140]]
private def range2 : List (List Nat) := [[10, 20, 160, 576, 6336], [10, 20, 160, 2112, 4866], [10, 20, 160, 2560, 4680], [10, 36, 144, 768, 4642], [10, 36, 144, 768, 5168], [10, 36, 144, 768, 6280], [10, 36, 144, 768, 7296]]

private def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
private def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 576, 4140], [10, 20, 160, 576, 6336], [10, 20, 160, 2112, 4866], [10, 20, 160, 2560, 4680], [10, 36, 144, 768, 4642], [10, 36, 144, 768, 5168], [10, 36, 144, 768, 6280], [10, 36, 144, 768, 7296]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1

namespace RangeProof1

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart11

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(18262774384003, [(30,0x20222010085000421201248300401500102520041142040050440012404004842001120800444004910808042280210490003204200c402003080008a101002221080540030144100048808011210003401000c408083080040920020148040032), (11,0x8d002003100200c200202a00800a200042840400a0800a25000049201002420820890)]),
(92451783054340, [(30,0x10020c02005200049440200508004141020049040012200044840009208440450001111080044201010c0020422200104a0003204000c200083022000a4001023002008884202120090520060142810048a1000c880003120040c20400248004032), (13,0x400c400083080002c080012a01000a208082840820940400248080091000423004008880042140100848)]),
(82145110665222, [(30,0x4002300008850001212000a520200944000250800414104004c04021220100484304114100044810211080104221000c402003083000c0820028400088c02802120200522000144420050810013000204880020d000283208000c41800248020032), (10,0xc03200008c104043021000a804082880020a1004028200809402002480100910)]),
(75515544209929, [(30,0x10024406008900102120400830010150004051001414105405020801240100484500120808044808011084044224040c2000628244008c004021200405400041440400508008130044048800811220003420000c800203100020920100149000032), (9,0x2000c800013080002c080802c0000ca800022880002a100022820800920)]),
(9182926052747, [(30,0x20812200404840401209000450800111002044202010c008042220010484003104000c202003048000a401002880040a10200282010088800421220005400801481000510010142004048808011280003400800c800203100200c28200248002032), (19,0x20d000013100200c200803020080b000042a02000a200202842000a080082422000890010214200084820020c080054002014804005080009408040490)]),
(101026399075856, [(30,0x948020051002014100805020011300a004901001212000450004112040044400c11080204220800c210003024000a402102880040a08004230220088880021220005404001482008510200142040048900211200103106000c20200248440032), (15,0x4d000023020002b001002a00020a2000828202049200022440400908010230004089001022210008500082120010830)]),
(83671768938897, [(30,0x41440004508080141000250210013008044882001210800482004112100043010010488003200040c400023041110c080402900010a0a0802300200888010150020852012014400084c080012200803400800c410803080200920080148020032), (12,0x223100480c101002c00100a208002840008a08400248000491010023000048908082220060848)]),
(49813850170520, [(30,0x100142000250400094080404c02001240002488120114040044801011080804301100c404003080008c100023020008a200802840100a080202221000540400148008051002414204004c0040112001032000c0c404003080100920400148800032), (19,0x100c800103100200c20040b040100c080802c00040a800042880002a100202500080920010a4400048c0001222000484800120c04005408001480400510)]),
(112440099709081, [(30,0x102220042850080212001083000415010005088001408400490400122001044802c111021044200210c040042208010480043100900c114002900140a200102840040a08020222002052100014200484c00040c820003110000c20100148010032), (12,0x1003400120c800043100400b000042a00040a200202840080a0840024804109080082302000890)]),
(57734024944031, [(30,0x8148002050810014100884c001012404004880401208008448002111040043010010885004128000c402003040040a208002840080a0a100230001088a0802120040540800148200051080214280004891000c480003080400920008148400032), (14,0x4003100040c201003040080b000022a00100a200012820080940000a44010290804022404008880082120c00830)]),
(63791456715306, [(30,0x400282040092010024200408c00402240040888021214020052000214084004c02001240020488800120804045004011088004308000c220003040400a402002880800a10008212020051000214200904c020011202003208000c20010248080032), (5,0x400d002003200100c400043080800c10)]),
(3039497528492, [(30,0x20020c002054008014102085022001300008490200122012048200211110004300200c80010308a000c100042880010a08400230400084800215020005200201442040508890130200048800211202003410000c840003120000920010148800032), (13,0x10d002003200040c100023020100a800a02841800940020248180091060024200828c02002140800848)]),
(111622585731501, [(30,0x4002440100908020222000285004020c001254000094200025040101210100450004112010044240410c080042200210481003080080c100203020040a2010028402008c00082220400848200144020050801013008003400040c80800308200052), (6,0x2803200300c400803080200c102002a00080a10)]),
(12765253276336, [(30,0x403020080b000012841000a0802024400048c00082242000848004150000450201013000404880009210060450110112002044401010c20004120080c800043100100a400c02880020a100402300200848010148004051010013001003408400c8), (3,0x100d004003082010c10)]),
(79464052359730, [(23,0x2d00000b202000c104002880004910400222001085040015010005200801420800504100130000448404012080204480400c20020290001088808014201004c0002122100044a0000c2)]),
(40137461696051, [(20,0x1003200008940020248008089001013001004840021208040450010110800443000110480403048000a200042828000540040130010048804011208003200080c2)]),
(66406864585269, [(30,0x800250001090801023002008900012140008830800144040048810012080044500021120040442010108a0804122000c820003080008c100802900200a200102840008a084002300040848040150100051040014201004c00040d000803200020c2), (5,0x4c802203040008c080042c00080a80)]),
(108626603399992, [(28,0x403402000c404003080400c080042840800940010242000850800094080c04880101210040482100114001044400110c000242200090480803201000c115003020200a408002848000a0801023002084c20001120008340400052)]),
(46063662867385, [(25,0x20d000013200800c402003080400b0000128404009088002142000848008150002052040014400105082001300004484010120810045010011110004120400c808003088000c0802028401005400020c8)]),
(100333797389887, [(9,0x1000c100102220010510100130041044400110888003200100c100080d0)]),
(57863211852736, [(15,0x2c800203100004c20000ac02000890080214010054004014220004824000c800023020020a4001028801004480040c8)]),
(26604413190985, [(8,0x43040800b0000094800044444000c0840029010008c00040d0)]),
(58416811788875, [(8,0x8003400080510000930080042220010480043080200a40010052)]),
(80316833608013, [(9,0x400c801003040004a0802025000104220100c800402900200508020112)]),
(20402517982035, [(6,0xa84000889000414410003020200a20020284)]),
(68382510729817, [(7,0x400c20004282010094080022400205100100c08002288)]),
(19053344922970, [(3,0x2000a088001500200302)]),
(65456941347045, [(4,0x828220009402002240400502)]),
(28472219698299, [(3,0x1009402001300200290)])]

private def part0 : List Nat × StartCommands :=
  ([4146, 4178, 4242, 4290, 4292, 4296],[.inr [.inr [(40,0x0), (2,0x0)], .inl 768, .inr [(40,0x0)], .inl 768, .inr [(39,0x0)], .inl 768, .inr [(37,0x0)], .inl 768, .inr [(37,0x0)], .inl 768, .inr [(35,0x0)], .inl 768, .inr [(33,0x0)], .inl 768, .inr [(31,0x0)], .inl 768, .inr [(31,0x0)], .inr [(26,0x0)], .inl 768, .inr [(24,0x0)], .inl 768, .inr [(24,0x0)], .inl 768, .inr [(22,0x0)], .inl 768, .inr [(22,0x0)], .inr [(19,0x0)], .inl 768, .inr [(17,0x0)], .inl 768, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inl 768, .inr [(10,0x0)], .inl 768, .inr [(11,0x0)], .inr [(7,0x0)], .inl 768, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inl 768, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inl 768, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (4,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inl 786, .inl 786, .inr [(37,0x0)], .inl 786, .inr [(35,0x0)], .inl 786, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inr [(19,0x0)], .inl 786, .inr [(17,0x0)], .inl 786, .inr [(17,0x0)], .inl 786, .inr [(12,0x0)], .inl 786, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inl 786, .inl 786, .inl 786, .inr [(5,0x0)], .inr [(5,0x0)], .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inr []],
  .inr [.inr [(40,0x0), (4,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4304, 4370, 4386, 4400, 4418, 4420],[.inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4424, 4432, 4626, 4642, 4656, 4738],[.inr [.inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4740, 4744, 4752, 4866, 4868, 4872],[.inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 5138, 5154, 5168, 5186],[.inr [.inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5264, 5312, 5378, 5380, 5384, 5392],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5408, 5440, 6192, 6216, 6224, 6280],[.inr [.inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6288, 6336, 6408, 6416, 6432, 6464],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6784, 6912, 7176],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 4140] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 4140] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 4140] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 4140] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 576, 4140] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 576, 4140] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 576, 4140] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 576, 4140] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 576, 4140] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 20, 160, 576, 4140] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 20, 160, 576, 4140] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 4140] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 4140] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart11

set_option maxHeartbeats 4000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 4140]] at hx
  have he := List.mem_singleton.mp hx
  subst xs
  simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart11.tail

end RangeProof1

namespace RangeProof2

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart30

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(96990190149765, [(3,0x400c108002880100908)])]

private def part0 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6664, 6672, 6688],[.inr [.inl 17, .inr [(1,0x0)], .inr [], .inr []],
  .inl 768,
  .inr [.inl 17, .inl 17, .inr [], .inl 768],
  .inl 17,
  .inl 17,
  .inr [.inl 17, .inl 17, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7424],[.inr [.inr [], .inl 768, .inr []],
  .inr [],
  .inl 768,
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 6336] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 6336] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 6336] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 6336] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart30

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart55

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(98546721096323, [(14,0x23401002c800803080200c100202a00800a200402840002920002242080089040020c01005400009480004508)]),
(881592968074, [(14,0x803202400c100023020020a2011028200409200242440040908000a24001082804015001005200801440008504)]),
(12997261565326, [(16,0x803402000c800083080010a200102842000a0808024800029100802420004890008222000283002020a00205200209420100504)]),
(71511210877839, [(13,0x800c200803040800c080082a00080a208002480004910400242001088810020c01005200081420010504)]),
(63403466665376, [(11,0x20c200013040002a0828024800809100402240008888000a0a00405400801440008508)]),
(77278584050596, [(16,0x83400800c80000b080400c100013020008a800082880400a10000a480400910008222020082800095000205100401420400504)]),
(30806406005290, [(10,0x43200800c200402880080a10001282040090802022208008300101440020508)]),
(18424708368427, [(6,0x23020200a0810022200208302001501000510)]),
(37681905027501, [(3,0x100a200202220010540)]),
(65425851646771, [(3,0x4a8001020a0080520)]),
(36705018250805, [(6,0x203020080a8008028400109080401482000510)]),
(64200504451257, [(3,0x40a80000a0c1000510)])]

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
  ([5256, 5264, 5312, 5380, 5384, 5392],[.inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(6,0x0)], .inl 776, .inr [(6,0x0)], .inl 776, .inr [(6,0x0)], .inl 776, .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 776, .inl 776, .inl 776, .inl 776],
  .inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6280, 6288],[.inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6664, 6672, 6688],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7200, 7296, 7424],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 4866] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 4866] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2112, 4866] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2112, 4866] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2112, 4866] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2112, 4866] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 4866] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 4866] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart55

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart77

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(10506719878401, [(29,0x2c800083100004c100c0302000894080024200408c00082240002888020214010883000820a10005402801480002508400141004049080012202004848001208002444008110880043024010a040042400490880404120800c80802310)]),
(90941936771205, [(25,0x2080d000023100800c20000b020080940002244010090840023000108900802220200828410141200050200213000404820101141000444020110840043000110a0800424100104908040c1000c80008310)]),
(39259862312966, [(23,0x200c800803100008c1040430200409402002481000890100222000885000820c0c00828002148000251000414104004c00421220100484004114040844201010900104220201030400320)]),
(1981104595850, [(22,0x803202800c401003040008c08100250008091020024202808c0000a240040828040148020051000214100204c040012200104840081208002424002104900040c0100c80200310)]),
(53577855671051, [(21,0x20d000803081000c100803020120910400230200089020020c1000828200150008052010014200025024081240800488400114012044202010c18004128081030100310)]),
(29885965513228, [(29,0x4d000013200200c400033040004c08200248000491001124220008c0005224000488841021420088280201500080520001144004450802114080204c000112400024880011208008450001111001043040010900104220011048204320)]),
(66941540784912, [(26,0x13400002c200403040008c08001248000891000824200408c001022400228888002140200828020150000252002014200205020011300800490100121002048280011404004440041108008428001109200040c)]),
(9054431499026, [(21,0x4d000023100800c2000824800089088082300008890100222000251004014200024c0008124008048840012110004820081140800424004908800240c0200c81000310)]),
(111877920434219, [(20,0x43200800c4000230800309202002422000890100222001085000820c0800540400144000450880014090104c00041210002428010109100040c0060c80008310)]),
(72857680585900, [(21,0x10d002003200040c1040025000809206002440100908000a300004828008150020050408214080084908001220020482010114000844440010c10004280201030080320)]),
(100627872106925, [(19,0x200c800803100200c2000830200049204002440004888000a14000254000094200025040101210100450040110801043020010880084120081030040310)]),
(58996688261939, [(15,0xad000803080004908100230000288820020c10005040201240100484002120804045000110c0200424001104900040c)]),
(27248918321976, [(18,0x403400100c4040030808009408002440002908080222002085000420c000850800214100025020201220400450c0011102004280009088002320)]),
(58702082212025, [(22,0x83400100c40000b080008c080042440400908010230010088880021400205100041420020504000930080049001092080024440109108040422200104a00040c0400c80040310)]),
(99299807143226, [(8,0x2320000492008020c002052020014200044448001088008310)]),
(13319250624573, [(16,0x103202000c203002500800920100230000889000821400048300041500020510001124080048810012100044821001110800428)]),
(1347059616708, [(9,0x20d002003200004940400248200083004014204004c00801112000412)]),
(68220240855752, [(9,0x100c20000a50020092020020a0800510000911000444200810a0008412)]),
(67186176629449, [(3,0x4009082001220080442)]),
(21599630701131, [(3,0x4008300009300100412)]),
(20952273795283, [(3,0x105020801210800430)]),
(20940678529244, [(3,0x109400009408040484)])]

private def part0 : List Nat × StartCommands :=
  ([4738, 4740, 4752, 4866, 4868, 4880],[.inl 31,
  .inl 31,
  .inl 31,
  .inl 31,
  .inl 31,
  .inr [.inr [(25,0x0)], .inl 800, .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inr [(16,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inl 800, .inl 800, .inr [(6,0x0)], .inl 800, .inl 800, .inr [(4,0x0)], .inr [], .inl 800, .inr [], .inr [], .inl 800, .inl 800]])
private def part1 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5154, 5156, 5160],[.inr [.inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5168, 5186, 5188, 5200, 5250, 5252],[.inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5256, 5264, 5312, 5378, 5380, 5384],[.inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6192, 6224],[.inr [.inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6280, 6288, 6336, 6408, 6416, 6432],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6464, 7176, 7184, 7200, 7232, 7296],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4680] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4680] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4680] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart77

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(39825437825024, [(30,0x803040040a800012820020940004248200091042024210008c04102280004888008214042084850020c0010540010148010050804014100204880081211080482804111001044204010a0080414001104810040c0200a200102841000920008244), (1,0x80d00)]),
(45184218709378, [(30,0xb040090c080802a00004a401082840010920208244008090800123000088a0002222004085010020a01005400081480010508070141010050240013000804a08101220200484010114001042800110480022c04000a201002840080920080244), (1,0x40c40)]),
(75686486836611, [(30,0x2003100080a808002900110a10008250000c92000224200208a0024222010085000120c04008280401500002520800144000450804014090004a01001210010482800114000244202210a200841200310300082880008a100042504000920004244), (1,0x8d00)]),
(59120687436804, [(30,0xb020004a800052902420a1020825000108c00402280400888004214010084810020c00028280041480012510020142001050402012200044840009208400450001111040044200810a004041402010328002c01000a200102840800920008244), (3,0x400c400083080008c10)]),
(46305167092618, [(28,0x803202000c408003042008c08200a84108092002024400808c0080228000484802020c0010828040148020051000614100204c00009280020488008120880045040010a0400414002104900040c4008a110002500008920200244)]),
(50167651362187, [(30,0x83400004c400803080200c080042a02000a40001a820020920100228004085020020c08005400201480400508800141000250202012808004880101211000450001112012044210010a080041200810320002c00040a200122840800940100248)]),
(53469290473873, [(30,0x9002840108a08500248040091040024204408c0800228002084810020c00208280801500410510880141000250210013000404a00011220800482002114000844250010c0010428100105100041200110300102c04800a200402842000940200244), (5,0x400d000023100400c200203040040a40)]),
(55581743532052, [(30,0x802a01800a400042840004a080082480080908008228020088800821401008280011482000510080141000450202013008024880041210010482020112000243080010a0200414400104820040c2000b000022880400a108002500040922000244), (4,0x13400040c400103040800c08)]),
(49274018379030, [(27,0x2000d008003020100a400022840020a08008248010091000424200028c0000a280100828002148020050200112202004840201209000448400111002044240210c020042840010520002880200a100042500400920100244)]),
(39686309100696, [(30,0x803080004a4021028200029100102280020888000a140a0084800120c08008281001482400510004142200050400114088004c030012804004882001208040448010111004044210110c0010428020105000440c0010b004002880200a11800250), (2,0x413200040c40)]),
(12782537489824, [(19,0x4c101002a00010a10000a820040940080248008091004023001008a080020c00108280801440008508400128040048804411102004120040940200248)]),
(106928535646497, [(28,0x43402000c108003020002a1000128208009400402480040908010230080088800420a0002540040144020050802014100105020201280100450082112000244200210c010041408010301002c00008a200042840010940400248)]),
(62419063145635, [(29,0x800d004013200200c208002a00002a402002820800940004248001091000424208008c0800222002084801020c0004828200150000252002014208004c00009210008444040105081041280010300802c02000a200022841000940200248)]),
(40322537953572, [(21,0x20d002003200002c200013020080a802002840200a08000a480200908800230040085004020c002051002014120004a0140112040044410011082004120020a20100244)]),
(26564929652261, [(8,0x103080800a80008244200054000092800404480041050080244)]),
(1950494693673, [(15,0x200d000043082000a804002840100a08100214000484800120c200054080014200084c0004121001044200110c0020244)]),
(63474464129578, [(19,0x10c800203040002a808202841000a08100248010090800121401005400081420008502010114010044804011108004420080b000802880100921000244)]),
(50647079298220, [(14,0x200b200080a10400250100090800815000025100801410200502400128200048801011430004288001030002248)]),
(85367744856366, [(11,0x100c800802a00004a100102440080908002112001044402010c02004120020920080244)]),
(28760785326768, [(3,0x49200802142000430)]),
(12801595001394, [(7,0x4c80002248000484800815004005020011212000430)]),
(30418454020915, [(6,0x83020400a8004021200405402001408100482)]),
(72832051774005, [(23,0x800c100023020080a800402822000940001228000883004014800805080401410080502400130020048410012080104480801110020430020105200041200210300802880040a10002244)]),
(19390883993655, [(9,0x10c801002900004a081002500800450008112008044210010c0100244)]),
(21672884853560, [(6,0x40308080094008022200025028001120004430)]),
(31145567850681, [(6,0xb080020a8000424420008480801280100450)]),
(100625355377096, [(3,0x100c200802820040940)]),
(58859173697752, [(9,0x100a10000a50004082804014400804c0004122080043008010a0010250)]),
(85046965522538, [(4,0x40025000108880011300200248)]),
(82069917633525, [(3,0x2c2080025000044c0)])]

private def part0 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4740, 4744, 4800],[.inr [.inr [(35,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(30,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x0)], .inr [(29,0x0)], .inr [(30,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5160, 5168, 5186],[.inr [.inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5380, 5384, 5392],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6720, 6784, 7176],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4642] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4642] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4642] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4642] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4642] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4642] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4642] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4642] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4642] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4642] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart240

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart257

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66013967521792, [(19,0x4c080102a00020a401002880400a100402820020940004248200091002024200408a00082140420848005150080050420812200204820041110010442)]),
(110868996653571, [(18,0x23401000c802003102000a402002881010a10003248100091000224200808a01042220040850400212002054000114204004840041208002442)]),
(76461617763332, [(20,0x103200400c40008b022020a10008250080092000423001008a0100222001085004021200028280081500080508004141004050202012200204840009208800442)]),
(19257887927048, [(22,0x83400800c400013021000a800022900400a20100282004092024024410008c0010228100088804021210005404801420004504400140801048800412100104820101110200442)]),
(88391839386121, [(16,0x12a01000a400022880008a081802440200908080222100085002020a0020540001141004050200812201004841001208080448)]),
(35275298871822, [(18,0x803400800c800103100008c080012a000c0a200102842000a0880025002009080202280100850042212008082842014220004c00041208008444)]),
(84262326938001, [(18,0x4003400008c400102900100a208002840008a08401244200090801023000028a000820a0200540001142020050400094080044882001208008444)]),
(2238845307412, [(20,0x113400008c080802a00800a401002880010a100012820080908200228000288840021401008280801410004502020130002048800412100104820201120008442)]),
(52837561679000, [(20,0x403200004a400042880010a102102820080940080248004091001022800208888002140200848100142100050400114088004c040012100404480101110040442)]),
(79960482779551, [(4,0x803200102908000a280040448)]),
(41472919049632, [(10,0x1002a00010a10010250008091004024200208c000420a02005020801210010442)]),
(18967529926945, [(16,0x43400800c800202900200a200042840800940040248040291011024200408c000120a000254002014100105022001208200448)]),
(37505211654690, [(7,0x80a0800224402008c000122802004c00021210004448)]),
(62419096437923, [(11,0x4c800083020020a080042480010910800230020084800120a08005402001300002484)]),
(176658978341, [(5,0x800a8000124800209100021300040448)]),
(36872877643945, [(6,0x803022000a8002025000408280021300004448)])]

private def part0 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5250, 5252, 5256],[.inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5440, 6184],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6336, 6408],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7232, 7296, 7424],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5168] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5168] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5168] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5168] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 5168] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5168] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5168] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart257

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart277

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(13443567818752, [(5,0x200c100082900040a200082500010920)]),
(31706021725571, [(3,0x200c208002900080910)]),
(85508966503428, [(3,0x2c208002840020940)]),
(98422725389064, [(3,0x800c401002880100910)]),
(346509587734, [(3,0x200c400022840020920)])]

private def part0 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6672, 6688, 6720],[.inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 6280] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 6280] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 6280] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 6280] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart277

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart293

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 7296] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 7296] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart293

set_option maxHeartbeats 4000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 6336], [10, 20, 160, 2112, 4866], [10, 20, 160, 2560, 4680], [10, 36, 144, 768, 4642], [10, 36, 144, 768, 5168], [10, 36, 144, 768, 6280], [10, 36, 144, 768, 7296]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart30.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart55.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart77.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart240.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart257.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart277.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart293.tail

end RangeProof2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1.H1 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H3_R1_H1_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2
