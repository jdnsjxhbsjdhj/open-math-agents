import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H4_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart99

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(63608785639424, [(30,0x8402820080940004248200091042024220008c000122204208480041500800504208122200048440812080104440041109000422001105000441204010300203100080c200203029000920a041440010509200128100048880011490004488800c8), (4,0x803400200c101002880400a10)]),
(46493847880195, [(30,0x42840400a0801225000049200022420010888400212012054000094800045082001301000484404120800244200810a2000414800104800440c0010d010003200200c400403084000c110003020080520200128001045080011200404320080c8), (6,0x4003200800c400803081000b008002902800a20)]),
(75911864013828, [(30,0x808284082094020024800108c0100222010084840020a00125100801420010504400122000448400092080804482001108020428208108808040c0800d020003200020c410003080020c08040248008052002014200104a200012210004501000c8), (6,0x23200400c400083080008c10000b021004a20)]),
(72156705752581, [(30,0x20248004091004024210008c001820a201052080014410005040021300004488060120800844840211100184420201089000414040104809040c1000c800083104000c20002302400092004014408005080101284000488008114002044802010c), (5,0x80d000043040004c0804028800c0940)]),
(17779481496328, [(30,0x83080008a401002880004a08240a44000488804121200408284001441200508400141100050230013006004842001120200442080105000241200210300103408000c800203080050c1010014800105104001421080488020114200044820010c), (2,0x83400800c40)]),
(71115350215177, [(30,0x4002900008a20002282080092030024400108c001022200c0828010148005050401014081004841001208080448004111020044204010a0004422004105020040c1000d000103080800c100102480010510100142004048800811210004320000c8), (5,0x2000c800013082000c10000b020200b00)]),
(44381022784394, [(30,0x2042840008a080012500080910001230000888800420a01005400401480200510002141000450200813010204880011208004422004105040841240010300403080030c100403020080920400144100050a000128020048820011402004301000c8), (6,0x803202000c408003042008c080102c00020a20)]),
(26949060904331, [(30,0x12422000888004212000282820115000025201001420002502200122200048404012080044480011110020442020108a000414200104802040c4000d004003100800c10010302004092060014420405080041281000488100114001044800410c), (7,0x20d000813100200c208042900002a080012480020910)]),
(47369929398798, [(30,0x2222010084802020a002852002094222004c008012200084840041208200448010111020044208090a020042240010512004120080d000023204000c200403040010c0a00024840005200101440008509000128040045000411244004302000c8), (15,0x200d008003200040c404003040008c080102c01000a404002880002a108002820200940080248020291048024210008c0)]),
(38160147982737, [(30,0x5002c00100a208002840008a084002480004910100230200088800821220008280801500010510001142020050400094084004c000112220004840021110010428000908800241200110308003201000c40002304040852002014420004882000c8), (3,0x8c401003040400c08)]),
(22199178890002, [(14,0x13401000a20010a84000890800094410004c0400121000844400090880043400200c8000212200204308000c8)]),
(14088304016536, [(25,0x100c800803080080b000012900010a100102820200848100150240051080014100045020101300010488010112004044401011080104280100c408003040080520400128010045004011200204300020c8)]),
(53573280471193, [(17,0x400d000083200010c400302900040a200102840400908020141200050200413002004220800d002003200040c0800814804004880400c8)]),
(70923799660571, [(28,0x83200008c104002900400a104002820100940040230001088800420a0004540400148000851000094200045020041301000484400112001044420010a00404140008c20200302002092000814802005100021280040450800112)]),
(21475696468257, [(25,0x10d002003202000c402003020200a400802880200a1000128208009401002480440908010230000254004014400105022001220800482002112020042808010310003208000c10008248040052010010c)]),
(29280349360674, [(17,0x200c200803020002a40400284000894001024200808c00041410010502008122000444808010a00804128000c2100014400104882000c8)]),
(82056995734691, [(6,0x2003400200c20000a9020004440008c80400308)]),
(61921100432933, [(12,0x83400040c200013020100a400022302000540800144010044200110a00024220800488008112)]),
(11901905153446, [(7,0x800c200803040020b00000a4201008480041440010502)]),
(12821597493417, [(4,0x803042010a400009220010320)]),
(45083137381040, [(8,0x4003080010c10100290000490800123000045020081110024310)]),
(40940341643826, [(10,0x4003400004c808003041000a4008014200104280010c400101480040510400122)]),
(100125295379251, [(3,0x20c084002900100310)]),
(85478877092664, [(6,0x40308080094000094080104448000c40400304)])]

private def part0 : List Nat × StartCommands :=
  ([4290, 4292, 4296, 4364, 4370, 4372],[.inl 863,
  .inl 863,
  .inr [.inr [(40,0x37c37c01c01c01c01c000000000)], .inr [(39,0x37c37c01c01c01c01c000000)], .inr [(40,0x37c37c01c01c01c01c000000000)], .inl 863, .inr [(37,0x36c36c01c01c01c01c000000)], .inl 863, .inl 863, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 863, .inl 863, .inr [(29,0x0)], .inl 863, .inr [(27,0x0)], .inr [(27,0x0)], .inl 863, .inl 863, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inl 863, .inr [(21,0x0)], .inl 863, .inl 863, .inr [(20,0x0)], .inl 863, .inr [(15,0x0)], .inl 863, .inr [(13,0x0)], .inr [(13,0x0)], .inl 863, .inl 863, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [(5,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr [], .inr []],
  .inr [.inr [(37,0x37c37c01c01c01c)], .inr [(37,0x37c37c01c01c01c)], .inr [(37,0x37c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x37c37c01c01c01c000)], .inr [(37,0x37c01c01c01c01c)], .inr [(35,0x37c37c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x37c37c01c01c01c000)], .inr [(36,0x37c37c01c01c01c000)], .inr [(37,0x37c01c01c01c01c)], .inr [(35,0x37c37c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4386, 4392, 4418, 4420, 4424, 4620],[.inr [.inr [(37,0x37c01c01c01c01c)], .inr [(35,0x37c37c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x37c01c01c01c01c)], .inr [(35,0x37c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(30,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4626, 4628, 4642, 4648, 4674, 4676],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 879,
  .inl 879])
private def part3 : List Nat × StartCommands :=
  ([4680, 4866, 4868, 4872, 4880, 4896],[.inr [.inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(15,0x0)], .inl 879, .inr [(13,0x0)], .inr [(13,0x0)], .inl 879, .inl 879, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 879, .inl 879, .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(26,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4928, 5132, 5138, 5140, 5154, 5160],[.inr [.inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5250, 5252, 5256],[.inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5440, 6184, 6216, 6280, 6336, 6408],[.inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4272] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4272] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4272] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4272] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4272] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4272] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4272] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4272] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4272] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 640, 4272] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 640, 4272] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4272] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4272] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart99

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(19380147619333, [(18,0x203400010c100013020100a200102500100908400230110089000820a001050840414100084c0020128000448802012080084484000c20002302)]),
(61768536478472, [(26,0x83400008c802003100028c200023042008a401002840404a0880025010008c02022280018890401222000484801020a080054008014210005020061280004490100122040048400212080103400080c20014304)]),
(18332349630985, [(22,0x8003402000c800013082000c10000b020200b004002900008a08004230001089002020a005050401014090004a0080124010048410012080804481000d000103088000c0a000148)]),
(70769301851018, [(25,0x2000d000803202000c408003082000c108023020040b000082880810a10002282000494000123000408900022220010828040150000850400114080204c000812200044820100c2000c3040100c0a000148)]),
(84457048194200, [(25,0x100d000413200040c400413080004c100302c00004a400042880040a10210282004090801122800048900082220200848010150200050400114080044a002112404404480100c201403040100c08020148)]),
(762359978137, [(26,0x1003400020c800043100410b0001029000c0a200102840080a0810024210008a000822400408880802120010540400142200050480014080104c0040128010049040012201004840800d000403040040c08004148)]),
(57235012307997, [(23,0x8c400023080008c108003021020b000102902000a104002500100908001228000482880015000205081001410040502004130000248402012080403402000c204003042400c08002148)]),
(40309781894178, [(19,0x100c101003020002a400042880010a1000225000409080012280024888200142001050400414080084c0400128080048800111208003400100c20002304)]),
(3165396276387, [(16,0x2803080020c080022c0001090802022802008480021500020504002130000449002012200044820200d004003080080c10200302)]),
(83739423129769, [(14,0x42c02000a2000428400809408002300040828800150200050880014100044a000112400104840011120100302)]),
(62675322540720, [(9,0x1000c2080024200048c0004150000450201012400024840101120020304)]),
(49738582149682, [(15,0x1000d008003040004b00400288080090804022800048481001300080488001121010048200811200043040040c08004148)]),
(92442956333621, [(13,0x4c800023020004a2080025000109080112301000828010140800449002012080104480008d00040304)]),
(44402089170999, [(3,0x80a1000124200408c0)]),
(59148580084536, [(9,0x100d001003020010a40004284020088820020a20005400101240020148)]),
(110594633512511, [(7,0x8c080012880200a1040021200024840100d00002308)]),
(107772594719432, [(5,0x2000c0804028800808c00011500002484)]),
(49276853159393, [(3,0x2000c0800115000024a0)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4420, 4424, 4620, 4626, 4628],[.inl 863,
  .inl 863,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x37c37c01c01c01c01c01c)], .inl 863, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 863, .inl 863, .inr [(16,0x0)], .inl 863, .inr [(15,0x0)], .inr [(15,0x0)], .inl 863, .inl 863, .inr [(15,0x0)], .inl 863, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [(5,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr [], .inr []],
  .inl 15,
  .inl 15,
  .inl 15])
private def part1 : List Nat × StartCommands :=
  ([4642, 4648, 4674, 4676, 4680, 4866],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4868, 4872, 4928, 5132, 5138, 5140],[.inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([5154, 5160, 5186, 5188, 5192, 5250],[.inl 15,
  .inl 15,
  .inl 879,
  .inl 879,
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inr [(15,0x0)], .inl 879, .inr [(9,0x37c000000000000)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x37c00000000037c)], .inl 879, .inl 879, .inl 879, .inl 879, .inr [(3,0x0)], .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5280, 5312, 5378],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5380, 5384, 5440, 6184, 6216, 6280],[.inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6288, 6304, 6336, 6408, 6464, 6664],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4400] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4400] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4400] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4400] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4400] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4400] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4400] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4400] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4400] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4400] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4400] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart104

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart119

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(47081751681024, [(30,0x108212001054020014101004a000912401204880401210020482004111011044204010a01044140080c400203081080c080042a00040a1001028290009200082440100830004144001050820012802003201800c226002a0180094040023004004c), (10,0x803400800c200803040500a201402842100a0802025000909208002441080908)]),
(55581636318212, [(30,0x80142001050408012410004880011210002482020112080044208810a00404140800d020003200020c40008302a000b000102a0010092008024401008a204020c008052002014208104a040011400203120000c210202a0010094008023010004c), (13,0x400c400083080008c10020b020080a400012882020a10208250100092004021210008280801480012510)]),
(102943014551813, [(30,0x2012800204880301208008448410111008044201010a04003200020c410003080008c080022c00020a800802900020a200042824000922000244800090800822808008500401440800508050128010045002010c014030a0080a8004023088004c), (18,0x303400040c400103040004c088002900100a2020028400c0940020248004091004024200608280101502000520810144104050480014080884c0)]),
(33379246681222, [(30,0x20014400105040009409008488020121040044800211090004281000c406003086000c080102c04000a802802904800a1020028201209108002420800850800148804051200012808004300080c820003100020c210002a0200094200023002004c), (12,0xb400208c104043020020a200082840100a0802025008009200402440010848200a0a0008520)]),
(84546609560336, [(30,0x2244002084801820a000252008014400044c08001280a00490800120801044208010521003200800c230003024000a802002880400a100102820400909004214480083000214408005080400c804103102400c241002a0040094800023002004c), (8,0x13400100c408003080008c08800ac01000a40000a840004920)]),
(45424114963738, [(30,0x2150000451001013008004a0200122001044804010a08003204000c408003080220c100102c00200a210002844000a09000248080091020024204008520021480200510014142400045000410c02003200020c202102a2200094800023100004c), (10,0x83400100c40c003080004c108003020020a200202840400910000a421000848)]),
(12958990864799, [(30,0x213000104a003012404004880201210080482010112000444480010a20003100800c108002a01040a208002842080a080102480200911080242800085002020c2000520800144200850900012800084530000c480003084020a8400025100008c), (16,0x4003100040c204803043000c080802c00020a401002882000a108002480080910000a42000484800814800205108001420400504)]),
(10136839721376, [(30,0x40812810004902001221000484400120840044820011100104280800d008003200048c408003028000a800902900080a2008228208009210002440800909000228400085002020c00404a000410c80003200040c400402a0420094080023100004c), (16,0x2003080800c102002c01400a404002881000a10400a82004094008024800809104002120100828004150000852008014410104c0)]),
(23243861066915, [(30,0x20014080044900201220002484002112000844420010504803401000c404003080800c080802c00100a8120029008009200042440200908004228004085081020c4000521000128220045100010c00403210000c440003084000a8020025020004c), (15,0x2c400803080100c108002880004a1000228201009400042480010910004242020084800120a08005100201420800504)]),
(54842454484517, [(30,0x12840020920400244008090820020a200052001014101005020101241020484010112002044200110a00903402000c080802c08000a204402820200911010228000885001020c0040520010144004050804011404004300080c8008031010004c), (6,0x83400040c200013020900b00000a901000a20)]),
(44536951583272, [(30,0x803081200c100103020100b00000a820100908200144040050402014088004c040010500043080800b002002a00800a410002880800a0840024220008a080020c0040508002128002045020010c80003200800c420003081000a8002025100008c), (2,0x803400080c40)]),
(9591094192169, [(30,0x8001502000520800144200050880014080084c000812400084420110c101003020080b001002a00200a400082888000a10040282008092002024210008500401442000508800128200045100010c40403100400c200802a0010094008023000404c), (14,0x8003400008c400103080220c100803020800b000082900040a20042282001094000424800089108002122020828)]),
(105906145299628, [(28,0x43400010c100023020180a10008250008092040024208008280009440008502400128000849080012201004820021110080320a000c100042c00800a800042820008908010228008052000414400405088001284000320010094)]),
(66027775623470, [(30,0x100284080094002024400809080402121000828002144000450811014101004c0002128010048801012100104420100d010003200100b004002900008a1000228201009084002140040830200148008050a00011408004301000c801002a0400094), (7,0x400d000403102000c208003040100c080012c00004a20)]),
(49481158726192, [(15,0x100d000803101000a08001242020050800114080104a02000c800043100020a10010282800083040014408004300400c4)]),
(56335651916338, [(20,0x4003400200c400012121000540080142040050210013000044a000112100043100080a4001028200208a0200214004052001014400104500400c4800030810008c)]),
(49013573944115, [(30,0x13040020c084002c01000a400802842000910001242010084802014800025040201240100488002120808044840011100103400400c401003080080c080022a00040a1000224200208a04001440040508004128008045002010c080032002008c), (2,0xb400200c20)]),
(89072433403959, [(21,0x800c400012820040908000948040051000094200104a000812400083401000c800043102000c100802908008a21000284800092100020c020051000814201003200400c2)]),
(58564567746745, [(15,0x100c400402c00080a081002480020540008144001050801011090003200080b0001028440008a000820c02005110000c2)]),
(93161075512126, [(16,0x2003100800c080882901000910800150000852000812100804480400c1004029000808a001020c10004510000c800203100100c2)]),
(4611238562504, [(14,0x403080800a1000220a004454000413000044424000c200043044000c0802029001008a0010148400031008008c)]),
(101314027148105, [(8,0xa48004090800814088004c08000d0002028400108a0040128)]),
(84220895692874, [(13,0x800a40020250001050800114080804a001011090003102000c100202900080a2002028400088a0100148)]),
(3702669784525, [(7,0x200d0000128200028488000d0008030400808a00040c2)]),
(103707299721433, [(7,0x10a0802012820003082000c10002290001052040008c)]),
(65782047716698, [(3,0x200a0804005200100c4)]),
(48455991645418, [(8,0x4003080040a0804015002003201000b0100020c0080520002114)])]

private def part0 : List Nat × StartCommands :=
  ([4172, 4236, 4244, 4264, 4290, 4292],[.inr [.inr [(40,0x0), (3,0x0)], .inr [(40,0x0), (1,0x0)], .inl 863, .inr [(40,0x0)], .inr [(37,0x0)], .inl 863, .inr [(38,0x0)], .inr [(35,0x36c00000000036c000000)], .inl 863, .inr [(34,0x0)], .inl 863, .inr [(33,0x0)], .inr [(33,0x0)], .inl 863, .inl 863, .inr [(28,0x0)], .inl 863, .inr [(26,0x0)], .inr [(26,0x0)], .inl 863, .inl 863, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inr [(4,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0), (4,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x14000000000000000)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(29,0x0)], .inr [(29,0x14)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x14000014000000000000000000000000000)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x14000000000000000000000000000000000000000000000000000), (4,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000000), (4,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x0)], .inr [(39,0x14000000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(35,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(36,0x14000000000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(35,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x14000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(39,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(36,0x14000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(28,0x14)], .inr [(28,0x14014)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(39,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000), (1,0x0)], .inr [(38,0x14000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(37,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(36,0x14000000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(35,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(29,0x14)], .inr [(29,0x14014)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x14000000000000000000000000000000000000000000000000000)], .inr [(40,0x14000000000000000000000000000000000000000000000), (2,0x0)], .inr [(38,0x14000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(39,0x14000000000000000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(36,0x14000000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(35,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(29,0x14)], .inr [(29,0x14014)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([4296, 4364, 4372, 4392, 4418, 4420],[.inr [.inr [(39,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(33,0x14000000000000000)], .inr [(28,0x14)], .inr [(28,0x14000014014)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(38,0x0)], .inr [(38,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(33,0x14000000000000)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x14)], .inr [(26,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(37,0x14000000000000000000000000000000014000000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(36,0x14000000000000000000000000000000000000)], .inr [(36,0x0)], .inr [(34,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(32,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(32,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x14000000000000000000000000000000000000)], .inr [(36,0x14000000000000000000000000000000000000)], .inr [(34,0x0)], .inr [(34,0x14000000000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(32,0x14000000000000000000)], .inr [(31,0x14000000000000000000000)], .inr [(30,0x14000000000)], .inr [(30,0x14000000000)], .inr [(30,0x14000000000000)], .inr [(29,0x14000000000)], .inr [(30,0x14000000000000)], .inr [(29,0x14000000000)], .inr [(26,0x14)], .inr [(26,0x14014)], .inr [(24,0x14)], .inr [(24,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(34,0x0)], .inr [(36,0x14000000000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(33,0x14000000000000)], .inr [(32,0x14000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(32,0x14000000000000)], .inr [(28,0x14014)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(36,0x0)], .inr [(38,0x14000000000000000000000000000000)], .inr [(33,0x14014000000000000000000000)], .inr [(35,0x14000000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(32,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14014000000000)], .inr [(31,0x14000000000)], .inr [(32,0x14014000000000000)], .inr [(28,0x14)], .inr [(26,0x14)], .inr [(26,0x14)], .inr [(26,0x14000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part2 : List Nat × StartCommands :=
  ([4424, 4620, 4628, 4648, 4674, 4676],[.inr [.inr [(34,0x0)], .inr [(34,0x14000000000000000000000000)], .inr [(33,0x14000000000000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(33,0x14000000000000000000000)], .inr [(30,0x14014000000000)], .inr [(30,0x14014000000000)], .inr [(30,0x14014000000000000)], .inr [(29,0x14000000000000014000000000)], .inr [(29,0x14000000000)], .inr [(30,0x14000000000000)], .inr [(26,0x14014000000000000000000000000014)], .inr [(26,0x14014)], .inr [(24,0x14)], .inr [(24,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000000000000)], .inr [(34,0x14000000000000)], .inr [(32,0x14000000000000)], .inr [(34,0x14000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14000000000000)], .inr [(32,0x14000000000000)], .inr [(32,0x14000000000)], .inr [(32,0x14014000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(28,0x14)], .inr [(28,0x14014)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14014000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(30,0x14014)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000000)], .inr [(33,0x14014000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4738, 4740, 4744, 4752, 4768],[.inr [.inr [(32,0x14000000000)], .inr [(32,0x14000000000)], .inr [(31,0x14000000000)], .inr [(31,0x14000000000)], .inr [(28,0x14)], .inr [(28,0x14014)], .inr [(26,0x14)], .inr [(26,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14014)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14000000000014)], .inr [(29,0x14014014000014014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(30,0x14014)], .inr [(28,0x14014)], .inr [(28,0x14)], .inr [(28,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(30,0x14000014000014000014014014)], .inr [(28,0x14)], .inr [(28,0x14014)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x14)], .inr [(30,0x14014)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4800, 4866, 4868, 4872, 4880, 4896],[.inr [.inr [(30,0x14000000000000000000000000000014)], .inr [(30,0x14000014000000000014014)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([4928, 5132, 5140, 5160, 5186, 5188],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5192, 5250, 5252, 5256, 5264, 5280],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part7 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part8 : List Nat × StartCommands :=
  ([5440, 6184, 6216, 6408, 6416, 6432],[.inl 7,
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7]])
private def part9 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6720, 6912],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7]])
private def part10 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7424],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 2176, 4146] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4146] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4146] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart119

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart220

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(57424032897024, [(30,0x410228000488810821214008300041500040520040142090050400812210204824441108100428400108900441204010300042a00040a100102829000920400230001088886021201008310001480410509100128808044810010c08003080800a2), (11,0x200c400803040040a800082900100a208402820020940004248200091002024210008c0)]),
(23936315347972, [(30,0x4944028050800414110804884011210002482020112080044208810a002042202010328802c00040a80080284080092001023000208a0480222108084804020c049052002014200084c0200128820048810011280103084000a8020828802008c), (14,0x1003100020c20000b020004a800012902020a1020825000108c004022804008880402121400830400a0a0200520)]),
(98416282872584, [(30,0x220c1000520480142004050440014080104a01001220640484080910800843000410a001042200210302002a08000a10040282002090828023000088a1000222800084810014804004c042011208004300100c800c03080800a8040028801008c), (13,0x20d002003100020c104002a02008a401002840400a08000a50014092024024408408a04002220100848)]),
(44411374275081, [(30,0x4230020088810020c008082800414101405022001301100484500120808044820010c0100428101108800240c1000b000402a00010a0801024860008c008020c0400508008130004048800811210004300080c808203080080a8012028800808c), (10,0x2003400004c20000b02000ca804022900008a2001228208009201802440200908)]),
(99081725223562, [(30,0x80144001850404014080204c00009281000488008121002048200210480402c04100a800402880008a10042248804090814023000408a1000222840084840420c010052041014209004c0010128020048808010c01083201400a8100028810008c), (13,0x100d000803202000c408003042008c08240a84008091002023002008a0040222000484800420a0100520)]),
(32575465481611, [(30,0x94080c04a02001222040484101112012044202010c0080422200104842040c8000b000102a00040a200022840800a081002488000908002230010088800421204008300801482000508040128104048808011201004300800c840002a20000a2), (18,0x83400004c402003080200c100803020090a808002900080a10001a82200092010023020008a020020c001082820015000805201001422000504)]),
(105644043049486, [(30,0xa148008050802014102004a00041208200448080110802043000090a12004120200b000102a00200a210802844000a080802480020908040230220084800420c2000521000128800048800411204004308800c810003082000a8080028808008c), (17,0xa00d00a003200040c404003040008c080012a000c0a200102842000a08080250020091048024200808a0042212004283002020a0080540)]),
(37989557487764, [(30,0x11500004520800144020250402013008024880041210010482020112008044200090c2000428100108820040c2000b000802a00400a20100284005092008023000108a0080222080084810014800084c0010122080044a0000c2010028800208c), (15,0x2d000103100040c102003020200a802002900400a20004284002092002024400809080082280202888000a0c0100828)]),
(31027650831512, [(30,0x114088004c010012804004884001210040448010110840443010410a000440c0010b000402a01000a200802844000a0900024210008c24002280080889000212010083000214210004c0100128010044800810c00083204400a8810028800408c), (14,0x13200040c400803080100c080012900010a2021028200029100102280a0084800120c04005209001440400508)]),
(10048275398683, [(30,0x4023000048a0200222000884810020a10005200009420400502020130100048400290c080042840010480022c00008a800402880800a1020028222009202002420080888040212000852002014200084a020012204004482000c2002028900008c), (9,0x8c100802a00200a400012880400a1040028203009400802480040910)]),
(71812713177377, [(30,0x95001005100041410010502002112000443008010a010041230010301002c00400a200042840400a08400248400090880022820008880102120080830900148001050900013001004a2000122001044810010c00203200100c200402a04000a2), (12,0x43402000c800802880010a100012820800940140248000291011024200508c00012120010828)]),
(80010946943139, [(30,0x800222020084801020c0800540010148008050800814100044c00201220020482002112000844204010c0010422200104808040c0200b000402a02000a20020282080092008024280008a010022200084c008011240004301000a8100028810008c), (9,0x800d006003200200c200083020008a08200250009092010024228008c0)]),
(79341487687205, [(29,0x20d000103080004c080042a00100a40001284002094000824400088c0004222008082880015001005020009280020484010112010044200090881004128000a2002028400808c0800228200084801020c004052040012808004880080c8)]),
(30054716089382, [(30,0xa3000108281001480200510004142200050400414080084a0100120802044208010c0080428040104808040c0080a800102880040a0a00024205008c20002122000830002148400050840012800084300040c800203082000a8000828800808c), (7,0x1000c801003040008a800102901000a084002500102908)]),
(38302947574695, [(29,0x80c801003080004a800a02900200a200802840200940400244120090808021200108300011300080484002112004042840010481002884000a1020024208008c0008222002084840020c080052020014208004c002012202004480400c2)]),
(24430615694508, [(15,0x2c8001029000809204002420002888100150000251000214090004a0800122000428210008c004022200404c010010c)]),
(58981613273390, [(28,0x403200100c101002a00400a400012840400a08010244008090840020a010851000114210084a0010121000844820010880022840008a08040242100084801020c080052002014201004a000212208004304000c8100030880008c)]),
(46199530703410, [(13,0x4c800803100100a200022480800908040228100088804020c100051004014082004a000208a010008c)]),
(90424321704501, [(8,0x13040100a2080025000048c002014400044c00081280010448)]),
(84345005792056, [(11,0x4a2000214400085081001282000448000908a00028800208a020014200084c08000a8)]),
(74239050911929, [(5,0x8c80010290004042210008c0080228)]),
(89267224838458, [(8,0x243080002a80200242200054000414400084c000109080040c2)]),
(30241990150856, [(4,0x4030800208480011500100484)]),
(8983204975458, [(7,0x2000c8000828800204c0080108a00024280004c0040128)])]

private def part0 : List Nat × StartCommands :=
  ([4236, 4258, 4264, 4290, 4296, 4364],[.inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(32,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4370, 4386, 4392, 4400, 4418, 4424],[.inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4626, 4642, 4648, 4656, 4674],[.inr [.inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4738, 4740, 4744, 4768, 4800],[.inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5132, 5138, 5154, 5160, 5168, 5186],[.inr [.inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5250, 5252, 5256, 5280, 5312],[.inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6280, 6304, 6336],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4180] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4180] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4180] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4180] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4180] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4180] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4180] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4180] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4180] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4180] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 768, 4180] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4180] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4180] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart220

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart276

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(39831846852608, [(3,0x8c200102a00080908)]),
(67989907538563, [(8,0x23401000c802002880400a0800124800089080082280010888)]),
(32732408370180, [(3,0x2c080012a02000920)])]

private def part0 : List Nat × StartCommands :=
  ([6280, 6304, 6408, 6432, 6664, 6688],[.inr [.inr [], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6784, 7176, 7200, 7296, 7424],[.inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 6224] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 6224] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 6224] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 6224] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart276

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart283

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6784, 7176, 7184],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part1 : List Nat × StartCommands :=
  ([7200, 7296],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 6464] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 6464] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 6464] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 6464] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart283

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart287

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 6720] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 6720] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 6720] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart287

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart323

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(10778793575939, [(15,0x800c4000825000029200082281400848040150000252010014108004c0100111000244280010c000440c0020a80002284)]),
(53416972964868, [(21,0x400c40008250100092000423001008a00402120200540080148001050408013002004a00011210200448001111080044200810c004041402010322003200840a80020284)]),
(96979927706758, [(7,0x4094000123010008a000214804004480010a80200284)]),
(73807151635851, [(8,0x2001500080520010128004048400111220004140081030002284)]),
(40223103818254, [(15,0x40c4000425000c08a0042212002852001013002004a00801120008444080110900043040010500023200100c100102a0)]),
(63980966120208, [(6,0x1023020008a0400212000252010012110002a0)]),
(10174179554582, [(3,0x209201001280002448)]),
(71056211367322, [(12,0x4031000028c0002228000854020013010004a0200121008044201010c00044140101030088304)]),
(10162967173535, [(10,0x2025020008c00081480400504004128008048400211200084440800c108002a0)]),
(13298078736673, [(11,0x40094004024800408c000095000084481001110008430040105020040c8000c108002a0)]),
(54431240558633, [(4,0x121200105400041210004304)]),
(64398775815340, [(3,0x809204001280800304)]),
(49791092591280, [(5,0x284800415000404a00041030020304)]),
(70550150284083, [(3,0x805200021030040304)]),
(5100501416501, [(3,0x4004a00041120800320)]),
(27170401141560, [(5,0x2000c40000a4800088481001108400304)]),
(88589476242361, [(3,0x205402001280100320)]),
(62726439181252, [(4,0x40024804004c00041210002304)]),
(90750513138505, [(3,0x292002015008004a0)])]

private def part0 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4866, 4868],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [(33,0x1dc1dc0001dc1dc1dc0001dc1dc0000001dc0001dc1dc0001dc1dc0001dc0000001dc1dc0000000000001dc1dc0001dc000)], .inr [(26,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc)], .inl 463, .inr [(27,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc1dc0000001dc1dc)], .inl 463, .inl 463, .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc1dc000000000)], .inr [(21,0x1dc1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc)], .inr [(22,0x1dc1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc1dc1dc0000001dc1dc0000001dc1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inr [(18,0x1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0001dc1dc1dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0001dc1dc)], .inr [(13,0x1dc1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inr [(33,0x1dc1dc0001dc1dc1dc0000001dc1dc0001dc0001dc1dc0000001dc1dc1dc0001dc0001dc0000000000001dc1dc0001dc000)], .inl 463, .inr [(24,0x1dc1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0000001dc1dc0001dc0000001dc1dc)], .inl 463, .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0000001dc1dc0001dc1dc0000001dc1dc)], .inl 463, .inl 463, .inr [(23,0x1dc1dc0001dc0000001dc1dc0001dc0001dc0001dc0001dc0001dc0001dc000000000)], .inr [(20,0x1dc1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc0001dc000)], .inr [(20,0x1dc1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc1dc1dc1dc)], .inr [(18,0x1dc1dc1dc1dc0000001dc1dc0001dc1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0001dc1dc1dc0000001dc1dc0001dc0001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc1dc1dc1dc0000001dc1dc1dc0001dc1dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc1dc0000001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc0001dc1dc0001dc0001dc1dc)], .inr [(12,0x1dc1dc1dc1dc0001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc0001dc)], .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(26,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc0000001dc1dc)], .inl 463, .inr [(27,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc0000001dc1dc0000001dc1dc)], .inl 463, .inl 463, .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc0001dc0001dc000000000)], .inr [(21,0x1dc1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc0001dc000)], .inr [(22,0x1dc1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc1dc1dc0000001dc1dc0000001dc1dc1dc0001dc1dc0000001dc)], .inl 463, .inr [(20,0x1dc0001dc1dc1dc0000001dc1dc0000001dc0001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc1dc)], .inr [(17,0x1dc1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0001dc1dc)], .inr [(13,0x1dc1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463]])
private def part1 : List Nat × StartCommands :=
  ([4872, 4896, 5132, 5138, 5140, 5154],[.inl 463,
  .inr [.inr [(24,0x1dc1dc0001dc1dc0001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc0000001dc1dc)], .inl 463, .inr [(25,0x1dc1dc0001dc1dc0001dc1dc0000001dc0001dc1dc0001dc1dc0000001dc1dc0000001dc1dc)], .inl 463, .inl 463, .inr [(23,0x1dc1dc0001dc0001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc000000000)], .inr [(20,0x1dc1dc1dc1dc1dc0001dc1dc0000001dc0001dc1dc1dc1dc0000001dc000)], .inr [(20,0x1dc1dc1dc1dc1dc0001dc1dc0000001dc0001dc1dc1dc1dc1dc0001dc1dc)], .inr [(18,0x1dc1dc1dc1dc0001dc1dc0000001dc1dc1dc1dc0001dc0000001dc)], .inl 463, .inr [(18,0x1dc0001dc1dc1dc0001dc1dc0000001dc0001dc1dc0001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0001dc1dc0001dc0001dc1dc0001dc1dc0001dc)], .inr [(16,0x1dc1dc1dc1dc0001dc1dc0001dc0001dc1dc1dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc1dc1dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0001dc0001dc0001dc000)], .inr [(17,0x1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc000)], .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc0001dc1dc0000001dc0001dc1dc)], .inr [(12,0x1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(18,0x1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc0001dc)], .inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc1dc1dc0001dc0001dc)], .inl 463, .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc0001dc1dc0000001dc0001dc1dc)], .inr [(12,0x1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc0001dc000)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5250],[.inl 463,
  .inr [.inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc000)], .inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0001dc1dc1dc1dc1dc)], .inr [(14,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0001dc)], .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc)], .inl 463, .inr [(13,0x1dc1dc0000001dc1dc0001dc0001dc1dc0001dc)], .inl 463, .inr [(12,0x1dc0001dc0000001dc1dc0000001dc0001dc)], .inl 463, .inr [(10,0x1dc1dc0001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inr [(17,0x1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc0001dc1dc)], .inl 463, .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc1dc1dc000)], .inr [(14,0x1dc1dc1dc1dc0000001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(15,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inr [(15,0x1dc1dc1dc0000001dc1dc0000001dc1dc1dc0001dc1dc)], .inr [(13,0x1dc1dc0000001dc1dc0001dc1dc1dc1dc0001dc)], .inl 463, .inr [(12,0x1dc1dc1dc0000001dc1dc0000001dc1dc1dc)], .inl 463, .inr [(10,0x1dc1dc0001dc1dc0000001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(5,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5380],[.inr [.inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc0001dc1dc0000001dc0001dc1dc)], .inr [(12,0x1dc1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc0001dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inr [.inl 463, .inr [(12,0x1dc1dc0000001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(10,0x1dc1dc0001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inr [(12,0x1dc1dc1dc0000001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(10,0x1dc1dc0001dc1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc0001dc000)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(6,0x1dc1dc1dc0001dc000)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463]])
private def part4 : List Nat × StartCommands :=
  ([5384, 5392, 5408, 5440, 6184, 6192],[.inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(4,0x1dc1dc1dc000)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [(6,0x1dc1dc1dc0001dc000)], .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([6216, 6280, 6304, 6336, 6408, 6416],[.inr [.inr [(3,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part6 : List Nat × StartCommands :=
  ([6432, 6464, 7176, 7184, 7200, 7232],[.inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4688] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4688] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4688] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart323

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart330

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5138, 5154, 5168, 5186, 5200, 5250],[.inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc1dc1dc1dc)], .inr [(7,0x1dc1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(5,0x1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inl 463],
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5392, 5408, 5440],[.inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(5,0x1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part2 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 7184],[.inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463],
  .inl 463])
private def part4 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inl 463,
  .inr [],
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 5132] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 5132] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 5132] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 5132] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 5132] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 5132] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 5132] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart330

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart374

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(40431247033731, [(26,0x23400800c400803080080a802002880010a1000094820005100011420400484002112001244202010a0088424004108a00041480210480482880008a10004250420092018024201008a0200222004085004020c)]),
(23693651629060, [(30,0x1003100020c200023040002c080012880024a10008148001251008014202004904001220002482010114080044200810a0004424008108800441402010300102a00020a4200828200809402402488000908048228004089008022200a084a00020c), (1,0x8c80)]),
(38166317794821, [(29,0x80d00000b200002c40000b080004c080012a00400a40040288040051000114200204900081220040482010114000844800211080404282001090080422400105008040c0008a800082881000a10004282400092010822408008500a0212)]),
(81592619436682, [(28,0x403400200c808003102000c108023020012a10040148020051000114080024a000812200244820801090004422004105000841240010310002a00100a400042840400940002248804090801022840108910002220400850100212)]),
(26610202352142, [(30,0x103100800c204003040008c081012a00400a400202880040a10800282002852002014202004a00021240400484004120924045000090a100041440010490102a02000a410002844000a0802025080009200082420100890800214220084800420c), (2,0x2803402800c80)]),
(108878061341458, [(30,0x13400008c400013080020c104002880002a1004028200025100041408020490020122100048440012080204500801120800424004908820240c0800a808002900400a20820284080094100024801009080402281000888200214080084810020c)]),
(64648419231892, [(29,0x2d000103100042c102003020200a806002900400a200042840004520000944040050200092200104840041208080448020110a000428100108800241408010300802a00400a21000284200094000424808009080842284200888002212)]),
(4710242827416, [(23,0x104c800803080004a402102820400520900144001050800114088004902001210080450010112004844210010a000440c0100a800082900400a1000825000808a0020222200085204020c)]),
(53502948562330, [(30,0x83400800c800403100004c108003020800a400082880040a10010148004051001014090004a0006112000844204010a04004240101088004414010104804040c0200a20200250400092020024210008a00202242000888100214040084800820c)]),
(93021476262303, [(30,0x1003041000c080022a00020a400022880004a080801442000508010140804049090012200804840801142040448040110a000428100105010041280010301002a08000a408002882080a080042504000908100224001088a000214400084802020c), (2,0x4003100040c20)]),
(64979520893345, [(20,0x2003400800c808003020200a40001282080050820014080804a040012408004880801120020442100109040041410010320002900110a10800228000888900020c)]),
(36086618357923, [(6,0x10028200025200201220800424004104a000222)]),
(18405188178468, [(16,0x13200400c100013020008a801402840800a0800814404004a02001212000424800108801041200090302002820040920100224)]),
(2029955455145, [(4,0x228220005080041088100414)]),
(59383209558570, [(12,0x100340002050800214088004a0400121004045080011080024241000a080102284000888800214)]),
(111867961606446, [(17,0x400d008003200100c201002a00004a1004014809005020021280004448020109010042208010503004120008a080082480800890200222)]),
(109734845959602, [(3,0x805080041281000288)]),
(83369016722227, [(13,0x2d004002a01000a4020014081004a002012400084500041120040442002103000428200208a0008224)]),
(20070609388085, [(7,0x100520008128000445080010480802880020a08010228)]),
(27900823771191, [(6,0x8014800104a000812408004500801030002288)]),
(97561546349374, [(3,0x20a401001088040290)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4644, 4648],[.inr [.inr [(35,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4680, 4688, 4738, 4740, 4744],[.inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c00618c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c00618c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c00618c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c00618c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4752, 4768, 5132, 5138, 5140, 5154],[.inr [.inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5156, 5160, 5186, 5192, 5200, 5250],[.inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5280, 5378, 5384],[.inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6216, 6224, 6280],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6288, 6304, 6408, 6416, 6432, 6664],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6784, 7176, 7184],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4420] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4420] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4420] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4420] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4420] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4420] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4420] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4420] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4420] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4420] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4420] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart374

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart379

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(90221296323073, [(22,0x13080008c100803020010a80002150020052040014404005040101242000488880121201848224010a080042209010481402a00200a21000282800092208024200208a0040222)]),
(75444056234499, [(22,0x23400200c802003100080a808002902810a20048150200051000114200204a010012110004828001140008448002109001042280210480202a00020a210002480400908040228)]),
(97910686503940, [(25,0x8c801003100020c200023040002c080012880200520004944020050800414102004904001220002482010114080044200810a0004424008108808040c0040a80002282090092200024201008a0080222)]),
(73327067537541, [(26,0x8203400002c80000b040002c081002900100a208001480400510001142100050480014080404820101140004448400111000844201010a08004240201088080412020103000a2880020a090002480080908080222)]),
(98583920651528, [(25,0x20d000083200020c100022900400a204001501000520080142004050400412802004901001220002482001114080044808011080104280041090010422000904800840c2000a800202880020908002228)]),
(35955907562378, [(23,0x200c808003102000c108023020040a20040150020051000214100024a0400122000448220011408004440801090004422102104900040c4000a80100288000892021024200408a0040222)]),
(80898427760909, [(26,0x1003400400c800013100202c101003020200a8000128810005100021420100504200940a0024a080012410004848001208200450004911000842840010882004120008a802002880200a090002480400908080222)]),
(88285932722702, [(18,0x2003400040c402003081000c100023020004a80020288002852002014220084908001210010482010114100041208010300802888000920008242)]),
(73262931773970, [(20,0x13402000c800023100004c208002a00012a404002880100520800141001050201012100024500801120800424800104800240c1000a8010028804008a0400222)]),
(90958176887068, [(23,0x20c800083082000c108002a01000a40020288000854010014802005044001242000484800120a008448080111080044200090a00044120010a800022880008a0a00024800208a0200222)]),
(108414639051167, [(18,0x4003100040c201003041000c080022a00020a4008014420005080101240400488020121020045081011201002a01000a208002824000908004222)]),
(11243634115106, [(19,0x200d000803100010a80000a9020005100041408008490002122000848400811400044480a011082004240100a80202282020092020024200088a0100222)]),
(27290525336739, [(12,0x2003400200c20000a9000025200201420004490020122000844420010900402a00200908800228)]),
(81194792655017, [(13,0x10c200803040200c088002a00020510800142080049000412100084440021109000424004108800240c)]),
(94783522190508, [(18,0x43080010c100023020100a80010290040054008214090004a000212420004880021110002424040104a00040c0010a082002484000908010228)]),
(92246403416366, [(5,0x4a4000212800044480008a08200222)]),
(36162218006064, [(8,0x103040100c08004150200051000412808004840081108100248)]),
(56958313115058, [(3,0x400a201001408080488)]),
(4204179854131, [(8,0x4002a0000250820014081004a002011200404420010a08010222)])]

private def part0 : List Nat × StartCommands :=
  ([4642, 4648, 4674, 4680, 4738, 4744],[.inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(29,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(29,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(29,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4768, 5132, 5138, 5154, 5156, 5160],[.inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5256, 5264, 5280, 5378, 5380, 5384],[.inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6216, 6224],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383,
  .inl 383,
  .inl 383])
private def part5 : List Nat × StartCommands :=
  ([6280, 6288, 6304, 6408, 6416, 6432],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6464, 6664, 6688, 6720, 6784, 7176],[.inl 383,
  .inl 383,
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
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4628] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4628] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4628] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4628] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4628] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4628] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4628] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4628] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4628] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4628] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart379

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart399

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5250, 5256, 5264, 5280, 5378, 5384],[.inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6216, 6224, 6280],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6288, 6304, 6408, 6416, 6432, 6464],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6720, 6784, 7176],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([7184, 7200, 7296, 7424],[.inl 383,
  .inl 383,
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5188] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5188] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5188] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5188] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 5188] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5188] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5188] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart399

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart420

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(109513387743232, [(29,0x200c801003080080b00100288001092000112400a04881081210800450100112001044400411080084240800c400203080080c10020302900092120824408008a10002248000541000148080051000414248004a080012440003402000c4)]),
(47047894467075, [(30,0x4003200800c400803083000b008002902800a2040012400204884401212000450000910810042810010900203404000c810803100800c210003044400c0800425002009100042421000540020148800051200014204004a200012480003201000c4)]),
(4761434248196, [(29,0x8c800043100020c20400288082094004024820004c04201220004484010114080044202810a20803200020c410003080200c10008302020094024024840009080402280040890080150008052002014206004900800d004003200080c4)]),
(77162468803205, [(27,0x2c202002c02004a40002130002049000812200404500031121000444002110800442820010904003200020c410003080008c0a000250400092200024400109080082240100540800148400050801012800404908000c8)]),
(73910629833230, [(22,0x8003200140c402003080040b0002028800404c0002124024045000090a00203400008c800403104000c200202500200910002242404089001014440004a010012400203400800c4)]),
(12919902046994, [(24,0x23100002b00400288001094000824800024c00081240080488400121002045020010900043400200c800103102000c08800248008091004024205008a200014400404a200012420003201000c4)]),
(39315501883671, [(16,0x8003200200920100130040044400210a00043104000c10002248001091001024202008a0040150002052008014240003400800c4)]),
(50786383772824, [(20,0x93200200c2000129000809401001240400488020114004044801011100104281000c800403101000c2080030410008a0012144000850840012800084900020c8)]),
(19838457223321, [(23,0x100c80020290001092000413001004900101222000484010114009044400411084004288000d000103204000c40010304010094010024810008a0010224040050a00012800404908000c4)]),
(83402360165786, [(6,0x2110820025000108a000422400805100800c8)]),
(88005039919519, [(13,0x20a40002130008048401011200044240800d000403044008908002228200051100012880004901000c4)]),
(1321417250208, [(16,0x43100800488040121000244400411080204240800d00800320004094010024240008a0004224040052100012800103401000c8)]),
(23233628345507, [(3,0x4004280800920004144)]),
(81403899517220, [(12,0x200290080049002012104004480020d004003042000941000224200051000412820004900800d0)]),
(11373501373351, [(14,0x203200400c20080250008048400211210004440400c80200250080090820014202004a0a000d001003200400c4)]),
(19416041593001, [(3,0x10a400400c08002144)]),
(70556926888365, [(4,0x8112100025000408a0200144)]),
(79592803164345, [(4,0x21029000404424000890080144)]),
(89923815258963, [(3,0x8a4008005110000d0)])]

private def part0 : List Nat × StartCommands :=
  ([4292, 4296, 4304, 4364, 4370, 4372],[.inr [.inl 11, .inl 11, .inl 11, .inr [(40,0x1a81a800000000019c19c00019819818c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c000000000), (1,0x0)], .inr [(38,0x1a81a800000000019c19c00019818c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c000000)], .inr [(38,0x1a81a800000000019c19c00019819818c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c00019818c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c00019818c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(34,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000000028028028000000000000000000000)], .inr [(31,0x1a81a800000019c00000019819818c18c18c18c000000000000000000028028028000000000000000000)], .inr [(31,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000000028028028000000000000)], .inr [(29,0x1a81a800000019c00000019819818c18c18c18c000000000000000000028028028000000000000)], .inr [(29,0x1a81a800000019c00000019819818c18c18c18c000000000000000000028028028000000000000)], .inr [(28,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000000000028028028)], .inr [(28,0x1a81a800000019c19c00000019819818c18c18c18c18c000000000000000000000028028028)], .inr [(26,0x1a81a800000019c00000019818c18c18c18c18c000000000000000000000028028028)], .inr [(26,0x1a81a800000019c00000019818c18c18c18c18c000000000000000000000028028028)], .inr [(26,0x1a81a800019c19c00019819818c18c18c18c18c000000000000000000000028028028)], .inr [(26,0x1a81a800019c19c00019819818c18c18c18c18c000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(23,0x1a81a800000000019c19c00000019819818c18c18c18c18c000000000000000)], .inr [(19,0x1a800000000019c19c00000019819818c18c18c18c000000000)], .inr [(20,0x1a81a800000000019c19c00000019819818c18c18c18c18c000000)], .inr [(17,0x1a800000000019c19c00000019819818c18c18c18c000)], .inr [(17,0x1a800000000019c19c00000019819818c18c18c18c000)], .inr [(16,0x1a800000000019c19c00000019819800718c18c18c)], .inr [(16,0x1a800000000019c19c00000019819800718c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 395, .inl 395, .inr [(7,0x1a81a800019c19c)], .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inr [(38,0x1a81a800000000019c19c00018c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c000000)], .inr [(37,0x18c18c00000000018c18c00018c18c18c00000000000000000002802802800000000000000000000000001c01c01c000000000)], .inr [(36,0x18c18c00000000018c18c00018c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c00018c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inr [(34,0x18c18c00000000018c18c00018c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000018c18c00000018c18c18c18c18c000000000000000000028028028000000000000000000)], .inr [(30,0x18c18c00000018c00000018c18c18c18c000000000000000000028028028000000000000000000000)], .inr [(29,0x18c18c00000018c18c00000018c18c18c18c18c000000000000000000028028028000000000000)], .inr [(29,0x1a81a800000018c18c00000018c18c18c18c18c000000000000000000028028028000000000000)], .inr [(27,0x18c18c00000018c00000018c18c18c18c000000000000000000028028028000000000000)], .inr [(26,0x18c18c00000018c18c00000018c18c18c18c18c000000000000000000000028028028)], .inr [(26,0x1a81a800000018c18c00000018c18c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c00000018c00000018c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c00000018c00000018c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c00018c18c00018c18c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c00018c18c00018c18c18c18c18c000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c00000000018c18c00000018c18c18c18c18c000000000)], .inr [(19,0x18c00000000018c18c00000018c18c18c18c000000000000000)], .inr [(18,0x18c18c00000000018c18c00000018c18c18c18c18c000000)], .inr [(17,0x18c18c00000018c18c18c00018c18c18c18c18c18c000)], .inr [(15,0x18c00000000018c18c00000018c18c18c18c000)], .inr [(16,0x18c18c00018c00018c18c00000018c18c00718c18c)], .inr [(14,0x18c00000000018c18c00000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 11, .inl 11, .inl 11, .inr [(38,0x1a81a800000000019c19c00018c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c000000)], .inr [(36,0x18c18c00000000018c18c00018c18c18c00000000000000000002802802800000000000000000000000001c01c01c000000)], .inr [(36,0x18c18c00018c00018c18c00018c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c00018c18c18c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inr [(34,0x18c18c18c18c00018c18c00018c18c18c00000000000000000002802802800000000000000000000000001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000018c18c00000018c18c18c18c18c000000000000000000028028028000000000000000000)], .inr [(29,0x18c18c00018c18c00000018c18c18c18c000000000000000000028028028000000000000000000)], .inr [(29,0x18c18c00000018c18c00000018c18c18c18c18c000000000000000000028028028000000000000)], .inr [(29,0x1a81a800000018c18c18c00018c18c18c18c18c000000000000000000028028028000000000000)], .inr [(27,0x18c18c00000018c00000018c18c18c18c000000000000000000028028028000000000000)], .inr [(26,0x18c18c18c00018c18c00000018c18c18c18c18c000000000000000000000028028028)], .inr [(26,0x1a81a800000018c18c00000018c18c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c18c00018c00000018c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c18c00018c00000018c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c18c18c18c00018c18c18c18c18c000000000000000000000028028028)], .inr [(24,0x18c18c00018c18c18c18c18c18c18c18c000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c00018c00018c18c18c00018c18c18c18c18c000000000)], .inr [(17,0x18c00018c00018c18c00000018c18c18c18c000000000)], .inr [(18,0x18c18c00018c00018c18c00000018c18c18c18c18c000000)], .inr [(17,0x18c18c00018c00018c18c00000018c18c18c18c18c000)], .inr [(15,0x18c00000000018c18c00000018c18c18c18c000)], .inr [(16,0x18c18c00018c00018c18c00000018c18c00718c18c)], .inr [(14,0x18c00018c00018c18c00000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4388, 4392, 4418, 4420, 4424, 4432],[.inr [.inr [(38,0x1a81a800000000019c19c18c18c18c18c18c18c18c18c00000000000000000000000002802802800000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c18c18c18c18c18c18c00000000000000000000000002802802800000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c18c18c18c18c18c18c00000000000000000000000002802802800000000000000000001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(33,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000028028028000000000000000000)], .inr [(31,0x1a81a800000019c19c00018c18c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(32,0x1a81a800000019c19c00018c18c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(29,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(29,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(30,0x1a81a800000019c19c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800019c19c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(22,0x1a800000000019c19c00018c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x1a81a800000000019c19c00018c18c18c18c18c18c18c18c000000000)], .inr [(20,0x1a81a800000000019c19c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000000019c19c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000000019c19c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a81a800000000019c19c00018c18c18c18c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00018c18c18c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00018c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000000019c19c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a81a800019c19c)], .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c00000000018c18c18c18c18c18c18c18c00000000000000000000000002802802800000000000000000001c01c01c)], .inr [(36,0x1a81a800000000019c19c18c18c18c18c18c18c00000000000000000000000002802802800000000000000000001c01c01c)], .inr [(34,0x18c18c00000000018c18c18c18c18c18c00000000000000000000000002802802800000000000000000001c01c01c)], .inl 15, .inl 15, .inl 15, .inr [(33,0x1a81a800000018c18c18c18c18c18c18c18c18c000000000000000000000000028028028000000000000000000)], .inr [(29,0x18c18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(29,0x1a81a800000018c18c18c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(27,0x18c18c00000018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(28,0x18c18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(22,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000000018c18c00018c18c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c00018c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inr [(14,0x18c18c00000000018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 15, .inl 15, .inl 15, .inr [(33,0x1a81a800000018c18c00018c18c18c18c18c18c18c18c000000000000000000000000028028028000000000000)], .inr [(31,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000028028028000000000000)], .inr [(32,0x1a81a800000018c18c00018c18c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x1a81a800000018c18c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(23,0x18c18c00000000018c18c00018c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c18c00018c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c00000000018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000000018c18c00018c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000000018c18c00018c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c00000000018c18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c18c18c)], .inr [(16,0x18c18c00000000018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 15, .inl 15, .inl 15, .inr [(35,0x1a81a800000019c19c00018c18c18c18c18c18c18c18c000000000000000000000000028028028000000000000000000)], .inr [(31,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000028028028000000000000)], .inr [(32,0x1a81a800000019c19c00018c18c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x1a81a800000019c18c18c18c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x1a81a800000019c19c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000019c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800019c19c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(24,0x1a81a800000000019c19c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x1a800000000019c19c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x1a81a800000000019c19c00018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x1a800000000019c19c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000000019c19c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a81a800000000019c19c00018c18c18c18c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00018c18c18c18c18c18c18c)], .inr [(16,0x1a800000000019c19c00018c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000000019c19c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 399, .inl 399, .inr [(4,0x1a81a8)], .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000028028028000000000000)], .inr [(31,0x18c18c00018c18c00018c18c18c18c18c000000000000000000000000028028028000000000000000000)], .inr [(30,0x18c18c00000018c18c00018c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(28,0x18c18c00000018c18c00018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(21,0x18c18c00000000018c18c00018c18c18c18c18c18c000000000000000)], .inr [(20,0x18c00000000018c18c00018c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00000000018c18c00018c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000000018c18c00018c18c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c00018c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inr [(14,0x18c18c18c00000018c18c00018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 15, .inl 15, .inl 15, .inr [(31,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000028028028000000000000)], .inr [(29,0x18c18c00018c18c00018c18c18c18c18c000000000000000000000000028028028000000000000)], .inr [(30,0x18c18c00000018c18c00018c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(30,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(28,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000028028028000000000)], .inr [(28,0x18c18c00000018c18c00018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800000018c18c00018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00000018c00018c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(21,0x18c18c00000000018c18c00018c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00000000018c18c00018c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000000018c18c00018c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000000018c18c00018c18c18c18c18c18c000000)], .inr [(16,0x18c00000000018c18c00018c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c00018c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00018c18c18c18c18c)], .inr [(14,0x18c18c00000000018c18c00018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4644, 4648, 4674],[.inl 15,
  .inl 15,
  .inl 15,
  .inr [.inr [(31,0x1a81a800018c18c00000018c18c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(29,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(29,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(30,0x1a81a800018c18c00000018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a818c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(22,0x1a800000018c18c00000018c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c000000000)], .inr [(20,0x1a81a800000018c18c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000018c18c18c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000018c18c00000018c18c18c18c18c18c18c000000)], .inr [(18,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x1a800000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x1a800000018c18c18c00018c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x1a81a8)], .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x18c18c00018c00000018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(29,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(27,0x18c18c18c00000018c18c18c18c18c18c000000000000000000000000028028028000000)], .inr [(28,0x18c18c18c18c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00000000018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c18c18c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(22,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000018c00000018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(30,0x1a81a800018c18c00000018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x18c18c00018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x18c18c18c18c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(23,0x18c18c00000018c18c00000018c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c00000018c18c00000018c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c00018c18c18c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000018c18c00000018c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c00000018c18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c00000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c18c00000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4866, 4868, 4872],[.inr [.inr [(30,0x1a81a800018c18c00000018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c18c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c18c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a818c18c00018c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(24,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x1a800000018c18c18c00018c18c18c18c18c18c18c000000000000000)], .inr [(21,0x1a81a800000018c18c18c00018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x1a800000018c18c18c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000018c18c18c00018c18c18c18c18c18c18c000000)], .inr [(18,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x1a800000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x1a800000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x1a81a8)], .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c00018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00000000018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(21,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c00000018c00000018c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000018c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(28,0x18c18c00018c00000018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(28,0x1a81a800018c18c18c18c18c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c00000000018c18c18c18c18c18c000000000000000000000000000028028028)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c000000000000000000000000000028028028)], .inl 27, .inl 27, .inl 27, .inr [(21,0x18c18c00000018c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00000018c00000018c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00018c18c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c00018c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inr [(24,0x18c18c00000018c18c00000018c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c00000018c18c00000018c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c00000018c18c00000018c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c00000018c18c18c00018c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000018c18c18c00018c18c18c18c18c18c18c000000)], .inr [(18,0x18c00000018c18c00000018c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c00000018c18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c00000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c18c00000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inr [(24,0x1a81a800000018c18c18c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x1a800000018c18c00000018c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c000000000)], .inr [(20,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000018c18c00000018c18c18c18c18c18c18c000000)], .inr [(18,0x1a800000018c18c00000018c18c18c18c18c18c18c000000)], .inr [(18,0x1a81a800000018c18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x1a800000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x1a800000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 411, .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inr [(22,0x18c18c00000018c18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00000018c00000018c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000018c00000018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5132, 5138, 5140],[.inr [.inl 27, .inl 27, .inl 27, .inr [(22,0x18c18c00000018c18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00000018c00000018c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00000018c00000018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00000018c00000018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c00000018c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inr [(22,0x18c18c00018c18c00018c18c18c18c18c18c18c005000000000000000000)], .inr [(20,0x18c00018c18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00018c18c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inr [(22,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00018c18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c00018c18c00018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c00018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00018c18c00018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00018c18c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5156, 5160, 5186, 5188, 5192, 5200],[.inr [.inr [(20,0x18c18c00000000018c18c18c00018c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c00000000018c18c18c00018c18c18c18c18c18c18c000)], .inr [(17,0x18c00000000018c18c00000018c18c18c18c18c18c18c000)], .inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c18c00000000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(18,0x18c00000000018c18c00000018c18c18c18c18c18c18c000000)], .inr [(17,0x18c00000018c18c18c00000018c18c18c18c18c18c18c000)], .inr [(15,0x18c18c00000018c18c18c18c18c18c000)], .inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c00000000018c18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000000018c18c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5312, 6184, 6216],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6336, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4258] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4258] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4258] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart420

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart425

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(56736829708288, [(11,0x8004a0001124042048400812088004500800c400203080080c104203020008942000150)]),
(29436385427971, [(12,0x40032000204a0040121100048280011400043400200c410003084000c101003020010940020150)]),
(2810147022341, [(5,0x804a002012084003200100940200150)]),
(79871822004756, [(7,0x24a0000921200048200811400103202000940020150)]),
(32064381715619, [(3,0x44900008c82000150)]),
(102513104702411, [(3,0x20004900008c80800250)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4418, 4420, 4432, 4620, 4626, 4628],[.inl 11,
  .inl 11,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inr [(26,0x1a81a81a81a818c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 15,
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4642, 4644, 4648, 4674, 4676, 4688],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inr [(26,0x1a81a81a81a818c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000028028028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(17,0x1a81a818c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x1a81a81a81a818c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a81a81a818c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 411, .inl 411, .inl 411, .inl 411, .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5160],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5186, 5188, 5200, 5250, 5252, 5264],[.inl 27,
  .inl 27,
  .inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5280, 6184, 6224, 6288, 6304, 6408],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7296],[.inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4296] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4296] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4296] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart425

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H4_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 36, 80, 640, 4272], [10, 36, 80, 640, 4400], [10, 36, 80, 2176, 4146], [10, 36, 144, 768, 4180], [10, 36, 144, 768, 6224], [10, 36, 144, 768, 6464], [10, 36, 144, 768, 6720], [10, 36, 144, 2560, 4688], [10, 36, 144, 2560, 5132], [10, 48, 192, 768, 4420], [10, 48, 192, 768, 4628], [10, 48, 192, 768, 5188], [10, 48, 640, 1280, 4258], [10, 48, 640, 1280, 4296]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart99.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart104.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart119.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart220.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart276.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart283.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart287.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart323.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart330.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart374.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart379.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart399.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart420.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart425.tail
