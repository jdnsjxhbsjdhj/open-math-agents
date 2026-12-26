import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart15

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27093495285123, [(30,0xa002880010a1010028200289400012480800890100222010085000120c0100540000948100049010012100104828001140808448200111000244280010c000842480210492003204200c402003020040a400082880008a100201500080508600122), (5,0x208d002003100200c200803020080a80)]),
(84311637232137, [(30,0xa840008a084012500800910180224104084810020c02808280101500004520010144004050208012410004884401211400482020112020044204010a020442410110882003204000c080042848018a0801015004105090081300040488008112), (6,0x8003200204c20080b020200b000032a00008a20)]),
(37746459064591, [(30,0x12a00090a2008124421008c00082240010888084214200083080020a020054000414080084c00021220004484010111004044202810c02004280401092020422808104a0003208010c403003024000a400402880400a100021424000488800112), (6,0x2043400020c802003100200c102003022000b00)]),
(9604187292434, [(30,0x102840100a0800824820208c08022240400888004212100082800215010024c000812400804884001211000482008114000844820010c080042400090880803204000c400083022000a408202840800a08400150100050a0001300008489800112), (5,0x100d000023100020c10080ac01000a20)]),
(23425571103896, [(30,0x2025000429100012300044888081212000483001020a0400540800148040051000094080404c020012400024882001210480450010112004044401011080104281100c400023020108a201402840100a0840015000905081401302000488040112), (10,0x403200040c400803080102c100403020200b000102a00050a20000a840040a08)]),
(33208693170329, [(30,0x42a00040a200202840080a0801024800208c08002240240888050a14001083080014081004c00401240200482028111001044200210c002042410010880403200010c400403021000a400402880040a080c015002005080021300100488080112), (5,0xc00d000483200010c4020030200c0b00)]),
(85291616605213, [(30,0x142a02000a1001028220009404002440040888000a14010084800120a2000540080148020051001014080104c002012100c0482004911040044230010c100042440010888004122000c808003020800a400402880040a1000814202004c0020122), (5,0x8d001003200008c408003020020b00)]),
(11834818573484, [(30,0x103040008c08000aa00100a200802840100a08600250008092020024420808c0200214000251000214088004c000212420004880401208008444040110900043040010a100042404010880803200008c40004282008054001014200404c0800112), (2,0x43400802c80)]),
(32711184305586, [(30,0x13200002c408003040400a2008025000089200012440010890004214020484804020a1000520400144020050210013000804880011210100482800114002044800811084004248000c800202900200a1001028202005080401301000488800112)]),
(98834181148857, [(28,0x83400800c800403100008c080402c00040a20010282080094000424400808c0040222200085080021200028302001500020510200130004044240010481003200400c080202900080a10400282010054080014201004c0010122)]),
(52992315545664, [(20,0x403400080c4020130800089408002240200888080214000884804015000024908001208080450400111002042800110490003201000c400082900040a21000282)]),
(101984429225155, [(24,0x4003100004c100403021000a800102840040a080012500010910002230001085000420c000482810014804004900009210002482400114000844810010a002042200110490002900400a08020150)]),
(44194451751753, [(16,0x43080010c082002c0000292004024400408c0002222002084801020c0020510400122020048202011400044444000c08420290)]),
(5648843590219, [(23,0x2000d000803100010c200102c00400a200402482000910044230000689002421200805020009302000488100121001042820010481003200800c0a0002900200a200802820100540200130)]),
(96809569792333, [(18,0x1003200410c10001282020092020024400808c0200224002083000415000085104001208008450800112000243000410888003020100a40008288)]),
(3460615017297, [(16,0x4003080800b000022a01000920001214000484880015020005020801300080488040114020044800110c00044280010a10080130)]),
(11606424948819, [(3,0x4009200042220100428)]),
(91622703964630, [(3,0x408900041440020444)]),
(99875501454682, [(3,0x10c100202480002888)]),
(29171983075548, [(3,0x400c800082480080412)]),
(2274397033566, [(6,0x40144020044801010a00204120100a40200130)]),
(79532556430695, [(3,0x200c200202140100510)])]

private def part0 : List Nat × StartCommands :=
  ([4370, 4386, 4400, 4418, 4432, 4626],[.inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr [(34,0x0)], .inl 768, .inr [(32,0x0)], .inl 768, .inr [(31,0x0)], .inr [(27,0x0)], .inl 768, .inr [(25,0x0)], .inl 768, .inr [(23,0x0)], .inl 768, .inr [(21,0x0)], .inl 768, .inr [(21,0x0)], .inl 768, .inr [(19,0x0)], .inl 768, .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inl 768, .inr [(10,0x0)], .inl 768, .inr [(9,0x0)], .inl 768, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inl 768, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inl 768, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inr [(31,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([4642, 4644, 4648, 4656, 4738, 4740],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x31f)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inl 786, .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4744, 4752, 4866, 4880, 4896, 5138],[.inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x3000000000000000000)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inl 786, .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inl 786, .inr [(17,0x0)], .inl 786, .inr [(11,0x0)], .inr [(11,0x0)], .inl 786, .inl 786, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 786, .inl 786, .inl 786, .inr [(4,0x0)], .inr [(4,0x0)], .inl 786, .inl 786, .inl 786, .inl 786, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5168, 5186, 5188],[.inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5312, 5378, 5392, 5408, 5440, 6184],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6288, 6336],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part9 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 4364] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 4364] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 4364] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 4364] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 576, 4364] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 576, 4364] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 576, 4364] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 576, 4364] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 576, 4364] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 20, 160, 576, 4364] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 4364] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 4364] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart15

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart52

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(13976122466949, [(16,0x203400002c08048288000891004024200108900802220200828800148100050480014080084c01000c800083101000c20020304)]),
(886192474633, [(25,0x3000c800803080002c080802c00008a200402840008a083002441000908080224004088840020c00c08280101500040520010144005050401014090004c008012401004841000d022003200040c20004304)]),
(65808182058382, [(23,0x200d008003200820c200102c00010a208002820200920000a4402009080012240020888000a0c0080828008148008250804014100404c0800124020048880012100203400100c41000308)]),
(82272306344467, [(17,0x80d00000b200002c101003020008a108012482000908001222001083004020a0020510020141002049001012100203200100c20002304)]),
(26475023237273, [(20,0x1003400008c101202c00040a200202840100a081042420020890090222001083008020a0010540000948008050480014081004c000092102003400008c80040304)]),
(73498623353246, [(7,0x1000c08020244008083008020a00025080009240100310)]),
(89748711202335, [(24,0x83400040c201003040100a201082840008a08000a480002908040224040288820020c000282800815000205108001420020502002130004049010012200804840800d010003208000c40400304)]),
(36016894412843, [(20,0x403200008c200023040008c082002c00400a10080282002092001024420008902001501000510008142000450201012100023400020c800083100020c20008304)]),
(14583597872300, [(15,0x40c104002c00200a10020248100091040024200048280009440200504002140a0004888000d000803200040c20800304)]),
(46477998049709, [(10,0x803040100a200102440800540004142000250400413000104880200c40110308)]),
(33260940119090, [(6,0x20302000892020024200105201001300080488)]),
(12649293513523, [(13,0x2d000803080004c104002c00010a104002820040540020148008049000212200103400400c20040304)]),
(24204465967174, [(3,0x8c208001408400490)]),
(48405493623389, [(3,0x1000c202001240010320)]),
(26475020681369, [(3,0x8c100009481000310)])]

private def part0 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 4928, 5132],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(18,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(14,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(19,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([5138, 5154, 5156, 5160, 5168, 5186],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5252, 5256, 5264],[.inl 7,
  .inl 7,
  .inl 7,
  .inr [.inl 776, .inl 776, .inl 776, .inl 776, .inl 776, .inr [(6,0x0)], .inl 776, .inr [(8,0x0)], .inl 776, .inr [(4,0x0)], .inl 776, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 776, .inl 776, .inl 776, .inl 776],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5440, 6184, 6192, 6280, 6288, 6408],[.inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6416, 6432, 6664, 6672, 6688, 6912],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2112, 4738] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 4738] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 4738] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart52

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart59

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6288, 6416, 6672, 6784, 6912, 7184],[.inr [.inr [], .inl 7],
  .inr [.inr [], .inl 7],
  .inr [.inr [], .inr []],
  .inr [.inl 7, .inr []],
  .inr [.inl 7, .inl 7],
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 6184] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 6184] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 6184] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 6184] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart59

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart101

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(28218255286272, [(30,0x803040400b000402880100a10840282008094002024220408a04002240004888100212040083000420a0040520a0014101004a0041124090048804012100204820041120010444440110810043004010a21044148000c214001480010511200128), (1,0x200d00)]),
(79352132588296, [(30,0x83400008c802003100020c208022900404a0840023018008a04042241004888041212000883001020a0800540400148120050840014100104a00011240400488100121000848208011080084300040d020003200080c200143040400520004144)]),
(18331812760073, [(26,0x8003200004c208003040002c080802c01000a400022880008a082002480800908004230021089002020c010054001414102004904401210400482004111030044204010a00104141000d000103080010510100128)]),
(27223938665867, [(21,0x20d000803080200c088002900002a080012482000890004222000284820020c20008282009500400508008124080048800111100044424000d001003080800c10100144)]),
(49272670862488, [(25,0x100c800103100200c200202c00004a400042880840a0801022800208880802120004830100150040052010014210005040201241000484110112004044400110c041042802010508003040080521400128)]),
(88515985704987, [(30,0x83200028c100122c01000a405002841000a0804025000109080402300200890200222000884818020a0004540400148000250800114100804c000092810004844001120010444400110880042801010502003200008c200081480200511002128)]),
(91143502175267, [(30,0x2003100020c081002c00004a1000a282001092020023000808a0800222040084801020c0004828090148008050880814108004c000112400804880011208008448002111000844204010c01004141200d020003201000c200203040800520100144), (1,0x804c80)]),
(57866128234021, [(30,0x23400040c200013020008b00000a900104a10008248002090800223000408a0200224001088801020c00808288001500040504002130104049040012210004840101120800444040110800243000110a00104140040d010003200040520010144)]),
(55951085612070, [(30,0x1003040880c080082c00010a20002a841000a08010250000290802023000108a0040212001083000420a0010540100148001050800414110004a04001241000484500120810044200210c20004280800d002003202000c100041484000510400128), (2,0x2003401000c80)]),
(66147237085353, [(24,0x43400008c400803080010c100042c02000a400042840008a0802025020008c00082282000890008222010084801020a20005088001410010484001112010044400211080204140008510800128)]),
(37571899197483, [(26,0x4003400008c20c003040008c084002900010a1008028201008c0040224020088880020c0080828800148000450480013020004a00041208800448800111020043000090a00023408020c800083080800c10002148)]),
(93719047260722, [(26,0x4003400200c408003040404b004002903000a204012840008920040228005089040022200048484001500010520080142100050410013000104a00011240080488001121010048200811200104280010c10004148)]),
(101204958052917, [(22,0x2003040004c080012880080a0880025000129200102300040890021222010050800812800044880021120200444010110802043002010500023402000c820003080100c10040128)]),
(44404773525559, [(5,0x490800811208004440011051800304)]),
(28363467119416, [(16,0x403101000c201003021004a2021025010008a0002212200083000214200404c0020122004048200110c02004280008c20400304)]),
(5041517245119, [(15,0x20c402002900004a20080284001090804022820008300801410008488000921000448201010c00403402000c80100128)]),
(39834913420355, [(7,0x1000c40100308000494000812800404900020c80100128)]),
(11015571481288, [(15,0x400d001003100100c2080029002009200042420010490000921000444880010a01004148000d002003204000c12000144)]),
(94701927603017, [(14,0x43401000c40000a900800a200102422000830020150000252020013008004a020012210004300400c10040128)]),
(80319065791063, [(3,0x2c404002420080890)]),
(24548095472217, [(7,0x2c40010242020089002012800044142000c10010128)]),
(74028389444954, [(6,0x8003400040a2008013000084140020d00100144)]),
(81227595950685, [(3,0x1000c201001220008128)]),
(75665132142049, [(5,0x2000c0800422800024c00080d01000128)]),
(47287761589482, [(3,0x1000c200011302000128)])]

private def part0 : List Nat × StartCommands :=
  ([4392, 4420, 4424, 4620, 4628, 4642],[.inr [.inr [(35,0x36c00000000000000000000000036c00001c01c01c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x37c00001c)], .inr [(29,0x37c00001c)], .inl 15, .inr [(25,0x37c)], .inl 879, .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x37c00001c)], .inl 863, .inl 15, .inr [(29,0x36c)], .inl 863, .inr [(22,0x0)], .inr [(24,0x0)], .inl 863, .inl 863, .inr [(21,0x0)], .inl 863, .inr [(18,0x0)], .inr [(19,0x0)], .inl 863, .inl 863, .inr [(17,0x0)], .inl 863, .inr [(9,0x0)], .inr [(11,0x0)], .inl 863, .inr [(9,0x0)], .inr [(10,0x0)], .inl 863, .inl 863, .inr [(7,0x0)], .inl 863, .inr [(5,0x0)], .inr [(5,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x37c00001c)], .inr [(29,0x37c00001c)], .inl 15, .inr [(25,0x37c)], .inl 879, .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inl 15,
  .inl 15])
private def part1 : List Nat × StartCommands :=
  ([4648, 4656, 4674, 4676, 4680, 4868],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 15, .inr [(30,0x37c)], .inl 879, .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4872, 4896, 4928, 5132, 5140, 5154],[.inr [.inl 15, .inr [(27,0x37c)], .inl 879, .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(27,0x37c)], .inl 879, .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(27,0x37c)], .inl 879, .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inr [.inl 879, .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5250],[.inr [.inr [(20,0x0)], .inl 879, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inl 879, .inr [(18,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inr [(17,0x0)], .inl 879, .inr [(9,0x0)], .inr [(11,0x0)], .inl 879, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inr [(4,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5280, 5312, 5380],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5384, 5408, 5440, 6184, 6192, 6216],[.inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6280, 6288, 6304, 6336, 6408, 6432],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6720, 6912],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4370] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4370] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4370] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4370] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4370] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4370] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4370] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4370] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4370] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4370] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4370] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart101

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart107

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(54740182991363, [(18,0x4003200800c400803082000a40e002880400a0800225010049200022420800890100222100084800120c002054000094800045081001411000490)]),
(49272676105368, [(16,0x413200040c400803080004a400022880800a080102280020888080212000c830100150020052010014220005040011408080490)]),
(82313049414819, [(21,0x800d006013200800c400803080020c08002282080094000424828008c00202282200890800222020084801020c0004828200150004052002014220205042001300004490)]),
(5089573246501, [(18,0x103080004c080402900004a20200250002092000824200028c00102280800890004222004483002020a200054001014101085020021301040490)]),
(27114574299305, [(10,0x803400200c808002902000a20008228002088804021200408288001482000508)]),
(14554210060850, [(18,0x4003400004c800803102000c100802900100a200022480800908040228001089040022200048484001500010520080142180050404014084004c0)]),
(9014243006519, [(9,0x200c1010025000408c0002228020083002020a00025400081480002508)]),
(32760305664824, [(15,0x100d000403101000c200403040400c080012880400a08210250000884840020c0800828002142000850400094080404c0)]),
(5041517246015, [(9,0x20c100023020040a400012880004a0801025001008a00042220040520)]),
(6170049306694, [(16,0x23200008c100043020200a400202880200a080402500800908040230002089020020c008082801014800045080801412000502)]),
(81384315652808, [(6,0x803042000c0804028820009200202300004540)]),
(28868668902217, [(5,0x2c1020028204029200081501000502)]),
(106707342236247, [(5,0x400d00004250008089002022220004c0)]),
(73240947153112, [(5,0x1100d000402900002a200802300008830)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5250, 5252, 5256],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([5264, 5280, 5312, 5378, 5380, 5384],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(5,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 879,
  .inr [.inr [(15,0x0)], .inl 879, .inr [(13,0x0)], .inl 879, .inr [(5,0x0)], .inr [(8,0x0)], .inl 879, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6280],[.inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6288, 6304, 6336, 6408, 6432, 6464],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6664, 6688, 6720, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4880] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4880] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4880] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4880] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4880] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4880] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4880] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4880] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4880] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart107

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart109

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(919855484161, [(14,0x83101000c201002c00400a400042880008940400248201091000423010008a0008224020084800220c0020828)]),
(27282635294082, [(11,0x40c400103080040c100102900040a20008284010092000824400088900022220100830)]),
(70556039629576, [(10,0x23200800c400083080008a40100288000291000422400048880012120040828)]),
(80000480030091, [(9,0x200c200023042000a400022840040940004224001088820020c0004828)]),
(15001013242257, [(13,0x8c400803080080c101002c00040a40040288020092010023020008a000122400208880102120020828)]),
(84457048194200, [(9,0x104c800202c00010a208002500008920008222020084800120c0008828)]),
(555055482907, [(3,0x20c100022c001008c0)]),
(29562805496870, [(3,0x400c1001025000108a0)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6280, 6288, 6304],[.inr [.inr [(4,0x0)], .inr [(4,0x1c000)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(2,0x1c)], .inr [(2,0x1c)], .inl 15, .inl 15, .inr [(2,0x0)], .inl 15, .inl 15],
  .inr [.inr [(4,0x0)], .inr [(4,0x1c000)], .inr [(3,0x0)], .inr [(3,0x1c)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x1c)], .inr [(3,0x1c)], .inl 15, .inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x1c)], .inr [(3,0x1c01c)], .inl 15, .inl 15, .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x1c01c)], .inr [(3,0x1c01c)], .inl 15, .inl 15, .inl 15, .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([6688, 6720, 6912, 7184, 7200, 7232],[.inl 15,
  .inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inr []],
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([7296],[.inl 15])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 5384] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 5384] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 5384] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 5384] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 5384] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 5384] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart109

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart120

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(64673937528832, [(30,0x4150004050801014108004a00091240020482004111011044204010c080042840010880044140080c400203081080c080042a00040a0a400248002091040023020108880402124000520204144001050920012880004484000b00200288200092), (14,0x803400800c200803040800c080402880100a1080028200809400042482000910020242042084810020c0800828)]),
(40349534800900, [(30,0x40020a0200520004944020050800414100404900009208004444200110820042820010882003408000c800083100020c0a8002c00040a8080029001009200102300200888020212001052006014288004a200012240004520040c208102c0008092), (11,0x20c200123040082c080012902020a10010282082094020024808009102002420100848)]),
(33383469064453, [(30,0x2a13000804a0100124004048200211200c044401010a00083105000c204023020008b000082a00200a400042828000922000244808090808223000208a0280214018051020014200204c0040128400048804011401003082000b04800288040092), (18,0x303400040c400103040002c080402881000a08030250008092001024401009081002120040828010150200052081014420005084101412000502)]),
(91652826082438, [(30,0x80020c000282800214808005100041410002502002130040044840010a00104221000c402003086000c080102c04000a80010290012091080024202008c00042280a00848080148804051008014280004c100012200404500020c290002c0200092), (10,0xb400008c100043020020a200082840100a0820024801009108002420014848)]),
(66782624832272, [(30,0x9280200490800120a000448800111003044280010c000242800810882004148000d001003208000c422003088000c130003024000a800102821000908004230001085080021200085102001420400488002112080030a0000b00100288002092), (16,0x13402000c408003082000c108023022002b004002900002a080812480008910018212202083080820a000252008014400044c0)]),
(72176288976145, [(30,0x80150001051000114200025021001300800490000920800844440010c00104282000c800023040010c090802a00100a4000428220009200102440040908080230020088818214820084c0800128004045001011212003080020b00080288080092), (12,0x223100080c101002c00040a400402882000a1000228210009200012440002848000a0c0020828)]),
(106996766119322, [(30,0x2150000451001013010004a00201208010448022110804043004010a008042200110510003102000c208883040240b000802a04200920200244080090808022880008881002140400848002148020051001414208004c02081220100308002092), (11,0x20d000403102000c200013040800b000082880080a100102820400910000a420080830)]),
(21759378858399, [(30,0x80014204005040041280240490100120804044800111104004228000c402003041000a80c202820040920080244400090810023010008a040022280008530002122000520800144200850900013040004a200012200084520000c21000288040092), (13,0x1000c401103080200c105003020200b000082900400a208002842000920000a42000484820020c0400828)]),
(71709491048864, [(30,0x1002901000a10000a8200409400802480900828004150020051000214200104c0008128040044820011100204300800d008003200008c408003080200b020002a00040a400022820800908100222400085100021200104a040012200804480040c2), (4,0x13080004c102003020800b00)]),
(67218689033379, [(30,0x120a000252001014208005040011240002482002111010043000410884803401000c404003080800c080802c08000a802002900800920004244020090a004228040088801021400108490001480008488080114a00044a0000c210002c00200a2), (10,0x400b100200c200403042000a20001284010094000424800109100042420200848)]),
(35910670469161, [(30,0x43040200c082042c00020a400042840008a080202500008910020242010084801020a20005408001480010510800142201050400213000084420010c120002c00400a8001029000809080102140400508800128004045000811204002c00800a2), (2,0x8043400200c20)]),
(84860067941291, [(30,0x820c0080828200150002050800114101004c004012808004480008d000083200020c202003040020c090002c00800a800222900080a0900024802009102002420400520002144800050801013004004a0010122400045002011200203080400a2), (8,0xb080008c084002900410a1008028200029400082481000910)]),
(92403168674094, [(29,0x400d000403020080b001002880c00a1020025000809080082120400830004150040052001014100104c000212800084480100d010003200100b004002900008a084802440100908c002300800888100214080052001011210002c0010092)]),
(31888970224176, [(23,0x100c404003080400a400212420004502080128200049010011202004142000c800203108000c100802c002009201002440200908100230004088880021210005100400c20100288040092)]),
(62683458822577, [(16,0x13400080c20080290200094010020c008052000114080403088000a80200282004092200022200108500081480020510010130)]),
(29947372849714, [(23,0x1000d00800288080090840020c1000540004148040050210013002004a000811201003040080a4000424800a08a000422208008502002128000510040130001045080011200202c02000a2)]),
(110029489668915, [(29,0x2d000083100004c100083021000b008002900010a104002820004908010150008052000094100404c0020124008044801011080044300040d0000428200208a0200214008084801014481004c000412841004480400b00040288040092)]),
(89484750264375, [(7,0x800c402002c0020083000412800083400200a40080144)]),
(49768472131769, [(13,0x20d000402c00040a408002120200520008144080050801011090003200400c080202900200920080228)]),
(32137305250759, [(27,0x2000c40000b021000b000012900008a2000825020009200802440200830008142020050208011200404422000d001003200800a80080282000892000224400808c08002280020888020214200084a00013080004a0004114)]),
(82470942575304, [(3,0x400d000800c82000114)]),
(22149189948233, [(3,0x48488000d00002130)]),
(21278212830669, [(6,0x803400004a2002014820003408000c10010148)]),
(68486748693584, [(6,0x2290001050220010c00102900200850100212)]),
(6470824988885, [(12,0x43400002c200081440020502008128000844400110c00603400040a402042280800848020114)]),
(80686275014873, [(8,0x800288010094000814088003048000a801002300800888800092)]),
(75600982888667, [(3,0x28308000d00004228)]),
(10858855967325, [(3,0x8009404000c10010212)]),
(72284839286124, [(5,0x20b0080014080203042000b00100282)]),
(29396438715381, [(3,0x20009400100c10008228)])]

private def part0 : List Nat × StartCommands :=
  ([4242, 4258, 4272, 4290, 4370, 4372],[.inr [.inr [(40,0x0), (4,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(40,0x0)], .inr [(38,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x14000014000000000000000000000000000)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000)], .inr [(40,0x14014000000000000000000000000000000000000000000000), (1,0x0)], .inl 863, .inl 863, .inl 863, .inr [(38,0x0)], .inr [(38,0x14000000000000000000000000)], .inr [(36,0x14014000000000000000000000000)], .inr [(36,0x14000000000000000000000000)], .inl 863, .inl 863, .inl 863, .inr [(35,0x14014000000000000000)], .inl 863, .inr [(30,0x14)], .inl 863, .inr [(28,0x14)], .inr [(28,0x14)], .inl 863, .inl 863, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(9,0x0)], .inl 863, .inr [(6,0x0)], .inr [(6,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inr [(4,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x14000000000000000000000000000000000000000000000000000000), (6,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x14000000000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(39,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(39,0x14000000000000000000000000000000)], .inr [(36,0x14000000000000000000000)], .inr [(35,0x14014000000000000000000000000)], .inr [(33,0x14000000000000)], .inr [(34,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(35,0x14000000000000000)], .inr [(34,0x14014000000000000000)], .inr [(29,0x14)], .inr [(29,0x14000000000000000000014)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14000000000000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x0), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x14000000000000000000000000000000000000000000), (2,0x0)], .inr [(39,0x14014000000000000000000000000000000000000000)], .inr [(40,0x14000000000000000000000000000000000000000000)], .inr [(40,0x14000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000)], .inr [(38,0x0)], .inr [(38,0x14000000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(36,0x14000000000000000000)], .inr [(34,0x14000000000000000000)], .inr [(35,0x14014000000000000000)], .inr [(35,0x14000000000000000)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14)], .inr [(28,0x14000000000000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(38,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(34,0x14000000000000000000000)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(34,0x0)], .inr [(33,0x14000000000014000000000000)], .inr [(32,0x0)], .inr [(32,0x14000014000014000000000)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(40,0x14000000000000000000000000000000000000000)], .inr [(38,0x14000000000000000000000000000000000000000)], .inr [(39,0x14000000014000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(35,0x14000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(33,0x14000000000000)], .inr [(35,0x14000000000000000000)], .inr [(32,0x14000000000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(32,0x14000000000)], .inr [(32,0x14000000000)], .inr [(29,0x14)], .inr [(27,0x14000000000014)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([4386, 4392, 4400, 4418, 4420, 4424],[.inr [.inr [(39,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x0)], .inr [(37,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(35,0x14000000000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000000000)], .inr [(32,0x14000000000000000)], .inr [(34,0x14000000000000)], .inr [(32,0x14014000000000)], .inr [(33,0x14000000000000)], .inr [(32,0x14000000000)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(33,0x0)], .inr [(35,0x14000000000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(33,0x14000000000000000000000000)], .inr [(31,0x14014000000000000)], .inr [(32,0x14000000000000000)], .inr [(31,0x14000000000000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14014000000000)], .inr [(31,0x14000000000000)], .inr [(30,0x14014000000000)], .inr [(27,0x14)], .inr [(27,0x14000000000000000000000000000014014)], .inr [(25,0x14)], .inr [(25,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(37,0x14000000000000000000000000000000000000)], .inr [(37,0x14000000000000000000000000000000000000)], .inr [(35,0x14000000000000000000000000000000000000)], .inr [(35,0x0)], .inr [(37,0x14000000000000000000000000000000)], .inr [(34,0x14000000000000000000000)], .inr [(33,0x14000000000000000000000000)], .inr [(31,0x14000000000000)], .inr [(32,0x14000000000000000)], .inr [(30,0x14000000000000000)], .inr [(31,0x14014000000000)], .inr [(31,0x14000000014014000000000000)], .inr [(31,0x14000000000000)], .inr [(30,0x14000000000)], .inr [(27,0x14000000014014)], .inr [(27,0x14)], .inr [(25,0x14)], .inr [(25,0x14000014000014014014014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(37,0x0)], .inr [(37,0x14000000000000000000000000)], .inr [(36,0x14000000000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(35,0x14000000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(34,0x14000000000000)], .inr [(32,0x14000000014014000000000)], .inr [(32,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(35,0x0)], .inr [(39,0x14000000000000000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(34,0x14000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14014000000014014000000000)], .inr [(32,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(33,0x0)], .inr [(35,0x14000000000000000000000000)], .inr [(32,0x14000000000000000)], .inr [(33,0x14000000000000000000000000)], .inr [(31,0x14000000000000000000)], .inr [(32,0x14000000000000000)], .inr [(33,0x14000000000000000000)], .inr [(31,0x14000000000)], .inr [(30,0x14014000000000)], .inr [(30,0x14000000000)], .inr [(31,0x14000000000000)], .inr [(27,0x14)], .inr [(27,0x14000000000000000000000000000000014)], .inr [(25,0x14)], .inr [(25,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part2 : List Nat × StartCommands :=
  ([4626, 4628, 4642, 4648, 4656, 4674],[.inr [.inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000000)], .inr [(34,0x14000000000000000)], .inr [(34,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(35,0x14000000000)], .inr [(34,0x14000000000)], .inr [(34,0x14000000000)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14000000000)], .inr [(32,0x14000000000)], .inr [(34,0x14014000000000)], .inr [(34,0x14000000000)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14014)], .inl 7, .inl 7, .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14000000000)], .inr [(33,0x14000000000000)], .inr [(33,0x14014014000000000)], .inr [(32,0x14014000000000)], .inr [(32,0x14000000000)], .inr [(29,0x14014)], .inr [(29,0x14000014)], .inr [(27,0x14)], .inr [(27,0x14014)], .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14000000)], .inr [(32,0x14000000000)], .inr [(30,0x14000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14000000000)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14014000000000)], .inr [(34,0x14000000000)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4738, 4752, 4768, 4800],[.inr [.inr [(35,0x14000000000)], .inr [(34,0x14000000000014014000000000)], .inr [(34,0x14000000000)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x14000000000)], .inr [(32,0x14014000000000)], .inr [(32,0x14000000000)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(27,0x14)], .inr [(27,0x14000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14014)], .inr [(31,0x14014014)], .inr [(29,0x14000000000014014)], .inr [(29,0x14014)], .inr [(29,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14)], .inr [(31,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x14014)], .inr [(31,0x14000000000000000014)], .inr [(29,0x14)], .inr [(29,0x14)], .inr [(29,0x14000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5186],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5188, 5192, 5250, 5264, 5280, 5312],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part7 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part8 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6408, 6416, 6432],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 7, .inl 7, .inl 7],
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
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 2176, 4236] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4236] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4236] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart120

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart142

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6216, 6408, 6464, 6664, 6720, 6912],[.inr [.inr [], .inl 7],
  .inr [.inr [], .inl 7],
  .inr [.inr [], .inl 7],
  .inr [.inr [], .inr []],
  .inr [.inl 7, .inr []],
  .inr [.inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([7176, 7232, 7424],[.inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 6192] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 6192] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 6192] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 6192] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart142

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart242

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(81606846289920, [(30,0x803040040a808412820080940004248200091002024220408a000122200208501082120010540050148010050824014100204a000812200204840081208800450804111011044204010a100441204010300022c04040a100142828000920008244), (1,0x200d00)]),
(93038154712451, [(30,0x2003100200c200202a02000a400042820020940003248000890800822800808880102140100540000948200051000114208004c04001280400484800114000244202210a0080422802104800c40c0800b000082880008a110002480210910100242), (1,0x8d00)]),
(32481152652292, [(28,0x1003100020c200023040002c08008282082094020024800108c00402280400888040212000282808014802025100201420010504080128008048800092084404502001108220428008108808040c2800b000a02840100920008244)]),
(64528827057669, [(30,0x13020004a8010029004809400202480100908400230004085001820a2000520100144000450840014100084c000812201404820101140008448402111000844201010a0080422400105008040c0008b000082881020a100042824000920080242), (1,0x80d00)]),
(54442260278024, [(30,0x2003100028c200023041000a808022900400a08010248090091021022810008880042140100848400144120050801014110005020041280400488090121004044408011080104280061088200414002104800840c8800a100402820008910248242), (1,0x20d00)]),
(88391830997513, [(30,0x13080200c10000b02000ca804002900008a081802440200908080222100085001021200808280101500040510080142001050411014088004c040012802004884001210400482020112020044210110884002c00080a200042820100910240242), (2,0x2803400200c80)]),
(46305169181578, [(30,0x803202000c408003042008c08001250100092002024400048c008022800108280401480100510006141000450200813000024a0008122002448220011410004280011088400414002104900040c0400a200062844000a080022480800910010242)]),
(6187186251147, [(28,0x83400004c400803080200c080042a02000a40001282002092080022800408502001500080520800141000250201012800404844001140004448020108880041200810320002c00040a200102840800a081002481000910020242)]),
(79793145590797, [(29,0x400d000013100002c100023020100a08200248200091002023000048a00082220010828040148000850820094080044c0800928100048480012082004500009111000422004105080041200210302002c00800a210002480008910100242)]),
(44071391894030, [(29,0x2800c800103100800c100023020004a80800282200094008024200808a0040214010884802020a002852002014220004c00801280010482080114004844400090a001042240010510004120200a200102842000a088002480200910008242)]),
(59531905247633, [(30,0x1003040400c080102900008a08400248000491010024204408c0000a28002084800820a0200540080141000250210013000404a00011220800482002114000844400410a0002422800105000241200110300102c00800a200402840010a08200244), (1,0x8c40)]),
(83598050540696, [(25,0x100c800013080004a4021028200029100082280020888000a1402008488001482000510100142100050400114088004c001011200404440101108010428020105000841200110300082c00200a11000282)]),
(99583544959260, [(26,0xc083200800c108002a00004a08004248001091040024201008a0080214200084820020a0008540100148020050440012110004820021120200444200110800242800110500044120080b000022888000920100242)]),
(35361615778207, [(14,0x103081000c10010248010090810022200405020041280100482010112000244208090500102882000a10080244)]),
(14981560767904, [(6,0xa82004094004022200108280401210010414)]),
(72676296331810, [(24,0x403200002a400202820008940020248100091001024202008c0001228040488880014400105020801300020488001114000444840010a008041220010300802888000a100022822000912008242)]),
(36013306418339, [(17,0x1004c8008030800109200042440010908800222002084800120a000854002014200804880011208800444040105200040c4000a10200248)]),
(8972743607845, [(17,0x440c20008244000a8c002020a200054080014401005020009280020484010112020044200090880104148000a204002820200911000242)]),
(1688505555113, [(8,0x43080200c10080302008094001020a00104840011120020414)]),
(85831451387052, [(19,0x2c800043080010c100402a00040a40400250080091040024200808c000120a002054008014090004a0010114008041404010480802c00010a08002248)]),
(94163837878574, [(12,0x403202000c200403040400a0802024202008c00011420040484002112001044402010a0400288)]),
(100762793691698, [(3,0x2000c100802900010520)]),
(81628144796213, [(7,0x8c08800250008050200812802004840041120200444)]),
(22222598816568, [(6,0x400308080094000221200104448000a21000244)]),
(47836323678920, [(5,0x10c80000a5000045400011108200244)])]

private def part0 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4738, 4740, 4744],[.inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4800, 5132, 5138, 5140, 5154, 5160],[.inr [.inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5256, 5280, 5312, 5378, 5380, 5384],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6216, 6224],[.inr [.inr [(7,0x0)], .inr [(5,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6464, 6664, 6720, 6784, 7176, 7184],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4656] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4656] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4656] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4656] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4656] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4656] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4656] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4656] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4656] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4656] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart242

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart297

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(70764789607302, [(30,0x94081004c0040128000848802012100044821001120400444004108900040c1000c402003081000c11c003020040b000042a0048092004824400108c010022800808880202148040512100130002048801011400203204000a8100028880408c), (14,0x803200400c40002304008094020024800048c0120228200088800c212002083020020a00085202001440010504)]),
(75332043262728, [(30,0x10013004104a01801210008482200112004044400210c004041401210300103408000c800203080040c100082c00800a82000284000891008023000888a1000214600083010014880004c0420122008045020010c00403108800a8200028800808c), (15,0x20d000823200800c40008308090091008024208008a0400222010084801220c004082840014412005084001411000502)]),
(28438103141258, [(30,0x813000024a000812200104840081209000448100105100040c0100c808003080108c080022840020a0802224808009101002304000888020214101083040014408004c0010128020048800811402004300020c881003101100a8110028a00008c), (13,0x200c80a003102400c10100250008091020024200808c0090228000484800820a01005200801440008504)]),
(38528292601995, [(30,0x20012220004840011120080422c00105202040c4000d000043201000c400043084800c110003028000b000202a00040a200122840800a0810024800088c0004228200085010020c1800510004128100048810011400203130000a8880028802008c), (13,0x20d000803100a00c20400304010091040023021008a08002222800830c0020a08045401001420002502)]),
(75407475874318, [(30,0x2020a0028520020144008250802014080404c00801280010482012111002043040010500203400100c800403100100c100063024040a800802880008a11080282800092008024400108c020420c0040511000128001048810010c02003102000a8), (11,0x200d008003200040c404003040010940000a44120090800123000048a004221200c0830)]),
(107979953290000, [(30,0x8001280400484008120800243000210a0002422080105200040c8400c800023104008c084002c04000a800022880400a10010282080092000224400108c1004214480083000214400204c0100122008045002010c00103110000a8002028a02008c), (15,0x4d008003200100c40000b080004920002a44040090801023020008a0000a22100084810020c000252000814080044c0)]),
(76024579664273, [(30,0x101280004488200120a00844440010c001042800110301003401000c404003080008c100443020040b010002a00800a200402840410a0808023004008a0080222040085000820c040852002014420084c080012210003200100a8040028820008c), (14,0x23100480c10040250100092000124404408c0800228002084800820a0010510001142020050400094084004c0)]),
(6185025327258, [(30,0x814080404c0400128080048401010c0100428020108840041401010308043400010c200883040100b000042a00200a20004248080091004023000808a2020222002085004020c801052008014408204c020012240004510800c800102a200008c), (14,0x83400800c800403102000c208003040400910000a4200408c0002228020088803020c00085400011440020508)]),
(80530637609375, [(30,0x800142040050400213000104a01001220080484030120800844800111100044148000c402003080800c102003022000a804102882100a1002028202009100202300010888040214008083080014800084500400c840003104000a8008028800808c), (12,0x4003100440c20000a50008091004024220008c0000a28020088800121208408300081480020510)]),
(89351997523107, [(30,0x20142080050401014088004a00201220002484001120800844800211100104220200d000023201000c404003080800c080802c02000a200022840100a082002480010910804228004085001020c000848802011440004300100c810002a00200a2), (15,0x800d004013200002c400803080100c100402500890920004244001090880023000808a0040222002084800120a0802520)]),
(11622217921708, [(30,0x944020050400214090004a0800122010048200211130004280200c820003100040c228003048000c080802c00800a800042880400a11000282004092000224410008c0100214008052000213020004a000211400104310000c800403102000a2), (7,0x10d00200b200010c40008250008092004024200808c0)]),
(103064895834674, [(27,0x4c808003040080940001244008083020020a101052020014104005020201220004484008112001042820010501003401000b0002028800808c0020228001088801014801004c021010c00403200100c4080028901008c)]),
(85393532096563, [(30,0x80222008084801020a004254000094400025085001410100484002120800443010010a100041440010300103400100c120002c00008a800102840010a0800224810008a0010222080085008013000104a004012202003200020a8800028820008c), (8,0x23400400c800803080004c10020248200091000124220008a0)]),
(65582230864437, [(15,0x4c10000a4801005208001440200484004112008041400210300023402000c802003080200a200042300800520800130)]),
(3110062466486, [(28,0x203400020c802003080002908080230000484804020c040054000814100084c0002120840044400090a00204220400c410003080020c100022840020910004230001088840020c400052100012820004880040c8008028800208c)]),
(79946959280952, [(30,0x4003080100c102002500002920000a30020088800420c080082800214400085080021410002502010120a000448004111000443008010a020242200410501003020020a808002848000a0800823000208a00082220080520002114408031010008c), (1,0x100d00)]),
(66046416554045, [(30,0x4150002052000814400205048001220400484001120880044808010c020042880010881003200100c404003020080a800402880080a10040282800091100023002008a0800214002052020014410004c004011400204304000c880002a08000a2), (9,0x40c808003082000c10200250000890804022800108881002120400830)]),
(72622867293120, [(25,0x800d000013081000920080222008083000814100204a0101112100044401010c100040c0008d004003100020c200043040020a80010288022088800821400284a000211400204300100c4002028820008c)]),
(89114718247876, [(28,0x2003200020c2002025010009200102440002908000a220080828040150020051001014104004c0080122000442201010300023100008c200023020008a2004024800809100202300008832040128400048800211400084310000c4)]),
(92378895059656, [(21,0x400d00040308000888800115000404880041210008482040112000244400810c200042800210881004144000c080082c0000892200013008004a001010c10003202000c4)]),
(32304640101193, [(13,0x2920001230020082802015008004a020012210004304000c080202840400a0804012820004304000c4)]),
(13061818534475, [(12,0x800340000254020014080104a000812200024480041088010310000888820014804004a01000c4)]),
(66633478837075, [(3,0x1004a001004a00020c8)]),
(112531552899541, [(6,0xa1200185400081280008320040088802010c)]),
(80623141007961, [(3,0x109200401220004414)]),
(57218974486750, [(4,0x400248002084800115001000c4)])]

private def part0 : List Nat × StartCommands :=
  ([4236, 4258, 4264, 4292, 4296, 4364],[.inr [.inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x0)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4372, 4386, 4392, 4400, 4420, 4424],[.inr [.inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(14,0x0)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(28,0x1dc000000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(14,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(12,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(6,0x0)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4628, 4642, 4648, 4656, 4676],[.inr [.inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x0)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x0)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x0)], .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(21,0x0)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x0)], .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x0)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4738, 4740, 4744, 4768, 4800],[.inr [.inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x0)], .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x0)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inr [(23,0x0)], .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(26,0x1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(19,0x1dc000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(25,0x1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(23,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x0)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(24,0x1dc000000000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(19,0x0)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5132, 5140, 5154, 5160, 5168, 5188],[.inr [.inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(6,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x0)], .inr [(4,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(4,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x0)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(13,0x0)], .inr [(13,0x1dc000000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5192, 5250, 5252, 5256, 5280, 5312],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(4,0x0)], .inr [(6,0x1dc000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inr [.inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(4,0x0)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(8,0x1dc000000000000000)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x1dc000000000)], .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(6,0x1dc000000000000)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x1dc000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6280, 6304, 6336],[.inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 7176, 7184],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inr []],
  .inl 463,
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 2560, 4178] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4178] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4178] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart297

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5378, 5384, 5392, 5408, 5440, 6184],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(6,0x1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6336],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part2 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 7176, 7184],[.inl 463,
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([7200, 7232, 7424],[.inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 5252] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 5252] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 5252] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 5252] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 5252] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 5252] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart336

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart348

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(30451629924352, [(19,0x200c100082900100a200402840100a08008250200091002024200508a04002240004888100212040083000420a00104c000112408004881001210020482)]),
(86046182485382, [(16,0x403200008c102002880020a1000428200049402002480100910000a3000808a00042220008850200a0a01004a00021220180484)]),
(83617276545425, [(17,0x8c400102900100a208002840108a080102501000920001244100090810023020008a0008222002084800820a04004c04001240100482)]),
(44792785684500, [(18,0x103100100c202002900400a200042840004a08008248080091002024200208a00812240200888008214010082802013000024880041210010482)]),
(103560789048472, [(14,0x83200004a40004288000291002024200408a0000a14020084800120c08004c010012804004901001221000484)]),
(55264704963614, [(17,0x2c200102820800940010248040290820023010008a0000a242000888020214200084880020a04004c000112800024900201220004482)]),
(70424882076063, [(12,0x1003100440c201002900400a202002840020940010248000490804022402008880041280040490)]),
(72648475087780, [(3,0x800c801002440200828)]),
(89073908842789, [(5,0x400c8010031000029400042222000830)]),
(18296085973035, [(4,0x18022200208308001280200490)]),
(71846358394028, [(5,0x2c800102900100a100202481000908)]),
(39053677953326, [(7,0x1000a0802024202008c004020c00084a00081240040484)]),
(53066697212213, [(3,0x4c800042480020848)]),
(47403051471926, [(5,0x800c20008224000484804020c0008482)]),
(62217745109062, [(3,0x200094020020c00024a0)]),
(55098989027544, [(4,0x823000088300009220400482)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inr [.inr [(9,0x0)], .inr [(9,0x18018000000000000000000000)], .inr [(8,0x0)], .inr [(8,0x18000000000000000000)], .inr [(9,0x0)], .inr [(9,0x28000000000000000000)], .inr [(9,0x28000000000000000000)], .inr [(9,0x28028000000000000000000)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inl 11, .inl 11, .inl 11, .inl 11],
  .inr [.inr [(9,0x0)], .inr [(9,0x28028000000000000000000000)], .inl 875, .inr [(8,0x28000000000000000000)], .inr [(9,0x0)], .inr [(9,0x28000000000000000000)], .inr [(9,0x28000000000000000000)], .inr [(9,0x28000028000000000000000000)], .inl 875, .inl 875, .inl 875, .inl 875, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27]])
private def part2 : List Nat × StartCommands :=
  ([5256, 5264, 5280, 5312, 6184, 6192],[.inr [.inr [(9,0x0)], .inr [(7,0x28000000000000000000)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x28000000000000000000)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x28000000000)], .inr [(5,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(7,0x0)], .inr [(9,0x28028000000000000000000000)], .inr [(6,0x28000000000000000)], .inr [(8,0x28028000000000000000000)], .inr [(8,0x0)], .inr [(8,0x28000000000000000000)], .inr [(8,0x28028000000000000000000)], .inr [(5,0x0)], .inr [(6,0x28028000000000)], .inr [(5,0x28000000000)], .inr [(5,0x28000000000)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(9,0x28000028000000000000000000)], .inr [(9,0x28028028000000000000000000)], .inr [(6,0x28000028000000000)], .inr [(6,0x28000000000000000)], .inr [(8,0x0)], .inr [(8,0x28000000000000000000)], .inr [(8,0x28000000000000000000)], .inr [(5,0x28000000000)], .inr [(5,0x28028000000000)], .inr [(6,0x28000000000)], .inr [(5,0x28000000000)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(7,0x0)], .inr [(7,0x28000000000000000000)], .inr [(8,0x0)], .inr [(8,0x28000000000000000000)], .inr [(8,0x0)], .inr [(8,0x28000000000000000000)], .inr [(8,0x28000000000000000000)], .inr [(5,0x0)], .inr [(5,0x28000000000)], .inr [(5,0x28028000000000)], .inr [(6,0x28000000000)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(1,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inr [(1,0x0)], .inr [(3,0x0)], .inr [(3,0x28000000)], .inr [(3,0x28000)], .inr [(3,0x28000)], .inl 27, .inl 27, .inl 27, .inl 27, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6288, 6304, 6336],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x28000)], .inr [(3,0x28000)], .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x28000000)], .inr [(3,0x0)], .inr [(3,0x28000)], .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x28000000)], .inr [(4,0x28000000)], .inr [(2,0x0)], .inr [(2,0x28)], .inr [(2,0x28)], .inl 27, .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x28000000)], .inr [(4,0x28000000)], .inr [(2,0x0)], .inr [(2,0x28)], .inr [(2,0x28)], .inl 27, .inl 27, .inr []],
  .inr [.inr [(4,0x28000000)], .inr [(4,0x28028000000)], .inr [(4,0x28000000)], .inr [(2,0x0)], .inr [(2,0x28028)], .inr [(2,0x28)], .inl 27, .inl 27, .inl 27]])
private def part4 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 27, .inr [(3,0x28)], .inr [(3,0x28028)], .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 27, .inl 27, .inr [(3,0x28028)], .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([6688, 6720, 7176, 7184, 7200, 7232],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27])
private def part6 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 640, 1280, 4866] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 4866] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 4866] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart348

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart381

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(101163979675648, [(22,0x803040040a80008290001054004014801005100401420900504040128010449000812200204840081208800450004111001044204010a0100414001104810040c0050a08400248)]),
(32489742554116, [(20,0x1003100020c200023040002c08080148001251002014202004900201220002482010114080044200810a0020422001105008040c0008a080802500900922000242)]),
(20574131750405, [(25,0x80d00000b200002c40000b080004c080012a00400a401001440004508400141002049000812200404820101140008448400111000844201010a0180422400105008040c0400a400042824000920020242)]),
(72195507366664, [(27,0x20d000083200800c404002a00008a404001501000520400144120050801014110005020041280200490100122000248200111408004440801108010428004108800241200210300022900080a210002504000920008242)]),
(97535001168778, [(21,0x200c808003102000c108023020100540040148020051000214100024a0400122000448220011102004280011088010414102104820040c0100a401002500008920010242)]),
(26713281567246, [(24,0x2803400800c800103100800c204003040008c080012a0002852002014202004a00021240010482010114004044400090a1000414400104820040c2000a400802884000a080202508000920008242)]),
(22346718124185, [(25,0x400d000483200010c402003080010a80020290001054000814410005088001412000502001128010049040012201004840041110010442100108802040c1000a400402880040a080402500010922000242)]),
(67485245854750, [(19,0x100c40000b080040c100403020008a8000094200024900201220004484010114040044800410a000242201010480022901000a200102500040920008242)]),
(73230266962335, [(20,0x4003100040c205003041000c080022a00020a4008014404005040101240080484040120a04044880010a010042214010481002901000a200202820010941000242)]),
(6292841741728, [(16,0x13200004c100022a0080052008014400085044081282000482100112001044208010480842900080a200042820040940008242)]),
(11277994005026, [(18,0x803400100c800803080200c080042a00002a4048014800105020021280008484001114000444802011082004280008a080402500200920008242)]),
(27050007397539, [(10,0x2003401000c40000a900042520020142000248404010500104120800a40800288)]),
(2029955455145, [(9,0x2000d000803020004448002110801042200810504004120020a20080250)]),
(68488540095018, [(16,0x1003400100c402003040002a8004015000085022001280020488000921200048280011084004288001088c004140040940800242)]),
(85640743747886, [(18,0x403400100c808003082000c108003020100a80001290010054004014080084a0010121000444802010a020041408010481002880008a08008248)]),
(107940654650032, [(11,0x1000c208043040100c0800415000045020011208400448008111001040c0010a40002250)]),
(55309154732594, [(3,0x10005404000a20100250)]),
(64689667113779, [(7,0x20c08020148080050206012400804480021050080290)]),
(99235363226165, [(4,0x4014810004900021120080414)]),
(49135166724151, [(3,0x25401001049000250)]),
(50803176613437, [(6,0x103200040c0800415000205020009240002414)])]

private def part0 : List Nat × StartCommands :=
  ([4674, 4680, 4688, 4738, 4744, 4752],[.inr [.inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5186],[.inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5264, 5280, 5378, 5380, 5384, 5392],[.inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6216, 6224, 6280],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part5 : List Nat × StartCommands :=
  ([6288, 6304, 6408, 6416, 6432, 6464],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6664, 6672, 6720, 6784, 7176, 7184],[.inl 383,
  .inl 383,
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4644] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4644] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4644] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4644] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4644] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4644] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4644] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4644] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4644] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4644] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart381

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 4364], [10, 20, 160, 2112, 4738], [10, 20, 160, 2112, 6184], [10, 36, 80, 640, 4370], [10, 36, 80, 640, 4880], [10, 36, 80, 640, 5384], [10, 36, 80, 2176, 4236], [10, 36, 80, 2176, 6192], [10, 36, 144, 768, 4656], [10, 36, 144, 2560, 4178], [10, 36, 144, 2560, 5252], [10, 36, 640, 1280, 4866], [10, 48, 192, 768, 4644]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart15.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart52.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart59.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart101.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart107.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart109.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart120.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart142.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart242.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart297.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart336.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart348.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart381.tail
