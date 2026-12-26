import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H4_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart16

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(79870053418371, [(30,0x803080080a80a002880010a1010028200289400022420800890104222010085000120c0900540001142100049010012100104828001140008448000910a00043000210910803100800c200023040040a400082880008a100201500080520020144), (2,0x23400800c40)]),
(99737296513030, [(28,0xc03200200c400023041010c084002a00020a200082840100a0802025001089104002300010828000944001050410013010084880401210c10450100112040044410011080404241000c402003081020c100102820200522000144)]),
(31760564881929, [(29,0x2000d000813082000c10080b020200b000012a00008a20000a840008a081002440600890010222004084810020c00408280501500200490440121140048202011203004420c010a02004240400c402003080800c100062828000520004144)]),
(92447720487185, [(30,0x1002c00100a208002840020a08010250001091040024204108c0808222000485090420a000854008814104004c000812420004840081208008450001112100043010010a00404241020c200023040180a410002884080a080101500008520100144), (4,0x203100400c200203040420c08)]),
(816849953944, [(30,0x102220002850080212000483001020a0400540100144040050840014104404c0300124040048840012108004820201140440448010111004044200110c04104281100c404003082400c104002901100a200402844100a094001501000520020144), (11,0x100d000103100200c200403040100c080802c00040a800142880840a080202500040910)]),
(6820816629913, [(30,0x1202c00010a800102880100a08040250010091010024200208900102220002850000a12001083008020a001054002014101004c00401240100482024111020044200210c04004280010c401003080100c104002900100a200102840400540008148), (3,0x400d000083200010c40)]),
(62241926121499, [(30,0x23040048b002002a00400a1040028201008c02802240080850002212008083008020a0008510400942000450402013010004840201208002450004111000243001010908003100800c208003040008a400402880020a080201500008520880144), (1,0x20c80)]),
(38025703429149, [(30,0x23400008c400013082000c084002c00010a800012882000a1040025000409100402420042890100222000285001020c001082808014400104c00009210040482001114000244420010c20004242000c208083040800a410002880040a10002148)]),
(83812707154336, [(24,0x4003200004c104002880002a08050250008091081022400088884002140040830000a0a00105400801440008508040141080048810011200104280008c400043080040a400022820100540040144)]),
(32615506937899, [(21,0x1000c800023080008c100023020400a100102442000890080222200085020015010005100081420004504800130080044808010c000242880010900022908000a10020144)]),
(55815283684524, [(29,0x10d00200b200040c10000aa00100a200802841008908020230080085000120a000251008014108004c000212420004880401208008444040110804043040010a10004240008c400103082000c100042880010a080201500080520008144)]),
(85487742438834, [(24,0x13200002c408003042000a20001244080090800c2240010850001212100051008014204004c00201222000450008112002044200410a00104240010c400202900200a100102820040520010144)]),
(48933554717747, [(24,0xb400400c800083021000b004002841000a0800224220008c0020224008084820420c000250401013001004840021208040450002112000443000410a02003100040a100042828000540080148)]),
(28361241009720, [(6,0x403100080c0820020a00085080801090020284)]),
(28465436975289, [(20,0x23400008c202003040100b0001028808808c0000a0c002051020014200205042001240800450100111004044208010908003080080a400202840100540080144)]),
(48467004817985, [(24,0x2003400002c200402c00400a8080024408008c0080224004084800420c020082800095002005040401300004490040122200044800090900083100080c200083048000a400202888000a10020150)]),
(28318009472451, [(8,0x403080040a8020024400088c000821200085080101241000450)]),
(15409322986184, [(10,0x43200400c400403080200a800042420020848080144010044800810a0020288)]),
(213986640713, [(13,0x10c202002c00100a10110242002084801020c0020540008144300048840010c00202900080a10004148)]),
(11914572281178, [(3,0x20090800820c0400448)]),
(75027327043041, [(3,0x45400009222000424)]),
(74002387311597, [(3,0x408900011221000430)])]

private def part0 : List Nat × StartCommands :=
  ([4420, 4424, 4432, 4620, 4626, 4644],[.inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(35,0x1e01e000000)], .inr [(35,0x1e01e000000)], .inr [(32,0x1e01e000)], .inr [(32,0x1e01e000)], .inr [(31,0x1e01e)], .inr [(31,0x1e01e)], .inl 17, .inl 17, .inr [(28,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(33,0x1e01e000000)], .inr [(32,0x1e01e000)], .inr [(31,0x1e01e000000)], .inr [(30,0x1e01e000)], .inr [(31,0x1e01e)], .inr [(29,0x1e01e)], .inl 17, .inl 17, .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(33,0x1e01e000000)], .inr [(32,0x1e01e000)], .inr [(30,0x1e01e000)], .inr [(31,0x1e01e000000)], .inr [(31,0x1e01e)], .inr [(29,0x1e01e)], .inl 17, .inl 17, .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([4648, 4656, 4738, 4740, 4744, 4752],[.inl 17,
  .inl 17,
  .inr [.inr [(35,0x1e01e)], .inr [(33,0x1e01e)], .inr [(33,0x1e01e)], .inl 17, .inl 17, .inr [(28,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1e01e)], .inr [(33,0x1e01e)], .inl 17, .inl 17, .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inl 786, .inr [(21,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1e01e)], .inr [(31,0x1e01e)], .inl 17, .inl 17, .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1e01e)], .inr [(31,0x1e01e)], .inl 17, .inl 17, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inl 786, .inr [(19,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 5132, 5138, 5156],[.inr [.inl 17, .inl 17, .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17,
  .inr [.inl 17, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5200],[.inr [.inl 17, .inl 786, .inr [(18,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 786, .inr [(18,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inl 17, .inl 17, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inl 17, .inl 17, .inl 17, .inr [(4,0x0)], .inr [(4,0x0)], .inl 17, .inl 17, .inl 17, .inl 17, .inr []],
  .inr [.inl 786, .inl 786, .inl 786, .inr [(17,0x0)], .inl 786, .inr [(11,0x0)], .inr [(11,0x0)], .inl 786, .inl 786, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inl 786, .inl 786, .inl 786, .inr [(4,0x0)], .inr [(4,0x0)], .inl 786, .inl 786, .inl 786, .inl 786, .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5264, 5312, 5380],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5384, 5392, 5440, 6184, 6192, 6216],[.inr [.inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6336, 6408, 6416],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6784, 6912],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 4386] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 4386] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 4386] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 4386] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 576, 4386] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 576, 4386] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 576, 4386] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 576, 4386] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 576, 4386] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 4386] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 4386] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart16

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart23

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(88844236885249, [(19,0x2c800083100004c200803020010a20020284000894002424400108c00082240002888020214020084800220c002082808014804005048001242000488)]),
(71073960396163, [(17,0x8d002003100200c200202a02800a20004284000894000124808008901042220100850010212000483004015000025201001411000490)]),
(73349017741318, [(18,0xc03200200c400023041010c084002a00020a20008284008094020024801009100022140900828100150000852000094400105041001300108488)]),
(31535062321673, [(20,0x2003402000c800013080002c080032a00008a20000a8410009400802480400910180224104084810020c0080828010150004051001014100405022001301000488)]),
(84998222259352, [(21,0x40c400803080102c100403020040a800042880002a100202500008920010a4400048c0010222020084800120c0008828080148000250400294080404c02001240002488)]),
(48560251165734, [(16,0x2003401000c800203020008a800202880002a1000824820808c080022400408500402120010828100148020051000414080204c0)]),
(23921553475627, [(13,0x8c200023040400a100082480040910040222200085000820c08005404001440004504800140a0004c0)]),
(29427004617900, [(6,0x20230080085000094401005020021242000488)]),
(67642523273645, [(10,0x803080200c108002880080a100012481000910010230000484804020c0002540)]),
(90038088130745, [(13,0x20d000403100008c0801028800808c02002240080888000a0c010054000814400205042001300800490)]),
(22678837470144, [(10,0x2003400080c400013080002940800224020088808021400028280209300010490)]),
(52989873685321, [(7,0x10c20090230004083008020a00205400081441000502)]),
(10605097962059, [(11,0x200d0008031001009200402300002890200222008085002014808005020009302000488)]),
(64635153304021, [(3,0x8c400012a00020502)]),
(91079409481050, [(3,0x80940000a220008510)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5154, 5156, 5160, 5168],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([5256, 5264, 5312, 5378, 5380, 5392],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inl 17, .inr [(10,0x0)], .inr [(6,0x0)], .inl 17, .inl 17, .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 17, .inl 17, .inr [(4,0x0)], .inl 17, .inl 17, .inl 17, .inr []],
  .inr [.inr [(15,0x0)], .inl 786, .inr [(13,0x0)], .inl 786, .inr [(8,0x0)], .inr [(8,0x0)], .inl 786, .inl 786, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 786, .inl 786, .inr [(4,0x0)], .inl 786, .inl 786, .inl 786, .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6280, 6288, 6336, 6416, 6432, 6464],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6672, 6688, 6784, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 4872] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 4872] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 4872] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 4872] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 576, 4872] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 576, 4872] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 576, 4872] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 4872] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 4872] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart23

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart106

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(88880743763201, [(21,0x2c800083100004c081002900010a20020284000894002424400108c04002280020890000a22020084802220c0020828080148100051010014108004a08001240100488)]),
(98211063143428, [(20,0x23400400c400083080008c10000b020004a40808284002094020024800108c004022800408880402120400830080148000251000414100105020801240080488)]),
(35577824848648, [(15,0x8c802003100020c208022900010a1001024800029100102280004888001212000883009014110005020011240400488)]),
(27128425875977, [(19,0x800d008003200004c208003040002c084002900008a20400250080092010024400108c0004224100084810020c008082801014100405022001301000488)]),
(44381021754250, [(19,0x200c808003102000c100023020020a20004284009091002023002008a001422400088880012120030828040150010052008014400085040081300020488)]),
(15120720833931, [(20,0x83400004c400803080200c088002900010a1001025000209100042240010888000a12080083080020a0802540400144000250200113000404a00081240800488)]),
(27159228987545, [(13,0xc00d000043100040a400302880040a1040024810008a0008224004088808021202005020041300400490)]),
(555055482907, [(19,0x20c800023041000a400802880080a1004025002009200402300800890200222000884808020a0004540400148000851000114080804c00009280080488)]),
(11236351517088, [(8,0x1002900080940080248008091001022800105400041301000490)]),
(85903674742309, [(8,0x1003200040c20001302002092000223000408308001500040490)]),
(22257252730923, [(4,0x828800808c02001500010490)]),
(33329787931820, [(4,0x2302008092000094410004a0)]),
(98976501697224, [(3,0x400d0000220a0010490)]),
(83135070768117, [(3,0x100083004014800044c0)]),
(57401508791419, [(3,0x10d00000a3000084a0)])]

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
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5264, 5280, 5312, 5378, 5380, 5392],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inl 879, .inr [(13,0x0)], .inl 879, .inr [(9,0x0)], .inr [(8,0x0)], .inl 879, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x37c000000000000)], .inr [(4,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6280],[.inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6288, 6304, 6336, 6416, 6432, 6464],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4872] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4872] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4872] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4872] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4872] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4872] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4872] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4872] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4872] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart106

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart173

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 6664] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 6664] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 6664] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart173

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart203

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(4477966373892, [(15,0x40c800043100020c200012a01000a20808284082094020024800408c00402280400888004214010084810020c1000828)]),
(47158962164233, [(13,0x200c800013080002c080022c0000ca800022880400a102002480800908080222040485010020c0080828)]),
(28195823856017, [(12,0x223100200c201003020400b000402882000a10002282020092001023020008a00082120020828)]),
(111386501332120, [(15,0x100c800103100200c200902c00010a20000a840040a08020250008092001024200048c001022800208880802120004830)]),
(90407192135068, [(7,0x408c400083020040a800022880200a101002500010908)]),
(32099993805858, [(9,0x100c400082c00020a10020282000894020024800089080012280002850)]),
(30516188389545, [(9,0x20c800803080200c082002c00008a0802025000208c00082280400850)]),
(66123396743733, [(8,0x8003100080c080042c00100a0880025000109080102300008830)]),
(20573331381048, [(3,0x400c0800128410008a0)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7176, 7200, 7232],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part3 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 5392] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 5392] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 5392] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 5392] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 5392] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 5392] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart203

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart206

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(20727832320000, [(5,0x200d000402880100a080102280004888)]),
(44634429013378, [(3,0x10c080802a00004920)]),
(62470874563203, [(5,0x200c204002c00080a800022420010888)]),
(32451047774984, [(3,0x2000c08000ac008008a0)])]

private def part0 : List Nat × StartCommands :=
  ([6280, 6304, 6408, 6432, 6664, 6688],[.inr [.inr [], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inl 879, .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inl 879, .inr [(1,0x0)], .inr [], .inr []],
  .inl 879,
  .inl 879])
private def part1 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7200, 7296, 7424],[.inr [.inl 879, .inl 879, .inr []],
  .inr [.inl 879, .inl 879, .inr []],
  .inl 879,
  .inl 879,
  .inl 879,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 6224] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 6224] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 6224] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 6224] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart206

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart225

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66890393814403, [(30,0x120c000252080014400045084001280010482800114000244202210a0080422802104800c40c0820a800082880800a08004250420092028024240008c0200222080085004020c0080541200148800050900013008004a0084114020044801010c), (13,0x8d000803200a00c400803080080a808002900800a20004284002094000324800089080082280490888)]),
(18988515120132, [(30,0x8014800125100801420010504008128100048800092084004502001108020428008108804041402010300102a08000a08080250080092300024200408c048022200808504202128100830024148408050800213008004a20001225000450100112), (16,0x1003100020c200023040002c080012a00004a404002882020a1020825010009200402280420888804214010084810020c1002828)]),
(28053980982024, [(30,0x4001501000520400144120050841014110005021001282400488080910800843000410a0010422080105200840c0800a800202880100a09000250400092000824202008c00022284000889000214c00084900020c0400520400122008045020010c), (14,0x83400020c802003101000a808022900400a201002820002940010248090091021022810008880402120008830)]),
(18023095208457, [(30,0x80222004084810020c0080828010150004051001414101405022001280400482200114008044820010c010042810110888004142100a80004282050094004024260008c0140214010084808020c004054010014200204c0010122002044840010c), (11,0x800d000013080002c080012a01000a400022880008a0820025008009201802440200908)]),
(45853658655626, [(30,0x202500020920080222000484800420a0100520080144000850400092810004882001140010414102104900040c4000a82000282000892020024204008c00402220080852000212101083040014280004c08001280100488020114080044888010c), (6,0x8803202000c408003042008c080082880002a10)]),
(23779372295563, [(30,0x100142000250400094080c04a020012210004500011120120442020108880041210810300102880808a08600250040092200024200088c02002280100888400214001084810020c240054008014820005080401289000488180114004044804010c), (14,0x83400004c402803080200c080042a02000a40001a822000920800228000288801021408008302001500080520)]),
(52867484916238, [(30,0x42212000283002020a002852002014202004a00009220010482010114002043000090a1000414400104800240c0040a8100028200809420002480020908040230010085008021200108304001502000521000128800048a000114001044810010c), (12,0x2803400800c800103101000c100023020004a801002900040a200102842000a088002500200908)]),
(84185017330065, [(30,0x8212040083000820a0208540004144020050400094080404a0200120800444810010c00104281001089000414100104a00040c0200a80200288200094000424202008c0080222080084800820c040852200014200084c0008122008045008010c), (13,0x80c800023100400c201203040400c080102900100a208002840108a0880024220008a00082220004850)]),
(22094122957976, [(30,0x10a4400408a00082220002850280212040052090014400105088001410004502080128040048802011400404480101108084430020105001440c0100a804002882000942020228008088a04020c008052002214210004c04001280100450040112), (7,0x104c800103100200c200012900040a080202500080920)]),
(14981563496864, [(30,0x40248008091001022800088884002141200828004150000850804014110004a0100122100048200410a0200414080104840040c8000a808002880008a08010250080092010024200108c0104222001084800820c10004c00141281000488800112), (7,0x1000c800013080004c101002a00400a10000a8200c0940)]),
(62312638911012, [(30,0x1003040004c080022a00400a102002820008940100244020090840022804008500802120100830008150002051010014108004880801142000422004104800240c8000a202002820040940010248080090880021200404c0010128800044800210c), (2,0x13200002c20)]),
(17766689146405, [(30,0x12500820910004222000883000220a2000540001142004050404014080024a04001220044448080110800242200410520002881000a0800425080009218002280040888020214200084810015000405204001280020489000114002044810010c), (6,0x83400400c400103080004c080042a00804a10)]),
(3116547910694, [(30,0x2003401000c801003040080c080022a00002a104002821000940000a42010084800420a040052002014200105040041408080488800114010044208010c010041202010302102881000920020214020084900015060005084001282000488080112)]),
(28338773825833, [(30,0x43080200c088002a000809400082281400850001212000483001020a200054000814410004a0000922000444800910c001042200810504004120008a81000282001092100024200208a00022221000850002150000850840813020004a004010c), (1,0x200d00)]),
(20607293174956, [(19,0x40c100202900200a10020248080091040024200028a0100150000850220012090004280010a082002482000850020150008052001014200084c0080122)]),
(83751001919921, [(21,0x100c400403020040a20000a8400209201202440040908400222002082800215000805200011408020488008120804044202010c100041400409200082220010850010130)]),
(30394049481266, [(30,0x40028400089200012440800908040228100088800121208008280081500010520400144020050860014104005020801280080488040120a000450008112000828800089080282280800850200212020050804013000804a0004114200044820010c), (7,0x1000d000013200200c408003040400a801002902000a20)]),
(50337218276532, [(22,0x4003200004c400103080040a200202440010908200214100083000415008005200021120002442000904802040c0040a0800225080008a0008214002052020014200404c0100112)]),
(99203234857525, [(13,0x80d000013200800c100402882000940000a480004850100120801044800810c00802820800888040150)]),
(48523110815799, [(18,0x803040080a1000425000088a001020c0080482200114008044280010c2000422100105040041208010300042820200940400228008048810010c)]),
(40353801558840, [(13,0x100d004003080400c08004284000885000221202005200021440040482000910820042800088a0100150)]),
(97116267090105, [(16,0x23200040a40010288010091008024200028a004015000404820009120040422000905100041202008a004015020004a0100112)]),
(74224602745544, [(13,0x200c108003020200920004242010048204011200084228001031040228010054004014840004a1000122)]),
(66559931894347, [(3,0x800c088001140002228)]),
(97726617602256, [(3,0x10c080022902000228)]),
(17976823461970, [(3,0x2009080082280200430)]),
(33231582270291, [(3,0x10090800810c0040228)]),
(30065949715037, [(3,0x2c100202220020150)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(40,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(40,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(38,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4418, 4424, 4432, 4620, 4626, 4628],[.inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(34,0x0)], .inr [(37,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(35,0x0)], .inr [(38,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(30,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(30,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4674, 4680, 4688],[.inr [.inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4738, 4744, 4768, 5132, 5138, 5140],[.inr [.inr [(29,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5192, 5200],[.inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5250, 5256, 5280, 5378, 5380, 5384],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4292] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4292] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4292] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4292] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4292] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4292] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4292] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4292] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4292] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4292] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4292] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4292] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart225

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart301

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(71043384527876, [(30,0x442120202510004142001050400414084004c000112100024820011110800442008108804041402010302003400020c800083104000c228002c00a00941000242024088900021481008300241484080508002130800048900011400203120040c2), (8,0x23200400c4000a308082094040024808009102002420080850)]),
(23514036871429, [(30,0x810142300050480014080804c00701208040450400111008044210010c0080422400105008040c1000c800083104100c200023020008b002002840100943000248800091200024206088c02002140008830240150080050900012204083100100c2), (7,0x20c0d00020250008092005024210008c00102142000520)]),
(53101199633542, [(30,0x9480800510000942001050400094080084c00011208010450100112001042240010304003200800c218003024000b01208284400094002024801209100042300080889020214800051008014280004c1000122400044820010c40003100020c2), (8,0xc032000809402002480100910401230000c8500082121020830)]),
(58014735106824, [(30,0x400141100050220013004004840029208800448010111020044200210c0002422010105004840c0040d020003200080c200103040020b028002840008910008242400085180020c04005208001301080488020114200044820010c00083100200c2), (12,0x83400008c802003100020c20000a480900910080242001085004021200488304001441200508)]),
(67193740536714, [(30,0x8003100400940004248008091000424200808c0001212020051000214100204c00081208800450200111101040c0040c800103080108c08002284008892020024400c0909000222008085000420c1040508200130020048820011402004300400c4), (1,0x200c80)]),
(97455241287051, [(30,0x240120900045000111200044440481108180422800105202040c4000d004003100800c100803028000b0001228488009401802488000908002230020085010020c0400540080148100051080014204004c0400122060045001011208004300080c4), (12,0x83400280c2004024401008c0010214008084880020c08005400201480400508000940a000484)]),
(49019059477134, [(30,0x802420008848000a0c000852000094220004c000412082404500021111020430080108900041410010300023200100c400043020008a100202508000920020244002890820420c20005200101440008508400130001044810010c02003104000c2), (6,0x803400800c8000830800109400802480002910)]),
(99183860267792, [(30,0x420c000252000814080044c010012100204828001140010448004110a000422080105200040c0400c800023084000c084002c00400a100022441400908004230001085020020c200054000214400204c0100122008045100211200404300020c4), (9,0x4d008003200100c40800b08000492000224404029080102301000850)]),
(32044114553233, [(30,0x41440204508080141000250210013020004842001208008450002111100043000110301003401000c404003080008c100043020800b00040284080092020024402008c0080222040085000820c040852002014400084c080012208003104000c2), (7,0x8c40040250100092000124400408c00082120200540)]),
(71815570699542, [(30,0x82480010908400a30100085040020c080052008014080104840201208020450000912002044200210c000242200090500023400008c20080284001094010024804009100402220800851000150c000510020130008048910011440003100400c2), (4,0x8003400002c800083101000940)]),
(52916455495066, [(30,0x21500100520000942010050404814088004c004092101004820021140080442040108810040c2000d011003100220c102002c00800941000248080091000424204008c00202220020852000150800052008014408204c010012200084300400c2), (10,0x83400800c800403102000c20040250040092001023000808500402120040830)]),
(1366874147231, [(30,0x10308008092006024224008c00082140040830008148002051080014204005040021300008448002111040044208010520003101800c100402840010940080248020091100024200808c00042220080830800148300051080214200084504000c2), (2,0x1003200400c40)]),
(30993474019617, [(30,0x1023000808482001500100510040114000244800210c010041408010310003208000c100043020400b0000428410109400082484000908008230200088802020c080054080014808005082001300800488020114080044808010c08003102000c2), (6,0x43401800c8020025001009201002440440908)]),
(80554260303011, [(30,0x40250001091000424208008c0000a14020084801020c0800540010148002050420013008004840011208008448002111000844200410880803402000c200203040800c08200248001091000422200408520001500400520020114a0004488000c4), (4,0x2003400004c802003100200c20)]),
(71825286325286, [(3,0x10004841000911000142)]),
(81990962099372, [(3,0x2005040101140800112)]),
(56762968459693, [(12,0x8031010009088002140002540010121001043020010500403100080c090002504000910080142)]),
(40527353727538, [(3,0x1000d001001300004114)]),
(41438862476083, [(7,0x490840014100404500040d0020025000208c3000112)]),
(65582230864437, [(6,0x1003200100510001141004044280010c0400230)]),
(108663111615926, [(15,0x80d000043100800c20001212010083090015000044140400c210002500020910002242800051002011410004481000c4)]),
(55331170326583, [(8,0x100250002048400811220004301000c800043108000920020122)]),
(88732316851000, [(5,0x1000c2000214420004421000c08040230)]),
(48453827928125, [(6,0x4150002052040008c000814840004488000c2)]),
(53930346159044, [(4,0x20032001005400011088002308)]),
(85769477556936, [(12,0x40308001085004020c000454000212080084224800c810003080020b002002442000908100214)]),
(19916731859163, [(3,0x405400201210080320)])]

private def part0 : List Nat × StartCommands :=
  ([4290, 4292, 4364, 4370, 4372, 4386],[.inr [.inr [(40,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000000)], .inr [(38,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000)], .inr [(39,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000000000000000001dc)], .inl 463, .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(20,0x1dc0000000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000000000001dc000000000000000), (1,0x0)], .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(39,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000000)], .inr [(38,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000000000001dc000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000001dc0000000000001dc0000000000000000001dc000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000000000001dc)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000001dc0000000000001dc0000000000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000001dc)], .inr [(31,0x1dc0030000000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(35,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(31,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(30,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(29,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(27,0x1dc1dc000000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(26,0x1dc1dc000000000000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000)], .inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(19,0x1dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000001dc000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(20,0x1dc0000000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x1dc000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4420, 4424, 4432, 4620],[.inr [.inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000000000000000000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000001dc)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000001dc000000000000)], .inr [(25,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000)], .inr [(25,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc1dc0000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc1dc0000000000000000000000000000000000000000000000001dc000)], .inr [(18,0x1dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000)], .inr [(10,0x1dc1dc000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc1dc000000000000)], .inr [(4,0x1dc)], .inr [(5,0x1dc000)], .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000001dc000000)], .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(20,0x1dc0000000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(27,0x1dc1dc0000000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(26,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc000)], .inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc0030000000000000000000000000000000000000000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(25,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000)], .inr [(25,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc1dc0000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc1dc0000000000000000000000000000000000000000000000001dc000)], .inr [(20,0x1dc0000000000000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc1dc000000000000000)], .inr [(10,0x1dc1dc000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc1dc000000000000)], .inr [(5,0x1dc000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc)], .inl 463, .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(25,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000)], .inr [(25,0x1dc1dc0000000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc1dc0000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc1dc0000000000000000000000000000000000000000000000001dc000)], .inr [(18,0x1dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc1dc000000000000000)], .inr [(10,0x1dc1dc000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(8,0x1dc1dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc0000000001dc000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc0000001dc)], .inl 463, .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4626, 4628, 4642, 4656, 4674, 4676],[.inl 463,
  .inr [.inr [(34,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc0000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(23,0x1dc0000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc0000000001dc)], .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(23,0x1dc0000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc0000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4688, 4738, 4740, 4800, 4866],[.inr [.inl 463, .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(23,0x1dc0000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(32,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inl 463,
  .inr [.inr [(30,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(24,0x1dc0000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(29,0x1dc1dc0000000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(28,0x1dc1dc0000000000000000000000000000000000000000000000000000000000001dc000)], .inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x1dc0000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(22,0x1dc1dc000000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 4928, 5132],[.inr [.inr [(24,0x1dc0000000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(22,0x1dc000000000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x1dc0000000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(21,0x1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(21,0x1dc1dc000000000000000000000000000000000000000000000000)], .inr [(20,0x1dc000000000000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x1dc000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x1dc0000000000000000000000000000000000000000000000001dc)], .inl 463, .inr [(20,0x1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc000000000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc000000000000000000)], .inr [(10,0x1dc1dc000000000000000000)], .inr [(7,0x1dc000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(15,0x0)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(7,0x0)], .inr [(6,0x1dc000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(4,0x1dc)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5168, 5186, 5188],[.inl 463,
  .inr [.inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc000000000000000000000000000000)], .inr [(13,0x0)], .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x0)], .inr [(4,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(12,0x0)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(11,0x1dc000000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(8,0x0)], .inr [(8,0x1dc000000000000000000)], .inr [(4,0x0)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5312, 5378],[.inr [.inr [(13,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(8,0x0)], .inr [(8,0x1dc000000000000000000)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(3,0x1dc)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc000000000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(8,0x0)], .inr [(8,0x1dc000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(7,0x1dc000000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000000000)], .inr [(8,0x1dc000000000000000000)], .inr [(8,0x1dc1dc000000000000000000)], .inr [(5,0x1dc000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(7,0x1dc000000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6192],[.inr [.inr [(7,0x1dc000000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x1dc000000)], .inr [(3,0x0)], .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x1dc000000000000)], .inr [(3,0x0)], .inr [(5,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x1dc000000000000)], .inr [(3,0x1dc000)], .inr [(3,0x1dc000)], .inr [(4,0x1dc1dc000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(5,0x1dc000000000)], .inr [(5,0x1dc000000)], .inr [(5,0x1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6216, 6224, 6336, 6408, 6416, 6432],[.inr [.inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inl 463, .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6464, 7176, 7184, 7200, 7232, 7296],[.inr [.inl 463, .inl 463, .inr [], .inr []],
  .inl 463,
  .inl 463,
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 2560, 4264] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4264] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4264] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart301

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart340

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(48043815804928, [(30,0x1002120010828004130000449020012204004840081208800450104112201044440411080844140800c400103080040c10030302900092000824408008a20001504000520004144001050920012840003401000c224002a05000940440230200054), (11,0x400c201803040510a201402842100a08004248200091002024220108a04002240004888)]),
(10800873151364, [(30,0x802240400888000a0a01004a008012410004880011210002482010114010044800111100a04280800d001083104000c20008302020094014024808009110002424000850004148008050900011400203120000c210202a02000940080230008054), (13,0x8c801003100220c200023040002c080812901000a200082840020940480248080091020024200108c0)]),
(103095900447895, [(30,0x60214010084800120a04004c000112801004900041220080484001120860045000210a20004148010c420003040200c08002248001091001024202008a000a2140100540008148002051008014240003200800c401002a004008c010015020004c), (12,0x8003200100c402023080280c100082c00002a200222840004a0800225000109204402302000890)]),
(55016386861209, [(30,0x10222004285000413001004a0100124004048804012120004820101140080444004110a4004288000d010003100100c100103020100940100248100091200024214008a0008148040050a00012820003408000c420003080400a8000825040004c), (13,0x100c800043100040c20a003040410b000202900040a20020282040092080024404009084002280020890)]),
(10102479983008, [(30,0x8002241100850040212010082800413010204a02001221000484400120810044400410a01004140800d018003200008c400043084000c1080030240409402002480c00909000228400054001012880003200040c420402a04000940800230800054), (10,0x4003201000b004002880002a080102501200920020244100090800823000088a0)]),
(28352560895010, [(30,0x12240004888010a14040082800213010004a0008122000445000111202004288000c802003100100c200203040080c0804025020009100082420010850100150400051040014208004a000211400403210000c40400308080094848023001004c), (11,0x100c800403100400c080082c01000a100202820008940020248100091001024200048a0)]),
(99036754057508, [(29,0x800c80000b080104c080202c00800a402082880100a10000a4802009088002300020888100214080084808020a08004c010012800024821000d000023101000c1010030200108a000815020005100800d008003100800a80400250020054)]),
(59378345575973, [(30,0xa500004920008244002090800223000108a020022408008284001220020484080110800442800410500103400010c404003082000c0808024410009090002281000850100150100052100011400203400080c810003080200940080230400054), (6,0x1003200400c400103080004c080082c00004a10)]),
(72433059174697, [(28,0x8003080004c100803020010a4000428820009208002442000908008228000484801020a00084c0021120a00045080011080204140080d000043100010c08008228800054200214420004a080011400103200020940200232000054)]),
(61621323045037, [(30,0x803040010b000102900010a20020284010090801023008108a0020222000285010020a20104a00201220010484004120800444802011080103200400c200103044000921000244080051008014218003404000c808003080420a8008025000204c), (3,0x10c800403100210c20)]),
(26609697620533, [(24,0x13200800c100023020010b000012880100a08800250001090800121400204a0040124040048200411200404422000c80200308010054020014800103400200c840003102000c20040230800054)]),
(83899235283647, [(19,0x1000c800083100008c08200290100091040012400104442000c800202500800920002150001052002814400203420080c200102a0004094000823020004c)]),
(109409087795533, [(11,0x80c202003040040a4000422400084500020c8040025000405200080c804003100040a8)]),
(35981797923151, [(7,0x800c20004290010091000122200803208000230200054)]),
(19914616938584, [(9,0x1000c080402500800490080110800830800109408000a8200023100004c)]),
(57278892419677, [(12,0x1003200100c20100290040091008021204004a020012400203404000c8000425000083208000c2)]),
(108085774091360, [(9,0x40c40000a50180088810021200044900010c808000d00020320080054)]),
(92125590470113, [(3,0x2c8000421200200d0)]),
(62129136404579, [(6,0x402c00020a400042120080304001030802008c)]),
(91902276408420, [(5,0x4c4001022820004901000320040054)]),
(56134254337393, [(3,0x2009400040c120000d0)]),
(92741393736951, [(3,0x894000103400200a8)])]

private def part0 : List Nat × StartCommands :=
  ([4172, 4180, 4236, 4244, 4264, 4290],[.inr [.inr [(40,0x0)], .inr [(38,0x18000000)], .inl 863, .inr [(36,0x36c00000000000000000000000000000000000002800000000000000000000000001c000000018)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x18000000)], .inl 863, .inr [(27,0x18)], .inr [(27,0x0)], .inl 863, .inl 863, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inl 863, .inl 863, .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 11],
  .inr [.inr [(39,0x0)], .inr [(37,0x2800000000000000000000000001c000000018000)], .inr [(38,0x2800000000000000000000000001c000000018)], .inr [(36,0x2800000000000000000000000001c000000018)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(29,0x18)], .inr [(29,0x18)], .inr [(27,0x18)], .inr [(27,0x18)], .inr [(27,0x28000000028000000000000000000000000000000000000000000000000000000000018)], .inr [(27,0x18)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 11],
  .inr [.inr [(40,0x0), (2,0x0)], .inr [(40,0x0)], .inr [(40,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x2800000000000000000000000000000001c000000000000018000), (1,0x0)], .inr [(40,0x2800000000000000000000000000000001c000000000000018), (2,0x0)], .inr [(40,0x2800000000000000000000000000000001c000000000000018)], .inl 11, .inr [(38,0x2800000000000000000000000001c000000000)], .inr [(37,0x2800000000000000000000000001c)], .inr [(37,0x2800000000000000000000000001c)], .inr [(35,0x2800000000000000000000000001c)], .inr [(35,0x2800000000000000000000000001c)], .inl 15, .inr [(33,0x28000000000000000000000)], .inr [(32,0x28000000000000)], .inr [(32,0x28000000000000)], .inr [(30,0x28000000000000)], .inr [(30,0x28000000000000)], .inr [(29,0x28)], .inr [(29,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inl 27, .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x2800000000000000000000000000000001c000000000000018)], .inr [(40,0x2800000000000000000000000000000001c000000000000018)], .inr [(38,0x2800000000000000000000000000001c01c000000000018018)], .inl 11, .inl 11, .inr [(35,0x2800000000000000000000000001c)], .inr [(35,0x2800000000000000000000000001c)], .inr [(33,0x2800000000000000000000000001c)], .inr [(33,0x2800000000000000000000000001c)], .inl 15, .inl 15, .inr [(30,0x28000000000000)], .inr [(30,0x28000000000000)], .inr [(28,0x28000000000000)], .inr [(28,0x28000000000000)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inl 27, .inl 27, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inr [(37,0x2800000000000000000000000001c)], .inr [(35,0x2800000000000000000000000001c)], .inr [(35,0x2800000000000000000000000001c)], .inl 15, .inl 15, .inl 15, .inr [(32,0x28000000000000)], .inr [(30,0x28000000000000)], .inr [(30,0x28028000000000000)], .inr [(29,0x28)], .inr [(29,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(27,0x28028)], .inr [(27,0x28)], .inl 27, .inl 27, .inl 27, .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4292, 4296, 4304, 4364, 4372, 4392],[.inr [.inl 11, .inl 11, .inl 11, .inl 11, .inr [(35,0x2800000000000000000000000001c)], .inr [(35,0x2800000002800000000000000000000000001c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(30,0x28000000000000)], .inr [(30,0x28000000000000)], .inr [(29,0x28000000028)], .inr [(29,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(27,0x28)], .inl 27, .inl 27, .inl 27, .inl 27, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(33,0x2800000000000000000000000001c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(28,0x28000000028000000000000)], .inr [(27,0x28)], .inr [(27,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(27,0x28)], .inr [(27,0x28)], .inr [(25,0x28)], .inr [(25,0x28)], .inr [(25,0x28028028)], .inr [(25,0x28000000000000028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 11,
  .inl 11,
  .inl 11])
private def part2 : List Nat × StartCommands :=
  ([4418, 4420, 4424, 4432, 4620, 4628],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4648, 4674, 4676, 4680, 4688, 4866],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 4928, 5132],[.inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(19,0x18000000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x28000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x28000000000000000000000000000000000)], .inr [(10,0x0)], .inr [(9,0x28000000000000000000000)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(15,0x0)], .inr [(15,0x28028000028000000000000000000000000000000000)], .inr [(10,0x0)], .inr [(7,0x28028000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x28000000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x28000000000000)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x28000000000000000000)], .inr [(9,0x28000000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inl 11])
private def part5 : List Nat × StartCommands :=
  ([5140, 5160, 5186, 5188, 5192, 5200],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part6 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5264, 5280, 5312],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part7 : List Nat × StartCommands :=
  ([6184, 6216, 6224, 6280, 6288, 6304],[.inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 11, .inl 11, .inl 15, .inl 15, .inr [(3,0x0)], .inl 11, .inl 11, .inl 11],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inl 11, .inl 11, .inl 15, .inl 15, .inr [(3,0x0)], .inl 11, .inl 11, .inl 11],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inl 11, .inl 11, .inl 15, .inl 15, .inr [(3,0x0)], .inl 11, .inl 11, .inl 11],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 27, .inr [], .inr []],
  .inr [.inl 11, .inl 11, .inr [(4,0x28000000000)], .inl 15, .inl 15, .inr [(2,0x0)], .inr [(3,0x0)], .inl 27, .inl 27, .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inr [(3,0x0)], .inl 27, .inl 27, .inl 27],
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 15])
private def part9 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inr []],
  .inl 11,
  .inl 11])
private def part10 : List Nat × StartCommands :=
  ([7200, 7232, 7296],[.inl 11,
  .inl 11,
  .inl 11])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 640, 1280, 4146] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 4146] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 4146] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart340

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart355

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6408, 6432, 6464, 6664, 6688, 6720],[.inl 11,
  .inl 875,
  .inr [.inl 15, .inl 879, .inl 27, .inl 875],
  .inl 15,
  .inl 879,
  .inr [.inl 27, .inl 879]])
private def part1 : List Nat × StartCommands :=
  ([6912, 7176, 7200, 7232],[.inr [.inl 27, .inl 891, .inr []],
  .inl 27,
  .inl 891,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 6288] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 6288] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 6288] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 6288] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart355

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart366

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(92367886653440, [(30,0x4248200091000415001005100401420800504001124202048400812088004508041111110442842109100042200110484102840040a0a40024800209110002240010888040212018083200015040005201041420400490400122100044802010c), (9,0x200c200803040200c080502a00020a401002880500a1004028200a0940)]),
(31757829932419, [(30,0x42842000a0800a25000049200401500102520800144000450840012404004840021120012442002109200041480210480022840800a0800425040009200802440400908100222080085004020c0080520010144008050a000124800048a00010c), (5,0x8d000803200800c400202a02800a20)]),
(85251268301828, [(30,0x4024802005200049440280508004141020049000092084404502001108004424008108800441402010300802848000a080802500900920008244800090801022402008884202128000830080150008052006014204004900401221000450100112), (6,0x1003100020c20002b020004a200092840820940)]),
(2981945714181, [(30,0x40288040094002024804005108011421000504010120804045000211210004440021108840424020108900041403010302002840010a08002250c0009200202420020890200214020084920015000805102021420040491000122001045000a112), (7,0x80d00000b100040c20000b040044c080012a00400a40)]),
(17946725339657, [(30,0x802480400910010150005050415014080204900401210400482060112080042410010880042900100a1204028204009400402440100908800224400088b0002120200830010150008052000414404005082001240440488004114002044860010c), (8,0x2003402000c800013082000c10000b020004a804002900040a08)]),
(63985401006986, [(30,0x12500040920020244010054008014400085040011408400490001120880045020011102004240011088400414102104801040c0100a40004284040094000224801009100102420010891040222800084840020c0100510400142010048888010c), (7,0x200c808003102000c108023020840a20000a840050a08)]),
(70693746678286, [(30,0x102842400a088002500028520020142000849000412080404501001091000414400104840040c2000a410002844000a0802025000809200802440020908050224200085008021200108308001480040510800124200048a000114001044810010c), (8,0x803402800c800103100800c204003040008c080012a00080a20)]),
(46894030261010, [(30,0x83040002a404002880002a1004028200109400082480200910060148008050800414090004840009140800424004908802041200090302002900800a084002220800850200212008083108015080005104001420080489000114200044a00010c), (3,0x4d000023100004c20)]),
(48734997190809, [(30,0x2028200105408001480020510400142200050480014081004900801208090444084110820042202810314002900040a10010282010094000424810009120002420020890400222008084800820c00205201001420040490010122040044882010c), (4,0x1003400120c800043100080a40)]),
(4510924444063, [(26,0x1003201000c404003020008a800082900008a20100284200050810014100405021101240080484040120820045081011201004121000a400202820200921000242001088a00021421005220001240020488002114)]),
(94058353104288, [(20,0x43400010c800042840002a0801025000085200801440010502004120840044804091100204240801048010290000889000421200808304001240008450020112)]),
(37631509463586, [(10,0x8031010005208001440010502002124000848440010880042240010850002124)]),
(27285928414371, [(20,0x13200008a0801014800205040401240008448002111000844220010908104128001031200290080092008024280008880102141000540100148008045100010c)]),
(38235152919590, [(12,0x4002500200510004140804048402011200204420008a404002480080850100150800051200010c)]),
(72398695799081, [(23,0x200d000043080200c1020028800809408001502000520044121040048200111200104420041088100414100104800240c0200a40004248080091040021400804908001140c0044804010c)]),
(57046210478634, [(11,0x10c20800244000850204011201004441001050400282200085000420c001049020010c)]),
(85989576651948, [(7,0x100a10100150020050200211110002420080540002114)]),
(4181731397042, [(7,0x4c80408150000448408010880022420200850020124)]),
(4204179854131, [(7,0x20c0880029000405404001050004282000885040010c)]),
(32573209435316, [(3,0x84220020850200148)]),
(28290450996024, [(3,0x25020041050020148)]),
(63447737870406, [(3,0x200a40020105000420c)]),
(101963347315659, [(4,0x2001050020290400054000210c)]),
(50385438942429, [(3,0x25020801052000150)]),
(96899464477538, [(3,0x2000c800011050080150)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4418],[.inr [.inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(18,0x18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(39,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([4420, 4424, 4432, 4620, 4626, 4628],[.inr [.inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c00000000000018c18c18c000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(17,0x18c000000000000000)], .inr [(17,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(15,0x18c000000000)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(12,0x18c18c)], .inr [(12,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(21,0x18c00018c18c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(18,0x18c00000018c18c000000000000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c000000000000)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c00000000000000000000000000018c18c)], .inr [(12,0x18c00000000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x318c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c003)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(33,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4644, 4674, 4676, 4680, 4688],[.inr [.inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c00000000000000000018c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c00000000000000018c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c00000018c00000000000000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x318c18c000000000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(18,0x18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(17,0x18c18c000000000000000)], .inr [(14,0x18c00000000000000000000000018c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c18c)], .inr [(12,0x18c18c18c)], .inr [(12,0x18c18c18c18c)], .inr [(12,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(20,0x18c00000000000000000018c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c000000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(17,0x18c18c000000000000000)], .inr [(14,0x18c00000018c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c18c18c)], .inr [(12,0x18c18c18c)], .inr [(12,0x18c18c18c18c)], .inr [(12,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4738, 4740, 4752, 5132, 5138, 5140],[.inr [.inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(21,0x18c00718c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(26,0x18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(21,0x18c00718c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c00000018c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c00000000000000018c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(19,0x18c00018c00000000000018c18c18c18c18c000000000000000)], .inr [(19,0x18c00000000000000000000000018c18c18c000000000000000)], .inr [(18,0x18c18c000000000000000000)], .inr [(18,0x18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c18c18c)], .inr [(12,0x18c00000000000000000018c18c18c)], .inr [(12,0x18c18c18c18c)], .inr [(12,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c00000000000018c00000018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c00000000000000000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c000000)], .inr [(17,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c000000)], .inr [(17,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(16,0x18c18c00000000018c00000018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c00000000000018c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5154, 5156, 5186, 5188, 5192, 5200],[.inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c00000000000018c18c18c000000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c00000000000000000000018c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c00018c00000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(15,0x18c18c000000000)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c18c18c)], .inr [(12,0x18c00000000000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(14,0x18c00000018c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c18c)], .inr [(12,0x18c00000000000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part5 : List Nat × StartCommands :=
  ([5250, 5252, 5264, 5378, 5380, 5384],[.inr [.inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c00000000000000000000018c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(14,0x18c00000018c18c18c)], .inr [(14,0x18c18c18c)], .inr [(12,0x18c18c)], .inr [(12,0x18c00000000000000000018c18c18c18c)], .inr [(12,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6216, 6224, 6288],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7176, 7184, 7200],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4264] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4264] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4264] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4264] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4264] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4264] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4264] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4264] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4264] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4264] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4264] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4264] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart366

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart405

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5408, 5440, 6184],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383])
private def part1 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6784, 7176, 7200, 7232, 7424],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5264] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5264] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5264] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5264] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5264] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5264] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart405

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart445

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(46817732330883, [(30,0x2244000890801423000208a020022410004a040012401004840041208108448000910840842480010500043404000c810803100800c201003020200910100242080085004020c040052001014404003100200a4840023200008a020013000804a), (9,0x800c400803080100c108002c00800a200042840400a0800a2500004920)]),
(103397744215557, [(30,0x4422400884c00a0128002048803012090404440201108800424010105008040c0100d004003200120c404003080100c10002302400092004024400208902402140100510200142004049000411400804304000a4024023000808a220013001004a), (13,0x40c40000b080040c100013020040b000102900100a2001028400c0940020248004091004024210008c0)]),
(46227179307161, [(30,0x400228004088804013020004a004012400024848001208010444020109200040c0800d000023204000c401002481000912000242002089001021400208300081480100510100142800049280010c01003208000c4800029200008c022022840004c), (10,0x403200002c402003040080b00000a900080a200042840100a081002482000910)]),
(23281274064163, [(22,0x13200200c200103040020c080012880008a08001248001091080023004808a0101128008048800112080084480200d000043200010c082002484000520020114000825000208c)]),
(52866929367332, [(30,0x8244020090880023010008a000822204004a000812200804841001120020444100110a00042402010304003400080c804003081000c1010030200109090002248000830008148008051080012480004500800c8040025002008a000813040004a), (7,0x800c800083040100c080202c00080a400082880080a08)]),
(65441914978606, [(20,0x1003200002c40002128000844801010902004140020c40048248020091020022404008302001480080508002124800045020010c0400320004094200023004008a)]),
(63785847087673, [(14,0x13200002c20002302000494004022208004900400c100103020200490002114008032004008c010013000204a)]),
(31099994124991, [(24,0x4003081000c100023020008a20080284100094010024811008a0c00130000848800112090004240100d008003200080c402002480400891000148400049100011401003200020c4000825002008a)]),
(79327317329994, [(3,0x800304004031008008a)]),
(111470258990027, [(14,0x43080020a10001282040092000822800024c010012400043081000c100401240400320200094004023000208a)]),
(62127391574115, [(3,0x1000c804000c2000808c)]),
(91895297086564, [(3,0x2000490000845004008a)]),
(75564251407349, [(3,0x24480200c20400094)])]

private def part0 : List Nat × StartCommands :=
  ([4170, 4172, 4234, 4236, 4244, 4260],[.inr [.inr [(36,0x0)], .inl 2, .inl 95, .inl 2, .inl 11, .inl 2, .inl 11, .inl 2, .inl 15, .inl 2, .inl 15, .inl 2, .inr [(27,0x0)], .inr [(27,0xf00000000000000000000000000000000000000000000000000000f000)], .inr [(25,0x18c00000000000000000000000000000000000000018c000000000000000000000000000000)], .inl 2, .inl 95, .inl 2, .inl 11, .inl 2, .inl 11, .inl 2, .inl 11, .inl 11, .inl 11, .inl 2, .inl 11, .inl 2, .inl 383, .inl 2, .inl 95, .inl 2, .inl 11, .inl 2, .inl 11, .inl 2, .inl 15, .inl 2, .inl 15, .inl 2, .inl 383, .inl 11, .inl 2, .inl 11, .inl 2, .inl 11],
  .inr [.inr [(38,0x0)], .inl 770, .inl 98, .inl 98, .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(27,0x18)], .inl 770, .inr [(25,0x18)], .inl 770, .inl 98, .inl 98, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(10,0x0)], .inl 770, .inl 98, .inl 98, .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 11, .inl 11, .inl 11, .inl 11, .inl 11],
  .inr [.inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x0)], .inr [(31,0x18c000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000000)], .inr [(27,0x18c00000000000000000000000042b000)], .inr [(25,0x18c000000000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000000)], .inr [(25,0x18c000000000000000000000000000000)], .inr [(21,0x18c000000000000)], .inr [(21,0x18c000000000000)], .inr [(21,0x18c000000000000)], .inr [(20,0x18c000000000)], .inr [(19,0x18c000000)], .inr [(18,0x0)], .inr [(17,0x18c)], .inr [(15,0x18c00000000000000000000000000000000018c)], .inr [(15,0x18c)], .inr [(15,0x18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 98, .inl 11, .inr [(37,0x18c00000000000000000000000002800000000000000000007f00001c000000)], .inr [(37,0x18c00000000000000000000000002800000000000000000007f00001c000000)], .inl 110, .inr [(35,0x18c00000000000000000000000002800000000000000000000000001c)], .inr [(33,0x2800000040c00000000000000001c)], .inl 15, .inr [(32,0x18c000000000000000000000000028000000000000000000)], .inr [(32,0x18c000000000000000000000000028000000000000000000)], .inl 114, .inr [(30,0x18c000000000000000000000000028000000000000)], .inr [(28,0x28000000000000)], .inr [(27,0x18c000000000000000000000000000028)], .inl 1023, .inr [(25,0x18c000000000000000000000000000028)], .inr [(25,0x18c000000000000000000000000000028)], .inr [(25,0x18c000000000000000000000000000028)], .inr [(25,0x18c000000000000000000000000000028)], .inl 27, .inr [(22,0x18c000000000000000)], .inr [(22,0x18c000000000000000)], .inl 126, .inr [(20,0x18c000000000)], .inr [(18,0x1ff000000000000000000000000000000000000000)], .inr [(17,0x18c)], .inr [(15,0x18c)], .inr [(15,0x18c)], .inr [(15,0x18c)], .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x198000000000000000000)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1fb000000000000000000)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 98, .inr [(38,0x1ff00000000000000000000000000000000000000002802800000000000000000000000000000001c000000000000018)], .inl 11, .inl 11, .inr [(37,0x7b00000000000000018c00000000000000000000000002800000000000000000000000001c000000)], .inl 110, .inl 110, .inr [(33,0x2800000000000000000000000001c)], .inl 15, .inl 15, .inr [(32,0x18c000000000000000000000000028000000000000000000)], .inl 114, .inl 114, .inr [(28,0x88f00019c00000000019800000018c00000000000008b08b00002802800000040f000)], .inl 258, .inl 1026, .inr [(25,0x20b0000000000000000001fb00000000000000018c00000000011b000000000000000028)], .inr [(25,0x1ff00019c0000001981ef00018c18c00000000000000008b08b000028028)], .inr [(25,0x20b00000000000000000000000000000000000018c000000000000000000000000000028)], .inr [(25,0x20b00000000000000000000000000000000000018c00000000000000000008b000000028)], .inl 27, .inl 27, .inr [(22,0x18c000000000000000)], .inl 126, .inl 126, .inr [(17,0x19c0001fb000000000000000000000000)], .inr [(17,0x11b00000000011b1ff00000000000000000019800000018c18c)], .inr [(15,0x20b00000000000000000000000000000000000000018c)], .inr [(15,0x19c0001fb00000000000000018c)], .inr [(15,0x88f1ff00000000000000019819800018c18c)], .inl 383, .inl 383, .inr [(10,0x1ef000000000000000000000000000)], .inl 482, .inl 395, .inr [(7,0x198000000000000000)], .inr [(7,0x1fb1fb0000001fb000000)], .inl 494, .inl 399, .inr [(4,0x19c19c000000)], .inr [(4,0x1ff000000)], .inl 498, .inl 2178, .inl 411, .inr [], .inr [], .inl 510, .inr []],
  .inl 98])
private def part1 : List Nat × StartCommands :=
  ([4290, 4292, 4296, 4362, 4364, 4372],[.inl 98,
  .inl 98,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(25,0x6f00000000006f00018c18c00006f00000000018c00000010c10c000000000028028028)], .inr [(25,0x6f00000000006f00000000000006f00000000018c00000040c118000000000028028028)], .inr [(23,0x18c00000000018c00000018c00000000018c000000418118000000000028028028)], .inr [(23,0x18c00018c000000000000000028000000000028)], .inl 98, .inl 98, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(15,0x18c00018c)], .inr [(15,0x6f06f00018c00000000000000006f00000018c00018c)], .inr [(13,0x18c000)], .inl 98, .inl 383, .inl 98, .inl 383, .inl 383, .inl 98, .inl 98, .inl 383, .inl 383, .inl 98, .inl 98, .inl 383, .inl 383, .inl 383, .inl 98, .inl 98, .inl 383],
  .inl 11,
  .inl 11,
  .inl 11])
private def part2 : List Nat × StartCommands :=
  ([4388, 4418, 4420, 4424, 4618, 4620],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4628, 4644, 4674, 4676, 4680, 4866],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 255, .inl 255, .inl 255, .inl 255, .inl 98, .inl 98, .inl 383, .inl 383, .inl 383, .inl 98, .inl 98, .inl 255, .inl 383, .inl 98, .inl 98, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 255]])
private def part4 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 4928, 5130],[.inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 1023, .inl 1023, .inl 1023, .inl 98, .inl 98, .inl 383, .inl 383, .inl 383, .inl 98, .inl 98, .inl 383, .inl 383, .inl 98, .inl 98, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 1023],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(13,0x18c)], .inr [(13,0x2802800000000000000000000018c18c)], .inr [(13,0x18c)], .inr [(13,0x18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 383],
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inr [(13,0x1800000000000000000000000000018c)], .inr [(13,0x18c)], .inl 110, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 383],
  .inl 98,
  .inl 98,
  .inl 11])
private def part5 : List Nat × StartCommands :=
  ([5132, 5140, 5156, 5186, 5188, 5192],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part6 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5264, 5280, 5312],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part7 : List Nat × StartCommands :=
  ([6216, 6280, 6288, 6304, 6336, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 98,
  .inl 98,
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
  .inl 383,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part10 : List Nat × StartCommands :=
  ([7296],[.inl 11])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [40, 80, 640, 1280, 4146] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [40, 80, 640, 1280, 4146] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [40, 80, 640, 1280, 4146] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart445

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart446

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(108390379292035, [(30,0x403040800a200042840400a08002250010091040012810004900421120002442002109008042280010500084124000c810803100800c200802440010908100222080085004020c0080520010144008050840012202004481000c400802c00200a4), (2,0x2003100200c20)]),
(24247939408517, [(30,0x20248010090801813002804a0010124008044210010c0800424020108820041202010300403401000c800483101000c22000248800091002024200088c000822408008500802120080510200142004049100012200104522000b09000292000094), (4,0xb022000a400402880080940)]),
(30248877196168, [(30,0x20250004292020024410008c00102280004490200112020044200210c0010424000908800840c0040d020003200080c2010024800209081002300800890004222020084880020c0200520004144020050802011410004481000b00200290200094), (6,0x2003100020c200203020008a401202840404a08)]),
(53475757408788, [(27,0x2c40000b020800a400042840004a0800212800224480009110200424100104800240c0800d000103200020c410003080040920002242480088a00020c04805200201300040490200122100045080011200102c08000a4)]),
(19841408444569, [(30,0x8101280400490004112009044400411080084308001090440422020105200040c0800d01000310800092040024401009080102300020890440222008084801020c010051008014200084c2040124800048808011220004308000c48000290002094), (13,0x10c400103082000c100102900040a200202840010a08400248200091010024200408c041022800404c0)]),
(82054545725855, [(24,0x83100400c100402880400a1002024800084c0004128000844800810c0020422048104802040c8000c4001024804008c0004222800085200021200804c2000124008048800211404003100080b0)]),
(23246915898531, [(30,0x83020004a200102840800a0800424408008c002022800044a00401240008444010110801041281010300803400010c8040030808009200042440100908004222004085004020c040052000a130000848802011440004308000c40400290002094), (3,0x1000c400803080040c10)]),
(5157049479470, [(16,0x40310010094004013000084a0002112008042208010501004124000c808002300800890100214080052000213000084904000a4)]),
(35503177163705, [(20,0x23020040a400012500400908040130001044808010c0800424020104900032000108c1000224080084800820c0010520040130008049100010c0040310002094)]),
(5921437699019, [(11,0x20c0880091100804140040d000022240200850020212010049000811208003108000b0)]),
(56322634777812, [(8,0x11301000422002088804014810004c000411210202c0008094)]),
(10023336057431, [(5,0x100c1000510900041140400310008094)]),
(112339459395803, [(3,0x10004c001010501000b0)]),
(41890028235997, [(3,0x20041404009210000b0)]),
(46430754290530, [(3,0x2c1008008900080b0)]),
(75505577347321, [(3,0x1022402004504000c4)])]

private def part0 : List Nat × StartCommands :=
  ([4244, 4260, 4272, 4292, 4364, 4370],[.inr [.inr [(40,0x10c00000000000000000000000000018c18c00000000000000000000000000000000000010c000000000000000000000000000000000), (1,0x10c)], .inl 770, .inr [(39,0x28c00000000000028c00000000000000000000000000018c18c00000000000000000000000000000000000010c000000000000000000000000000)], .inr [(39,0x28c00000000000028c00000000000000000000000000018c18c00000000000000000000000000000000000010c000000000000000000000000000)], .inr [(38,0x28c00000000000028c00000000000000000000000018c00000000000000000000000000000000010c10c00000000000000000000000030f30f)], .inl 770, .inl 770, .inl 770, .inr [(34,0x28c00000000000028c00000000000000000000000000018c18c00000000000000000000000000000000000010c000000000000)], .inl 770, .inr [(32,0x28c00000000000028c00000000000000000000000000018c18c00000000000000000000000000000000000010c000000)], .inr [(32,0x28c00000000000028c00000000000000000000000000018c18c00000000000000000000000000000000000010c000000)], .inr [(31,0x28c00000000000028c00000000000000000000000018c00000000000000000000000000000000010c10c000000000)], .inl 770, .inl 770, .inl 770, .inl 255, .inl 255, .inr [(25,0x28c00000000000000000000000000000000000018c18c000000000000000000000000000000)], .inl 770, .inr [(25,0x28c00000000000000000000000000000000000018c18c000000000000000000000000000000)], .inl 770, .inr [(23,0x28c00000000028c00000000000000000000000000000018c18c000000000000000000)], .inl 770, .inr [(20,0x28c00000000028c00000000000000000000000000000018c18c000000000)], .inr [(20,0x28c00000000028c00000000000000000000000000000018c18c000000000)], .inr [(19,0x28c00000028c00000000000000000000000000000018c000000000000)], .inl 770, .inl 770, .inl 770, .inr [(15,0x28c00000000000000000000000000018c18c)], .inl 770, .inl 383, .inl 383, .inr [(10,0x28c000000000000000000)], .inl 770, .inr [(7,0x28c000000000000000000)], .inl 770, .inr [(7,0x28c000000000000000000)], .inl 770, .inr [(4,0x28c000000000)], .inl 770, .inr [(4,0x28c000000000)], .inl 770, .inl 639, .inr [], .inl 770, .inr [], .inl 770, .inl 639],
  .inr [.inl 255, .inr [(39,0x28c00000000000028c00000000000000000000000018c18c18c00000000000000000000000000000000000010c000000000000000000000000000)], .inr [(40,0x28c00000000000028c00000000000000000000000018c18c18c00000000000000000000000000000000000010c000000000000000000000000000000)], .inl 363, .inr [(38,0x28c00000000000028c00000000000000000000018c18c00000000000000000000000000000000010c10c000000000000000000000000000000)], .inl 863, .inl 863, .inl 863, .inr [(34,0x10c00000000000010c00000000000000000000000018c18c18c00000000000000000000000000000000000010c000000000000)], .inr [(32,0x28c00000000000028c00000000000000000000000018c18c18c00000000000000000000000000000000000010c000000)], .inr [(33,0x28c00000000000028c00000000000000000000000018c18c18c00000000000000000000000000000000000010c000000000)], .inl 863, .inr [(31,0x28c00000000000028c00000000000000000000018c18c00000000000000000000000000000000010c10c000000000)], .inl 863, .inl 863, .inl 863, .inl 255, .inl 255, .inr [(25,0x28c00000000000000000000000000000000018c18c18c000000000000000000000000000000)], .inr [(25,0x28c00000000000000000000000000000000018c18c18c000000000000000000000000000000)], .inl 863, .inl 863, .inr [(23,0x28c00000000028c00000000000000000000000000018c18c18c000000000000000000)], .inr [(20,0x28c00000000028c00000000000000000000000000018c18c18c000000000)], .inr [(21,0x28c00000062b28c00000000000000000000000000018c18c18c000000000000)], .inl 863, .inr [(19,0x28c00000028c00000000000000000000000000018c18c000000000000)], .inl 863, .inl 863, .inl 863, .inr [(15,0x28c00000000000000000000000000018c18c)], .inl 863, .inl 383, .inl 383, .inl 383, .inl 863, .inl 639, .inr [(7,0x28c000000000000000000)], .inl 863, .inl 863, .inr [(4,0x28c000000000)], .inr [(4,0x28c000000000)], .inl 863, .inl 863, .inl 639, .inr [], .inr [], .inl 863, .inl 863, .inl 639],
  .inr [.inr [(40,0x28c36f00000000000000000028c18c00000000000000000000000000000000010c10c00000000000000000000000000000000000000010c), (2,0x7000)], .inl 255, .inr [(38,0x18c00000000000018c00000000000000000018c00018c00010c00000000000000000000000000000010c000000000000000000000000000000)], .inr [(38,0x28c00000000000028c00000000000000000000000018c00010c00000000000000000000000000000010c000000000000000000000000000000)], .inr [(37,0x18c00000000000018c00000000000000000000018c18c00010c00000000000000000000000000000010c000000000000000000000000000)], .inr [(37,0x28c00077800000028c00000000000000018c00018c18c00010c00000000000000000000000000000010c000000000000000000000000000)], .inr [(35,0x18c00000000000018c00000000000000000000000018c00010c00017b00000000000000000000000010c000000000000000000000)], .inr [(35,0x28c00000000000028c00000000000000000000000018c00010c00000000000000000000000000000010c000000000000000000000)], .inr [(33,0x18c00000000000018c00000000000000000000000010c00000000000000000000000000010c10c000000000000000000000)], .inl 255, .inr [(31,0x18c00000000000018c00000000000000000000000018c00010c00000000000000000000000000000010c000000000)], .inr [(31,0x28c00000000000028c00000000000000000000018c18c00010c00000000000000000000000000000010c000000000)], .inr [(30,0x18c00000000000018c00000000000000000018c00018c00010c00000000000000000000000000000010c000000)], .inr [(30,0x28c00000000000028c00000000000000000000000018c00010c00000000000000000000000000000010c000000)], .inr [(28,0x18c00000000000018c00000000000000000000000018c00010c00017f00000000000000000000000010c)], .inr [(28,0x28c00000000000028c00000000000000000000018c18c00010c00000000000000000000000000000010c)], .inr [(26,0x18c00000000000018c00000000000000000000000010c00000000000000000000000000010c10c)], .inl 255, .inl 255, .inr [(23,0x10c00000000000000000000000000000000018c00010c000000000000000000000000)], .inr [(23,0x18c00000000000000000000000000000018c18c00010c000000000000000000000000)], .inr [(23,0x18c00000000000000000000000000000000018c00010c000000000000000000000000)], .inr [(23,0x18c00000018c00000000000000000000000018c00010c000000000000000000000000)], .inr [(19,0x28c00000000018c00000000000000000000000000018c000000000000)], .inr [(20,0x18c00000000018c00000000000000000000000018c18c00010c000000000)], .inr [(19,0x28c00000000018c18c00000000000018c00018c18c18c000000000000)], .inr [(19,0x18c00000000018c00000000000000000000000000018c00010c000088)], .inr [(18,0x28c00000000018c00000000000000000000000000018c000000000)], .inr [(16,0x18c00000000018c00000000000000000000000000018c10c)], .inr [(15,0x28c18c18c00018c00018c00000018c18c18c18c18c18c)], .inr [(14,0x18c00000018c00000000000000000000018c00010c)], .inl 255, .inr [(13,0x18c18c00018c00000018c18c00000018c00018c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 255, .inr [(39,0x28c00000000000028c00000000000000000000000018c18c18c00000000000000000000000000000000000010c000000000000000000000000000)], .inr [(40,0x28c00000000000028c76f00000000061b00028c00018c18c18c00000000000000000000000000000000000010c00000000000000000000000007b000)], .inl 866, .inl 866, .inr [(37,0x28c00000000000028c00000000000000000000018c18c00000000000000000000000000000000010c10c000000000000000000000000000)], .inl 366, .inr [(35,0x28c00000000000028c00000000000036f00000018c18c00000000000000000000000000000000010c10c000000000000000000000)], .inl 255, .inr [(32,0x28c00000000000028c00000000000000000000000018c18c18c00000000000000000000000000000000010c10c000000)], .inr [(33,0x28c00000000000028c61f00000000000000028c00018c18c18c00000000000000000000000000000000000010c000000000)], .inl 866, .inl 866, .inr [(30,0x28c00000000000028c00028c00000000000000018c18c00000000000000000000000000000010c10c10c000000)], .inl 370, .inr [(28,0x28c00000000000028c00000036f00000000000018c18c00000000000000000000000000000000010c10c)], .inl 255, .inl 255, .inl 255, .inr [(25,0x28c00000000028c00000000000000000000018c18c18c000000000000000000000000000000)], .inl 866, .inl 866, .inr [(23,0x10c00000000010c00000000000076f00000000000018c18c18c000000000000000000)], .inr [(20,0x28c00000000028c00000000000000000000000000018c18c18c000000000)], .inr [(21,0x28c00000000028c00000000000000000000000000018c18c18c000000000000)], .inl 866, .inl 866, .inr [(17,0x28c00000028c00000000000000000000000000018c18c000000)], .inl 866, .inr [(17,0x28c00000028c00000000000036f00000000000018c18c000000)], .inr [(15,0x28c00000000000000000000000000018c18c)], .inl 866, .inl 383, .inl 383, .inl 383, .inl 383, .inl 639, .inr [(7,0x28c000000000000000000)], .inl 866, .inl 866, .inl 639, .inr [(4,0x28c000000000)], .inl 866, .inl 866, .inl 639, .inr [], .inr [], .inl 866, .inl 866, .inl 639],
  .inl 255,
  .inr [.inl 14, .inl 14, .inl 14, .inl 255, .inl 255, .inr [(33,0x10c00000000000010c00000000000000000000000018c18c18c00000000010c00000000000000000000000000010c000000)], .inr [(32,0x10c00000000000010c00000000000000000000000018c18c18c00000000010c000000000000000000000000000000000)], .inr [(32,0x18c00000000000018c00000000000000000000018c18c00000000010c00000000000000001b00000000010c000000000)], .inr [(31,0x11b00000000000011b00000000000000000000000018c18c18c11b00000010c00000000000000000000000000010c)], .inr [(30,0x11b00000000011b11b00000000000000000000000018c18c18c00000000010c000000000000000000000000000)], .inr [(28,0x18c00000000000018c00000000000000000000018c18c00000000010c00000000000000001b00000010c)], .inl 255, .inl 255, .inl 255, .inl 270, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 383, .inl 14, .inl 383, .inl 383, .inl 383, .inl 14, .inl 14, .inl 14, .inl 255, .inl 255, .inl 383, .inl 383, .inl 255, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14]])
private def part1 : List Nat × StartCommands :=
  ([4372, 4386, 4388, 4400, 4418, 4420],[.inr [.inl 107, .inl 110, .inl 782, .inl 255, .inl 255, .inr [(32,0x10c00000000000010c00000000000000010c00000018c18c18c00000000010c00000000000000000000000000000007c)], .inr [(33,0x10c00000010c00010c00000000000000000000000018c18c18c00000000010c00031b00000000000000000000010c000000)], .inr [(32,0x28c00000000000028c00000000000000000000018c18c00000000010c00031b00000000000000000000010c000000000)], .inr [(30,0x28c00000000000028c00000000000000000000000018c18c18c00000000010c000000000000000000000000000)], .inl 1038, .inr [(28,0x28c00000000000028c00000000000000000000018c18c00000000010c00000000000000000000000010c)], .inl 255, .inl 255, .inl 255, .inl 1038, .inl 255, .inl 255, .inl 255, .inl 255, .inl 255, .inl 782, .inl 782, .inl 782, .inl 255, .inl 255, .inl 255, .inl 255, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 255, .inl 782, .inl 782, .inl 255, .inl 255, .inr [(4,0x10c000000000)], .inr [(4,0x10c00010c000)], .inl 255, .inl 255, .inl 255, .inl 255, .inl 782, .inl 255],
  .inr [.inl 107, .inl 107, .inl 255, .inr [(34,0x10c00000000000010c00000000000018c00000000018c18c18c00000000010c00000000000000000000000000010c000000000)], .inr [(32,0x28c00000000000028c00000000000000000000000018c18c18c00000000010c000000000000000000000000000000000)], .inl 363, .inr [(32,0x18c00000000000018c00018c00018c00000000018c18c00000000010c00000000000000000000000000010c000000000)], .inr [(31,0x18c00000000000018c00000000000000000000000018c18c18c00000000010c00000000000000000000000000010c)], .inr [(30,0x28c00000000000028c00000000000000000000000018c18c18c00000000010c000000000000000000000000000)], .inr [(28,0x18c00000000000018c00000000000000000000018c18c00000000010c00000000000000000000000010c)], .inl 255, .inl 255, .inr [(27,0x18c00000000000000000000000000000000018c18c18c000000000078000000000000000000000000)], .inr [(27,0x18c00000000000000000000000000000000018c18c18c000000000078000000000000000000000000)], .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107, .inl 383, .inl 107, .inl 383, .inl 383, .inl 383, .inl 107, .inl 107, .inl 107, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 107, .inl 107, .inl 107, .inl 107, .inl 107],
  .inr [.inl 110, .inl 875, .inl 255, .inl 255, .inr [(34,0x10c00010c10c00010c00000010c00018c00018c18c18c18c18c00000000010c00000000000000002b00000000010c00000007c)], .inl 367, .inr [(32,0x28c00000000000028c00028c00000000000000018c18c00000000010c00000000000000000000000000010c000000000)], .inr [(30,0x28c00000000000028c00000000000000000018c00018c18c18c00000000010c000000000000000000000000000)], .inr [(31,0x28c00000000000028c00000000000000000000000018c18c18c00000000010c00000000000000000000000000010c)], .inr [(28,0x28c00000000000028c00000000000000000000018c18c00000000010c00000000000000000000000010c)], .inl 255, .inl 255, .inr [(27,0x28c00000000000000000000000000000000018c18c18c00000000010c000000000000000000000000)], .inr [(27,0x28c00000000000000000000000000000000018c18c18c00000000010c000000000000000000000000)], .inl 255, .inl 875, .inl 875, .inl 379, .inl 875, .inl 875, .inl 875, .inl 875, .inl 255, .inl 875, .inl 875, .inl 875, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 875, .inl 639, .inr [(4,0x28c000000000)], .inl 1899, .inr [(4,0x28c378000000)], .inl 639, .inl 639, .inl 875, .inl 875, .inl 875, .inl 639],
  .inr [.inl 110, .inl 878, .inr [(33,0x18c00000000000018c00000000000000000018c00000000010c00000000000000000000010c10c000000000000000000000)], .inl 255, .inl 255, .inl 255, .inr [(31,0x18c00000000000018c00000000018c00000000018c18c00000000010c00000000000000000000000000010c000000)], .inr [(31,0x28c00000000000028c00000000000000000000018c18c00000000010c00000000000000000000000010c10c000000)], .inr [(28,0x18c00000000000018c00000000018c00000000018c18c17f00000010c00000000000000000000000010c)], .inr [(28,0x28c00000000000028c00000000018c00000000018c18c00000000010c00000000000000000000000010c)], .inr [(26,0x18c00000000000018c00000018c00000000018c00000000010c00000000000000000000010c10c)], .inl 255, .inl 255, .inl 255, .inr [(25,0x18c00000000000000000000000000000018c18c00000000010c000000000000000000000000)], .inl 255, .inr [(21,0x18c00000000018c00000000000000000000000018c18c00000010c000000000)], .inr [(20,0x28c00000018c18c00000018c00000000000000018c18c000000000000000)], .inr [(20,0x18c00000018c18c00000000000000000000000018c18c00000010c000000)], .inr [(19,0x28c00018c00018c00000000000000000000000018c18c000000000000)], .inr [(18,0x18c00000000018c00000000000018c00000000018c18c00000010c)], .inr [(17,0x28c00000000018c00000000000018c00000000018c18c000000)], .inr [(16,0x18c00000018c00000000000000000000000018c00000010c)], .inl 255, .inr [(13,0x18c00000000000018c00000000018c)], .inr [(13,0x18c00000000000000000000018c18c)], .inr [(13,0x18c00000018c00000000000000000000018c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 255, .inl 255, .inl 255, .inr [(33,0x17c00000000000017c00000000000000000000000018c18c18c00000000010c00000000000000000000000000010c000000)], .inr [(31,0x28c00000000000028c00000000000000000000000018c18c18c00000000010c00000000000000007b000000000000)], .inr [(30,0x18c00000000000018c00000000000000000000018c18c00000000010c00000000000000007b00000010c000000)], .inl 366, .inr [(29,0x18c00000000000018c00000000000000000000018c18c00000000010c00000000000000002b00000000010c)], .inl 255, .inl 255, .inl 255, .inr [(27,0x18c00000000000000000000000000000000018c18c18c00000000007b00007b000000000000000000)], .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 110, .inl 110, .inl 110, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 110, .inl 110, .inl 110, .inl 110, .inl 110],
  .inr [.inl 255, .inl 255, .inl 255, .inr [(31,0x17c00000000000017c00000000000000000000000018c18c18c17c00000010c000000000000000000000000000000)], .inl 1134, .inr [(30,0x28c00000000000028c00000000000000000000018c18c00000000010c00000000000000000000000010c000000)], .inl 370, .inr [(29,0x28c00000000000028c00000000000000000000018c18c00000000010c00000000000000000000000000010c)], .inl 255, .inl 255, .inl 255, .inr [(27,0x28c00000000000000000000000000000000018c18c18c00000000010c000000000000000000000000)], .inl 255, .inl 255, .inl 878, .inl 379, .inl 878, .inl 878, .inl 382, .inl 878, .inl 255, .inl 878, .inl 878, .inl 878, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 639, .inl 639, .inr [(4,0x28c000000000)], .inl 1902, .inl 639, .inl 639, .inl 878, .inl 878, .inl 878, .inl 639]])
private def part2 : List Nat × StartCommands :=
  ([4424, 4620, 4626, 4628, 4642, 4644],[.inr [.inl 255, .inl 255, .inl 255, .inr [(29,0x18c00000000000018c00000000000000000000018c18c00000000010c00000000000000000000000010c000)], .inr [(29,0x28c00000028c00028c00000000000000000000018c18c00000000010c37c00000000010c00000010c10c000)], .inr [(28,0x18c00000018c00018c00000000000000000018c00000000010c38b00000000000000000010c10c37f000)], .inr [(29,0x18c00000000000018c00000000000000000000018c18c17f00000010c00000000000000000000000000010c)], .inr [(29,0x28c00000000000028c00000000018c00000000018c18c47f00000010c00037f00000000000000000000010c)], .inl 255, .inl 255, .inl 255, .inr [(25,0x18c00000000000000000000000000000018c18c00000000010c000000000000000000000000)], .inl 255, .inl 255, .inl 255, .inr [(19,0x18c00000018c18c00000000000000000000000018c18c00000010c088)], .inr [(18,0x28c00000000018c00000000000000000000000018c18c000000000)], .inr [(17,0x18c00000018c00018c00000000000000000018c00010c38b000)], .inr [(18,0x18c00000000018c00000000000000000000000018c18c00000010c)], .inr [(17,0x28c00000000018c00000000000018c00000000018c18c000000)], .inl 255, .inr [(13,0x10c00000000000000000000000018c)], .inr [(13,0x18c00000000000018c00000018c18c)], .inr [(13,0x18c18c00018c00018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 255,
  .inl 255,
  .inl 255,
  .inr [.inl 111, .inl 111, .inl 255, .inl 255, .inl 255, .inl 367, .inl 111, .inl 30, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111, .inl 383, .inl 111, .inl 383, .inl 383, .inl 383, .inl 255, .inl 383, .inl 367, .inl 383, .inl 111, .inl 111, .inl 111, .inl 255, .inl 111, .inl 111, .inl 111, .inl 111, .inl 111],
  .inr [.inl 114, .inl 879, .inl 255, .inl 255, .inl 255, .inl 1135, .inl 255, .inl 30, .inl 255, .inl 123, .inl 255, .inl 126, .inl 879, .inl 879, .inl 255, .inl 255, .inl 255, .inl 255, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 255, .inl 383, .inl 383, .inl 383, .inl 255, .inl 255, .inl 879, .inl 255, .inl 255, .inl 255, .inl 255, .inl 879, .inl 255]])
private def part3 : List Nat × StartCommands :=
  ([4656, 4674, 4676, 4680, 4866, 4868],[.inr [.inl 114, .inl 882, .inr [(26,0x18c00000000000018c00000000000000000018c00000000010c00000000000000000000010c10c)], .inl 255, .inl 255, .inl 255, .inr [(25,0x18c00000000000000000000000000000018c18c00000000010c000000000000000000000000)], .inl 255, .inl 30, .inl 255, .inl 123, .inl 891, .inl 126, .inl 894, .inr [(16,0x18c00000018c00000000000000000000000018c00000010c)], .inl 255, .inl 255, .inr [(13,0x18c00018c00000000000000018c18c)], .inr [(13,0x18c00000018c00018c00000000000000018c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 255, .inl 255, .inl 255, .inl 255, .inl 114, .inl 30, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 114, .inl 114, .inl 114, .inl 383, .inl 114, .inl 114, .inl 114, .inl 114, .inl 114],
  .inr [.inl 255, .inl 255, .inl 255, .inl 255, .inl 255, .inl 30, .inl 255, .inl 123, .inl 882, .inl 882, .inl 126, .inl 882, .inl 255, .inl 255, .inl 882, .inl 882, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 639, .inl 639, .inl 639, .inl 882, .inl 882, .inl 639],
  .inr [.inl 255, .inl 255, .inl 255, .inl 255, .inl 255, .inl 30, .inl 255, .inl 123, .inl 255, .inr [(17,0x18c00000018c00000000000000000000000018c00010c000000)], .inl 126, .inl 894, .inl 255, .inl 255, .inr [(13,0x10c00000000000000000000018c18c)], .inr [(13,0x18c00000018c00000000000000000000018c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 255,
  .inl 255])
private def part4 : List Nat × StartCommands :=
  ([4872, 4880, 4896, 4928, 5132, 5138],[.inl 255,
  .inl 255,
  .inl 255,
  .inr [.inl 255, .inl 30, .inl 255, .inl 123, .inl 255, .inr [(18,0x10c00000000000000000000000000000018c18c00010c000000000)], .inl 126, .inl 894, .inr [(16,0x18c00000000000000000000000000000018c18c00000010c)], .inl 255, .inl 255, .inl 255, .inr [(13,0x18c00000000000000000000000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 255,
  .inl 255])
private def part5 : List Nat × StartCommands :=
  ([5140, 5154, 5156, 5168, 5186, 5188],[.inl 255,
  .inl 255,
  .inl 255,
  .inl 255,
  .inr [.inl 255, .inl 255, .inl 126, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 255, .inl 383, .inl 383, .inl 382, .inl 126, .inl 126, .inl 126, .inl 126, .inl 255, .inl 126, .inl 126, .inl 126, .inl 255],
  .inr [.inl 255, .inl 255, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 255, .inl 383, .inl 383, .inl 383, .inl 255, .inl 255, .inl 383, .inl 383, .inl 255, .inl 255, .inl 255, .inl 255, .inl 255]])
private def part6 : List Nat × StartCommands :=
  ([5192, 5252, 5264, 5280, 5312, 6192],[.inr [.inl 255, .inl 255, .inl 255, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 255,
  .inl 255,
  .inl 255,
  .inl 255,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6288, 6304, 6336, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 255,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inl 383,
  .inl 255,
  .inl 255,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inl 255,
  .inl 255,
  .inl 255,
  .inl 255,
  .inl 383,
  .inl 255])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [40, 80, 640, 1280, 4234] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [40, 80, 640, 1280, 4234] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [40, 80, 640, 1280, 4234] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart446

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H4_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 4386], [10, 20, 160, 576, 4872], [10, 36, 80, 640, 4872], [10, 36, 144, 320, 6664], [10, 36, 144, 576, 5392], [10, 36, 144, 576, 6224], [10, 36, 144, 768, 4292], [10, 36, 144, 2560, 4264], [10, 36, 640, 1280, 4146], [10, 36, 640, 1280, 6288], [10, 48, 192, 768, 4264], [10, 48, 192, 768, 5264], [40, 80, 640, 1280, 4146], [40, 80, 640, 1280, 4234]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart16.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart23.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart106.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart173.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart203.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart206.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart225.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart301.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart340.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart355.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart366.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart405.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart445.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart446.tail
