import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart4

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(9558769704960, [(30,0x102a00100a10840282001092002024400809088002301000890001222040084810020c001082804014401005082001410104490240122202048400812088004500041122000444004110a1084240080c128102881000a108002509000920008244), (3,0x200d000803040100b00)]),
(77106241963395, [(30,0x23400800c400803040080a80044284000492000824404289082002240410888008214002084810020a0002520001142040050404014090004901001210010482002112000244280010c04084244200c400082c02040a400082880008a10080244)]),
(49626485595531, [(30,0x8002900080a10000a8220009200082442000908800224000284820020c20008280201480400508800141000250240012408004880401209000450001112002044202010c040042802010904003100800c100102c00400a200122840800942000248), (6,0x83400004c400803080200c080082c00010a80)]),
(53469559114129, [(30,0x223100400c200203040100b000102900004a10002282300092080024204008c000122420008880082122000828004144020050400094084004c00011222000484200120800844240010c005042801010920003101008c100102c08100a40800250)]),
(56977071289235, [(30,0x2002900008a10100282202092080024200808c0004214002084800420c0200828100144008050440014080404c001012100404820841120200444080110810843004410a04004241000c400403080808c101022900400a210002500100920010244), (5,0x80d00000b200802c101003020008a80)]),
(46403268706457, [(30,0x42a00082a400202840080a0810024804009080082240240888010214020084800420c02008280009480008510020141200050204013001004900009210200482004111020044210010a08003080020c128002c01000a400022840400922400244), (5,0x400d000403200012c402003080480b00)]),
(3644868906014, [(30,0x102820060920000a4200028908002220800850a0021200a083080020a00205104009420800504108130000249040012220004820101140002444100110801043000410a00104240400c408003080080c120002904000a100102500140920010244), (7,0x100c400083080040c100403021000b004002a00800a40)]),
(65602447949216, [(26,0x43100400a400042840002a0803024400208c080022400088880102122000830000a0a020051000214208004880401212000482100112000244400411080104280008c410003080200a400202880040942000248)]),
(4073059660065, [(18,0x43402000c080202900002910008230080089002014100105024001240008448000911000843008010a04004248000c200102900400a10008248)]),
(35497142196516, [(28,0x83400800c80001b080400c100013020080b000202a00800a10080282020090884023000208881002140020510200124010048802012100024820401120400444100110820043080010904003080800c100082c00020a40008288)]),
(79528753529386, [(14,0x2003040100b00010222000485008014804004c0008122000248404011120003080400c100202c00400a40010250)]),
(76293671199916, [(26,0x43400802c804002c00100a800202840080a08020248100091040024200808c000120a0800490008120804045001010c100042800090904003100040c220003040200b010002900010a210002844000920002244)]),
(19539963169197, [(21,0x800c800803040040a40000a840100908010230008088800121201008302001480800508010121010045000811200104300100c401003080080c100102880008a10200248)]),
(71183883895086, [(10,0x8003020080b0001024402008c0040142004048404011400104442000c420402c0)]),
(10720817532338, [(26,0x13200020b008002900010a1080028200089200032440020890010222200484880020a1000520020142040050210013000804880011212000450020112200043000410a00202900040a200102848000920080244)]),
(32440502518579, [(18,0xb400200c200022c01000a804002820010910100230004088801020a008052000414200404c004012200404500400c220002c00100a10020250)]),
(74088329806645, [(15,0x20c202003040008c0804028200408c00012140100520400130020044440010904003108000c200802900200a20002244)]),
(10246215631926, [(6,0x203400800c0880024420004c01000c20800248)]),
(27350892961977, [(10,0x2003200100b00004244001085004020c00105080400c410002c00080a10200250)]),
(72949214819775, [(7,0x40c2080024420008c000414084004c00020a41000248)]),
(59478119850944, [(3,0x2c8080020c0080450)]),
(2631712944715, [(3,0x8c800201480800250)]),
(110294972144742, [(3,0x10d004002220002428)]),
(30021863480301, [(3,0x48c00021480100490)]),
(71821249155570, [(3,0x8c800041480080310)])]

private def part0 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4740, 4744, 4752],[.inr [.inr [(35,0x14014000)], .inr [(35,0x14014000)], .inl 774, .inl 774, .inl 7, .inl 7, .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inl 774, .inl 774, .inl 774, .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inl 774, .inl 774, .inl 774, .inl 774, .inl 774, .inr [(11,0x0)], .inr [(11,0x0)], .inl 774, .inl 774, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inl 774, .inl 774, .inl 774, .inr [(5,0x0)], .inl 774, .inr [(5,0x0)], .inl 774, .inr [], .inl 774, .inr [], .inl 774, .inr [], .inl 774],
  .inr [.inr [(35,0x14014000)], .inr [(33,0x14014000)], .inr [(34,0x14014)], .inr [(32,0x14014)], .inl 7, .inl 7, .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14014000)], .inr [(33,0x14014000)], .inr [(34,0x14014)], .inr [(32,0x14014)], .inl 7, .inl 7, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 800, .inl 800, .inl 7, .inl 7, .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inl 800, .inl 800, .inl 800, .inr [(22,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inl 800, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 800, .inl 800, .inr [(10,0x0)], .inl 800, .inl 800, .inl 800, .inr [(5,0x0)], .inl 800, .inr [(5,0x0)], .inl 800, .inr [], .inl 800, .inr [], .inr [], .inl 800, .inl 800],
  .inr [.inl 806, .inr [(32,0x14014)], .inl 7, .inl 7, .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 806, .inr [(32,0x14014)], .inl 7, .inl 7, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4800, 4868, 4872, 4880, 5132, 5138],[.inr [.inr [(34,0x14014)], .inr [(32,0x14014)], .inr [(32,0x14014)], .inl 7, .inl 7, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [(29,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inl 806, .inl 806, .inl 806, .inl 806, .inr [(21,0x333000000000000000000000000000000000)], .inl 806, .inl 806, .inl 806, .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 806, .inl 806, .inr [(9,0x0)], .inl 806, .inl 806, .inr [(8,0x0)], .inr [(5,0x0)], .inl 806, .inr [(5,0x0)], .inl 806, .inr [], .inl 806, .inr [], .inr [], .inl 806, .inl 806],
  .inr [.inl 7, .inl 7, .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x33b03a000000000)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x33b03a)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x31b000000)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5156, 5160, 5168, 5186, 5188, 5192],[.inr [.inl 13, .inl 776, .inl 776, .inl 39, .inl 776, .inl 776, .inl 776, .inl 45, .inl 776, .inl 776, .inr [(12,0x0)], .inl 776, .inr [(9,0x0)], .inl 776, .inr [(8,0x0)], .inl 776, .inr [(9,0x0)], .inr [(6,0x0)], .inl 776, .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 776, .inl 776, .inl 776, .inl 776, .inl 776],
  .inr [.inl 13, .inl 782, .inr [(19,0x0)], .inl 39, .inl 808, .inr [(17,0x0)], .inr [(18,0x0)], .inl 45, .inl 814, .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 13, .inl 782, .inr [(19,0x0)], .inl 39, .inl 808, .inr [(17,0x0)], .inr [(18,0x0)], .inl 45, .inl 814, .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 13, .inl 13, .inl 13, .inl 13, .inl 13, .inl 13, .inl 13, .inr [(11,0x0)], .inr [(11,0x0)], .inl 13, .inl 13, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inl 13, .inl 13, .inl 13, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 13, .inl 13, .inl 13, .inl 13, .inl 13],
  .inr [.inl 39, .inl 782, .inl 782, .inl 45, .inl 782, .inl 782, .inl 782, .inr [(11,0x0)], .inr [(11,0x0)], .inl 782, .inl 782, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inl 782, .inl 782, .inl 782, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 782, .inl 782, .inl 782, .inl 782, .inl 782],
  .inr [.inl 39, .inl 808, .inr [(18,0x0)], .inl 45, .inl 814, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5264, 5312],[.inr [.inl 39, .inl 808, .inr [(18,0x0)], .inl 45, .inl 814, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 39, .inl 39, .inl 39, .inl 39, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 39, .inl 39, .inr [(10,0x0)], .inl 39, .inl 39, .inl 39, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inl 39, .inl 39, .inl 39, .inl 39, .inl 39],
  .inr [.inl 45, .inl 808, .inl 808, .inl 808, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 808, .inl 808, .inr [(10,0x0)], .inl 808, .inl 808, .inl 808, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inl 808, .inl 808, .inl 808, .inl 808, .inl 808],
  .inr [.inl 45, .inl 814, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 45, .inl 814, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 45, .inl 814, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 6184],[.inr [.inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 45, .inl 45, .inr [(9,0x0)], .inl 45, .inl 45, .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 45, .inl 45, .inl 45, .inl 45, .inl 45],
  .inr [.inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 814, .inl 814, .inr [(9,0x33b000000000000000000000000)], .inl 814, .inl 814, .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 814, .inl 814, .inl 814, .inl 814, .inl 814],
  .inr [.inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6288, 6336],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6664, 6672, 6720],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 320, 4642] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 320, 4642] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 320, 4642] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 320, 4642] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 320, 4642] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 320, 4642] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 320, 4642] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 320, 4642] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 320, 4642] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 320, 4642] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 320, 4642] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart4

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart25

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(66719409244681, [(14,0x8003200204c201003040002c082802c00004a800022880002a100022820400910010242020089010020c0080828)]),
(5742967469069, [(14,0x13100800c201023020008b000022a00004a20000a84080092080024401009080202300002890000a0c0010828)]),
(40691649577875, [(7,0x2c402003040020a2080024820009080202300010890)]),
(5833385059480, [(15,0x100c808003100008c200403040100c080802c00040a800042880002a100102820084940001230004088800120c0040828)]),
(112373530243225, [(12,0x83200010c400803020080b000042a00040a2004025001009100082240240888000a140200828)]),
(67173437422747, [(6,0x23041000a0800124801008c02002220004830)]),
(39345416115108, [(3,0x800a10000a480020888)]),
(111881812610219, [(3,0x8c200012500002890)]),
(45814629030343, [(3,0x80c200802440400888)]),
(41601806277582, [(3,0x2c400202480008888)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6288],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17,
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x1e)], .inr [(4,0x1e)], .inl 17, .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inr [(4,0x0)], .inr [(4,0x1e)], .inr [(4,0x0)], .inl 17, .inl 17, .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(3,0x0)], .inl 17, .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(3,0x1e000)], .inl 17, .inl 17, .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inl 17, .inr [(3,0x0)], .inl 17, .inl 17, .inr [], .inr []],
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([6672, 6688, 6784, 6912, 7176, 7184],[.inl 17,
  .inl 17,
  .inr [.inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inr []],
  .inl 17,
  .inl 17])
private def part3 : List Nat × StartCommands :=
  ([7200, 7232, 7296],[.inl 17,
  .inl 17,
  .inl 17])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 5378] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 5378] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 5378] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 5378] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 5378] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 5378] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart25

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart29

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27093495285123, [(3,0x800c408002880080910)]),
(83758769263620, [(5,0x20c200023041000a208002840820940)]),
(108532047652870, [(3,0x200c400082840800920)])]

private def part0 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6672, 6688, 6912],[.inr [.inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inl 786, .inl 786, .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 6280] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 6280] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 6280] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 6280] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart29

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart76

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(48757463442818, [(29,0x800d008003200002c200103040010c0820824400048c00042240008888020212004083002020a0100540008148010051000414201405048001300004490010122020048401010c0800428008109000441208010300043200008c20030304)]),
(32118081462405, [(30,0x23100010c10000b0200809400022440100908400230111089008022200408501002120240828004148100050480014080084c000412200104840081208004448400111040043000110a0800424100104809040c1000c800083105000c20020304), (1,0x80d00)]),
(37165476684682, [(23,0x200c80a003102400c10002302040094002024408009080a023000028900012120040828040148020051000214110004880041210010444000909000841240010300403200800c40040308)]),
(91457677144716, [(30,0x88310000cc10001302080092000124400049088002300014890001222100085000820c00088280201500080520001144004450802114080204c0001124000248800112080084500091110010430400109001042200110482043200100c20010304), (2,0x13400004c80)]),
(66941540776720, [(24,0x13400002c20002302000492000224400209080102300040890018a221000850400212000252000814080044c020012404004840081208200450100111000842800110902004128001030020308)]),
(14436627528081, [(26,0x23100400c200203040100940400248100090810023020008880082120400830002150001051008014100025020021302000484200120940043001410a0040424400104a00040c1000c800103100020c20002304)]),
(27323828937758, [(29,0x100c40004b080040c1004030218009400102480080910000a4200088c0000a242000888020214008083000094208005040081300006490001121200048210011404004481009110010428000908804041240010308003200400c40002308)]),
(76698782828587, [(30,0x23080008c10002302007092001024420008901002222000850004212002083002020a08005404001440020508001141200050280013020004880101210010482800112200044400090a0040424400108b00040c0060c800083100020c20008304), (1,0x10c80)]),
(99795748795564, [(21,0x10d00200b200008c080082500800910040242000482800094402005040821408008490800122004045040010c1000428400109010042280010300803200008c40800304)]),
(49022255202606, [(20,0x403200800940020242100084840020a0008510101142004050410014081004900401220040484080114000844802010c080042208010490003200010c42000304)]),
(5223124913586, [(17,0x4c8080030400809402002420010850001212008083040015000105204001440200508100140800448480011400204480041090004310)]),
(6219727475507, [(13,0x2d00080308000490820020c00405400009480080490040122000848201011400804488000c40040304)]),
(3183009793078, [(6,0x203400800c80004214010083008010a0040412)]),
(13306499926077, [(11,0x40c808003080800940200248002084810020c002052000814088004882001120200430)]),
(3437386572736, [(6,0x2003400002c8040024800104900011120004412)]),
(71722246249412, [(5,0x20d0010022200028480041210004422)]),
(74376776043083, [(9,0x2000d000043080080520020144200049080012200024480009110800422)]),
(9948089103821, [(3,0x20008c00021440200448)]),
(6740049179093, [(3,0x209400041480040490)]),
(38009724866782, [(3,0x10004900011120040424)])]

private def part0 : List Nat × StartCommands :=
  ([4740, 4744, 4752, 4868, 4872, 4880],[.inl 31,
  .inl 31,
  .inl 31,
  .inr [.inr [(27,0x0)], .inl 800, .inr [(26,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inr [(18,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inr [(14,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 800, .inl 800, .inr [(7,0x0)], .inl 800, .inl 800, .inl 800, .inr [(4,0x0)], .inr [], .inl 800, .inr [], .inr [], .inl 800, .inl 800],
  .inr [.inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5154, 5156, 5160],[.inr [.inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5168, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5256, 5264, 5312, 5378, 5380, 5384],[.inr [.inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(13,0x0)], .inr [(13,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6192, 6216],[.inr [.inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6224, 6280, 6288, 6336, 6408, 6416],[.inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6432, 6464, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4674] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4674] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4674] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart76

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart86

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(38178560488461, [(6,0xb040008c0820024810009100202300010828)]),
(23232988826001, [(5,0x200c2002030402009200402440020848)]),
(63025342153363, [(5,0x2c8080024800109100082120200828)]),
(59239759716766, [(3,0x4c802002140200828)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6288],[.inr [.inr [(1,0x0)], .inr [], .inr [(2,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inl 768,
  .inr [.inl 31, .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inl 768,
  .inl 31,
  .inl 31])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 7176, 7184],[.inr [.inl 31, .inl 31, .inr [(2,0x0)], .inr [], .inl 768, .inr []],
  .inl 31,
  .inl 31,
  .inl 31,
  .inr [],
  .inl 768])
private def part2 : List Nat × StartCommands :=
  ([7200, 7296],[.inr [],
  .inl 31])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 5440] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 5440] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 5440] tables part2 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 5440] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 5440] tables [part0, part1, part2] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2

end E19InsideThirteenFourCheckedPart86

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart94

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(49021434036739, [(30,0x50021204008280481500002520001142040050400812810004904041208400444000910840041400110300243400200c402003084000c080842440400908200214008052040014208004a000411400404320000c804003100020c200a02a200808c), (11,0x1000c802003100200c204002c02000a40a002880010a1000324804089082002240010888)]),
(58319677969412, [(30,0x49440200508004141020049040012200044840009208080448200110822042802010302003408000c800083104000c2000830209009200802444000909000214008052002014200104a040011400203120000c210202a0010094008023010004c), (15,0x8c801003100020c200023040002c084012882020a10208250080092001423001008a0100222010084840020a0200520)]),
(98544984819205, [(30,0x402240060828804148200051040014100884c002012800244880201208008448402111000844200410304003200020c410003080008c0900024800208a0004214010051020014200404a004811400804300c00c280202a0004094022023008004c), (10,0x203400010c100013020100a2020028400c0940020248004091004024210008c0)]),
(17779481168648, [(30,0x4001440200508400141100050210013004104a00011240400484200112020044200210300103408000c800203080050c11000248400091100024240808a10002140400520400142008045020010c00403100200c202002a2200094002023100004c), (16,0x83400008c802003100020c201022900400a20001282000291040023018008a0404224100488804021200408284001501000520)]),
(27127905782281, [(30,0x22880048a082002480c0091020024200108c0180224001050401014090004a00801241100484500120801044408011081004281000d000103080040920004144040050900012850004328000c800203108000c200202a2000094100023200804c), (6,0x8003200004c208003040002c080802c01000a40)]),
(53177115806602, [(30,0x401500100520080144000850400114080204c00021240020488001120801041440010300403200100c2000c3040100c08020248080091001024200408a0400144100050a000128002045008010c04003220000c404002a2000094800023000204c), (14,0x803202000c408003042008c080102c00020a202042840008a0800125000048c008022800408900022220010828)]),
(9356874882443, [(30,0x42880002a08008244000490800423000108a08002240002828201150000252010014200025020181240800488001112000444410010a10003401000c402003040040c081002481000510010142040045020410c00203100200c240002a002008c), (6,0x83400004c402003080200c100803022010a40)]),
(44742825089177, [(30,0x41501000508800141200050200413001004a004012410004880401210400444004110840042800810302003404000c400403040040c0840024480009081002280020520040144040050880010c01003208000c4200030a0000a8000825040004c), (14,0x1003400020c800043100800c101042c00040a400202880080a08100248040090840022800208900102220200848)]),
(20503671932067, [(30,0x80224020084800120a0042520200144008050820014080044900201220002484001120800844800211109004140200d000023201000c404003080800c0820024800108a1000148040051088011400403210000c204002a0080094040023020004c), (13,0x800d000013200002c400803080800c10000a900004a100022820010920004244001090880023000808a0)]),
(100960899406116, [(25,0x20d00000b080400c100013020080a40020284000292008024220008c0008222000254000814400205021001280800488020121000248202010504003040800c08008148800045000210c08003100020c2)]),
(53193592669733, [(30,0x402900004a10000a50002091000223000108a02002240800828000948010050201012410004884081210040448200111010044200110a00104140040d00400308100052001014410004a004011404004300080c81000308020094008023010004c), (6,0x83400400c801003100040c200013020020b00)]),
(77208911817001, [(30,0x2012c00100a08004250001092000424400208a000122400208880012122000540800144200050880014080084c00011208004448008105000240c0010c400403040010c080021440008508800128200045100010c00103210100c4010030808008c), (4,0x8003400004c800103080200c08)]),
(62405095868589, [(17,0x40a40020284001094002024800108c0004212000254000094220004c0800128004048440010a002040c0080c10010148004032008008c)]),
(62675994579632, [(11,0x490800415000104a0010112002044201010a08004142000c8020010c01103201000c4)]),
(58534675171890, [(10,0x400290080090840014404004c00011280010428004051000411408004310100c8)]),
(30870305178165, [(15,0x8c080042c00080a0880025000048c0800144010050800113004204a00101108002340080052020012800803210000c4)]),
(32761508977464, [(13,0x100d000042900800940080222000250280013004004a000411100023081000c1002012800803108000a8)]),
(31429796311743, [(5,0x800a4000422200025100040510100128)]),
(4650541331523, [(7,0x4c100403020400a4000125020005020400c82000144)]),
(4527486700232, [(12,0x1003400020a402002840010908002222000454000092100044424000c8000430400404a10000c8)]),
(105766685002061, [(3,0x200b0008011200040a8)])]

private def part0 : List Nat × StartCommands :=
  ([4172, 4236, 4244, 4264, 4290, 4292],[.inr [.inr [(40,0x0), (3,0x0)], .inr [(40,0x0)], .inl 863, .inr [(39,0x0)], .inr [(36,0x0)], .inl 863, .inl 15, .inl 15, .inl 15, .inr [(33,0x0)], .inl 863, .inr [(31,0x0)], .inr [(31,0x0)], .inl 863, .inl 863, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(19,0x0)], .inl 863, .inr [(17,0x0)], .inr [(17,0x0)], .inl 863, .inl 863, .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inl 863, .inl 863, .inr [(7,0x0)], .inr [(7,0x0)], .inl 863, .inl 863, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inr [.inr [(40,0x0), (5,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1c000000000000000), (4,0x0)], .inr [(40,0x1c000000000000), (5,0x0)], .inr [(40,0x1c000000000000), (3,0x0)], .inr [(40,0x0)], .inr [(39,0x1c000000)], .inr [(39,0x1c)], .inr [(39,0x1c)], .inr [(37,0x1c)], .inl 15, .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1c000000000000), (3,0x0)], .inr [(40,0x1c000000000000), (3,0x0)], .inr [(38,0x0)], .inr [(39,0x1c000000)], .inr [(37,0x1c)], .inr [(37,0x1c)], .inr [(35,0x1c)], .inl 15, .inl 15, .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(40,0x1c000000), (1,0x0)], .inr [(38,0x1c000)], .inr [(39,0x1c)], .inr [(37,0x1c)], .inl 15, .inl 15, .inl 15, .inr [(37,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x1c000000000), (2,0x0)], .inr [(38,0x1c000)], .inr [(39,0x1c)], .inr [(37,0x1c)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4296, 4364, 4372, 4392, 4418, 4420],[.inr [.inr [(38,0x0)], .inr [(39,0x1c000000)], .inr [(37,0x1c000000)], .inr [(37,0x1c)], .inr [(37,0x1c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1c000)], .inr [(37,0x1c)], .inr [(35,0x1c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inl 15, .inr [(25,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1c)], .inr [(35,0x1c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inl 15, .inl 15, .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inl 15, .inl 15, .inl 15, .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x1c000000)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4424, 4620, 4628, 4648, 4674, 4676],[.inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4680, 4866, 4868, 4872, 4880, 4896],[.inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4928, 5132, 5140, 5160, 5186, 5188],[.inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(20,0x1c000000000000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part5 : List Nat × StartCommands :=
  ([5192, 5250, 5252, 5256, 5264, 5280],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part6 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inl 15,
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x1c00001c000000)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(5,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inl 15],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x1c000)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inl 15],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inl 15]])
private def part7 : List Nat × StartCommands :=
  ([5440, 6184, 6216, 6280, 6288, 6304],[.inr [.inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 15, .inl 15, .inl 15, .inl 15, .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inl 15],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15, .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15, .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inl 15, .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 15, .inl 15, .inl 15, .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 15])
private def part9 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 15,
  .inl 15])
private def part10 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inl 15,
  .inl 15,
  .inl 15,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4146] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4146] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4146] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4146] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4146] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4146] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4146] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4146] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4146] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 640, 4146] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 640, 4146] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4146] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4146] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart94

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart145

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 6664] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 6664] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 6664] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart145

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart153

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(62509274011648, [(30,0x1082120400830040148010051004014209005040009220800450000912201044404010c0100428400108800441400110480203100080c200203020010a8001028400089424002480020910400230201088804021201008301001300400452200112), (14,0x803400200c800803040100b000102a00100a200402842100a08004248200091002024220008a00012220020850)]),
(6636297618819, [(30,0x1248002091010224200208a00242220120850000948000450810014110004a01001210800450002112200043002010a008042280010500084124000c810803100800c20a002a00020a2000424420008c0200222080085004020c0080450880112), (7,0x8d000803200200c400803080080a802002880010a10)]),
(5893601831814, [(30,0x82c00020a804002901020a2002828420008880032140802828002148009050401012800084880201210010450100112040044440010a00104220200c406003081000c10400302040092000824400108c0100228080084a1201300080450020112), (5,0x2d000803200200c400023041010c08)]),
(73133018196744, [(30,0x400222001085004121200088304001481000510080142100050440014080104a01001220040484001114080044800210c02004148000c800803100080c200103040080a22000284020094000224402008c0002228800084880020c0080450100112), (9,0x20d000083200800c40000ac02008a401002880400a0804024408408a0)]),
(90594905950729, [(30,0x80214004084818020c00808280101440002508014141004050208012800024880401210200450020112020044408010c010042800110882004140800c802003100040c202003040008c0810025040008c000221402008300081300008450008112), (13,0x200c800803100204c200803040002c08080ac00006a804002900008a20002282040091020024202008a0)]),
(30048179006346, [(30,0x8248001091001022802008880012120010828040148020051000214100024a04001220400450200111001041400210480403201000c200423024000a80002284040094020224804008c1000222008085200021200108320001300080450200112), (7,0x200c808003102000c108023020040b002082880002a10)]),
(23239011722635, [(30,0x10214000284820020c00048280201480400508800141000250202012808004888001211000450001112000444402010888004121000c402003040800a800102880048a1020025004009200022300080888800214010084810020c0200450010112), (10,0x83400200c800013100a00c200202c00010a808002900002a0880024820008a0)]),
(85852836338190, [(30,0x4003040008c080102c00004a80800282000291008024200048a0002212004083002020a00285200009420010502080128002043040010500503200100c400403040010c080102a00200a21000284009094008024400108c08802120010830004112), (3,0x200d008003200040c40)]),
(41853551094161, [(30,0x102902000a104002481000908100228000485000820a001051008014100025021101280400484001112040043000410a0c003201000c400083081008c100403024000a810002880100a1080025002008c0080222800084800820c00084c0020114), (6,0x1003200008c401003080080c100402c00100a80)]),
(32854649635605, [(20,0x803080102a408002880008a1010024800109100042420020510002141004050208012808004288008c100043022000a800802882000a100802480008888020112)]),
(82051367222688, [(28,0x13200010c400013040010a10000a82030092002024400408a0000a2200108280801440100504200122010048404411100104282000c800023100400c08010250080092000824440008a0100222004085001021210004c0002112)]),
(89786308404773, [(30,0x2402c00010a80000a900004a1000924800809080012280008888002a14000884802020a000450801014101005020011220020484010112000243000810880104140010c42000288800092008024440008a101022200088500042124000450008112), (3,0x20d000103080004c08)]),
(21797507771430, [(29,0x800d004003200400c102203020020b000202900002a104002481000910000a42100085040020c0400520004142001050208011402004300800c810003082000c100202a00040a20010284100092040024440008a00202140200849000130)]),
(40776455926956, [(10,0x43100008c080402a0100090800094400803200010a202102480008910800214)]),
(62280014037294, [(28,0x403400100c208403020400a800012840400a0801024401009081002220400850400212010083004020a00085101401420400502002112001044402010c01003044000c084002880008a1040025002009102002222400850100130)]),
(54583304997426, [(21,0x200c408003040400a801002902000a200012440800908c00222000484840020c1000520400144008050810014080104a020011100803042000a800202280800850040130)]),
(23271150293043, [(8,0x80308008092008022200025080100c108002880008920080130)]),
(65023885214261, [(17,0x80c202003040088c080042c00004a20000a4800028a000220c0100510001141000445000211202004440200a2000224400408a0800130)]),
(45229407246391, [(3,0x2004220040c08008214)]),
(30469669264184, [(18,0x403080400c080042c00004a80004248200091040020c000851000814204004a000110c00204220040c804003041000c0820025000208a0100212)]),
(18501112828089, [(13,0x800c200102900002920100242200084800414204004444000c801003020040a1008024802008a0040130)]),
(33240106841278, [(8,0x80290000290800211100104300400c0820025000808a0020214)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inl 867,
  .inr [.inl 867, .inr [(37,0x0)], .inr [(39,0x14000000000000000000000)], .inr [(39,0x14000000000000000000000)], .inr [(34,0x14000000000000)], .inr [(36,0x14000000000000000000)], .inr [(36,0x14000000000000)], .inr [(34,0x14000000000000)], .inr [(36,0x14000000000000000000)], .inr [(34,0x14000000)], .inr [(32,0x14000000)], .inr [(32,0x14000000)], .inr [(32,0x14)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inl 867, .inl 867, .inr [(39,0x0)], .inr [(40,0x14000000000000000000000000)], .inl 867, .inr [(34,0x14014000000000000)], .inr [(36,0x14000000000000000000)], .inl 867, .inl 867, .inr [(36,0x14000000000000000000)], .inr [(35,0x14000000000)], .inr [(32,0x14000000)], .inr [(32,0x14000000)], .inl 867, .inl 867, .inl 867, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(9,0x0)], .inr [(11,0x0)], .inl 867, .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 867, .inl 867, .inr [(5,0x0)], .inr [(5,0x0)], .inl 867, .inl 867, .inr [(5,0x0)], .inl 867, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inl 867,
  .inl 867,
  .inr [.inr [(35,0x0)], .inr [(38,0x14000000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(37,0x14000000000000000000000)], .inr [(33,0x14014014000000000000000)], .inr [(34,0x14000000000000)], .inr [(32,0x14000000000000)], .inr [(34,0x14000000000000000000)], .inr [(32,0x14000000)], .inr [(30,0x14014014014000000)], .inr [(31,0x14000000000)], .inr [(30,0x14)], .inr [(30,0x14014014)], .inr [(28,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x14000000000000000)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7]])
private def part1 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(28,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000)], .inr [(38,0x14000000000000)], .inr [(36,0x14000000000000)], .inr [(36,0x14000000)], .inr [(34,0x14000000)], .inr [(34,0x14000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inr [(27,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x14000000000)], .inr [(33,0x14014000)], .inr [(35,0x14000000000)], .inr [(34,0x14000000)], .inr [(34,0x14000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x14000000000)], .inr [(35,0x14000000000)], .inr [(36,0x14000000000000)], .inr [(36,0x14000000)], .inr [(34,0x14000000)], .inr [(34,0x14000014)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inl 7, .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14014000000)], .inr [(33,0x14014000000000)], .inr [(34,0x14000014014000000)], .inr [(32,0x14014014)], .inr [(32,0x14014)], .inr [(30,0x14014)], .inl 7, .inl 7, .inl 7, .inl 7, .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(34,0x14000000)], .inr [(32,0x14000000)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4740, 4744, 4768],[.inr [.inr [(35,0x14000000000)], .inr [(35,0x14000000000)], .inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14)], .inr [(32,0x14000014)], .inr [(30,0x14)], .inr [(30,0x14000014000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x14000000000)], .inr [(33,0x14000000000)], .inr [(33,0x14000000000)], .inr [(32,0x14)], .inr [(32,0x14014)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x14)], .inr [(32,0x14)], .inr [(32,0x14)], .inr [(32,0x14000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14000000000000014000014014)], .inr [(32,0x14)], .inr [(30,0x14)], .inr [(30,0x14000000000000000014)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x14)], .inr [(32,0x14000000000000000000014000014014)], .inr [(30,0x14)], .inr [(30,0x14)], .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 5132],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7])
private def part4 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5188],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5252, 5256, 5280, 5378],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 6184, 6192],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7]])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6408, 6416],[.inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(5,0x0)], .inr [(5,0x14000000000)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7]])
private def part8 : List Nat × StartCommands :=
  ([6432, 6664, 6672, 6688, 6720, 6784],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 7, .inl 7, .inl 7, .inl 7],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part10 : List Nat × StartCommands :=
  ([7424],[.inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4290] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4290] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4290] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4290] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4290] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4290] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4290] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 320, 4290] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 320, 4290] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 320, 4290] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 320, 4290] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4290] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4290] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart153

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart228

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(39831846885376, [(30,0x2024220408a00012222000850108212040083000415001405200401422900504208122100048220011420104440441108100428801105010040c0010a804102840040a0a4002480020910440230001088900021401008304001480010510100128), (7,0x200c100102a00020a400402882100a080202500010920)]),
(58094300792195, [(30,0x120c090054000094800045084001280400484004120a000450200910800843002210a0008422002105000c40c0800b000082a00020a200022840020a0800425040009200842440400909000230280088820021401008310001480080510200128), (13,0x8d002003100200c200202a02000a402002880010a10008250000c92000224200208a00242220100850)]),
(67916780459012, [(30,0x402120400830400a0a0202520020142001050442012200044840009208400450001111080044200090c0020428008108804041402010328002c00040a800802840200940200248002091001023000208a0480222000885204020c0090520200128), (13,0x400c400083080008c10000b020004a800012902020a10208250000290800423001008a01002220010850)]),
(41522503101830, [(30,0x82a00020a200202840100a080202500800920000a3000808a0800222000c850200a0a0400540002148001050440212200804841041141400448100111040844240010a00104220008b004002a0002091000423000088a04022141000832000144), (4,0xb400100c800023040010c08)]),
(89626498149128, [(30,0x8022900400a2001024808408a040022200108500402120008830080142104050400412802404842001120040444080110800843000410a0010422080105000840c0800a820002840100a08002244002090808023000888a10002146000830100148), (4,0x83400800c400083081000a80)]),
(18022558337545, [(30,0x2282080092008024202008880102120480830050150001050420013011004845001208080450040110880043004010a0404422200105080040c1000b000402a00010a08140250010091004024260008c080022820008880c02142000830100128), (6,0x2003400004c20000b02000ca804002900008a20)]),
(70489591065482, [(30,0x82880800a1000824800808c001022802008880012120010828040148000850400813000024a040012208004502001110002422100105100040c4100a800082820800920040244804090810023000408a1040222008085040420c0100510010128), (5,0x200c808003102000c108023020040a80)]),
(32480978657419, [(30,0x40023020008a0010214080083040020a08045401001422000504200122200048440011400044480481108080422400105002040c8000b000202a00040a200122840800a08200250040092200024200088c0204228200085010020c0400510004128), (8,0x83400200c204003040200c080042a02000a40000a822000920)]),
(8887019805198, [(30,0x8024200808a0042212004283002020a0028520020142040050480013002004a00041208040450012111102043000090a04004140040a800802884000a100802820080942000248020091000824201008c004021400108308001480040510400128), (10,0x2803400800c800103101000c100023020004a800302880040a108002822000940)]),
(82037533878673, [(30,0x11023020008a0008222002084808020c0020828080150000450808014104004c001012800044882001208008450002111100043000410a004042200110304002c04000a802002880010a08a00250080090808023002008882002140008520020144), (8,0x23100080c101003020100a208002840108a084002482000908)]),
(48482396880024, [(30,0x2802120004830100148001050840014108004c010012804004884001210040448010111020443000410a0200422020105000440c0100a804002880200a11000282200094000424210008c0420228008088800821481008300201480040511400128), (9,0x100c800103100200c200012900010a2021028200408a00082220002850)]),
(44788188764575, [(30,0x1003040200a800082900100a20100284010290808023000028a0001222002085020020c001052010014100104a00011210080482080114004044800410c08002a01040a200402840080a08080250020091028024200808c20002140080830800144), (1,0x40c20)]),
(88807039966243, [(30,0x6013200020c0800a282001092010024208008c0800222000285001020c00048280101480080508200130008048800112080084480021108100430004108810041480010300802c02000a20020282100094020024880008a01002220800520100144)]),
(109591636284324, [(30,0x1b080400c100013020008a801002840800a08002250000292008024220008c0400228040085010015024004a004012200024824001140100448100111100044200090320002880020a10010250004092040024400109080042280080888010128), (2,0x83400800c80)]),
(17768836630053, [(17,0x20d0000128400028c002020a00024a04001220040448080110800442800410504002c08000a2008024420008a00102220040520400128)]),
(55882366135334, [(16,0x2003401000c8040025000408c0040212001082800210c040040c0200b002102880040a0840024480009090002284000510400128)]),
(66048452313385, [(14,0x43400200c8004028200809400012120004830002150000248800111200044308000a0802024200208a0002222)]),
(90951067600044, [(12,0xb200008c088002900080920400242200085000120a040054040012800404500021110080414)]),
(91966700636722, [(9,0x1000d00002248001085010013000104280200a1000424800208a0004222)]),
(109583349941043, [(6,0x80250008044800110c02004220021050004282)]),
(61768250449076, [(3,0x800d00004130002040c)]),
(99220414726709, [(3,0x80d0000128800408c0)]),
(31558788047672, [(3,0x88488001108010288)]),
(68528963195065, [(4,0x23200800a408002120040442)]),
(49153015849920, [(3,0x2c800022900004830)]),
(35582522200134, [(3,0x10c080802900040444)]),
(22579466783307, [(5,0x2000d0000093000104228000a20800244)]),
(17636044650578, [(28,0x83400200c200203040004c080022a00008a400022880020a100102820010940080214100083001020a10004c000410c000842800210308002880800a080402500010920004244001090840023000408a00402220800850004128)]),
(77108237581793, [(3,0x40d0008022200024c0)]),
(35405842725730, [(9,0x100940200222008052000414200204c008010884002a00020a1002020c)]),
(6655407959140, [(5,0x100094020022800805040009302000414)])]

private def part0 : List Nat × StartCommands :=
  ([4392, 4420, 4424, 4620, 4628, 4642],[.inr [.inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4648, 4656, 4674, 4676, 4680, 4688],[.inr [.inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4800, 5132],[.inr [.inr [(27,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5140, 5154, 5160, 5168, 5186, 5188],[.inr [.inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5280],[.inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5312, 5380, 5384, 5408, 5440, 6184],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6336],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6408, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4370] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4370] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4370] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4370] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4370] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4370] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4370] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4370] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4370] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4370] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4370] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4370] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart228

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart319

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27017956348932, [(23,0x400c40008308082094020024800108c00402280080850040212020052000414102004a00011210440450200110802042800810880044140201030220340a800b008202840100921000242)]),
(64528827056389, [(20,0x200308008094002024810008c0200212200052041014100084c00101140008448400111008044201010a0080422400105008040c0008b008002488000912080242)]),
(9189990870150, [(18,0x20250080092000123020808a0002214002084800214800105040201210010450100112000844240010a008041440010300803400800a10048244)]),
(101036239882761, [(10,0x130808009200022280040540040121008044804010a04002c00020910040242)]),
(67198035504010, [(16,0x800310040094002023000408a0001214000484800214100204c0000928080045020011104004140008a100222480800910010242)]),
(3438407181707, [(20,0x13100200c2000824801008a0010214080054002014800404a001012110004500011120120442020108802040c0800c120002c00040a101002481000910020242)]),
(92984629565966, [(17,0x40c400042500100850042212002852001013002004a0010114000844400090a10004140040d000403040008a120002480200910002242)]),
(58432393619857, [(18,0x4025010009201102300020848080150020050410013000404a0002114000844400410a200041400110301003400008c100102c00100a12000242)]),
(89339016819990, [(7,0x28c0002148000244800811090024140100c10100248)]),
(40378062082463, [(4,0x80023000804840101120200304)]),
(10583514256544, [(7,0x40940400214010048400411100104428000c100802c0)]),
(22094339518753, [(9,0x8009400102300002540002112020042804010500803041000920010244)]),
(72676698886562, [(3,0x2850002130020040c)]),
(39666176104739, [(3,0x208480021500004244)]),
(15020057560613, [(5,0x28c004021420005400081210010414)]),
(45127769510950, [(3,0x48484001210800304)]),
(18374308119352, [(3,0x88488001108400304)])]

private def part0 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4738, 4740, 4744],[.inr [.inr [(35,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc0001dc0000001dc1dc0000000000000000001dc000009)], .inl 463, .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc0000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc000000000000)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0000001dc000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000000000)], .inl 463, .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0000001dc000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc000)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc0000001dc1dc0001dc0000001dc1dc0000000000000000001dc000009)], .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0001dc0000001dc1dc1dc0000001dc0001dc0000000000000000001dc000)], .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0000001dc0001dc0000001dc1dc0000001dc1dc000000000)], .inl 463, .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0000001dc000000000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0001dc0001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc1dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0000001dc1dc0001dc0001dc0001dc1dc0001dc)], .inr [(17,0x1dc0001dc1dc0000001dc1dc0001dc0001dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc0000001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc0001dc1dc0000001dc0001dc)], .inr [(12,0x1dc0001dc1dc0001dc1dc0000001dc0001dc)], .inl 463, .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc0001dc0000001dc1dc0000000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc1dc000000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0000001dc)], .inr [(22,0x1dc1dc1dc1dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inr [(18,0x1dc1dc1dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([4800, 4866, 4868, 4872, 4928, 5132],[.inr [.inl 463, .inr [(33,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000001dc0000001dc1dc1dc0001dc0001dc0000000000000000000001dc000)], .inl 463, .inr [(24,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc0000001dc1dc0001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0000001dc1dc0001dc0000001dc0000001dc1dc0001dc1dc000000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000001dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc1dc1dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0001dc0001dc0001dc0001dc0000001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc0000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0000001dc1dc1dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc0000001dc1dc0001dc0000001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc0001dc1dc0001dc0000001dc)], .inr [(12,0x1dc0001dc1dc0001dc1dc0001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc1dc)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(26,0x1dc1dc0000001dc0000001dc1dc0000001dc0000001dc0000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(27,0x1dc1dc0001dc1dc0000001dc1dc0001dc1dc0000001dc0000001dc1dc0000001dc1dc0000000001dc)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc0001dc000)], .inr [(22,0x1dc1dc1dc1dc1dc0000001dc1dc0001dc1dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc0000001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000001dc0000001dc1dc1dc)], .inl 463, .inl 463, .inr [(17,0x1dc1dc1dc1dc0000001dc1dc1dc1dc0000001dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inr [(24,0x1dc1dc0000001dc0001dc1dc0000001dc0000001dc0001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc1dc0000001dc0001dc1dc0000001dc0000001dc0001dc1dc0000001dc1dc000000000000)], .inl 463, .inl 463, .inr [(21,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc0000001dc000)], .inr [(21,0x1dc1dc1dc1dc1dc0001dc1dc0001dc1dc0000001dc0001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc1dc1dc0001dc1dc0000001dc0001dc0001dc0001dc1dc0001dc)], .inr [(20,0x1dc1dc0001dc0001dc1dc0000001dc0001dc0001dc0001dc0001dc0001dc)], .inl 463, .inr [(18,0x1dc0000001dc1dc0001dc1dc0000001dc0000001dc0001dc1dc1dc)], .inl 463, .inl 463, .inr [(17,0x1dc1dc1dc1dc0001dc1dc1dc1dc0000001dc0001dc1dc0001dc)], .inl 463, .inr [(14,0x1dc0000001dc1dc0001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc1dc1dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(17,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc000)], .inr [(16,0x1dc1dc0000000001dc1dc0000001dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc1dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc0001dc0001dc1dc0000001dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(7,0x1dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463]])
private def part2 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5186, 5188],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [(18,0x1dc1dc0001dc0000001dc1dc0000001dc0000001dc0001dc0001dc)], .inr [(16,0x1dc1dc0000000001dc1dc0000001dc0001dc0001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0001dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc1dc0001dc1dc0001dc1dc0000001dc)], .inl 463, .inl 463, .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inr [(17,0x1dc0001dc1dc0000001dc1dc0000001dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0000001dc1dc0000001dc0000001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463]])
private def part3 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5280],[.inr [.inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc0000001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inl 463, .inr [(15,0x1dc0001dc0000001dc1dc0000001dc0001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc0001dc0000001dc1dc0000001dc0001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inr [(12,0x1dc1dc0001dc1dc0000001dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part4 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inl 463, .inr [(12,0x1dc1dc0000001dc1dc0001dc0000001dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([5440, 6184, 6216, 6224, 6280, 6304],[.inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4656] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4656] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4656] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart319

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart356

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 6912] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 6912] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 6912] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart356

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart383

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(21999813564416, [(17,0x200c1000415001005102001410104490008122002048400812081004508041110008428002109180042200110480042a02000a20010284)]),
(66647728326019, [(17,0x8d000803200800c4000094820005100011420400484000920a0004500011120080428002109001042280010520084120020a20002284)]),
(110006386039812, [(23,0x400c400083080008c10000b020002510020142001050400414082004900201220002482010114020044800810a00044240081088004414200104808040c0040a808002901000a20080284)]),
(38165512488453, [(24,0x203400002c80000b100002c200013022000540100144000450840014100204900081220040482010114000844840011100404282001090080422400105040041202010300022a08020a20400284)]),
(28816061303690, [(21,0x200c808003102000c10002302010054004014802005100021410004502000928002048800912088004440801090004422004105040841240010310002a00100a40004284)]),
(2523983813134, [(11,0xa00d000009420100504080128004045000090a100041440010488002900200a21000284)]),
(73461692416020, [(9,0x4d000011480004502004121001048202011220004280200a80002288)]),
(108108625090713, [(15,0x400d00004150100050880014102005020011280100490400112001044400810480a040c0040a804002900100a20010284)]),
(101266739728799, [(9,0x20005080101408080484080114004044880010a01004120400a82000290)]),
(20039323750946, [(9,0x10005208001440010502002128002048800111400044480100a81000288)]),
(53676656985251, [(15,0x800d000013200802520010140800449000092100044820021140008444200109200040c1000a802002900400a20002284)]),
(27333755279529, [(12,0x4340001052000814400044a00041210020450001112000844440010910004220009030080290)]),
(39454829740970, [(3,0x8004a00401120400414)]),
(30260772556210, [(6,0x815004005020011210c0044400410a0020290)]),
(66156735519550, [(3,0x85200081240080448)])]

private def part0 : List Nat × StartCommands :=
  ([4740, 4744, 4752, 4768, 5132, 5138],[.inr [.inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(27,0x18c00018c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c00000018c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c00000018c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00000000018c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c00000000000018c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c00000018c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c00000018c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([5140, 5154, 5156, 5160, 5188, 5192],[.inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5264, 5280],[.inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 5440],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([6184, 6216, 6224, 6280, 6288, 6304],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part5 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6688, 6784, 7176, 7184, 7200, 7232],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4674] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4674] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4674] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4674] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4674] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4674] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4674] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4674] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4674] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4674] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart383

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart390

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(1864335792128, [(14,0x803400100510040142080050400812200204840081208800450000912001044400411080084244001088004412)]),
(31429247992323, [(14,0x803200200c400803080120540000948200051000114200204a0100121100048220011400024428001052000412)]),
(23691504145412, [(15,0x8d001003100020c2000494402005080041410200488000920804045020011080204280011090020422001105008040c)]),
(55586705311237, [(17,0x80d00000b200002c40000b08040051000114210005040101208040450002112100044400211080044282001091000414040104808040c)]),
(88013873875465, [(17,0x800d008803200004c208003040040540010144001050401014090004a0080122020048410012080804480801108800424001108820040c)]),
(46401804897162, [(15,0x200c808003100100540080144000850400114080024a0008122080045020011102004240011088010414102104900040c)]),
(81093848772877, [(13,0x400d000401480008508000940a0024a00021220010484800120800844800091110004220041050200412)]),
(81170590210201, [(3,0x44a0004110802040c)]),
(106215617892767, [(5,0x200510001121020045080010a0040412)]),
(33231021990177, [(9,0x10d000009500010502200120800244408010a0100414040104840040c)]),
(71270990447779, [(10,0x13201000c40400304000252002012200044820021140008444004104a00040c)]),
(3653417784358, [(8,0x10030404005200041408080488080114010044280010a004040c)]),
(63643819737642, [(3,0x85020009210040450)]),
(6469195641134, [(3,0x2000c201001408200414)]),
(39400486776242, [(4,0x815004005020011210010428)]),
(56980737983283, [(4,0x2014801004840101108008414)]),
(40238224001995, [(4,0x80034004004840009108020428)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5160],[.inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5256, 5280, 5378, 5380, 5384, 5392],[.inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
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
  ([6304, 6408, 6416, 6432, 6464, 6664],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part5 : List Nat × StartCommands :=
  ([6688, 6720, 7176, 7184, 7200, 7232],[.inl 383,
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
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4752] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4752] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4752] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4752] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4752] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4752] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4752] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4752] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4752] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart390

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart397

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(21999276701696, [(5,0x80050400112400204820041140100442)]),
(57851635303811, [(5,0x8d0000114404004848001140002442)]),
(46961337075205, [(5,0x4d00000b2004005100081241000444)]),
(79476697873560, [(6,0x40320200051000114088004900021208010444)]),
(106215621562783, [(3,0x405020011210200450)]),
(103581762696364, [(3,0x10d000401208008444)])]

private def part0 : List Nat × StartCommands :=
  ([5186, 5188, 5200, 5250, 5252, 5264],[.inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([5378, 5380, 5392, 5440, 6216, 6224],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6280, 6288, 6304, 6408, 6416, 6432],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6720, 6784],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([7184, 7232, 7296, 7424],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5160] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5160] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5160] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5160] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 5160] tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5160] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5160] tables [part0, part1, part2, part3, part4] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end E19InsideThirteenFourCheckedPart397

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart417

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(30462367342592, [(30,0x112400204822041140480448800111001044220010a0008424020108808041400110480203200840c4002030410c0c084002480820910200228201088801021280005402001440010508240128210049005011220003401000c28000288200092), (12,0x1003200200c100042880100a100402820080940004248200091042024220408a040022408204a0)]),
(37198236785668, [(30,0x9208040450100112080044208010a002042200110508004120800d020003200020c410003080020c08080250090092100024201008a001222400408890002140080848100148018050820012880004900401224000450100112000828800c092), (15,0x8c801003100020c208023040002c084002882024a102082501000920200244080090800423001408a01001300200490)]),
(29198023427589, [(30,0x4024204008c044022400084c00a012800204900021121080444002110888042450010506004128000d004003200020c404003081000c10002302030094300024801008a000822402008500202120800540200142400848800411400204482000a2), (5,0x2c200013020100a200202500080920)]),
(29702444068238, [(30,0x1013002004a040212402004500101108002428008109000441400410488003104000c20044302008094200024802809100082422010850880212004054080014800085090001282008492800122800045040411200203404000c20800288080092), (13,0x804c800103100820c200023020040b000082900080a208002822000940000a4402009080202280004890)]),
(32686987163919, [(30,0x10122800208900021300010450010111004044208010a01004248001088080414008104a0103208080c20c0030400209418002441000908800224004088802021200405400021480008508008128020049040011420004484000c20200288002092), (11,0x20c802003100800c200803040800c088202c00004a400042881000a0800124420008c0)]),
(38055788559888, [(30,0x1023000044c080092808804908001140080448004110800242800110900204120600c800203108000c20040248040091050024202208900c0222011085080021220005400801480008510100124040048900211280003401000c20020288002092), (10,0x403200100c400023020022b001002900020a10000a82000492000a2440400908)]),
(90210471412627, [(30,0x2024200808c080212800404901101208010448080111200044200410a240042400210881003401000c400403080800c110002500040911000228004089002022280008504001500400520004128220048804011401004480800d01000308008092), (8,0x2003040400c082002900020a200022840400a088002480080910)]),
(62279904395796, [(30,0xa28000489002013000024a04001242010482008114008044800810a000242408010500403400040c802003100800c200403040808c08800250004092200024400108a0002222080084802015000804a0012124004048820011280003090000a2), (11,0x2c800103100002c200103040800c082002900010a10001282000292002024210008c0)]),
(2246942267545, [(30,0x10024200108a000822400404a004012420004820101140090444100108a0003400040c810003100040c100103020100940100248100091200024200208900102220080848008148040050a000128004049000212204004480400d040003080080a2), (10,0x503200010c400103082000c101042c00080a400042880080a084042482000910)]),
(28900102181534, [(30,0x20a24004249080012084004480009110008442002109000242220010500103400020c801003100008c200083040200c0a010250040092001024204008900022220080851000212040054100014408084a200012400404480200d00080308002092), (10,0x23200100c40000b080080c100403020002a204002500080910100a4210088a0)]),
(88279865921951, [(24,0x4003201000c400103080400c082002840006a0800825000409200041280100482080114004044804010482003400100c1008024400089080022142000509000128002048840011440003420000c2)]),
(63261429225761, [(30,0x802c00010a10040248040091000823000404c020012081004500009120002444008110800442410010500404120400d020003088000c10400250002092010024220008a00102120080540008148040050804012840004900801141000288200092), (2,0x2003200040c20)]),
(5675263597731, [(26,0x803080040c100012c00004a1020023000808a008022404004a00011240004482100114000844800211100404280041088200302080092008024220108a1000214040052000414401004a000212200804510000a2)]),
(28315157119145, [(29,0x8c400803080800b008002902000a20002282008094002024204008c000222800884c0100120800444880010a10004240201088100414100104810030202009400082280008890002222000851000214210004a020012200204480080a2)]),
(37403739447481, [(18,0x403100002c202003040100b00010290000292024022401004c008012808004240400c808002502000908080228020051000211408003410000c2)]),
(31149462773063, [(7,0x10c104002c00004a4020010a000224401008a2000214)]),
(19451985410899, [(3,0x20014420004881000c2)]),
(21858339148900, [(3,0x100a200800c20040144)])]

private def part0 : List Nat × StartCommands :=
  ([4242, 4258, 4290, 4304, 4370, 4372],[.inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(19,0x18c18c18c000)], .inr [(19,0x18c18c18c000)], .inr [(17,0x18c18c000)], .inr [(17,0x18c18c000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c18c18c000)], .inr [(19,0x18c18c18c000)], .inr [(17,0x18c18c000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(20,0x18c18c18c000000)], .inr [(18,0x18c18c000000)], .inr [(17,0x18c18c000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c000000000)], .inr [(17,0x18c18c000)], .inr [(18,0x18c18c000000)], .inr [(16,0x18c000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 395, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4386, 4388, 4392, 4418, 4420, 4424],[.inr [.inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inl 395, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c000000000)], .inr [(16,0x18c000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inl 395, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x1a800000000000000000000000000018c18c000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(16,0x18c000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4432, 4626, 4628, 4642, 4644, 4648],[.inr [.inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c000000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inl 395, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 399, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inl 399, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x18c18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(29,0x18c18c000000000000000000000000000000000000000)], .inr [(27,0x18c000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c000000000)], .inr [(16,0x18c000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4688, 4866, 4868],[.inr [.inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 399, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(16,0x18c000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c000000000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x19c)], .inl 399, .inr [(4,0x0)], .inr [(5,0x0)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c18c18c000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4872, 4880, 4896, 4928, 5138, 5140],[.inr [.inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c003000000000000000000)], .inr [(18,0x18c18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c003000000000)], .inr [(16,0x18c18c000000)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(18,0x18c18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c000000)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(18,0x18c18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c000000)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(18,0x18c18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c000000)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c18c000)], .inr [(17,0x18c18c000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 395, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 399, .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c000000)], .inr [(19,0x18c18c000000000)], .inr [(19,0x18c18c18c000)], .inr [(18,0x18c18c000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5186, 5188, 5192],[.inr [.inr [(19,0x18c18c18c000)], .inr [(17,0x18c18c000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inl 395, .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inl 399, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c000)], .inr [(18,0x18c18c000000)], .inr [(17,0x18c18c000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c000)], .inr [(18,0x18c18c000000)], .inr [(15,0x18c000)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inl 395, .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inl 399, .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inl 395, .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 399, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inl 395, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 399, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5200, 5250, 5264, 5280, 5312, 6184],[.inr [.inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inl 395, .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 399, .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inl 395, .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 399, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x1a8)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inl 395, .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 399, .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inl 395, .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inl 399, .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inl 395, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 399, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6288, 6304, 6336, 6408],[.inl 383,
  .inl 383,
  .inr [.inl 395, .inr [(4,0x0)], .inr [(4,0x0)], .inl 399, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr []],
  .inr [.inl 395, .inr [(4,0x0)], .inr [(4,0x0)], .inl 399, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr []],
  .inr [.inl 395, .inr [(4,0x0)], .inr [(4,0x0)], .inl 399, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr []],
  .inr [.inl 395, .inl 395, .inl 395, .inl 395, .inl 395, .inl 395, .inl 395]])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inl 399, .inr [(3,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 399, .inr [(3,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 399, .inr [(3,0x0)], .inr [(3,0x0)], .inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 399, .inl 399, .inl 399, .inl 399],
  .inr [.inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 411, .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inr [.inl 411, .inr [], .inr [], .inr []],
  .inr [.inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 640, 1280, 4236] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4236] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4236] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart417

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 320, 4642], [10, 20, 160, 576, 5378], [10, 20, 160, 576, 6280], [10, 20, 160, 2560, 4674], [10, 20, 160, 2560, 5440], [10, 36, 80, 640, 4146], [10, 36, 80, 2176, 6664], [10, 36, 144, 320, 4290], [10, 36, 144, 768, 4370], [10, 36, 144, 2560, 4656], [10, 36, 640, 1280, 6912], [10, 48, 192, 768, 4674], [10, 48, 192, 768, 4752], [10, 48, 192, 768, 5160], [10, 48, 640, 1280, 4236]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart4.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart25.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart29.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart76.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart86.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart94.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart145.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart153.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart228.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart319.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart356.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart383.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart390.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart397.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart417.tail
