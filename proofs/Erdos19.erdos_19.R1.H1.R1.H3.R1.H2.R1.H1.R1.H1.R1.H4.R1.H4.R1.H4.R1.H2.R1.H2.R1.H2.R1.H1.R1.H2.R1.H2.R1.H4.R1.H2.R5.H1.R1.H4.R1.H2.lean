import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H4_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart53

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(28937662144512, [(18,0x803400200c102003022000a2004028400109200202440080908400224040083080020a001054020014100044900080c820003100080c10020302)]),
(93723858363009, [(18,0x1b200004c100013020410a20040284200092000424400a089000220c0020828080148000250801012400803400800c800123100400c10080302)]),
(19381881800067, [(17,0x8d00000b200200c200803040800a20001a48040090820022400408300401500002520001142040050440012400043404000c80080310)]),
(79977710691210, [(17,0x200c801003042008c080102c00020a20000a840090910000a2400108280401500200510040142000850400813000403200020c10042302)]),
(29390747063691, [(14,0x83400200c200803020080b00008244200089080020a0002540100142000250200812410003400400c40200304)]),
(1911890195469, [(16,0x83200002c100023020004a20a002480008910002224000283020020a0020540040144010050420094088003400800c80010302)]),
(57009983513102, [(19,0x200d008003200800c204003040008c080102c00010a2008024800029100802420004890000a0c002852000094200404c000212400203400100c40004302)]),
(48052095824025, [(12,0x83200008c101202c00002920100242002089000420c008050480014082003400800c81000310)]),
(28347858570783, [(17,0x20d000103081000c080402880820a10000a4800029080402240800830000a0a0020510800142040050400213002003408000c40400304)]),
(105867742676517, [(19,0x1000c800103080400c100013020900b000402880004a100082440020908200224004083000220a2000540000948010050208013000103400008c10002302)]),
(14583597872300, [(10,0x43400010c080802840080920400242000251000214084004c00200c80800304)]),
(29161763785133, [(8,0x803080020b00020284000492000095000025040080c10020302)]),
(2567486287918, [(8,0x403200008c200012c00004a1001024400085100401241000320)]),
(4433423733555, [(5,0x10a1000124200025200101300040304)]),
(54297204295221, [(6,0x13200020c200042c000109088001440020302)]),
(42032030693561, [(5,0x800c800402c000028304001440080304)]),
(36395707154493, [(7,0x2000c20400288080091010014100205020008c80040310)]),
(37433915507400, [(3,0x100c202001440200320)]),
(5106956351570, [(4,0x8030800808304001300040320)]),
(59732585047386, [(3,0x20005020801300040310)])]

private def part0 : List Nat × StartCommands :=
  ([4866, 4868, 4880, 4896, 4928, 5132],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(13,0x0)], .inr [(14,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(12,0x315)], .inr [(14,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(14,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([5138, 5154, 5156, 5160, 5168, 5186],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5264],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inl 776, .inl 776, .inl 776, .inl 776, .inl 776, .inr [(4,0x0)], .inl 776, .inr [(3,0x0)], .inl 776, .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inl 776, .inl 776, .inl 776]])
private def part3 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(2,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5440, 6184, 6192, 6288, 6408, 6416],[.inr [.inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6432, 6672, 6688, 6912, 7176, 7184],[.inr [.inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part6 : List Nat × StartCommands :=
  ([7200, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2112, 4744] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 4744] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 4744] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart53

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart62

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6664, 6672, 6784, 7176, 7184, 7296],[.inr [.inr [], .inr []],
  .inl 768,
  .inr [.inl 7, .inl 7],
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 6432] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 6432] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 6432] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart62

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart100

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(70762195888392, [(30,0x2003100020c208002900480a1000128200809400102480102910610228001089042022200048484001481000502004128060049010212200404842001120040444280110800843000110500024120040d020003200100c080801420080488c00112), (1,0x20d00)]),
(79905000786441, [(30,0xb020200b004002900008a20002282100494020024808009100042300610890400212040083002020a0004520010140820049040012211004841001208080448004111020044204010a04044220041051000302041050b0081300040488008112), (3,0x2000c800013082000c10)]),
(53177114776458, [(30,0x803202000c408003042008c080142c00020a200042840008a0800424400808c00802280050890002222000484801c20a010054004014802005100081300020488006121002048210410500084120100c800103100100c0841014288004c0008112)]),
(9631752627595, [(28,0x883400004c402803080200c088002900010a10000a8200409400042240010888010a12080083080020a000254000094080404900101220020484048110808042220010490003400800c804003100140c088001421000488010112)]),
(36992733756944, [(30,0x1248001891001023000208a0010222100084810020c0010540000948008050280113020004a0200124200048810012100204828001120010444004110a00043080010a002042208010524003400400c820003104000c084001300400489002112), (6,0x13400100c400023020002b005002900020a20)]),
(22884397038744, [(29,0x104c800103100200c200013020080b000012900010a20210282000291001022800248880802120004830100150240051000114080044882011210040448010111004044210110c0410428020105004031000085084001302000488040112)]),
(27159229014169, [(30,0x3003400120c800043100800c080102c00080a200102840080a08400248004091000823000208a0800224004088800420c200050200413001004904001220420444004110800843010010882003402000c800403100100c0810014200084c0140112)]),
(83610136816669, [(30,0x43102000c200023040008c084082c00040a408002841000940001228010084800120a2000540080148020051001014080104c002012080024441001108c0043080010a100042220010508004120100d008003202000c081001300080488088112), (2,0x23400008c80)]),
(65456161577249, [(28,0x43400800c802003020200a402802880210a1000128200809401102480002910010230080088801420a000254000414088004884001210800482082112000843008010a0400414040104a0003404000c800023022000508040112)]),
(61715612730917, [(26,0x83400400c800103080004c080082c00100a40001284000294000824800088c0200224001088801020c008082880015000025204001220020484010112080044400110a000242204010480103402000c08200122)]),
(50754748815529, [(25,0x210c200803040010a400042880008a08024250001092000224400208a0008222001054000414080084c00041210004448040111000844240010a001042200810480103400040c8000214210004c0010122)]),
(47098645689516, [(26,0x43400800c800103040008c080402c00004a200402840100a084002500080920820230000483000120a000251000214090004a00021242000488040120800844440010a01004120200c8001014200084c0080122)]),
(110544977363246, [(30,0x403020004b00000a900040910000a300060890040222002084810020c0400828100150020851010014090084a004012401004880101210100482002112001044402010c0080428200108820041404010480403400008c800083100080508002122), (2,0x1003400100c10)]),
(32283835054642, [(26,0x13200200c408003041000a201002840400a08080250000892004022800508904002220004848400148200051010013002104a002012200044840401208020448040110a0004140400d0000431001004c0400112)]),
(62002864101431, [(20,0x803040080a10001282040094001024800408c002020a000254010014400104a00081120800444020110800842880010884004120010c400401300080489000112)]),
(99247303368889, [(14,0x403100800c2000428400028a004022208008300081500800510010120801044840010481003100400c08040130)]),
(101406756123843, [(11,0x1000c400013040004940004224001083000120a10004c000812804004280011048080302)]),
(30257023388360, [(11,0x100c200082902000a2008024800808c040020c090051000210882003201000c41000302)]),
(105980679598681, [(6,0x40250002051002012800044300020c40040302)]),
(100416667661658, [(3,0x2083000214402004c0)]),
(46043127386717, [(4,0x4003080004a10000a240100510)]),
(5777423783393, [(3,0x400a4001022400024c0)]),
(80452801641314, [(5,0x20c2000428408008901001300010310)])]

private def part0 : List Nat × StartCommands :=
  ([4370, 4386, 4400, 4418, 4626, 4628],[.inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inl 863, .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inl 863, .inl 863, .inl 863, .inr [(21,0x0)], .inl 863, .inr [(19,0x0)], .inr [(18,0x0)], .inl 863, .inl 863, .inr [(17,0x0)], .inl 863, .inr [(11,0x0)], .inr [(11,0x0)], .inl 863, .inr [(10,0x0)], .inr [(9,0x0)], .inl 863, .inl 863, .inr [(7,0x0)], .inl 863, .inr [(5,0x0)], .inr [(5,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr [], .inr []],
  .inr [.inr [(35,0x1c01c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15,
  .inl 15])
private def part1 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4674, 4676, 4680],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4866, 4880, 4896, 4928, 5138, 5140],[.inr [.inr [(28,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5188, 5192],[.inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(17,0x0)], .inl 879, .inr [(11,0x0)], .inr [(11,0x0)], .inl 879, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inr [(4,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5264, 5280, 5312],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5378, 5392, 5408, 5440, 6184, 6192],[.inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6216, 6280, 6288, 6304, 6336, 6416],[.inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6912, 7176, 7184, 7200, 7232, 7296],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part9 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4364] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4364] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4364] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4364] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4364] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4364] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4364] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4364] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4364] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 640, 4364] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4364] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4364] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart100

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart138

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(38285658462208, [(14,0x803400800c200803040100a200402840100a080202500010920800244008090800821204008300041500800504)]),
(20569062921220, [(16,0x1003100020c200023040082c080012900400a201082840820940400248010084810020c100082808014800025100801420010504)]),
(100449992846470, [(15,0x8c104043020020a200082840100a082002480100910800242001084880020c000282810015000085202001440010504)]),
(101966999003920, [(10,0x8003102000c100403022000a40200282002094000124800089100009482000510)]),
(74552311568799, [(14,0x4003100040c200803042000c080082900400a20800284000290820020c000854000814800205108001420400504)]),
(84815170044963, [(7,0x2c40800288001091010021200048280201420800504)]),
(62367635449897, [(13,0x2010d000903080010c100082900010a100022820080940006244202082880015000105108001420040504)]),
(23838514710571, [(7,0x800c40080282002092000820c10005100481420004504)]),
(67073999016496, [(3,0x400a400202480020540)]),
(67355157930169, [(3,0x20d000102900100830)])]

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
  ([5264, 5280, 5312, 5380, 5384, 5392],[.inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(6,0x0)], .inr [(7,0x0)], .inl 871, .inr [(6,0x0)], .inr [(6,0x0)], .inl 871, .inl 871, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 871, .inl 871, .inl 871, .inl 871],
  .inr [.inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6408],[.inr [.inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6720, 7176, 7184, 7200, 7232, 7424],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4866] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4866] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4866] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4866] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4866] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4866] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4866] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4866] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart138

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart167

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27187462971392, [(3,0x200d000102a01000850)]),
(35892405447057, [(3,0x200d0080028400408c0)])]

private def part0 : List Nat × StartCommands :=
  ([6224, 6336, 6416, 6672, 6720, 6784],[.inr [.inr [(1,0x0)], .inl 867, .inl 7, .inl 7],
  .inr [.inr [], .inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inl 867,
  .inr [.inr [], .inr [], .inr []],
  .inl 867,
  .inr [.inl 7, .inl 7, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6912, 7184, 7232, 7296, 7424],[.inl 867,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 6184] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 6184] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 6184] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 6184] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart167

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart192

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(98243535609856, [(22,0x803400200c100102a00100a200402840500a080042482008910800228001083000214808005040021280900488040121002048200111401004300800c404203020040a10200282)]),
(36082861835651, [(27,0x8d002003100200c200803020080a80a002880010a10100282000492000822804108880402140004830000948040050440013010004a04001220400484004120a00045080010c12003204200c402003020020a20002284)]),
(39662068964356, [(27,0x400c400083080002c084002882020a10200248080091001423001008a0100222040083040020a0200520080944001050400414082004a00a0122000248211011402004308000c800803040020c080102a02000a20080284)]),
(50047530294024, [(27,0x20d002003100020c200403040100c08000ac00100a10140282090091000223018408a00042140048830400148010051044014110005020041280400488010121010048200111420003200200c400103048000a10140282)]),
(52916430417291, [(27,0x20d000013100200c200803020010a808002882000a1000128208009208002302000888800214280083080020a080051000094080404a0200122004048420011404003102800c100403028000a800102880040a12200282)]),
(99046975904270, [(29,0x200d008003200840c404003040008c080102c00004a800202880002a108002820002910030228004283002020a000852000414080404c0080128001048209011400204300048c800403100100c100043024040a800802884008a11000282)]),
(1806873700753, [(25,0x80d000203040400c080402c00100a208002840008a08400248000491001023020008a000820a001051008014104004c0001122080048240010c00803201000c400043024000a802002880100a10004282)]),
(41017757154456, [(27,0x100c800803080002c100802c00010a800042880002a100102820088920010a44200085000120c00088281001482000510000941000a502000922008045002010c04003200020c400023040008c080c02a00008a20080284)]),
(99252400528547, [(22,0x2003400004c802003100200c200083020080a200012840008a080042482000888000a14004083000120a00405200401440020504200130000448200810c00803020100a80080282)]),
(80990215284261, [(19,0x40c200482c00004a1000824800088c0004222000285001020a0010510010141010050200812100024302000c400803041000a820002880080a10400282)]),
(93265760463910, [(8,0x100304100091000420a040052001012100403200080a80010288)]),
(6062811154475, [(20,0x23082000c100082480040910040222200085000820c0080828400144000450480014080104c080012800104840020c802003040020c082002a08000a10020282)]),
(64405184853164, [(4,0x402a000205102001300800482)]),
(109713934717616, [(4,0x4003080080b0000421400404c0)]),
(100236964266803, [(6,0x40028804008c008022200108500401210004282)]),
(37056479796024, [(12,0x403100100c100102c01000a20800244020088840020c000250201013004004a00101208400450)]),
(4649450357566, [(3,0x10b000022220008520)]),
(50584970922696, [(3,0x200c100022220400310)]),
(27720663976269, [(3,0x10c10000a220080520)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879])
private def part1 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4866, 4868],[.inr [.inr [(33,0x37c37c00037c37c37c37c37c)], .inr [(31,0x37c37c00037c37c37c37c37c)], .inr [(31,0x37c37c00037c37c37c37c37c)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(22,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x37c37c00037c37c37c37c37c)], .inr [(31,0x37c37c00037c37c37c37c37c)], .inr [(31,0x37c37c00037c37c37c37c37c)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x37c37c00037c37c37c37c37c)], .inr [(31,0x37c37c00037c37c37c37c37c)], .inr [(29,0x37c37c00037c37c37c37c37c)], .inr [(29,0x37c37c00037c37c37c37c37c)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(20,0x37c37c)], .inl 879, .inl 879, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x37c37c00037c37c37c37c37c)], .inr [(31,0x37c37c00037c37c37c37c37c)], .inr [(29,0x37c37c00037c37c37c37c37c)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(22,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(22,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4880, 4896, 5132, 5138, 5140, 5154],[.inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(21,0x37c37c)], .inl 879, .inl 879, .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(21,0x37c37c)], .inl 879, .inl 879, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5200, 5250],[.inl 879,
  .inr [.inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(15,0x0)], .inl 879, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 879, .inl 879, .inl 879, .inr [(3,0x0)], .inr [(3,0x0)], .inl 879, .inl 879, .inl 879, .inr []],
  .inl 879,
  .inl 879,
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5380],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6192, 6224, 6280],[.inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6304, 6336, 6416, 6432, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 4424] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 4424] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 4424] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 4424] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 576, 4424] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 576, 4424] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 576, 4424] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 576, 4424] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 576, 4424] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 4424] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 4424] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart192

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart222

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(57424032929792, [(30,0x415000405200401420900504208122200048420011420104440041108100428001105100441204010320002881040a12400248002091040023080008a1000214018084804020c8000540004144041050a00013004004a202011204004302000c4), (15,0x200c800803040040a800082900100a2084028200a0940004248200091002024220008c000122200208501082120400830)]),
(84482577761667, [(30,0x402140024830040150000252080014420004500009108088428802104800c40c0800b000482880008a1000425040009200842440010909000230080085004020c0080541000148008051200014201004c0200128020044801010c80003201000c4), (12,0x23400800c400803080080a808002900800a20004284006094000224800089080102300090888)]),
(6337686852612, [(30,0x10020c100082808014800125100a014200105044201220004484100114000444420011080a0428010105008040ca000b008802840200940200248002091001023000208a00282128100830080150009052002014208004a040011404004481000c8), (13,0x400c400083080008c10000b020004a800012902020a10208250080092000423004008880042140100848)]),
(63242648267528, [(30,0x220c00048284001441200508410141100050220013004004880101210040444080110800c43000410a0200414001104800840ca000a10002244002090808023000888a1000214c00084900020c0400520800130048045020010c00403200100c4), (11,0x20d002003100020c204002a02008a40100282004092024024410008880042140100848)]),
(17879213804041, [(30,0x10222004084810020c0280828010150004051000414101405022001300002488040121008044820010c010042820010504402c0050094004024260008c0010228200085204021202008300101500c0050a00013008004a060010c80003209000c4), (11,0x800d008003200004c208003040002c080012a01000a400022820a009201002440200908)]),
(45991097609098, [(30,0x801440008504008130100048800412108004442001108400430004105040841240010304002880008a10202248010091020024204008c040022800808520002120010830040144100050808013020004a00201140a0044808010c00083220000c4), (14,0x803202000c408003042008c082082880002a1002824800809100202300200888001212008083000420a0100520)]),
(76555930541451, [(30,0x200122004048440011400044480081108400428800105080041200810300102c00400a2001228408009420002488000908002230200085000421204008308001500200520400144004050a00013001004a0180114800044804010c02003200080c4), (19,0x20d000013100800c200803020010a808002900006a0880024820009108002422000888010214280083080020a080054002014804005088001410002502)]),
(70459670960654, [(30,0x2020a000852002014220004c0090114004844440810c000242840010510004120200a210002840080942000248020091000824201008c200022801008500802120010830800148004051200014240004a2000114001044810010c20003200800c4), (15,0x200d00a003200040c404003040008c080012a000c0a200102842000a08800250200092008024201008c00422120002830)]),
(66663698442641, [(30,0x801500010510001142020050400094084004c00011222000484002114000844210010c0010428100105040041200110300102c00800a20040284200094020024402008c02002122000830102148008051200014200084c200012808003204000c4), (16,0x23100400c200203040400c080102900200a208002840008a08400248000491080024204408c0800222002084810020c0020828)]),
(48791635573912, [(30,0x1001440400508c0014120045022001301000484010112004044410110c008041400110300042c01000a20080284200094080024200808a0008214200084a00020c4000540020148200051002214210004c0400128010045000810c00083200080c4), (13,0x104c800103100200c200012900010a200042840040a08000a440020888000a14020084820020a0400520)]),
(84802251089306, [(30,0x80222008085002020c0008540008142002050201013008004882401210008450020110804043004010a004040c0800b000802880800941000248080091020424200808a00082140400848002148020051004813000084a000210c42003200020c4), (9,0x20d002003202000c200013040020a200202840004a0804025001008c0)]),
(62816241340699, [(30,0x12880200a100802820100940000a4204008c0020214010084808020a0004540400148000451000114104005020041302000488400121000843000090500024120010b000402880008a10080248080091020023002008a040021480004c0100114), (2,0xb040002a80)]),
(6187615206816, [(15,0x2a0801025000809100402300800520002142010050400091102004120010b0080028808009203002420040850002114)]),
(80471501463841, [(30,0x40248000291011024200408c0020212001082800095001005100041408800488040114020844800210c010041408010301002c00010a10004250100092100024220008a00102120080830100144200050900013001004a002011402004300100c4), (8,0x8043402800c808003080200a400802880010a100012820800940)]),
(97465694035107, [(30,0x2282080094000424808008c0800222000285001020c0004828200150004052000814108004c00021120008444002110810043004010508004120200b00400288080092008024210008a0200214100054010014400084c04001280200450a00112), (6,0x2003400004c800803080020c080802a00200a10)]),
(79904956029220, [(30,0x202a00100a400082880400a10010248040091008024221008c0008222040085004020c04005400081440080504008140808048414011204004440400b000082880400a1050024400808c0002212100083000815010005100801282000452000112), (5,0x20d000013200002c201003040004c08)]),
(8972609390117, [(14,0x83400004c0804028800808288001500800484010112001043000410500204120200910800228040054010010c)]),
(73143722072999, [(17,0x2d000202900200a08080250004085000094800044c0020121000844800210c020040c020091000220c00405404001300080450080112)]),
(54710007372073, [(10,0x803400200c0802025000084c0001112002041208009100022300008540002142)]),
(38016943043756, [(9,0x800c800103040008c08400250000251008014080084440401108200248)]),
(72743397921456, [(3,0x10c100101120100130)]),
(74374514592306, [(3,0x2000c100041480020448)]),
(72832135660085, [(3,0x800c108002500010448)])]

private def part0 : List Nat × StartCommands :=
  ([4292, 4296, 4364, 4370, 4372, 4392],[.inr [.inr [(40,0x0), (3,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(40,0x0), (2,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(38,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4420, 4424, 4432, 4620],[.inr [.inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(38,0x0)], .inr [(38,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4626, 4628, 4648, 4656, 4674, 4676],[.inr [.inr [(36,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4688, 4740, 4744, 4800, 5132],[.inr [.inr [(33,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5138, 5140, 5160, 5168, 5186, 5188],[.inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5252, 5256, 5312, 5378],[.inr [.inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6336, 6408],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4258] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4258] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4258] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4258] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4258] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4258] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4258] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4258] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4258] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4258] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 768, 4258] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4258] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4258] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart222

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart235

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(39952627369347, [(30,0x42840400a0800124800208a0104222010085000120c0002520800144040050440013010004a04001220400484004120a0004500009108008428802104800c40c0020a800082880008a11404250021091010024240008c1000228100088804020c), (7,0x8d002003100200c200803020080a808002900800a20)]),
(41322073988100, [(30,0x40228040088810020c00028280801480202510004141001050208012812804880009208400450001111080044208010c02004280081088040414200104808040ca800b000102a02000a200802840a0094000824400208a0490222108084a04020c), (8,0x23400400c400083080002c080012902020a1020024400108c0)]),
(63238353300232, [(30,0x10248080091021022810008880042140008830480144024050440014080104a01801220640484010111020044200210c0010428004108820041408210302002a08000a100402820200940002244002090808023000888a1000214c00084900020c), (7,0x20d002003100020c204002a02008a401002880400a08)]),
(58963744370059, [(30,0x80024420008a0800222280083080020a08005108001410002502030128080048801012118004500081108080422800105080041200810320002c00040a200122840800a0a200250200091200024200088c02002280100888800214001084810020c), (8,0x83400004c400803080200c080042a02000a40001a822800920)]),
(88051857005070, [(30,0x102842000a0840024800808a0010a0c108082800a1481000510004140a0004c008012800104820901140048444004110902043000090a100041440010490102a04200a210002844000a08020250020091000824201008c0040214220084820420c), (7,0x200d002003200040c404003040008c084012a000c0a20)]),
(5020179999121, [(30,0x11023020008a0008222000485010020c0020828004144220050410013000404a0200120800844450010c00104281001088400414100104a40040c0040b010002a00800a200402842000940200244001090808023002008a0080222080084800820c), (10,0x203400008c401003080480c100203020040a400802882000a100022821000920)]),
(39686309100696, [(30,0x42880040a080022480002910010228000285000120c00088289001480400510800141000c5022001300400488010111004044210110c0010428020105000440c0010b000402a01000a20180284200094040023010008a0020222002085004020c), (4,0x413200040c400803080004a40)]),
(71176872057247, [(30,0x402880400a100022820800910000a28040488800821400205201001410100502002130040048802112100404500021112000428080104a00040c2000b008002a00040a208002842080a08040244400090802023004008a0040214900084802020c), (5,0x1000c400103080400c100822a00020a40)]),
(44668777368992, [(20,0x13080400a801002840002a080202440008888800214001082820014801005040401212000482004110880041204010300802c08000a8000228240008a0010214)]),
(62947901727009, [(28,0x43402000c802003020200a400802880010a100012820400920000a4400408c0020214001082800414080084c0002122080044200210c020042804010501004120801030100282001094100024220008a0800222004084802020c)]),
(26564929652261, [(25,0x400d000103080004c080012840004920008244000a8c001020a004050404014080024a04001220020484080110800442800090884002a01000a20400282020091004024200108c08002280040888800212)]),
(91066737208358, [(30,0x203020008a80000a841000a0840024400c08c000420a0400520080144001050400414080084a00101210400482800114010044208010c2000428040104840040c0200b000202a00040a20010282100091200024204008c0020214820084900020c), (3,0x3000c802003080400c10)]),
(10725112551593, [(25,0x200d000803022000a800022820008910008228040085001020a002051080014100084c00041210004430004108802041400090301002a08000a22000284020094002024400088c02002280008888400214)]),
(3874567260203, [(26,0x4403200008c084042900010a1008028200209200102440100888800214002083002020a000450400413000104840401140100422010105010040c0020b002002a00080a0808024408009080082280020888008214)]),
(41851271492780, [(25,0x10d000103040100a800102900100a0802024820808c0080214000482808014100085028001220100482010114000844404010480802c00800a80004282080091000224210008c0040222200085004020c)]),
(76573799317806, [(17,0x100c800403042000c081002a004008880021440040484004111080044220010884002880008a100022821000940200222240085001020c)]),
(46354581787312, [(9,0x2010c1010029000809201001220002484008110801040c0020a10800212)]),
(30394049481266, [(7,0x2000c10800288000491004022800044880401208008228)]),
(17787787435188, [(10,0x8030401008c000420c0400520008122001028202009401002288000888008214)]),
(39735117677109, [(11,0x800c1000128800408c000220c020048400111400404420200a204002500008910010228)]),
(37056479796024, [(11,0x100c101003021000a2000223002005204001220400450000908800823000088a0200214)]),
(3939026227385, [(7,0x800c800011300100450010108a00040c10008c000820c)]),
(47836323678920, [(7,0x10c800803042000a2004013000084220080a20400212)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4744],[.inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4768, 4800, 5132, 5138, 5140, 5154],[.inr [.inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5200, 5250],[.inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5312, 5378, 5380],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6192, 6224, 6280],[.inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6304, 6336, 6416, 6432, 6664, 6672],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4424] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4424] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4424] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4424] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4424] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4424] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4424] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4424] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4424] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4424] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4424] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart235

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart274

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(81611141257216, [(7,0x200d000043100050a8000229000809080012220020848)]),
(19257888188808, [(3,0x20d0010028200408c0)]),
(90926782990, [(5,0x800c800023020004a800202822000940)]),
(79204374493208, [(3,0x100c800012900008908)])]

private def part0 : List Nat × StartCommands :=
  ([6216, 6280, 6336, 6408, 6464, 6664],[.inr [.inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7232, 7296, 7424],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 6192] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 6192] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 6192] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 6192] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart274

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart304

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(3166629307909, [(30,0x202480008910040242200052080014210405040201280040450400111008844210010c0840428020108900041402010304003200020c410003080008c081002a0020094080024406088c0200214200083024015008005080101284000488008112), (4,0x203400008c402003080080940)]),
(17986083892358, [(30,0x820c08208280009500008520200144001050400094080804841041141000428004108900040c1000c406003086000c080042a00800a10020250018091002024202108c002022800808880202140080832000144400050a000130002048820010c), (5,0x8094020024801009100202280024850)]),
(31352517143304, [(30,0xc024208408a00402140008830400144120050841014110005021001280040484010111020044200210c0010422080105000840c8000c800103040040c082002a08000a10002244002090808023000888a10002144000830100150100048820010c), (5,0x20c4000830801009400102480100910)]),
(1878025382794, [(30,0xa00310048094020024202408a000820a010052008014401005080021410010484200114001041440010300403202000c200023024000a80200244808090810023040008880202140010830400144104050820013000404a0080122080045008010c)]),
(56214965310859, [(30,0x80020a0800540020148040050800094080404a081012110004500481108080422800105202040c4000d004003100800c10012284880094200024200088c0200228010088810020c040054040014420005080401281000488180114004044804010c), (7,0x20d000013100a00c2004024409008a00022142000830)]),
(92999524588174, [(30,0xa440200908020228000283002020a000852002094202004a01001210040450102111102043000090a10004140108c800403100100c200043020040a810022840080940020244000890800420c10005400101440008509000128001044810010c), (3,0xa00d000083080010940)]),
(37611209014032, [(30,0xc002140400830020150000252002014200205020009280404484800114001044200290a0020422080105200040c8400c800023084000c090002a00400a100022441400908080228001085020020c200054000214400204c01001220080451002112), (6,0x13400100c40800b080008910100a4220008a0)]),
(76024579664273, [(30,0x800228040085000820a0010510001142020050400094080404a00021140008444100910900043000410a000440c1400d004003101000c200023040010c090002a00100a1000224402008c01002280200888100214000883002014400084c0800122), (4,0x231001009404002480004910)]),
(45347339258271, [(30,0x40a4200028a00082140840830008148002051080014204005040041280080484002111040044210010882004148000c406003041000a808002848010940080244100090802023010108880402140080830400144200850900013040004a0002114), (3,0x400c400103082000940)]),
(23915233698081, [(30,0x4420a08005400401440200508004140810045000210c0200428140105060040c0800d002003208800c102043022000a800042840010940040244080090800823020008a0a0022200808301001440c0050900013001004a0200122028045010010c), (7,0x10d00080250070092010024404409080102280080850)]),
(73262961925154, [(27,0x10d0004031000089400202480008908001228000285080020a00105404001480020504004140800848480010c00203080088c101002a0200091000824200088a010022200108501001504000510002114041044802010c)]),
(74886551798051, [(25,0x2c402003080080920004242040085001020c00048280009480002484a0011102004300200d000023200020c204003041000c080402a00008a1000422840008500081300008488020114080044900010c)]),
(10252635679782, [(21,0x800d0000120c001082880014100105020021280040484040110820043080010a00403200800c208003040040a110002280100888020214400054100014210004a2000114)]),
(96901192811048, [(19,0x200d000803100200c2001021420008302001440400504020140800244400110a000430802008a1000222004050800813000804a0800114020044820010c)]),
(10450775709737, [(16,0x20250000483001020a001054080014110004a000611080104221000a1008025020008a040021410004c0400128002044804010c)]),
(99583148143788, [(7,0x10d00000944000844480010a0080320a000c10800112)]),
(49791087022768, [(11,0x80920020242020085000415000104a001010c00203100400c20004250104088820010c)]),
(52957964239667, [(18,0x23400200c20001242004054000094102004a0040121004044200110c020042800210300103404000c40008228004088820021400104a1000112)]),
(39400110228021, [(20,0x4a48000485000220c0100520040144010050800114104004a0080121000445008011100804140008d000203100010a80200222010054040014220004a1000112)]),
(11906088371638, [(9,0x80d00200308004045010011120003400400c2100025010008a0020114)]),
(37739007875127, [(13,0x20083002020a04005100101140800444010110800842880010880083401000c8004025000804c010010c)]),
(62344034048824, [(18,0x403401000c2000424800085100021410008502100128101044400091080024220040d000082a000409400022280800852000114800044800410c)]),
(83638200016957, [(3,0x89080081408040310)]),
(71522532203460, [(4,0x40024800029080011088040340)]),
(77105697010265, [(3,0x1092000815000084a0)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inr [.inr [(36,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000000000000000000001dc000000000000000000000)], .inr [(37,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000000000001dc000)], .inr [(35,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000000000001dc000)], .inr [(36,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000000000001dc)], .inr [(34,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000000000001dc)], .inl 463, .inr [(35,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc0000000000001dc000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(34,0x1dc0000001dc0030000000000000000000000000000000000001dc0000000000000000001dc0000000000001dc000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc0000000001dc000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc0000000000001dc)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc0000000000001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000001dc000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000000001dc000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000001dc000000000)], .inr [(16,0x1dc0001dc0000000000000000000000000001dc000000)], .inr [(16,0x1dc0001dc1dc000000000000000000000000000000000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(15,0x1dc0001dc0000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(35,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000000000000000000000001dc000000000000000000000000)], .inr [(36,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000000000000000000001dc000000000000000000000)], .inr [(35,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000000000000001dc000000000000)], .inr [(35,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc000000000000000000000000000000000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000000000000000001dc000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc000000000000000000000000000000000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000000000000001dc)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000001dc000000000000000000000000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc000000000000000000000000000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000000000000001dc000000000000000000000000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc000000000000000000000000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc000000000000000000000000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc000000000000000000000000)], .inr [(20,0x1dc0000001dc0000000000000000000000000000001dc000000000000)], .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000001dc000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc0001dc1dc0000000000000000000000000000001dc)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(36,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(35,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000000)], .inr [(36,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(37,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc000000000000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc000000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000000001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000001dc000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000000001dc000000)], .inr [(16,0x1dc0001dc1dc000000000000000000000000000000000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(36,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(35,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(34,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc000000000000000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inl 463, .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(20,0x1dc0000001dc0000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc0000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000001dc000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc0001dc1dc0000000000000000000000000000001dc)], .inr [(15,0x1dc0001dc0000000000000000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(34,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(32,0x1dc0000001dc1dc0000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(35,0x1dc0000001dc0030000000000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc000000000000000000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc000000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(25,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(20,0x1dc0000001dc0000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(16,0x1dc0000001dc0000000000000000000000001dc000000)], .inr [(16,0x1dc0001dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc0001dc0000000000000000000000001dc000000)], .inr [(14,0x1dc0001dc1dc000000000000000000000000000)], .inr [(14,0x1dc0001dc1dc0000000000000000000000001dc)], .inr [(13,0x1dc0001dc0000000000000000000000001dc)], .inl 463, .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc0000001dc1dc000000000000000)], .inr [(10,0x1dc0000001dc1dc000000000000000)], .inr [(8,0x1dc0000001dc000000000000)], .inr [(8,0x1dc0001dc1dc000000000000)], .inr [(5,0x1dc0001dc000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(34,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(34,0x1dc0000001dc1dc0000000000000000000000001dc0000000000000001dc0000000000000001dc0000000000000001dc000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc000000000000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc000000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000000001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(25,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(18,0x1dc0000001dc0000000000000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc0000000000000000000000000001dc000000000)], .inr [(16,0x1dc0001dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc0001dc0000000000000000000000001dc000000000)], .inr [(14,0x1dc0001dc1dc000000000000000000000000000)], .inr [(14,0x1dc0001dc1dc0000000000000000000000001dc)], .inr [(14,0x1dc0001dc0000000000000000000000000001dc)], .inl 463, .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc0000001dc1dc000000000000000)], .inr [(10,0x1dc0000001dc1dc000000000000000)], .inr [(8,0x1dc0000001dc000000000000)], .inr [(8,0x1dc0001dc1dc000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4418, 4420, 4432, 4620, 4626, 4628],[.inr [.inr [(35,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc000000000000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000000001dc)], .inl 463, .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(20,0x1dc0000001dc0000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc0000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc0001dc0000000000000000000000000001dc000000)], .inr [(15,0x1dc0001dc0000000000000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(37,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(35,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc000000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000001dc000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000001dc000000000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000001dc0000000000000000001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(16,0x1dc0001dc1dc000000000000000000000000000000000)], .inr [(16,0x1dc0001dc0000000000000000000000000001dc000000)], .inr [(15,0x1dc0001dc0000000000000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc000000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc000000000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(27,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(25,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000001dc1dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc1dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(18,0x1dc0000001dc0000000000000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc0000000000000000000000000001dc000000000)], .inr [(14,0x1dc0001dc1dc000000000000000000000000000)], .inr [(14,0x1dc0001dc0000000000000000000001dc000000)], .inr [(15,0x1dc0001dc0000000000000000000000001dc000000)], .inr [(15,0x1dc0001dc1dc000000000000000000000000000000)], .inr [(15,0x1dc0001dc1dc0000000000000000000000000001dc)], .inl 463, .inr [(13,0x1dc1dc000000000000000000000000)], .inr [(11,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc1dc000000000000000)], .inr [(10,0x1dc0000001dc1dc000000000000000)], .inr [(8,0x1dc0000001dc000000000000)], .inr [(8,0x1dc0001dc1dc000000000000)], .inr [(4,0x1dc0001dc)], .inr [(5,0x1dc0001dc000)], .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc0000001dc000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000000001dc000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0000000000000000000000000000000000000001dc000000000)], .inr [(20,0x1dc0001dc1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc0001dc0000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000000001dc000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc1dc0000000000000000000000000000000000000001dc)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc000000000000)], .inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc0000000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0001dc1dc000000000000000000000000000000000000000000000)], .inr [(20,0x1dc0001dc0000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000000001dc000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc1dc0000000000000000000000000000000000000001dc)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4674, 4676, 4688],[.inr [.inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000001dc000000000000)], .inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(23,0x1dc0000001dc0000000000000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000000000000000000000000000000000001dc000000)], .inr [(20,0x1dc0001dc0000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000000001dc000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc1dc0000000000000000000000000000000000000001dc)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000001dc000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000001dc0000000001dc)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(23,0x1dc0000001dc0000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000000001dc000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc1dc0000000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000001dc000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000001dc0000000001dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0000000000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc1dc0000000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(33,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(23,0x1dc0000001dc0000000000000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000000000000000000000000000000000001dc000000)], .inr [(20,0x1dc0001dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000001dc000)], .inr [(19,0x1dc0001dc1dc0000000000000000000000000000000000000001dc)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc0000000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0000000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000001dc000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(32,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(31,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0000000000000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc1dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4738, 4740, 4768, 4866, 4868, 4872],[.inl 463,
  .inr [.inr [(30,0x1dc0000001dc1dc0000000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(24,0x1dc0000001dc0000000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0000000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc1dc0000000000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(22,0x1dc0000001dc0000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(23,0x1dc0000001dc0000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000000000000000000000000000000001dc000000000)], .inr [(20,0x1dc0001dc1dc000000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc1dc0000000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(24,0x1dc0000001dc0000000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0000000000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc1dc0000000000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc1dc000000000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc0000001dc1dc000000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0000001dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(11,0x1dc0001dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(23,0x1dc0000001dc0000000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5132, 5138, 5140],[.inr [.inr [(22,0x1dc0000001dc0000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(22,0x1dc0000001dc0000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc000000000000000000000000000000000000000000)], .inr [(19,0x1dc0001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc000000000000000000000000000000000000)], .inr [(17,0x1dc0001dc1dc0000000000000000000000000000000001dc)], .inr [(16,0x1dc0001dc0000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(22,0x1dc0000001dc0000000000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0000000000000000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000000000000000000001dc000000000)], .inr [(17,0x1dc0001dc0000000000000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc000000000000000000000000000000000000000)], .inr [(18,0x1dc0001dc1dc0000000000000000000000000000000000001dc)], .inr [(17,0x1dc0001dc0000000000000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc000000000000000000000000000000000)], .inr [(14,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc000000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0000001dc000000000000000000)], .inr [(10,0x1dc0001dc1dc000000000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(15,0x1dc0001dc000000000000000000000000000000000)], .inr [(14,0x1dc0000000000000000000000000000001dc000)], .inr [(15,0x1dc0001dc000000000000000000000000000000000)], .inr [(14,0x1dc0000000000000000000000000000000001dc)], .inl 463, .inr [(13,0x1dc000000000000000000000000000000)], .inr [(12,0x1dc0000001dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc000000000)], .inr [(6,0x1dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(3,0x1dc000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(14,0x1dc0001dc000000000000000000000000000000)], .inr [(14,0x1dc0000000000000000000000000000001dc000)], .inr [(15,0x1dc0001dc000000000000000000000000000000000)], .inl 463, .inr [(13,0x1dc000000000000000000000000000000)], .inr [(12,0x1dc0000001dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(6,0x1dc000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x1dc000000)], .inr [(4,0x1dc0000001dc)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5188, 5200],[.inr [.inr [(14,0x1dc1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000000)], .inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(12,0x1dc0001dc1dc000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc1dc1dc000000000000000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(13,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc0000000000000000000000000001dc)], .inr [(12,0x1dc0000000000000000000000000001dc)], .inl 463, .inr [(13,0x1dc000000000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(8,0x1dc000000000000000000000)], .inr [(8,0x1dc1dc000000000000000000)], .inr [(5,0x1dc000000000)], .inr [(5,0x1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc000)], .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(13,0x1dc1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc0000000000000000000000000001dc)], .inl 463, .inr [(13,0x1dc000000000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(8,0x1dc000000000000000000000)], .inr [(8,0x1dc1dc000000000000000000)], .inr [(6,0x1dc000000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(6,0x1dc000000000)], .inr [(2,0x1dc000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(15,0x1dc1dc000000000000000000000000000000000)], .inr [(13,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc0001dc1dc000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc1dc1dc000000000000000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(5,0x1dc1dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(13,0x1dc1dc000000000000000000000000000000)], .inr [(12,0x1dc0001dc1dc000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc1dc1dc000000000000000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(5,0x1dc1dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(13,0x1dc000000000000000000000000000000)], .inr [(11,0x1dc000000000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(10,0x1dc0001dc000000000000000000000)], .inr [(8,0x1dc000000000000000000000)], .inr [(8,0x1dc1dc000000000000000000)], .inr [(4,0x1dc000000)], .inr [(5,0x1dc1dc000000)], .inr [(5,0x1dc000000000)], .inr [(2,0x1dc000)], .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5250, 5252, 5280, 5378, 5380, 5384],[.inl 463,
  .inr [.inr [(12,0x1dc1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc000000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x1dc1dc000000000000000000000)], .inr [(10,0x1dc1dc000000000000000000000)], .inr [(8,0x1dc000000000000000000)], .inr [(8,0x1dc000000000000000000)], .inr [(8,0x1dc1dc000000000000000000)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc000000)], .inr [(4,0x1dc000000)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(6,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0000001dc)], .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc0001dc000000000)], .inr [(3,0x1dc000000)], .inr [(4,0x1dc000000000)], .inr [(4,0x1dc000000)], .inr [(3,0x1dc000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463]])
private def part7 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6192, 6224],[.inr [.inr [(4,0x1dc000000000)], .inr [(5,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc000000000)], .inr [(4,0x1dc000000)], .inr [(3,0x1dc000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000000)], .inr [(4,0x1dc1dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inr [(4,0x1dc1dc000000)], .inr [(3,0x1dc1dc000)], .inr [(6,0x1dc0001dc000000000)], .inr [(4,0x1dc1dc000000)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inr [(2,0x1dc)], .inr [(2,0x1dc000)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(2,0x1dc000)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(3,0x1dc000)], .inr [(2,0x1dc000)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6304, 6408, 6416, 6432, 6464, 7176],[.inr [.inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inl 463],
  .inr [.inl 463, .inr [], .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463])
private def part9 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inl 463,
  .inr [],
  .inr [],
  .inl 463,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 2560, 4296] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4296] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4296] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart304

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart332

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5252, 5256, 5280, 5380, 5384, 5392],[.inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(7,0x1dc1dc1dc1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([5408, 6184, 6192, 6216, 6224, 6280],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([6304, 6336, 6408, 6416, 6432, 6464],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7296, 7424],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 5186] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 5186] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 5186] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 5186] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 5186] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 5186] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart332

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart375

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(101163979151360, [(28,0x803040140a801082900400a20140284000852004014408005040021280100490248122002048400812080044508041110110442042109100042200110480102840040a0840025000209104002284000890804222010084806020c)]),
(101282344600963, [(27,0x8d000803200800c400803020080a808002902800a200042840002520800144040050410012120004500009108080428002109001042280010520084120020a2000228400109400802440400908040228100088804020c)]),
(41285835557892, [(30,0x23040002c080012880020a10080148001251000114102004904201220002482010114080044208010a0004424008108880041202010300102a02000a408002880200a1200028202009400082448000908048228004089008022200a084a00020c), (2,0x1003100020c20)]),
(37043070129034, [(30,0x8003102000c108023020040a20040148060051000214100024a04001220010484008120840045020011100024280801090010414102104900040c4000a800402900008a20100250010091200024201008a10002244100888020214800084800420c), (1,0x200c80)]),
(88285932722702, [(30,0x103100800c204003040008c084012a00080a200102840028520400144001050208012800084900041208040450004110800242840010510004120040a808002904200a210002844000a0802025002009100082420040890800214220084800420c), (2,0x803402800c80)]),
(4992263238801, [(29,0x80d000043200008c400142900200a20004144020050410012804004901001220010482002114000844400410a0040424000908800241280010310002a00100a40200288200094020024400409080022240200888002214080084804820c)]),
(57217559632025, [(29,0x400d000483200010c402003020010a8000214420005020401241000488020121041044400411080044280201090400422020105002040c0040a814002900100a200102840040a08040250100091002024220008a0800224110088800820c)]),
(953755030938, [(19,0x20d000013042000c080102a00800a400181408040490002114008044210010900804220011050040412010103002022800208900202220020850100212)]),
(71030844199327, [(18,0x103080400c100022a00020a401001410400488001121010041280010320002902000a1082028201009101002280800892000214100084802020c)]),
(50067551260064, [(10,0x134000204a00401210010442040105010040c0200a4000228280008a0010212)]),
(73367114846754, [(15,0x2a404001480010504002128002048800212102004820011140080442080109100042201010320002840008a08004214)]),
(97659269514403, [(12,0x2003400200c20000a9000025200011240002484002111200040c0008a12000222004085001020c)]),
(10826048477353, [(8,0x43082000a80002111010041400208a00022240008888400214)]),
(109719286469162, [(8,0x214088004a00081220002484010114010044400408a0400222)]),
(32168106674605, [(7,0x200c20100140a0004a010012088004140081030100284)]),
(68048423551278, [(8,0x1003400400502002128004048408010500022842000852000212)]),
(28920875535794, [(8,0x1290010050200112208004440040a08080214080084810020c)]),
(109999761433536, [(3,0x800c200801221000414)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4644, 4648],[.inr [.inr [(33,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c00318c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c003000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c00018c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c00000000000000018c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(33,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c00000000018c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00000000000018c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c00318c000000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000000000)], .inr [(17,0x18c00000000000000000000018c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(14,0x18c00000000000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4744],[.inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c00000000000018c18c18c18c18c18c18c00618c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c00000000000000018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c00618c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00018c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c00000000000018c18c18c18c18c18c18c000000000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000000000018c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c00000000000000000018c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c00000018c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c00000000000000000000018c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c00000018c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c00000000000000018c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000000000000000018c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c18c18c003000000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c000000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00000000000018c18c18c18c18c18c18c000000000000000000)], .inr [(18,0x18c18c18c18c18c000000000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000000000000018c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c000000000)], .inr [(14,0x18c00000018c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([4752, 4768, 5132, 5138, 5140, 5154],[.inr [.inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c00018c18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00000000000018c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c18c000000000)], .inr [(14,0x18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inr [(12,0x18c00018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c00018c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(20,0x18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00000000018c18c18c18c18c18c18c18c000000000000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c000000000000)], .inr [(15,0x18c18c18c18c18c18c000000000)], .inr [(14,0x18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inr [(12,0x18c00018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c00000000018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c00000000000000018c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c000)], .inr [(16,0x18c00018c18c18c18c18c18c18c18c000000)], .inr [(15,0x18c00000018c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([5156, 5160, 5186, 5188, 5200, 5250],[.inr [.inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c00000018c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(14,0x18c18c18c18c18c18c000000)], .inr [(14,0x18c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c00000000000000000018c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c00000000000000000018c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c00000000000000018c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000000000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000000000000018c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c000000)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5280, 5378, 5380],[.inr [.inr [(16,0x18c18c00000018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000000000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(14,0x18c18c00000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c00000000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(14,0x18c00000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part5 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6224, 6280, 6288],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6304, 6416, 6432, 6664, 6672, 6688],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7200, 7232],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([7296, 7424],[.inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4424] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4424] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4424] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4424] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4424] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4424] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4424] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4424] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4424] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4424] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4424] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart375

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart382

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(49055542281603, [(21,0x8d000803200800c400401500102520800144000450810012120004500021120002442002109001042280010520084122000a400022840800a080042500200910100242)]),
(50081794366468, [(25,0x400c400023080008c10000b020010520000944008050800414100105020801241080488000920804045020011080044240081088004414200104808040c2000a400902848040a080802500020912000242)]),
(50260945675781, [(22,0x303400002c80000b040002c080012a004005100011420040504010120804045000111210004440021108800424060108900041442010301022901000a100042820400910020242)]),
(46393214962570, [(23,0x200c808003102000c100023020100540040148020051000214100045020009280020488009120880045020011102004240011088400414102104801040c0010a110002824400940010242)]),
(81128267034893, [(25,0x400d000083200004c40080b040200a80008150010052000214208025028009282000490002122200048208011400084480009110020424080105020041200410302002840200a088002500008910100242)]),
(80583687083153, [(19,0x10c800043080200540100144220050400094080104a000412200104820011120008444010109000241280010300402900200a108002500800910004242)]),
(108000253641250, [(13,0x100c200042a000105040041408008490002121000445000111210004220200a400022820100940080244)]),
(88858579537059, [(12,0x10148008050800814100044a00081140008444002110a00040c0800a400102840080a08020250)]),
(48600250670118, [(4,0x212801004420101050002290)]),
(19622141499561, [(11,0x2000d000043080200c100803020020510200128001048400111200084420401050200244)]),
(68488003224106, [(4,0x430801005401001051000244)]),
(71750260513197, [(6,0x4950000849001012100404242001088002242)]),
(108085041763762, [(3,0x1005020011210008242)]),
(12274254807881, [(3,0x10c080081500200244)]),
(5205652982731, [(3,0x20004900009111000422)])]

private def part0 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4752],[.inr [.inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x918c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c00018c18c18c18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(27,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(17,0x18c00000000018c18c18c18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part1 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5186],[.inr [.inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000000018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c00000018c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inr [(19,0x18c00000000018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(17,0x18c00000018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00018c18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c00000018c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([5264, 5280, 5378, 5380, 5384, 5392],[.inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c00018c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(14,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([5408, 5440, 6216, 6224, 6280, 6288],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part5 : List Nat × StartCommands :=
  ([6304, 6408, 6416, 6432, 6464, 6672],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7184, 7200, 7232],[.inl 383,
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
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4648] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4648] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4648] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4648] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4648] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4648] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4648] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4648] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4648] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4648] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart382

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart426

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4418, 4420, 4424, 4620, 4626, 4628],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 15,
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4642, 4644, 4648, 4674, 4676, 4680],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(16,0x1a81a81a81a818c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a81a81a818c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 411, .inl 411, .inl 411, .inl 411, .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(12,0x18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5160],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5250, 5252, 5256],[.inl 27,
  .inl 27,
  .inl 27,
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5280, 6184, 6216, 6280, 6304, 6408],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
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
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4304] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4304] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4304] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart426

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H4_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 2112, 4744], [10, 20, 160, 2112, 6432], [10, 36, 80, 640, 4364], [10, 36, 80, 2176, 4866], [10, 36, 144, 320, 6184], [10, 36, 144, 576, 4424], [10, 36, 144, 768, 4258], [10, 36, 144, 768, 4424], [10, 36, 144, 768, 6192], [10, 36, 144, 2560, 4296], [10, 36, 144, 2560, 5186], [10, 48, 192, 768, 4424], [10, 48, 192, 768, 4648], [10, 48, 640, 1280, 4304]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart53.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart62.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart100.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart138.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart167.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart192.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart222.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart235.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart274.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart304.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart332.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart375.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart382.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart426.tail
