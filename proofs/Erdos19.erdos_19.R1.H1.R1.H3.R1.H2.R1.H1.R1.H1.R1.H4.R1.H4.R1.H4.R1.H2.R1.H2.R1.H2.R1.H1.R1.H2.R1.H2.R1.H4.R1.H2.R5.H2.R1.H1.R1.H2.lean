import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H1_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart18

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(35889588307331, [(28,0x23400800c400803080080a80a002880010a1010028200049201022420800890104222010085000120c000252000114204005040009301000490100121001248280010c00084242000c810803100800c200102900020a20002284)]),
(72249987440773, [(27,0x82d000043040100a2004024210008c04442242200888010214040084809020a001052040014100284c00041220010484004120840043000110a08004241000c800083105000c200023040010a420082880800a10008282)]),
(99884667710342, [(25,0x2d000803200200c400023041010c080082880020a1020024800028c08002220008850200a0a000852020014400905040401300008488020121004042400410884003201200c402003081000c10080290)]),
(66719182752265, [(27,0x2000c800803100204c20000b020200b000012a00008a20000a840008a081002440800908180224004084810020c008082801814400505040801241100484500120810042808010900044220080c800103080800c10006282)]),
(14629478081688, [(30,0x503100200c20040b040100c080802c00040a800042880002a1001028200429100082300040888080212000483001020a2000520100144040050800094100404c0200124000248800410a00203201100c404003080008c100422880500a10040282), (1,0x100c80)]),
(59596972044441, [(30,0x483200010c401002c00010a800102880100a08040244041090800823020208900102220002850080212001083008020a000851080014101004c0040124010048200810c06004220800c800043100400c200083041000a400102880040a10010282), (1,0x400d00)]),
(2219073929770, [(27,0x400d002003200100c402003040100a20440282040092010024200408c02402240080888001214008083004020a020052001014400205081001300800490008122280048210010a00403204000c420003080400a40800284)]),
(29427004617900, [(27,0x2c800103040008c08000aa00100a2008028400809206002440008908820230080085020120a000251008014108004c02021242000488040120900043040010a100042404010880083200008c408003040010a20004282)]),
(76503657957679, [(30,0x803200100c404003081000c104003020020b001002a00080a1008028200049200402300080890000a2200028500042120200828800148000851004114200025040011220100484020120a10043010010880023200210c100802880010a10100282)]),
(6322906549682, [(25,0x2c800883102000c101002c00020a0800124408009080082240010850001212080082850014810005100a014208005041001300080488001121010048200410a001042410010880043100200c10020290)]),
(70545830205491, [(24,0x23400200c200083021000b001002a00010a10020248001091000224204008c0020224020088802021208008300009480002508040121000443010010a02004248000c400403040040a10004282)]),
(83984018277173, [(22,0x13200020c202003040008c080042c00100a08000a4800408c0080224002084800220c2000510040142020048402010c0080428008108a0003080008c100802900200a20002282)]),
(71769622353975, [(6,0x403080004a0801024404008480400c20080290)]),
(10872982561337, [(15,0x8c401402c00040a8000424401008880081480010508200130000448410010c02004242000c200202900080a20400282)]),
(5086654047168, [(3,0x800d000041240400428)]),
(76436192400326, [(17,0x8c400023080010c0802024800029102002420020890000a1208008300401300100490010122040048204010a01003108000a40008282)]),
(15504835156681, [(3,0x80a080802440040430)]),
(14444936940107, [(3,0x10c208002c000024c0)]),
(53928554443085, [(3,0x400c0800210c0040290)]),
(10595185432911, [(3,0x10d000012820040428)]),
(110114609903698, [(3,0x808300081410008488)]),
(62800157346916, [(3,0x8c080202142000490)]),
(109186759400429, [(3,0x80d000082a00004488)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4642, 4644, 4648, 4656],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4752, 4868, 4872],[.inr [.inr [(35,0x1e01e01e00000000000001e01e)], .inr [(33,0x1e01e01e00000000000001e01e)], .inr [(33,0x1e01e01e00000000000001e01e)], .inr [(33,0x1e01e01e00000000000001e01e)], .inl 17, .inl 17, .inr [(29,0x1e01e01e)], .inr [(26,0x1e01e)], .inr [(24,0x1e01e)], .inr [(24,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1e01e01e00000000000001e01e)], .inr [(33,0x1e01e01e00000000000001e01e)], .inr [(33,0x1e01e01e00000000000001e01e)], .inl 17, .inl 17, .inr [(28,0x1e01e01e01e)], .inl 786, .inr [(24,0x1e01e)], .inr [(24,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1e01e01e00000000000001e01e)], .inr [(31,0x1e01e01e00000000000001e01e)], .inr [(31,0x1e01e01e00000000000001e01e)], .inl 17, .inl 17, .inr [(26,0x1e01e01e)], .inr [(24,0x1e01e)], .inr [(23,0x1e01e)], .inr [(22,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1e01e01e00000000000001e01e)], .inr [(31,0x1e01e01e00000000000001e01e)], .inr [(31,0x1e01e01e00000000000001e01e)], .inl 17, .inl 17, .inr [(26,0x1e01e01e)], .inl 786, .inr [(22,0x1e01e)], .inr [(23,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(28,0x1e01e01e)], .inr [(27,0x1e01e)], .inr [(24,0x1e01e)], .inr [(24,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(26,0x1e01e01e)], .inr [(24,0x1e01e)], .inr [(23,0x1e01e)], .inr [(22,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4880, 4896, 5132, 5138, 5154, 5156],[.inr [.inl 17, .inl 17, .inr [(26,0x1e01e01e)], .inr [(24,0x1e01e)], .inr [(22,0x1e01e)], .inr [(23,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(27,0x1e01e01e)], .inr [(25,0x1e01e)], .inr [(23,0x1e01e)], .inr [(23,0x1e01e)], .inl 17, .inl 17, .inl 17, .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17,
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(19,0x0)], .inr [(17,0x1e000000000000000000000000000000000)], .inr [(17,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inl 17, .inl 17, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 17, .inl 17, .inl 17, .inr [(4,0x0)], .inr [(4,0x0)], .inl 17, .inl 17, .inl 17, .inl 17, .inr []],
  .inr [.inl 17, .inl 17, .inl 786, .inl 786, .inl 786, .inl 786, .inr [(17,0x0)], .inl 786, .inr [(11,0x0)], .inr [(11,0x0)], .inl 786, .inl 786, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x31f000000000)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 786, .inl 786, .inl 786, .inr [(4,0x0)], .inr [(4,0x0)], .inl 786, .inl 786, .inl 786, .inl 786, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5160, 5168, 5188, 5192, 5200, 5250],[.inr [.inl 17, .inl 17, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 17, .inl 17, .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 17,
  .inl 17,
  .inl 17,
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5312, 5380, 5384],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5392, 5408, 6184, 6192, 6216, 6224],[.inr [.inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6280, 6288, 6336, 6408, 6416, 6432],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6784, 6912, 7176],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 4418] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 4418] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 4418] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 4418] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 576, 4418] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 576, 4418] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 576, 4418] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 576, 4418] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 576, 4418] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 4418] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 4418] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart18

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart27

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(705232994819, [(13,0x1000c802003100100c104002c02800a200042840400a08002250010091000224208008901042221000848)]),
(20572459608070, [(10,0xc03200200c400043021000a800082880020a1002025001009100022140800828)]),
(49352750926345, [(8,0x13102000c100802c00004a8010024406008900102120080828)]),
(111386499228824, [(10,0xb040100c080802c00010a20000a840040a0802025000029100012300040828)]),
(6649426346393, [(8,0x83200400b000102880080a1080024400408500012120200828)]),
(97432337975323, [(3,0x1009400802240400828)]),
(73510515614892, [(6,0x103040100a800202880200a1042024200028c0)]),
(37261530063033, [(3,0x100c400082a00400908)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6288],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inl 768,
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inl 768,
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inl 768])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inl 768, .inr [(1,0x0)], .inl 768, .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inl 768],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inl 768,
  .inr [.inr [(2,0x0)], .inl 768, .inr [(3,0x0)], .inr [(2,0x30d000)], .inr [], .inl 768, .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inl 768])
private def part2 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7176, 7184, 7232],[.inr [.inr [], .inl 768, .inr [], .inr []],
  .inr [.inr [], .inl 768, .inr []],
  .inr [.inr [], .inl 768, .inr [], .inr []],
  .inr [],
  .inl 768,
  .inr []])
private def part3 : List Nat × StartCommands :=
  ([7296],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 5408] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 5408] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 576, 5408] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 576, 5408] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 5408] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 5408] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart27

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart33

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6664, 6672, 6688, 6784, 7176, 7184],[.inl 17,
  .inl 17,
  .inl 17,
  .inr [.inl 17, .inl 17, .inr []],
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([7200, 7296],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 576, 6464] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 576, 6464] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 576, 6464] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 576, 6464] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart33

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart63

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2112, 6664] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2112, 6664] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2112, 6664] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart63

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart96

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(72198720395264, [(30,0x50020c0010540010148080050401014081004a02481220100484004111001044204010c0100428400108810441404010300203100080c20020302900092000824410008c02002284000851000148081051000414248004a080011402003201000a8), (12,0x803400100a200402842100a080202500010920800244108090840023010408a00012220420848)]),
(13837061947907, [(30,0x3248040890800422214008480481500002520001142040050420013000204a0100111000244280010c040041400110300243400200c402003084000c080842440400908800230080085002014808004a040012200404320000c804003100280a8), (7,0x1000c802003100200c204002c02000a40a002880010a10)]),
(61759946607368, [(30,0x1020a1000510480142100050440014084004c010412806004842001120a0044200210c020041401210300103408000c800203080050c100082420a008c00202284000850100148001051040014280004c2420122008045020010c00403100800a8), (12,0x83400008c802003100020c209022900400a20001282000291020022800048880412120008830)]),
(53516723292681, [(30,0x20024400108c0080222040083002020a0080540014141004050200092211004840201120010444080110810042800110880104140800c402103080200c1001024840008c0002214001051010014280204c001012240004320000c804203100080a8), (9,0x2200c800013082200c10000b020200b004002900008a200122820880920)]),
(17992742677386, [(30,0x401500100520080144000850420813010204880041210800442004105100040c0100c800103100020c10040302008092020024400c090810023000408a0020214100051041014208004c2010128020048820011402004301000c801003101100a8), (13,0x200c808003102000c108023020050b000082880810a10002282009091002023002408a00012120010828)]),
(106388775865739, [(30,0x12480020910004222000284820020c2000828001950040050800094088004880011110004442020108802040c4000d004003100800c10010302040092000224200888c020022800408504001442000508004122040045020010c00083112000a8), (8,0x83400200c800013100a00c200803022000a400042840012a08)]),
(47359460416014, [(30,0x20a0c008082800a1480080510020942008050280013002004a00021210240448080110802043000090a10004140080d000023204100c20004302800092120024440089088002300800851000148004051000214240004a100010c40003102000a8), (17,0x200d008003200040c402003081000c100023020040b004002901000a20000a842000a08080250020291048024201008c04002280008888)]),
(38160147982737, [(30,0x8212020083000820a0200540084144000450808014102025023001300004488002111100043000410a000440c2000c804003101000c200023041010c0820024428009082002140408520020144040050800213020004886000c840003100100a8), (11,0x8c401003040400c085002c00100a208002840108a08400248000491010023020008a0)]),
(31680490060952, [(30,0x802120004830100150040052090014404005088001410004502010112104044400110c0410428080108808041400110300403102000c10200302400090a0202280020850020148000850840013010004a004011400204300020c800203100400a8), (11,0x104c800103100200c200202c00004a400042880040a08000a4420008c00102280020888)]),
(35224026267675, [(30,0x4023000048a0200222000884800120a1000520000942000450400114080804c080012210004844001120010444400110800243020010a00404140800c820003040800c080082482000910400214000852100013000084a100012204404502000c4), (7,0x8c100102c01000a400012880400a104002820100940)]),
(83048347623713, [(30,0x1020c011082800095001005100041408800488082112000843008010a090041408010320003404000c820003040008c08008248400090800823020008a00402140400520100144040050900013001004a002011404004300080c800403100100a8), (14,0x43402800c808003100800c080802900200a200842840004a082002500500920000a4404409080102300800888)]),
(57866128234021, [(29,0x40c200013020002a40008248002090800223000448a001020c0080828800150004050400214080084c00011220800484010112080044400090c00044280040d00800310800092008024440008a0010148004051020012201004500400c8)]),
(29504828615462, [(30,0x42880002a104102500002908800230010084800420a0010540100148001050800414100084a01001220400484040110840040c0200c800803100800c102003021040920010244100090808023002004c0400128010048a00011400103200020c4), (5,0x3000c802003080200c102003020020b00)]),
(6773612339369, [(27,0x2010d000023100200c200843040200c0802025000208a0008222200052000414420005020021300004448040111000844200090300103100080920020244008090820023008008a040013020004a080011401004300040c8)]),
(40942489128370, [(22,0x83102000c1000224808009080402280020828400144020050810013002104a00011210020448008111000431000089080282280040520040130001045001010c00403210000a8)]),
(47357326885683, [(25,0x2d000083100200c200083040020c088002900008908000a28004082802014800025040021220008484020112000840c0040d000043080100c1000224200208a008013000104a040011408003200040c4)]),
(4447934822965, [(18,0x13200800c100033020010b000012882000940004a48000883080014400204a008011100404420008d0080032000108a0800130200048800210c)]),
(35608680503351, [(30,0x403040080a100012820400940010244004090801023000088a0001222020083002020a000254010014400025080011210020448200111200042208010300083401000c8080030440009101002420020850080144002050810010c01003200800a8), (1,0x10c80)]),
(23974945479480, [(30,0x42842000a082102502000910080222000884800420c0800828002142000850481013004004a0800112001044400090880104148000c400023081000c10100302010090805023000288a0200214008052080014202004c010211400103208000a8), (8,0x403402000c404003080100c101003020040b000042900004a20)]),
(93199184040121, [(22,0x83400100c402003080040a4010024200808c0000a2820008480081440020504100111004042240010500103404000c80100302020092080024420004a001012202004500020c8)]),
(22736782504639, [(16,0x83200020c404003040008c0800424201008a0000944000248400110888003200008c2000414820004c0100128004048a000114)]),
(41789012347592, [(14,0x40308020092000424208005100041300040488002108a00040c0800c810003080010c1010024801008c002010c)]),
(109545331952457, [(13,0x1000c40200288000292001024208004c02001280004444040108a0003404000c1200014400084c0040128)]),
(33024826526283, [(3,0x2000d0000810a0100122)]),
(49308692040149, [(3,0x20d000400c22000122)]),
(88375877087833, [(7,0x1100940020228002051000413000084228000c20100122)]),
(12455738488154, [(3,0x10c100802120008340)]),
(19654848326237, [(3,0x80094000404890000a8)]),
(80452801641314, [(3,0x1009400801088002320)]),
(39809322747003, [(3,0x100084800410a0100340)])]

private def part0 : List Nat × StartCommands :=
  ([4264, 4292, 4296, 4364, 4372, 4386],[.inr [.inr [(40,0x36c00001c000000000000000000), (7,0x0)], .inr [(40,0x37c000000000000), (2,0x0)], .inr [(40,0x37c01c000000000), (2,0x0)], .inr [(40,0x1c000000), (1,0x0)], .inr [(40,0x37c00001c000000000)], .inr [(39,0x37c00001c)], .inr [(39,0x37c00001c)], .inr [(37,0x37c00001c)], .inl 15, .inr [(38,0x37c)], .inl 879, .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x37c000000000000), (4,0x0)], .inr [(40,0x37c01c000000000000), (5,0x0)], .inl 863, .inr [(40,0x36c00001c000)], .inr [(40,0x37c00001c000000), (1,0x0)], .inl 863, .inl 863, .inl 15, .inr [(40,0x36c), (1,0x0)], .inl 863, .inr [(36,0x0)], .inr [(37,0x0)], .inl 863, .inl 863, .inr [(33,0x0)], .inl 863, .inr [(31,0x0)], .inr [(31,0x0)], .inl 863, .inl 863, .inr [(27,0x0)], .inr [(29,0x0)], .inl 863, .inr [(22,0x0)], .inr [(24,0x0)], .inl 863, .inl 863, .inr [(22,0x0)], .inl 863, .inr [(19,0x0)], .inl 863, .inr [(17,0x0)], .inr [(17,0x0)], .inl 863, .inl 863, .inr [(9,0x0)], .inr [(11,0x0)], .inl 863, .inr [(11,0x0)], .inl 863, .inr [(7,0x0)], .inr [(7,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [(5,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr [], .inr []],
  .inr [.inr [(40,0x37c000000000000), (2,0x0)], .inr [(40,0x37c01c000000000), (2,0x0)], .inr [(40,0x1c000)], .inr [(39,0x37c00001c000000)], .inr [(39,0x37c00001c000000)], .inr [(39,0x37c00001c)], .inr [(39,0x37c00001c)], .inl 15, .inr [(38,0x37c)], .inl 879, .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(38,0x37c000000)], .inr [(39,0x37c000)], .inr [(40,0x37c)], .inl 879, .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1c000)], .inr [(38,0x37c01c000)], .inr [(39,0x37c01c)], .inr [(37,0x37c01c)], .inl 15, .inl 879, .inr [(35,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x1c)], .inr [(37,0x1c)], .inl 15, .inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4392, 4400, 4418, 4420, 4424, 4620],[.inr [.inr [(37,0x37c00001c)], .inr [(37,0x37c00001c)], .inl 15, .inr [(36,0x37c)], .inl 879, .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x37c00001c)], .inr [(37,0x37c00001c)], .inr [(35,0x37c00001c)], .inl 15, .inr [(38,0x37c)], .inl 879, .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x37c000000000000)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(23,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(38,0x37c)], .inl 879, .inr [(34,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(40,0x37c)], .inl 879, .inr [(34,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(36,0x37c)], .inl 879, .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4648, 4656, 4674, 4676],[.inr [.inl 879, .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inr [.inr [(35,0x0)], .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(19,0x0)], .inl 879, .inr [(17,0x0)], .inr [(17,0x0)], .inl 879, .inl 879, .inr [(9,0x0)], .inr [(11,0x0)], .inl 879, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inl 879, .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4866, 4868, 4872, 4880, 4896],[.inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4928, 5132, 5140, 5154, 5160, 5168],[.inr [.inr [(25,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5252, 5256, 5280],[.inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5440, 6184, 6192, 6216, 6280, 6304],[.inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4242] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4242] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4242] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4242] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4242] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4242] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4242] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4242] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4242] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 80, 640, 4242] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 80, 640, 4242] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4242] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4242] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart96

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart103

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(28427496236549, [(19,0x80d000043040002c08040288004094001024401008900102122000510400141010050200213000804a0001122008048200211204004300020c40002302)]),
(105953672895370, [(23,0x200c808003102000c100023020050b000042880800a10002282008091002023002108a0010224000888800121201005400801440008504008130002048800412100204822001120040302)]),
(9631752629643, [(20,0x83400004c400803080200c088002900010a10000a8200409400022440010890004222000284800220c0802540000940902049020012210004301000c40050302)]),
(84457048194200, [(20,0x403400104c800103100100c200202c00004a400042880840a08000a4400408a0008222020084800120c2000510800141000c502020124004044800110c0008310)]),
(816448155801, [(22,0x1003400020c800043100800c080202c00040a400102880040a1004028210008a00082240040888080212001083002014120005020401280400490400122008048400210c1000310)]),
(2008438052250, [(23,0x20d002003202000c208013042000c080012c00020a200202840004a0810024400048a0008224020088802020c000854000114400404c04001280800488200121001044801010c1000310)]),
(555055482907, [(20,0x83200028c100022c01000a404002880400a10400282010094001024401008c0080224080088800115000085100011410004502020130100048420010c0200302)]),
(18223621966877, [(19,0x10c400013082000c080082c00040a408002840010a0840025000409100142280010888800150020051000114080104c0020120801044820010c0100302)]),
(79307933550117, [(17,0x20d001003200040c200013020020b000402900004a10000a50020091000223000408a0004222024083008015001005020101241000488)]),
(82339363630118, [(20,0x2003400400c102203020020b000042880002a10400282004094002023000108a0800222010084840420c0010540004144001050400414090004901001208200430)]),
(94735213926569, [(6,0x8003400210c2000822820005040041210010302)]),
(57353846425643, [(24,0x4003200008c208003041000a400082880010a1040024400808c004022801008901002220020830200150100051000114120004c080012800104908001222000484004120880044808010c0008302)]),
(63499699636653, [(14,0x403100200c200102902000a20010230000254000094120004c0800128000849000111200104300300c40020302)]),
(9905206858416, [(12,0x403400010c101002901000a0808025000048c000420c00104a001012200024840080c40020302)]),
(49737911061042, [(16,0x4003400004c800803100002c20400290020094000124401008a00042241000888001212100083040015001004820010c40010302)]),
(44402626041911, [(7,0x100c0800128200408c000222800205020201208804310)]),
(20087700607929, [(3,0x20d000102900040482)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4420, 4620, 4626, 4628, 4642],[.inl 863,
  .inl 863,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part1 : List Nat × StartCommands :=
  ([4656, 4674, 4676, 4680, 4866, 4868],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [(24,0x37c37c)], .inl 879, .inl 879, .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part2 : List Nat × StartCommands :=
  ([4880, 4928, 5132, 5138, 5140, 5154],[.inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [(23,0x37c37c)], .inl 879, .inl 879, .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([5168, 5186, 5188, 5192, 5250, 5252],[.inr [.inl 863, .inl 863, .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inl 863,
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part4 : List Nat × StartCommands :=
  ([5256, 5264, 5280, 5312, 5378, 5380],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inl 863,
  .inr [.inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 863])
private def part5 : List Nat × StartCommands :=
  ([5392, 5440, 6192, 6216, 6280, 6288],[.inr [.inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6304, 6336, 6416, 6464, 6664, 6672],[.inl 863,
  .inl 863,
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 863,
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6688, 6720, 6912, 7176, 7184, 7200],[.inl 863,
  .inl 863,
  .inr [.inr [], .inr [], .inl 863, .inl 863, .inr []],
  .inr [],
  .inr [],
  .inl 863])
private def part8 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inl 863,
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 4392] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 4392] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 4392] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 4392] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 640, 4392] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 640, 4392] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 640, 4392] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 80, 640, 4392] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 80, 640, 4392] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 4392] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 4392] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart103

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart164

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27187462971392, [(17,0x200d000803040100b008002900100a20004248200091002024210008c0c002281000850100212001083004014801005082001282000310)]),
(89465395668225, [(15,0x6c800083100004c081002c00010a2000424400508c0020214020084800220c002082808014800025080200c80012310)]),
(46528207618563, [(18,0x4003200800c400803083000b008002902800a20004284000492000224201008504002120004830000948200051000114200204a04000c80080310)]),
(11426042233353, [(14,0x803200004c20000b020202b004002900008a202002480400910001214004084810020c00808280101440002508)]),
(32034299434379, [(16,0x83400004c400803020080b0080029020009208002442000908200228004085080020c200482802014804005080201280100310)]),
(59464419941006, [(18,0x2803400020c204003040008c084082901000a20000a44020090840023010008a00022120002830002148000250801013002004a00040c80040310)]),
(44688498477457, [(17,0x88c400203040100b00002284100092080024204008c00802280040850008212000483000820a001051008014204004c02000c82000310)]),
(46400680835225, [(11,0x400d000043100080a40020288100092010024400208a0000a14000851040014201004c0)]),
(65696675553569, [(13,0x800d008003200800c402003020200a40004284040092010024400408c020021200108282001301800320)]),
(107379571164709, [(12,0x83400400c800103080004c080402c00004a10002a30080085002020a000252008013000024a0)]),
(30593600281638, [(10,0x2003400400c100203021000a20000a841000920010212040052040013000084a0)]),
(107520522066089, [(5,0x10c2008030200088a000814400084c0)]),
(163983951915, [(4,0x23020010a100402281000510)]),
(14388176860332, [(10,0x43400040c100023020100a1002023000028a020020a00025104001280080320)]),
(79872334201134, [(6,0x403040002a4000428800028c000420a0008510)]),
(12841193069748, [(4,0x4002c00200a100402280800520)]),
(56227792192053, [(3,0x80c200102300100510)]),
(109633835481912, [(3,0x20c100012880200520)])]

private def part0 : List Nat × StartCommands :=
  ([4866, 4868, 4880, 4896, 5132, 5138],[.inl 867,
  .inl 867,
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x378378)], .inr [(17,0x378378)], .inl 875, .inl 875, .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x370370)], .inr [(17,0x370370)], .inl 867, .inl 867, .inl 867, .inl 867, .inr [(9,0x0)], .inr [(8,0x0)], .inl 867, .inr [(6,0x370000000000000000)], .inr [(8,0x0)], .inr [(7,0x0)], .inl 867, .inl 867, .inr [(5,0x0)], .inl 867, .inr [], .inr [], .inl 867, .inl 867, .inr [], .inl 867],
  .inl 7,
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([5140, 5154, 5160, 5168, 5186, 5188],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5280, 5312],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inl 875, .inl 875, .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 875, .inl 875, .inr [(13,0x0)], .inr [(13,0x0)], .inl 875, .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 6184],[.inl 875,
  .inl 875,
  .inr [.inr [(9,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x378000000000000000000)], .inr [(8,0x0)], .inl 875, .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inl 875, .inl 875, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x378000)], .inl 875, .inl 875, .inl 875, .inl 875],
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6304, 6336, 6408],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6416, 6432, 6672, 6688, 6720, 6912],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4744] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4744] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4744] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4744] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4744] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4744] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4744] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4744] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4744] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart164

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart182

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(62470872466819, [(30,0x8228049088800120c0002520001142040050440012800104828001140008448000910a00043002010a0080422800105200841200110310003204200c402003080800a800082880800a0802015008005202001281000488084114020044801010c), (11,0x8d000803200a00c400803080080a80a002880010a1010028200289400012480408908)]),
(32451047611144, [(30,0x600228010484800220c00408284001480100510080142100050440014084004a090012201004820011140900448080910824041481010320003200400c400203080800a800202880400a0808023081008481001481000488020114200044820010c), (10,0x483400020c802003100100c10000ac00400a200402840400a08000a500900910)]),
(20771891055113, [(30,0x1002840008a0820025008009203002440200888100214040083002020a004051001414100405020801221400482020112060044204010a00044221000c802003104840c204002a00008a09000230004054010014200204c0010122002044940010c), (7,0x200c800013080200c10000b020200b000012a00008a20)]),
(47404695497610, [(30,0x200a840080910080228000484800420a0100540040148008051000614100024a000812200204822001140080422100105040841242010300403200108c090002a08000a081002308000848200150104050a20013000404a0080122080045008010c), (7,0x80d008203202000c408203042008c080142c00020a20)]),
(17732058619275, [(30,0xa22004085020020c080054002014804005080009410002502030128080048840011400044480481108080422800105080041210810304003100800c100102a08000a222002820010848100150020052001014201004a0410122060045004010c), (8,0x83400004c400803080200c080202c00010a808002842004a08)]),
(55045030713870, [(30,0x202880002a108002820200908010228000884801020c008082800a14800805080801280010482090114002043040010510004120100c800403100100c100043024040a8100028220008c0880212100054080014840004a0800122001044810010c), (8,0x803400800c800103100800c204003040008c080102c00404a80)]),
(54497934879121, [(30,0x1214002084800820a0208540004144020050400094080404a02001209000450001112100043000410a1400414400104a00040c2000c804003100020c204023040100c090002a04800a2100028202008c020021204085200021302020488020114), (12,0x1003200008c401203040400b000402882000a10042282100094040024810009088002280020888)]),
(18451990690968, [(30,0x102280020888800a140a0084800120c04005409001482000510100142200050400114082004a00041220080450010112004044202110c0400428020105000440c1000c800403101000c202003040100a8042014800085084001280100450040112), (10,0x413200040c400803080200b000042a00010a1021028200809400202480042910)]),
(85777347915929, [(30,0x202c00010a800302880100a0810024404009080102220040850080a120010830004150200050480014080044a00801108008430100108802040c0010c400403042000a800402880080848008148020050801013000084a0002122040044880010c), (3,0x400d000083200810c40)]),
(79857331734555, [(30,0x1024800048a008022200808500022120400828400148000851000094200045040011409000488000914100044820090c0800428400104900040c0800c402003080800c102003020008a800402880020a0800214800805080021280040450800112), (4,0x23040800a801002840100940)]),
(83597960722848, [(30,0xa82004094004024800809100102280008888008214020082800415000085080081280800488400120802043000410a020041408010488003200008c400043082000c101003028000a800202880008a0840013000404a0400122008044800410c), (2,0x4003201000a20)]),
(30426799084068, [(30,0x2250004292008024210008a008022204008500802120100830008950002051010012801004880009208200450800108801041200090300103200008c404003040800c0a0002880800a08020230200084801013000404a0800114800044800210c), (6,0x1b080400c100013020088a802002840800a08)]),
(54056491980325, [(30,0x13020010a800012840080a08008250002091000824200088a0004222080285002020a200054001014100085020021281000488010112020044200090c001041400110308003021000a82000288040054001014810004a0008122400045010010c), (3,0x8c801003100048c20)]),
(5304833354790, [(30,0x1003040080c080082c00040940000a420100888040212100083000420a0400520004142001050400414081004820801140080448040110820043080010a01004120100c808003040100c080102880040a08100230400054100014210004a2000114), (1,0x800d00)]),
(56769018397224, [(27,0x200d000803080040c080202880400a100402440100908800228004085080020c04005402001440080502004120900045000110a100041404010480043082000a20080230804084801014200204c0800114020044820010c)]),
(20572896208044, [(21,0x10d000023020100a8002024808009104002420800850020212000482800815010004a0800122100042804010480803200040c20800304000854001014200084c000410c)]),
(101299178897973, [(23,0x800c400023020010b000202a00002a200402840002920004242000485040020a01005200401440100508100120800445001011080804148000c2040023000408480401501000508800130)]),
(106252328347703, [(19,0x40d000103100200910002228020083000120a0002540000942001048800811200c044280010c20004220400c208003040100c080022880400520004130)]),
(38154778303288, [(23,0x100d000403101000c200403040400c080012880010910400228020088800221400088480021440008508100114000244200090880104140040c404003041400c0800823080004c2000112)]),
(98765459034297, [(11,0x800c200802422000848008144080050801010888003080400c084002302000520040130)]),
(31014583404858, [(8,0x8003021000920200242040052000414400404882000520200130)]),
(15197954234695, [(6,0x4304020091008011202004220101048008148)]),
(76973384207048, [(12,0x1403080100a2008024820009100042420020848010122000444204010490003020100540400122)]),
(81921402538825, [(4,0x4302000292040010c0080308)]),
(20471234433875, [(3,0x4009200011420008422)]),
(91412150530649, [(3,0x100488800104a000148)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inr [.inr [(39,0x37c37c37c)], .inr [(40,0x37c37c000000)], .inr [(38,0x37c37c37c000000)], .inr [(40,0x37c37c37c000), (1,0x0)], .inr [(39,0x37c37c37c000)], .inr [(37,0x37c)], .inl 879, .inl 879, .inl 879, .inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(25,0x0)], .inr [(29,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x37c37c37c)], .inr [(39,0x37c37c37c37c)], .inl 879, .inl 879, .inl 879, .inl 879, .inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x37c00037c000)], .inr [(38,0x37c00037c000)], .inr [(40,0x37c37c00037c), (1,0x0)], .inr [(39,0x37c37c00037c)], .inl 879, .inr [(38,0x37c)], .inl 879, .inl 879, .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x37c37c00037c)], .inr [(39,0x37c37c00037c)], .inl 879, .inr [(38,0x37c)], .inl 879, .inl 879, .inr [(35,0x0)], .inr [(36,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x37c37c00037c)], .inr [(37,0x37c37c00037c)], .inl 879, .inr [(34,0x0)], .inl 879, .inl 879, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x37c37c37c00037c)], .inr [(37,0x37c37c37c00037c)], .inl 879, .inr [(36,0x37c)], .inl 879, .inl 879, .inl 879, .inr [(33,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4418, 4424, 4432, 4620, 4626, 4628],[.inr [.inl 879, .inr [(39,0x37c)], .inl 879, .inl 879, .inl 879, .inr [(35,0x0)], .inr [(37,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(36,0x37c)], .inl 879, .inl 879, .inl 879, .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 879, .inr [(37,0x37c00000000000000000000000037c)], .inl 879, .inl 879, .inl 879, .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 879,
  .inr [.inl 879, .inr [(35,0x0)], .inl 879, .inr [(35,0x0)], .inr [(33,0x37c000000)], .inr [(33,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(19,0x0)], .inl 879, .inr [(17,0x0)], .inr [(17,0x0)], .inl 879, .inl 879, .inr [(9,0x0)], .inr [(11,0x0)], .inl 879, .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 879, .inl 879, .inr [(5,0x0)], .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr []],
  .inl 879])
private def part2 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4738, 4744, 4768],[.inl 879,
  .inl 879,
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 5132],[.inr [.inr [(29,0x0)], .inr [(27,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x0)], .inr [(26,0x0)], .inr [(30,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(25,0x0)], .inr [(28,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(24,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5186],[.inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5256, 5280, 5378],[.inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 4292] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 4292] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 4292] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 4292] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 576, 4292] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 576, 4292] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 576, 4292] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 576, 4292] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 576, 4292] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 576, 4292] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 576, 4292] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 4292] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 4292] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart182

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart275

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(81757035698176, [(9,0x200d000083200004c100102a00004a20040284001092080024400408a0)]),
(67711295213956, [(3,0x20c200012a00002910)])]

private def part0 : List Nat × StartCommands :=
  ([6304, 6416, 6432, 6672, 6688, 6784],[.inr [.inr [], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 6216] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 6216] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 6216] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 6216] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart275

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(105947015162374, [(20,0x100310080092000123004008a00032140800828002148080051010411404004481021109000428004108900040c0080c800242a00040a100802500080920004230)]),
(79863055246731, [(26,0x883400a80c2020024801008a0010214008084820020c008052020014400804a080012118004500011120120442020108802040c0800c820002c00048a10200250060092200024200088c0200228020085010020c)]),
(31427010796046, [(22,0x803400040c400302280008848010a0c0080828002148008250801013002004a0090114102043000090a10004140108c800802c00040a800822840080942080248000890800420c)]),
(2426837023504, [(26,0x13400100c40000b08000492001023020008a0400214080084810020c08044c08001280400484800114001044200210a2000422080105200040c8400c804002c04000a800102841400908004230001085120020c)]),
(40754039466385, [(26,0x23100400c2040024804408c0800228000485010020c002082800414404004c00101281000450001112140043000410a140041480010304003200040b010002a04100a1000424202008c0080222040085000820c)]),
(66576859809940, [(27,0x2d0001031000209200082280020850000a0c010082800114820005100201300010484020112008044200090c2000428100108820041408010300103202000b000802a04000a1080025000109200842284200888008214)]),
(53464025420314, [(28,0x8003400100c404003080400920000a3000088a04002120040830001144002050801013010004a0200121000845001010c0100428020108800441401010302402c04000a10200250400092020024201008c0420228042085004020c)]),
(89321361922463, [(26,0x1003400400c4001030820008c0000a28042085001020c0020520008144200050800213000104a00201210400450002112010044280010a02004142000a80040284101094040024280808c0004222010085002020c)]),
(67895804703137, [(19,0x400920010230080884800220c020050802012802004482001108200428100105020040c0800c800802a00010a100042501000920800228280088802020c)]),
(89345555136675, [(18,0x803080010920800230040085000821200025200401440080508000921000844200410880023200200b000402a0001094020024800108a0010214)]),
(21630706061860, [(9,0x20008c010021400808280201210100448800108800424200808c080020c)]),
(1654682687657, [(14,0x80308040085001020a200050800412100044480021108024430004108802024800809082002300008888200214)]),
(84975464583856, [(8,0x4034000048c0008114002044201010c0040248100088900020c)]),
(79346218139827, [(13,0x200c20800228008084801020a00105080401210004450010110800443000210300042c00040888200214)]),
(47090527045046, [(4,0x121200105200021300004222)]),
(55399889803319, [(6,0x2230008082800094200104a0080110820020c)]),
(62354776775480, [(3,0x88480011440008222)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4656],[.inr [.inl 463, .inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000000001dc0000001dc0001dc0000000000000000001dc1dc000000)], .inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000001dc1dc0001dc000)], .inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000000001dc0000001dc0001dc0000000000000000001dc0001dc000)], .inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000001dc0001dc0001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000000001dc0001dc0001dc0000000000000000000001dc1dc1dc)], .inr [(34,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000000001dc0001dc0001dc0000000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc1dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(26,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc000000000000)], .inr [(22,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000000000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc000000)], .inr [(21,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000000001dc000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0000001dc)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc1dc0001dc1dc0000001dc0000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inr [(17,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(36,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000000001dc0000001dc0001dc0000000000000001dc0001dc0001dc000)], .inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0001dc0001dc000)], .inr [(36,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000000001dc0000001dc0001dc0000000000000001dc0000001dc0001dc)], .inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0000001dc0001dc)], .inl 463, .inl 463, .inr [(33,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inr [(34,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000000001dc0001dc0001dc0000000000000000001dc0000001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc1dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000000000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc000000)], .inr [(21,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000000001dc000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0000001dc)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc1dc0001dc1dc0000001dc0000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inr [(17,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(33,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0001dc000)], .inr [(34,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0001dc1dc000)], .inr [(34,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000000001dc0000001dc1dc0000000000000000001dc0001dc1dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc000000000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc000000)], .inr [(21,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000000001dc000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0000001dc)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc1dc0001dc1dc0000001dc0000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inr [(17,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(33,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0001dc000)], .inr [(33,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000001dc0001dc1dc)], .inr [(32,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000001dc000000000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0001dc000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000)], .inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(18,0x1dc1dc0001dc1dc0000001dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc1dc0001dc0000000000000001dc)], .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0001dc1dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(34,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000001dc0001dc1dc000)], .inr [(33,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000001dc0001dc1dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(24,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000001dc0000001dc000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000)], .inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(18,0x1dc1dc0001dc1dc0000001dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc1dc0001dc0000000000000001dc)], .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0001dc1dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4674, 4680, 4688, 4738, 4740, 4744],[.inr [.inr [(35,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000000001dc0000001dc1dc0000000000000000001dc0000001dc1dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc1dc1dc0000001dc0000000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc000000000)], .inr [(22,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0000001dc)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc1dc0001dc1dc0000001dc0000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inr [(17,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(34,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000001dc0000001dc1dc)], .inr [(32,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(30,0x1dc0000001dc1dc1dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000001dc000000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000001dc0000001dc000000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0001dc000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(18,0x1dc1dc0001dc1dc0000001dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc1dc0001dc0000000000000001dc)], .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0001dc1dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(34,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000001dc0000001dc1dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0001dc1dc0001dc0000000000000000001dc0001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(30,0x1dc0000001dc1dc1dc1dc0000001dc0000000000000001dc0000001dc0001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000001dc0001dc1dc0000001dc0000000000000001dc0000001dc1dc000000000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000001dc000000)], .inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000001dc0000001dc000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0001dc000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000)], .inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0000001dc)], .inl 463, .inr [(18,0x1dc1dc0001dc1dc0000001dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc1dc0001dc0000000000000001dc)], .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(12,0x1dc0001dc1dc1dc1dc0000001dc000000000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc1dc1dc0000001dc0000000000000000001dc0000001dc1dc0000000000000000000001dc000)], .inr [(26,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(26,0x1dc0000001dc0001dc1dc0000001dc0000000000000000001dc0000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000001dc000000)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc000000)], .inr [(20,0x1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc1dc000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0000001dc0000000000000000000000001dc)], .inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0001dc)], .inr [(19,0x1dc0001dc0001dc1dc0000001dc0000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(16,0x1dc1dc0001dc1dc0001dc0000000000000000001dc)], .inr [(17,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0000001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([4768, 4800, 4866, 4872, 4880, 4896],[.inr [.inl 463, .inl 463, .inl 463, .inr [(24,0x1dc0000001dc0001dc1dc0001dc0000000000000000001dc0001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc1dc0001dc0000000000000000001dc0001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc1dc0001dc0000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc1dc0001dc0000000000001dc0000001dc000000)], .inr [(20,0x1dc0001dc0001dc1dc0001dc0000000000001dc0001dc0001dc000000)], .inr [(19,0x1dc0001dc1dc0001dc1dc0001dc0000000000000000000001dc000)], .inr [(17,0x1dc0001dc0001dc1dc0001dc0000000000000001dc0001dc)], .inr [(18,0x1dc0001dc0001dc1dc0001dc0000000000000001dc1dc0001dc)], .inl 463, .inr [(18,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc1dc1dc0000000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc0001dc0001dc000000000000)], .inr [(12,0x1dc0000001dc0001dc0001dc000000000000)], .inr [(12,0x1dc0001dc1dc1dc1dc0001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(6,0x1dc0001dc0001dc)], .inr [(7,0x1dc0001dc0001dc1dc)], .inl 463, .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inl 463, .inl 463, .inr [(30,0x1dc0000001dc1dc1dc1dc0001dc0000000000000000001dc0001dc0001dc0000000000000000000001dc000)], .inr [(24,0x1dc0000001dc0001dc1dc0001dc0000000000000000001dc0001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc1dc0001dc0000000000000000001dc0001dc1dc000000000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0001dc0000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0001dc1dc0001dc0000000000001dc0001dc000000)], .inr [(19,0x1dc0001dc0001dc1dc0001dc0000000000001dc1dc0001dc000000)], .inr [(20,0x1dc0001dc1dc0001dc1dc0001dc0000000000000000000000001dc000)], .inr [(18,0x1dc0001dc0001dc1dc0001dc0000000000000001dc0000001dc)], .inr [(19,0x1dc0001dc0001dc1dc0001dc0000000000000001dc0001dc0001dc)], .inl 463, .inr [(18,0x1dc1dc0001dc1dc0001dc0000000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc1dc1dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc0001dc0001dc000000000000)], .inr [(12,0x1dc0000001dc0001dc0001dc000000000000)], .inr [(12,0x1dc0001dc1dc1dc1dc0001dc000000000000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(7,0x1dc0001dc1dc1dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inl 463,
  .inl 463,
  .inr [.inr [(24,0x1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc1dc1dc0000001dc0000000000000001dc0000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc1dc1dc0000001dc0000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc1dc1dc0000001dc0000000000001dc0000001dc000000)], .inr [(20,0x1dc0001dc1dc1dc0000001dc0000000000001dc0001dc0001dc000000)], .inr [(19,0x1dc0001dc1dc1dc1dc0000001dc0000000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc1dc0000001dc0000000000001dc0000001dc)], .inr [(18,0x1dc0001dc1dc1dc0000001dc0000000000001dc0001dc0001dc)], .inl 463, .inr [(17,0x1dc1dc1dc1dc0000001dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc1dc1dc0001dc0000000000000000001dc)], .inr [(15,0x1dc1dc1dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000001dc1dc0000001dc000000000000)], .inr [(12,0x1dc0000001dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(6,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inr [.inl 463, .inr [(17,0x1dc0001dc0001dc1dc0000001dc000000000000000000000)], .inr [(16,0x1dc1dc0000001dc1dc0000001dc0000000001dc0001dc000)], .inr [(17,0x1dc0001dc0001dc1dc0000001dc000000000000000000000)], .inr [(16,0x1dc0000001dc1dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000000001dc0000001dc000000000000)], .inr [(12,0x1dc0001dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0000001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(6,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000000000000001dc000)], .inr [(16,0x1dc0000001dc1dc0000001dc0000000001dc0001dc000)], .inr [(18,0x1dc0001dc0001dc1dc0000001dc0000000000000000000001dc)], .inr [(16,0x1dc0000001dc1dc0000001dc0000000000001dc0001dc)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc0000000000000001dc)], .inr [(15,0x1dc0001dc1dc0001dc0000000000000000001dc)], .inl 463, .inr [(12,0x1dc0000000001dc0000001dc000000000000)], .inr [(12,0x1dc0001dc1dc1dc0000001dc000000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(6,0x1dc0000001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(6,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(14,0x1dc1dc0001dc1dc0000001dc000000000000000)], .inr [(15,0x1dc1dc0001dc1dc0000001dc0000000000001dc000)], .inr [(16,0x1dc1dc0001dc1dc0000001dc000000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc1dc0001dc000000000000000000)], .inr [(12,0x1dc0001dc0001dc0000001dc000000000000)], .inr [(12,0x1dc0001dc0001dc0000001dc000000000000)], .inr [(7,0x1dc0001dc1dc000000)], .inr [(8,0x1dc0001dc1dc0001dc000)], .inr [(6,0x1dc1dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(6,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(14,0x1dc1dc0001dc1dc0000001dc000000000000000)], .inr [(13,0x1dc0001dc1dc0000001dc0000001dc0001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0000001dc0000000000001dc)], .inr [(12,0x1dc0001dc1dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(6,0x1dc1dc0001dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(15,0x1dc1dc0001dc1dc0000001dc0000000000001dc000)], .inr [(13,0x1dc1dc0001dc1dc0000001dc0000001dc0001dc)], .inl 463, .inr [(14,0x1dc0001dc1dc0000001dc0000000000001dc)], .inl 463, .inr [(12,0x1dc0001dc1dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc1dc1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463]])
private def part4 : List Nat × StartCommands :=
  ([5186, 5192, 5200, 5250, 5252, 5256],[.inr [.inr [(17,0x1dc1dc0001dc1dc0000001dc000000000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc1dc0001dc000000000000000000)], .inr [(12,0x1dc0001dc0001dc0000001dc000000000000)], .inr [(12,0x1dc0001dc0001dc0000001dc000000000000)], .inr [(12,0x1dc1dc1dc1dc1dc0000001dc000000000000)], .inr [(6,0x1dc1dc1dc000000)], .inr [(7,0x1dc1dc1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(8,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(15,0x1dc0001dc1dc0000001dc0000000000000001dc)], .inr [(12,0x1dc0001dc1dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc1dc1dc1dc0000001dc000000000)], .inr [(6,0x1dc1dc1dc000000)], .inr [(5,0x1dc1dc0001dc)], .inr [(7,0x1dc0000001dc0001dc)], .inl 463, .inr [(4,0x1dc1dc1dc)], .inr [(6,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(15,0x1dc0001dc1dc0000001dc0000000000000001dc)], .inl 463, .inr [(12,0x1dc0001dc1dc0001dc0000000000001dc)], .inl 463, .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc1dc1dc1dc0000001dc000000000)], .inr [(4,0x1dc1dc000)], .inr [(7,0x1dc1dc1dc0001dc000)], .inr [(6,0x1dc0000001dc000)], .inl 463, .inr [(4,0x1dc1dc1dc)], .inr [(6,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inl 463, .inr [(12,0x1dc0001dc0000001dc000000000000)], .inr [(12,0x1dc0001dc0000001dc000000000000)], .inr [(12,0x1dc1dc1dc1dc0000001dc000000000000)], .inr [(6,0x1dc1dc000000)], .inr [(7,0x1dc1dc0001dc000)], .inr [(6,0x1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc1dc)], .inr [(7,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5384, 5392, 5408],[.inr [.inl 463, .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(6,0x1dc0001dc1dc000000)], .inr [(7,0x1dc1dc0001dc000)], .inr [(4,0x1dc0001dc)], .inr [(5,0x1dc0001dc1dc)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc1dc1dc1dc0001dc000000000000)], .inr [(4,0x1dc1dc000)], .inr [(5,0x1dc1dc1dc000)], .inr [(6,0x1dc0001dc000)], .inr [(7,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inl 463,
  .inr [.inr [(6,0x1dc0001dc1dc000000)], .inr [(5,0x1dc0000001dc000)], .inr [(6,0x1dc0001dc0001dc000)], .inr [(5,0x1dc0000000001dc)], .inl 463, .inr [(3,0x1dc1dc)], .inr [(4,0x1dc0001dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(4,0x1dc000000000)], .inr [(7,0x1dc0001dc1dc0001dc000)], .inr [(4,0x1dc000000000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(3,0x1dc1dc)], .inr [(4,0x1dc0001dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc0001dc1dc000000)], .inr [(7,0x1dc0001dc1dc0001dc000)], .inr [(4,0x1dc1dc1dc000)], .inr [(5,0x1dc1dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inl 463]])
private def part6 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inr [.inr [(2,0x1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(2,0x1dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(3,0x1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inr [], .inl 463]])
private def part7 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 7176, 7184],[.inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463])
private def part8 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inl 463,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4420] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4420] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4420] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart312

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart370

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(83571793631232, [(28,0x803040140a800082900500a1000415001005100009420800504041124092048800812100204822001142010444444110800242804210900044120010a804102840040a084002484020911000224010084806020c8000541000148)]),
(110799991965059, [(30,0x202a02000a402002880010a1024015000045080009280400484004120a000450002112080244202010a040842480010500084120040a400082880008a1000425040009200802440400908040228000889020021401008300201504000520020144), (3,0x8d002003100200c20)]),
(45134128370692, [(29,0x8c801003100020c200023040002c080012880004a10004944020050800414102004904001220002482010114080044200810a0004424001105008040c0040a820002820200940240248c00090809022440008500202128000830020148)]),
(2979798222341, [(30,0xb200002c400013020004a801002900100a201001440004508400141002049000812200404820101140008448400111000844201010a080042402010300082881000a100042828000941000248008090800822408008500a02120800540020144), (1,0x80d00)]),
(26757850747401, [(30,0x8003200004c20000b02000ca804002900008a200022820140540010144004050440012810004900401210400482020112010044204010a08004240100a800042908000a0814025001009100402422000890040214050084808020c8000520004144), (1,0x2800d00)]),
(45857953090442, [(30,0x8003042008c080082880002a1001028201005400801440008504400122001048400112088004440801090010414102104900040c4000a800402900010a1010025000089200402440800908004224008085200021210008320001508000520400144), (4,0x8003400200c808003102000c20)]),
(9121095555598, [(30,0x103100800c204003040008c080012a00040a1080028200805080801280008490004120804045000090a100041440010480102a02000a400802884000a11000282001094200024802009120002280040890800214220084800420c2000520010144), (2,0x2803400800c80)]),
(38647695411986, [(30,0x13400008c400013080020c10000aa00002510000924008048840012100024820201140200448200109000241208090306002a02000a401002882000a1080028208009412002440900908040228080085020021200808310001502000522000144)]),
(4710237813912, [(23,0x100d000403200400510004142300050420012400084820201140040448010111000844200410a000440c0020a401002844000a080082500010908020228200084a00020c4000540008148)]),
(31142811146393, [(24,0x1003400020c80004310002051040014220005040011281000488024111020044202810314002900100a200102840100940004248100091200024210008a0008224008084800820c0400540008148)]),
(18340051228058, [(20,0x83400800c800013042000c0801014410004a020012200104481001090004414010104804040c0200a20010282080094020024410008a01002140400848080144)]),
(17705005322655, [(15,0x1000c1000829000024a008011400404480009108002414040104a00040c0400a808002882000a102002248000850400144)]),
(85262258083232, [(8,0x4014100204a0100112000244408010480202880008a08800244)]),
(11243230532130, [(6,0x414100084a0008122000445000088a0004214)]),
(934458754211, [(9,0x800504020122000845000211108004120800a4001024480008a1000214)]),
(62385653291300, [(11,0x4025409001280200490200122040044400090300082880800a080022500400850008150)]),
(70446493237541, [(9,0x2000540010124100048800410520002880100a080082280100848100150)]),
(27333755082921, [(8,0x80015001005040011280100414100104800240c0040a10008228)]),
(90439354090037, [(3,0x4c800801090010228)])]

private def part0 : List Nat × StartCommands :=
  ([4420, 4424, 4432, 4620, 4626, 4628],[.inr [.inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c18c)], .inr [(16,0x818c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c00000000018c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c00000000018c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(25,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c00000000000018c18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(35,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c00000018c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4644, 4648, 4674, 4676, 4680, 4688],[.inr [.inr [(36,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c00518c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c005000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c00000018c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c00018c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c00000000018c18c18c00518c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c00000000018c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c00018c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c00000000018c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00018c00018c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00000000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c00000000000000018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4752, 4768, 5132],[.inr [.inr [(25,0x18c18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(28,0x18c00018c18c18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c00000000018c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c00000000000000018c18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c00018c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c00000000000000000000018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c00000018c18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c00000000018c18c18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c00000000018c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c00000000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(23,0x18c00018c18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c00000000000018c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c00018c18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c00000018c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c00018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c005000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c00018c18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c000)], .inr [(18,0x18c00018c18c18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c00000000018c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5138, 5140, 5156, 5160, 5186, 5188],[.inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c00000000018c18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c00000000000018c18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(19,0x18c00000000000000000018c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c00000000000000018c18c18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000000000000018c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c00018c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c00000000018c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c00000000000018c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part5 : List Nat × StartCommands :=
  ([5280, 5380, 5384, 5392, 5440, 6184],[.inr [.inr [(16,0x18c00000000000018c00018c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00000000000000000018c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6288, 6304, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6416, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7200, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7424],[.inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4386] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4386] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4386] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4386] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4386] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4386] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4386] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4386] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4386] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4386] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4386] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4386] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart370

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart371

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(65979607586816, [(30,0x803040140a800082900400a201402840100a080082500010540000942010449004812200204840081208800450804111011044200090a100042200110480042a00040a100102829000920008244201088804021201808308001504000520004142)]),
(49227339728259, [(30,0x2003100200c200202a02000a40a002880010a10008250010054080014400045080009280400484800114001244202010a0010422800105200841200210300482880028a100042504000920080244040090820022200408500201504000520002142), (1,0x8d00)]),
(29370224772613, [(30,0x4028804009401001440004508008124002048800812100404820101140008448402111000844201010a0080422400105008040c0028a800082881020a10004282400092002024200208a000822208008500a021200208312201500080520202142), (7,0x80d00000b200002c40000b080004c080012a00400a40)]),
(63399414344456, [(30,0x1002880400a088002501000540001144120050840014080104a00801240400488000920800445008011080104280041088004414000904800840c0008a400202888010a11000250400092100224400209090022284000889000214c00084900020c), (5,0x20d000083200800c404002a00008a40)]),
(70738315858441, [(30,0xb02000ca804002900008a200022820004940010150004051015014090004a04001240100484100120808044804010a04004220100a800042900010a1200028205009400402440100908800222010085104021202008300141508000520100142), (3,0x800d008003200004c20)]),
(88285932722702, [(30,0x23020004a800302880040a108002820100940002150008050808012800084900041208240450010111000242840010510004120040a808002900200a210002844000a080202508000920080244002090800822201008508802120010831000148), (4,0x803402800c800103101000c10)]),
(4710242925720, [(30,0x413200040c400403080004a400042880840a0810014400105080011408800490200121000848201011200404440121108010428020105000440c0100a800082900200a108082502000910020228008088880021481008308001500020520020142), (1,0x100d00)]),
(31142811146393, [(30,0x1003400020c800043100010a800202900080a08000a50002051080014080044a040012201004841201110200442100108802040c1000a400402880040a0804025000109204002448000908100228110088802021200208300401500020520100142)]),
(75429290217887, [(30,0x82900008a2000128220005080101408040490900122008048404012082004508101122000428100105010041280010301002a08000a408002882000a1082028200109400802444000908004222800085100021200808310001502100520002142), (6,0x4003401000c404103081400c104003020008a80)]),
(85457678941600, [(26,0x13200004c101002900010a10010250020051080014090204a0200122200048210011200024440041108010428080104a0002a00200a400202880010a1000228208009208002440800908100222001085000820c)]),
(72815882736162, [(18,0x42a00200a10000a50200051000414080084a00081220008484001114000444840010890002888000a1100028200209080022280200832000142)]),
(88313420678307, [(23,0x1004c80000b100200c200032840080508001124008048800092100044820021110002422040105001041280010300402a04800a402002480010912004228040088801020c1000541000148)]),
(36129848301737, [(24,0x8003400010c200803022000a8000228200809400041500410502001128000444800211100084420041088100414100104800240c0400a800802900020a2008025008009100082280008888002142)]),
(15711982191146, [(17,0x800c10000aa000809400401500020508002140802048800092120004820401110100290004094100024401408a00082120200540002142)]),
(11041225544368, [(16,0x403401000c200403040004a10800250005054000412820004900101220040448008110841040c0040a08040248020090a000142)]),
(39353217011122, [(11,0x2000c1040015000104a000112100802840040a0800224200208a00802140200540010148)]),
(65226538320691, [(16,0xb400020c200083020010a10010150080050202012410004840201120040442002105000840c0010a8000224200208a0200142)]),
(32573214481588, [(19,0x1000c800043100200c1008028400025021001280008448040111000244280010520004120081030010282020094010022800208500082120020520200142)]),
(23182985855157, [(9,0x800c100023020020a10800144001044800810880042280080850004150)]),
(48791544698935, [(4,0x8030400204220008a20080250)]),
(3962941299907, [(5,0x100c2004030210005408001408200248)]),
(105768876519757, [(5,0x400c10004108800440c0100a40400242)]),
(98763950565981, [(3,0x4a100009408020150)]),
(32713587163365, [(3,0x100c10000a900008228)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4424, 4432, 4620, 4626, 4628],[.inr [.inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c18c)], .inr [(16,0x818c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c000000000000000)], .inr [(17,0x18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c000000)], .inr [(16,0x818c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4642, 4648, 4674, 4676, 4680, 4688],[.inr [.inr [(36,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c00518c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c005000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c00518c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4752, 4768, 5132],[.inr [.inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c18c000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c18c18c18c000000000000000000000000000000)], .inr [(24,0x18c18c18c18c18c18c18c000000000000000000000000)], .inr [(22,0x18c18c18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c000000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c18c18c005000000000000000000000000000)], .inr [(23,0x18c18c18c18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5186, 5188],[.inr [.inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x18c18c18c18c18c18c18c18c000000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(20,0x18c18c18c18c18c18c18c000000000000)], .inr [(17,0x18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x18c18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(19,0x18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c000)], .inr [(18,0x18c18c18c18c18c18c18c000000)], .inr [(15,0x18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5280, 5378, 5384, 5392, 5440, 6184],[.inr [.inr [(16,0x18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383])
private def part6 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6288, 6304, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6416, 6464, 6664, 6672, 6688, 6720],[.inl 383,
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7200, 7232, 7296],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part9 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4388] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4388] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4388] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4388] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4388] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4388] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4388] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4388] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4388] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4388] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4388] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4388] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart371

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart423

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(65532922796032, [(17,0x200c800202c000044900009220420484200114008244800411102003100080c200203040080c0800225012009200082448000540200144)]),
(3048102003203, [(15,0x1000c800803101000b00008128010048480011400203400200c410003040400c0800425002009100201500080522000144)]),
(107566846745604, [(10,0x928020049000112100404508000c800083100020c080802500900920020148)]),
(55585899840133, [(16,0xb200002c400801280020490008122000844840011120003401000c800083101000c2000230201009410002488000910200150)]),
(30242300373896, [(16,0x83200800c4000229004004a0001124008048801012100404448000c800103080010c1004030204009210001500800521000144)]),
(82706722462222, [(7,0x2004a000212402404500100c410003088000920010144)]),
(28461546117909, [(12,0x4012800804900081220100484020114040044800811100403400020c408002448000520100144)]),
(55022831933593, [(9,0x40488800121004045040011200104440040c800402501000910008148)]),
(108654083477919, [(4,0x829002004508000c40800144)]),
(49622216213667, [(4,0x2012200084500008c80004144)]),
(66741646012718, [(6,0x40012800084484000c801003041000940800144)]),
(63535536159571, [(3,0x4a408001120200144)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4420, 4424, 4432, 4620, 4626, 4628],[.inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(30,0x1a81a81a800019c19c18c18c18c18c18c18c18c18c000000000000000028028028028028028000000000)], .inr [(30,0x1a81a81a800019c19c18c18c18c18c18c18c18c18c000000000000000028028028028028028000000000)], .inr [(30,0x1a81a81a800019c19c19c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a800019c19c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a800019c19c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a800019c19c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x1a81a800000019c19c19c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x1a81a800000019c19c19c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x1a81a81a800000019c19c19c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000019c19c19c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000019c19c19c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800000019c19c19c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 399, .inl 399, .inl 399, .inr [(4,0x1a81a81a8)], .inr [(5,0x1a81a81a8)], .inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(30,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c000000000000000028028028028028028000000000)], .inr [(28,0x18c18c18c00018c18c18c18c18c18c18c18c000000000000000028028028028028028000000000)], .inr [(28,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c00000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c00018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c00018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [(30,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c000000000000000028028028028028028000000000)], .inr [(28,0x18c18c18c00018c18c18c18c18c18c18c18c000000000000000028028028028028028000000000)], .inr [(28,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c00018c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c00000018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c00000018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00000018c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 15,
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([4642, 4644, 4648, 4676, 4680, 4688],[.inl 15,
  .inl 15,
  .inl 15,
  .inr [.inr [(30,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x1a81a81a8)], .inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(28,0x1a81a81a818c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inr [(26,0x18c18c18c18c18c18c18c18c18c18c18c18c000000000000000000028028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4866, 4868, 4872, 4880, 4896, 4928],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(21,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(21,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x1a81a818c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(19,0x1a81a818c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(18,0x1a81a81a800018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x1a81a800018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 411, .inl 411, .inl 411, .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c00018c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c00018c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000000000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part4 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5156, 5160],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5252, 5256, 5264],[.inr [.inr [(16,0x18c18c00000018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c00000018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c00018c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5280, 6184, 6216, 6224, 6280, 6288],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6304, 6408, 6416, 6432, 6464, 6664],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7200, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4290] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4290] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4290] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart423

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart447

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(46886435030403, [(3,0x8004c00200c40100148)]),
(77009465148933, [(3,0x84c00020c41000248)]),
(9484555698708, [(3,0x24880100c40020148)])]

private def part0 : List Nat × StartCommands :=
  ([4290, 4292, 4296, 4362, 4364, 4370],[.inl 2,
  .inl 2,
  .inr [.inl 11, .inl 11, .inl 2, .inl 2, .inl 11, .inl 11, .inl 2, .inl 2, .inl 15, .inl 15, .inl 2, .inl 2, .inl 15, .inl 15, .inl 2, .inl 2, .inl 255, .inl 255, .inr [(21,0x18c18c18c18c18c18c18c18c18c18c18c10c10c02b02b028028028028028028)], .inl 2, .inl 95, .inl 2, .inl 27, .inl 27, .inl 2, .inl 2, .inl 27, .inl 27, .inl 2, .inl 2, .inl 255, .inl 255, .inl 383, .inl 2, .inl 95, .inl 2, .inl 383, .inl 2, .inl 95, .inl 2, .inl 383, .inl 383, .inl 2, .inl 95, .inl 2, .inl 383],
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4372, 4386, 4388, 4418, 4420, 4424],[.inl 11,
  .inl 11,
  .inl 11,
  .inl 14,
  .inl 14,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 18, .inl 18, .inl 255, .inl 255, .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c00000001b01b01b01b01b01b01b01b01b01b)], .inl 98, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14, .inl 383, .inl 98, .inl 14, .inl 14, .inl 383, .inl 383, .inl 98, .inl 98, .inl 383, .inl 14, .inl 14, .inl 14, .inl 14, .inl 14]])
private def part2 : List Nat × StartCommands :=
  ([4618, 4620, 4626, 4628, 4642, 4644],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4866, 4868, 4872],[.inl 18,
  .inl 18,
  .inr [.inl 255, .inl 255, .inr [(23,0x18c18c18c18c18c18c18c18c18c18c18c00010f01f01f01f01f01f01f01f01f01f01f)], .inl 98, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18, .inl 383, .inl 98, .inl 383, .inl 383, .inl 98, .inl 98, .inl 18, .inl 18, .inl 383, .inl 18, .inl 18, .inl 18, .inl 18, .inl 18],
  .inl 255,
  .inl 255,
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 30, .inl 30, .inr [(13,0x18c18c18c18c18c18c18c18c18c18c18c10c10c)], .inl 255, .inl 255, .inl 255, .inl 255, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 255, .inl 383, .inl 383, .inl 255, .inl 255, .inl 255, .inl 383, .inl 255]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5130, 5132, 5138],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 30, .inl 30, .inl 30, .inl 255, .inl 255, .inl 258, .inl 258, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 98,
  .inl 98,
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5140, 5154, 5156, 5186, 5188, 5192],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 30,
  .inl 30,
  .inr [.inl 255, .inl 255, .inl 383, .inl 98, .inl 383, .inl 383, .inl 98, .inl 98, .inl 30, .inl 30, .inl 30, .inl 30, .inl 383, .inl 30, .inl 30, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5312, 6216, 6280],[.inl 255,
  .inl 255,
  .inl 267,
  .inl 98,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inl 98,
  .inl 383,
  .inl 383,
  .inl 98,
  .inl 98,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inl 383,
  .inl 98,
  .inl 98,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7200, 7232, 7296],[.inl 98,
  .inl 98,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [40, 80, 640, 1280, 4272] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [40, 80, 640, 1280, 4272] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [40, 80, 640, 1280, 4272] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart447

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H1_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 576, 4418], [10, 20, 160, 576, 5408], [10, 20, 160, 576, 6464], [10, 20, 160, 2112, 6664], [10, 36, 80, 640, 4242], [10, 36, 80, 640, 4392], [10, 36, 144, 320, 4744], [10, 36, 144, 576, 4292], [10, 36, 144, 768, 6216], [10, 36, 144, 2560, 4420], [10, 48, 192, 768, 4386], [10, 48, 192, 768, 4388], [10, 48, 640, 1280, 4290], [40, 80, 640, 1280, 4272]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart18.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart27.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart33.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart63.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart96.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart103.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart164.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart182.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart275.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart312.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart370.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart371.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart423.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart447.tail
