import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart71

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(97155217074694, [(30,0x2002480100910900222000885030020a0008520000944000250410013000084880401210100482004114040044802011100c0424004108900040c1080c800203101800c202002c00080a40080250008092004824402808c0200224080084810020c), (4,0xc03200600c400023041010c08)]),
(28369383138186, [(30,0x802302008091020024200848c0010224000484801020a01005201801440008504008130100048800412100244821001140002424000908840841240010300403201100c200043040010a1000224800809101002304000891000222800084840420c), (3,0x200c80a003100400c10)]),
(8852510479770, [(30,0x13042000c0810424800408c00082240200888020214080084801420c0012508200930080048804010a0402424020108800241200410310003102000c200083040800b000102900200a20200250400092020024410008a0008224040084800420c), (3,0x2020d002003200100c40)]),
(29427004847276, [(30,0x200b200008c08020248082091000224220808c0008214002084820120a000251008014108084908001220100482010114000844440010c1000428400909200040c0020c801003082000c100802c00010a2020024800089104002300020889000212)]),
(57999951482290, [(30,0x2002420010890004214200484802020c080082800414810005100801420c0050410013000804880011210100482800114002044800410a001042410010880043100080a410002880200a11000250001092100023080008a00202240010888200212), (5,0x4c800083102000c10020302000c910)]),
(76588873945907, [(30,0x13040020c0800424400449081002300202888004214080083002014800025084001410080490040121000848201011400904484001110004430080109000441240010300803200100c120002c00200a400022880200920008224004088880020c), (2,0x2b400200c20)]),
(83434262463285, [(30,0xa4810109080102300200890001214002084800220c200051004014200045040801210004450024112020044402010c0080428008108a00041200210308003208800c202802c00200a40010284000891040023000408a0200222204084a00020c), (4,0x13200020c202003040008c08)]),
(20071101012023, [(30,0x20022202008501002120080828008148040051000094200204900201208800450008112080044480010c00084288001092000422100104820040c1000c800043102000c101002c00200a4000228802009420002480400910400228004088820020c), (6,0x43200800c400403080200c1009024400408c0)]),
(30898685970493, [(30,0x4103102000c20004302080092040024400089080022242000888008212040083000814800205081001410800488100121000448208010c020042820010310003200100c400402c02000a10800250200091080023002008a08402246000888800212), (1,0x40c80)]),
(94215013030848, [(29,0x80c400013080800c0801024204008c00082240200888000a0a004052004014200205040041240004484001112100044401010c0400428010108800441210010304003100020c20024304100091080023080008a04082241000888080212)]),
(54130064759748, [(27,0x20d000083081000920800a42004083002020a02005100101410200488004121040045008011100044300101090004422400104804040c0080c800023080008a1010025001009200202441000890800222000884800220c)]),
(88147133416389, [(30,0x200222004084820020c00048280801480010508040130090049024012210004840081208008450800111080043020410a0200422100104801040c0400c820003045000b00200284001094000824804008c01002281000890010222004084800820c), (6,0x1003400800c2020030200409101002420010890)]),
(72038145889222, [(14,0x230800409202002420020890010222080083010013001004900101220100310100092100024408008a0020222)]),
(85812427229896, [(16,0x200340020092000421400088280901240008482050112000842200210480403204000c20008250002091040023001008a0800212)]),
(14510993245001, [(9,0x4009080102300004890008144002050400092120002c00040940010224)]),
(12804125215307, [(11,0x2000d0000430800028900102140080504000930200049000091200203100080940002222)]),
(110110314936402, [(11,0x20d0000230200088c0020214004082800814110004c000410c00404240010910002230)]),
(50328503037012, [(3,0x29200041240004224)]),
(47092524984918, [(4,0x234010004c00008c40100248)]),
(9422422545118, [(3,0x10009202001300020430)]),
(79220079559008, [(5,0x40c0800814108004844000c40008248)]),
(11598570208098, [(3,0x103100200920100224)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4642, 4644, 4648, 4656],[.inr [.inr [(34,0x0)], .inr [(36,0x0)], .inr [(33,0x2c)], .inr [(33,0x2c)], .inl 31, .inl 31, .inr [(33,0x0)], .inl 31, .inl 31, .inr [(25,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(17,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 31, .inl 31, .inr [(7,0x0)], .inl 31, .inl 31, .inl 31, .inr [], .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inl 31, .inl 31, .inr [(34,0x0)], .inl 31, .inl 31, .inl 31, .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(17,0x0)], .inl 31, .inl 31, .inl 31, .inl 31, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 31, .inl 31, .inr [(7,0x0)], .inl 31, .inl 31, .inl 31, .inr [], .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x2c)], .inr [(34,0x2c)], .inl 31, .inr [(32,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x2c)], .inr [(33,0x2c)], .inl 31, .inl 31, .inr [(31,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x2c)], .inr [(33,0x2c)], .inl 31, .inl 31, .inl 31, .inr [(32,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4738, 4740, 4744],[.inr [.inl 31, .inl 31, .inl 31, .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inr [(30,0x0)], .inr [(30,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inl 31, .inr [(30,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31])
private def part2 : List Nat × StartCommands :=
  ([4752, 4800, 4868, 4872, 4880, 4896],[.inl 31,
  .inr [.inl 31, .inl 31, .inl 31, .inr [(30,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31,
  .inl 31])
private def part3 : List Nat × StartCommands :=
  ([5132, 5138, 5154, 5156, 5160, 5168],[.inr [.inr [(16,0x0)], .inr [(18,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inl 31, .inl 31, .inr [(14,0x0)], .inl 31, .inl 31, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inl 31, .inl 31, .inr [(6,0x0)], .inl 31, .inl 31, .inl 31, .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inl 31, .inl 31, .inr [(15,0x0)], .inl 31, .inl 31, .inl 31, .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 31, .inl 31, .inr [(6,0x0)], .inl 31, .inl 31, .inl 31, .inr [], .inr [], .inr [], .inl 31, .inl 31],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inl 31, .inr [(13,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inl 31, .inl 31, .inr [(11,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(13,0x0)], .inl 31, .inl 31, .inl 31, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inl 31, .inl 31, .inl 31, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inl 31, .inl 31, .inl 31, .inr [(10,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31])
private def part5 : List Nat × StartCommands :=
  ([5264, 5312, 5380, 5384, 5392, 5408],[.inl 31,
  .inr [.inl 31, .inl 31, .inl 31, .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31,
  .inl 31])
private def part6 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6288],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inl 31, .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31])
private def part7 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 7176, 7184],[.inr [.inl 31, .inl 31, .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inl 31,
  .inr [],
  .inr []])
private def part8 : List Nat × StartCommands :=
  ([7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inl 31,
  .inl 31])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 2560, 4418] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4418] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4418] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart71

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart92

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 7200] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 7200] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart92

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart110

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(61622457258760, [(9,0x800c400083082008a401002840010890001222010084800220c0040828)]),
(28814332709265, [(11,0x8c400083021400b000102900100a2008024804008c080022800048900082120020828)]),
(84482868133016, [(13,0x104c808103100200c200102c00004a400042880002a10020250008092001024200208880802120004830)]),
(18147241527323, [(9,0x20c800013080040b00400290010094000424201008c02802240200828)]),
(29425367591974, [(9,0x880c080082c00010a20010250000290802023000108a08002241000830)]),
(30962864988329, [(3,0x8c4080024200208a0)]),
(102515140282930, [(5,0x200c4040029008009080402280010890)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6280, 6288, 6304],[.inr [.inr [(4,0x0)], .inr [(2,0x1c)], .inr [(2,0x1c)], .inl 15, .inl 15, .inr [(2,0x0)], .inl 15, .inl 15],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x1c000)], .inr [(3,0x1c)], .inr [(3,0x1c)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15],
  .inr [.inr [(4,0x0)], .inr [(2,0x1c)], .inr [(2,0x0)], .inl 15, .inl 15, .inr [(2,0x1c)], .inl 15, .inl 15],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x1c)], .inr [(4,0x1c)], .inl 15, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x1c)], .inr [(3,0x1c01c)], .inl 15, .inl 15, .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x1c)], .inr [(3,0x1c01c)], .inl 15, .inl 15, .inl 15, .inr [(2,0x0)], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 15,
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([6688, 6720, 6912, 7176, 7200, 7232],[.inl 15,
  .inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inr []],
  .inl 15,
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([7296],[.inl 15])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 5392] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 5392] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 5392] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 5392] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 5392] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 5392] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart110

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart156

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(44779649013760, [(30,0x4248200091002024210008c0c002280004888408214242084810020c010052004014209005040081221020482200114001044444411081004284001088004414401104a0203101080c090002c0c010a80010282400094200024210008c0804222), (7,0x200d000803040100b004002a03000a404402881000a10)]),
(89205553291777, [(30,0x800248001091001423010008a0000a2200808500802120008830080148100051000094214005048001282200484800120800244420010c0100428200908804041409010480803200048c400803020040b000402a04000a0a0002420100888200212), (4,0x1b200800c200013020400b00)]),
(50926000375171, [(30,0x202a02800a200042840004920008244040890800822800908880482140004830000948000450810014110004a010092100104822021120800444000910a00043002010a008042280010520084124008c810803100020b000042500008908200222), (3,0x8d002003100200c20)]),
(90725070252808, [(30,0x10028801009102102281000888004214010484800220c1000510480142100050440014080104a010012206404840011140a0044200210c001042800410882004148080c8008031000c0c080242c00800a800402820200940080230008088a000212), (6,0x83400800c400083080020c08000ac02008a40)]),
(55406507330057, [(29,0x200c800013080200c10000b020002b000032a01000a40002288080092010024400108880102120400830010144000250800414100405020801221100484100120820044204010a00044220800c400042c00008a0811025040008c0010222)]),
(67493549417867, [(30,0x42a02000a4020028820009208002420040850000a12080083080120a0080520100142200050400094080804a0200122002048440011400044480011110120442020108880041420010484003100080a80200282080094200224200088c0840212), (5,0x20d000013100200c200803020080b00)]),
(77056740002318, [(30,0x4012a00080a20000a44100090800123000048a0042212004283002020a002852002094200404c008012820004880901140008444004110802043000090a100041440410480403200100c400043024000a0802025000209080102308000888880212), (6,0x2803400800c800103101000c100023020040b00)]),
(4716042205455, [(30,0x1244104090800823000048a0004222001085080020a0080510004141001050201213001004a000212202004840009140040448010111000244200090c02004280009088080414000904a0003200100a0800825010009080402300040888800212), (7,0x810d002003200200c102003020040b000012900090a20)]),
(18300219402641, [(30,0x102902000a10400248200090811023020008a0008212000483000820a0010510080141000250210013000404a00011220800484200120800845040010c000442810010488003201000c404403020040b010002a00010a0880025000088c0004222), (5,0x8c400203040400c080402c00002a80)]),
(20012405956761, [(30,0x1003400020c800043100080b000042a00080a400102880100a1010024404109080082280040888000a14020084800420c0008510020141200050204013000044a0004112001044400411084004220400c0a0002c00040a080402508000908020222)]),
(20582600779168, [(26,0x43100004c200013040400a800082900410a10080248008091002024200208c000420a02005101001222000482100112001044400411088004122000c800023100080c080802c08000a800022820040940010212)]),
(39445839632673, [(30,0x2003202800c080802900040a200842840400920000a440040908010230008085004420a080050800414088004c020012210004842001208208448200110800843008010a010041404010488003200008c080402c02000a8100024200208c0010212), (1,0x810d00)]),
(32171806033059, [(22,0x4013201000c400803080020c080012c00004a1000424820008c0020228080482800094801005100101420024482040114000844400410880043020200b000802420400888004212)]),
(28213657249317, [(8,0x103080004a10002230008082804014080204220800c80004230)]),
(92166251437094, [(22,0x2003403000c801003040080c084002900002a1040024800029080102140010828100148001050800414090004c0400121020045008010c004041404010480202a0c000908080212)]),
(27095776067886, [(6,0x403200100c1001012100084482001108100310)]),
(36991119201714, [(11,0x4c808003040008b000022481000520400144000448404012080804480081108080302)]),
(100798767838388, [(13,0x1000c80020248100091080023001108880802140010830004130000844808011080023108000a80800250)]),
(109004350325301, [(3,0x40048200211200042a0)]),
(3376000116285, [(6,0x103080080a1004023004008480801480800448)]),
(80136408239051, [(21,0x10c200012a00020a10000a4408009080042220080520200144080050400214080024c000210508004120008c810003100010a8000428200809402002420008888020212)]),
(53475467372750, [(13,0x100c208002c02100a400022220800850200212020052080014210004c000210880083102000c080042a0)]),
(82611890401879, [(3,0x400c200101300002230)])]

private def part0 : List Nat × StartCommands :=
  ([4626, 4642, 4656, 4674, 4688, 4738],[.inr [.inr [(34,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(35,0x0)], .inl 867, .inr [(29,0x0)], .inr [(29,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inl 867, .inl 867, .inl 867, .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inl 867, .inl 867, .inl 867, .inl 867, .inl 867, .inr [(11,0x0)], .inr [(11,0x0)], .inl 867, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 867, .inl 867, .inl 867, .inr [(5,0x0)], .inl 867, .inr [(5,0x0)], .inl 867, .inr [], .inr [], .inl 867, .inl 867, .inr [], .inl 867],
  .inr [.inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(34,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4768, 4800, 4866, 4880, 4896, 5138],[.inr [.inr [(34,0x0)], .inr [(32,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(26,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(28,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5140, 5154, 5160, 5168, 5186, 5188],[.inr [.inl 875, .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inr [(11,0x0)], .inr [(11,0x0)], .inl 875, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 875, .inl 875, .inl 875, .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 875, .inl 875, .inl 875, .inl 875, .inl 875],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5280],[.inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inr [.inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6672, 6688],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6720, 6784, 6912, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4620] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4620] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4620] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4620] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4620] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4620] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4620] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 320, 4620] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 320, 4620] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4620] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4620] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart156

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart169

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(35983555991552, [(5,0x200d000402880100a084002280004888)])]

private def part0 : List Nat × StartCommands :=
  ([6280, 6304, 6408, 6432, 6664, 6688],[.inr [.inr [], .inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inr [.inr [], .inr [(1,0x0)], .inr [(1,0x14)], .inl 7, .inl 7],
  .inl 867,
  .inl 867,
  .inr [.inr [], .inr [], .inr []],
  .inl 867])
private def part1 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7200, 7296, 7424],[.inr [.inl 7, .inl 7, .inr []],
  .inl 867,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 6224] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 6224] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 6224] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 6224] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart169

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart247

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(72267439904768, [(26,0x803400200c100082900100a20840282002094080024400809088142280004888008214042084810020c004052004014209005040041300820488200114001044400411081004282001088004414001104810040c)]),
(23936317445124, [(30,0x23400400c400083080008c10000b020004a401002882420a1020825000108c00402280402888004214010084810020c10028280801480012510080142001050400092810004880011210400450001111040044200810a0022422010105008040c)]),
(45646167255816, [(27,0x20d002003100020c208022900400a20001282004092024024408008a0001222001085004021200088304001441200508410141100050200412804004881801210040444080110800843000410a0010422080105000840c)]),
(9227002186249, [(25,0x800d000013080002c084002900008a2000228208009201802440200908080222004084810020c0080828010150004051000414100405022001300002488440121008044820010c01004281001088800414)]),
(45991097609098, [(25,0x200c808003102000c108023020020a20000a840008a08008248008091002023000088880012120010828040148020051000214100204c0000928100048800412108004442001108010414102104900040c)]),
(76555930428811, [(25,0x20d000013100200c200803020040a400042840002a0880024820008a0004222004085020020c080054002014804005088001410002502010128080048801012110004500011120080422200104802040c)]),
(61663535995406, [(24,0x803400800c800503101000c100102880040a10800282200094008024200808a0002212004283002020a0020520020142010050480013002004a0090114004044400810c00024284001051000412)]),
(101568193707160, [(28,0x413200040c400803080004a400042880010a1021028200029100102280020888000a14020084800120c04005201001440400508400141200450220013004004a01001220040448010111004044210110c0010428020105000440c)]),
(36030481833123, [(29,0x800d006013200200c200083020040a10202282080094002424828008c00202282000888000a14020084801020c0004828200150004052002014200205042001300080488002112000844400211081004300041088100414040104a00040c)]),
(79341485164069, [(20,0x1003100040c200013020040a200012840020910020242000a8c002020a200054001014101005020009281000488008121004044808011080044280009088010414)]),
(63238238845482, [(25,0x10c800403100080c10000a880080a10000a820400920800244080090800123008008a0010222000485080020c0100540008142008050400214088004a00081220040450200110a000422020104800240c)]),
(15463395079340, [(21,0x802c800103040008c080102900100a10400250008092020024420808c0000a220004828100150000251008214090004a080012200404500021112000428040104a00040c)]),
(6204920922414, [(23,0x100c800403042100c080012840400a08010244010090808023004008881002141000828042144000450801014105005020201280040484080114000844800411100804302001088100412)]),
(30394049481266, [(23,0x4c800803102000c108002880800a08002248000c91020024220008c004022800108500012120020540004148100051050014084004c00801280004484800114002044800410a2000412)]),
(12826326696755, [(14,0x803080020c08800290200891001224200028a0040212004082801015000804480101108004430002104800840c)]),
(55239949615669, [(15,0x800c100012880100a088002500010908010230000883080014400204a008012100104480101108020430800104800840c)]),
(10594790971447, [(3,0x20009401001440020448)]),
(109633773230904, [(20,0x4003080100c101003020010a400012880400a08200250200091010024210008a0002214001083000214400025021001280400450800112101044400110c0010414)]),
(39942331961529, [(5,0x8c8001029008009080401140040422)]),
(74243527444936, [(6,0x103200040c10008290020092004020c0004540)]),
(103462886325075, [(3,0x8009400041408200484)]),
(35814033663574, [(5,0x8c08040284004094002020a10004c0)]),
(20498758670935, [(4,0x425000025028001300002430)]),
(49892970345049, [(3,0x10094000814400024c0)]),
(57836200218730, [(3,0x1000c2020025000044c0)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inr [.inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5252, 5256],[.inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5380, 5384, 5392],[.inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6720, 7176],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part6 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4738] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4738] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4738] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4738] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4738] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4738] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4738] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4738] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4738] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart247

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart292

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 7232] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 7232] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart292

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart303

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(18438759306244, [(30,0x944020050800414100204a040012204004502001108020428008108804041402010302003408000c800083104000c200083020040a80080250080092300024200408c0480222008085204020c001052102014200084c02001288000489400114), (10,0x1003100020c20208250100092004022800908500402120400830400a0a0200520)]),
(70762645268998, [(30,0x202500100910120228000c85020020a00025400021480010504000940800848810411404004481021108010422200105100040c0080c804203100800c204003041000c080042a00080920004230808052200014200804c0200128002048a00010c), (3,0x100c801003100200c20)]),
(31351577619208, [(30,0x10248090091008024200408a00402120008830400144120050841014110005021001280400488200112020244200210c020041480210320003200100c082002a0008092000824202008c0002228400085180020c0400520400122200044820010c), (4,0x823200820c400083080002940)]),
(45858490493834, [(30,0xa00310048094020024206008a00012120020828040148020051000214100024a00081220800450004105100040c0100c808003080008c090002a0000892002024204008c1000222008085000420c004050820013000404a0080122080045008010c), (1,0x2200c80)]),
(21030593226123, [(30,0x201480400508000941000250203012808004884001140004448048110808042210810310003401000c402003041800940100248800090800223008008a0040222300085010020c240054008014820005080401281000488180114004044804010c), (8,0x83400004c402803080100910840228004085020020c0800540)]),
(57793809783310, [(30,0x42500200908010228000884801020c00808280021480080508080128024045040810c10004140080d000403202100c400403040010c080102a000809420002480008908800230200085020420c100054080014840004a0800122001044810010c), (4,0x2803400800c800103100800c20)]),
(63999485983504, [(30,0x80248000891010024202008a0400214100084810020c000252008014420004a0800114001044200210a0020422080105200040c0008d001003200800c200023044000c090002a01000908004214080083080015008005080081300400489002112), (4,0x13402000c80000b080002940)]),
(84734504708497, [(30,0x10020c002082808215000105100801410002502010128000444810010c0010428400105200040c0400d004003201000c400083080008c100403020200a8000424202008c01002280200888100214002083010214800084c0808122008045008010c), (8,0x203200008c40100308010094040024220008a00012140020848)]),
(82478813032601, [(30,0x431000089401002440400908010214000284800420c0008828004150208050480014080044a000210c040042200810300043100100c108002a001009400042488000908440222400085000820c002052008014200404c0002128040044880010c), (2,0x1003400120c80)]),
(98123897395615, [(22,0x8002500102908000a28042085000814800205108001422400488002112010044210010c040042208010520003100800c108002a000109400202300010888802142000845010010c)]),
(92477391470755, [(30,0xb1001009402202480010908100214002084800220c00208280009480080508080128008048808010c200040c0200d000023201000c204003041000c080402a0001094008024200208c080422880008890002148000540020114280044900010c), (2,0x2003401000c80)]),
(65536009179684, [(30,0x4a4800409100802420080850200212080083002020a002054000814404004a02001222000422080105000240c1000d000023101000c102003020200940010248001090802023002108a0800222001085200020c00404a0800114800044880210c), (2,0x2003200008940)]),
(18872119891493, [(24,0x4003200020910008242008082880015000405040021409000488010112020044200090c00104140040d008003102000c081002a0040094200024840008a001022204005404001284000450080112)]),
(1456542657574, [(27,0x800d004003200040940000a42000484800420a001050800414100105028001140080448040110820043080010a00403202000c100403020080a80400248800090810023040008a0040222400054100014210004a2000114)]),
(28042961754153, [(20,0x8003400004c80002244004082800414820005080041408004448002110801042200810500043040200940020248008090880022808008510001482000508400130)]),
(20590109635756, [(21,0x10d00000b20008092020024400025100801410008502800122004045040010a01103082000c1020024810208c0020150008052001014200084c0002114002044800410c)]),
(100749423084085, [(16,0xa48000485040020a0100508004112004044202010500023400800c208002502000908200222010054040014220004c1000112)]),
(73480887010742, [(18,0x203400010c400802440008908900150010044208010a00044140400c414003080020c1100025020009200042220020508008130100044802010c)]),
(35955755047736, [(12,0x800310080082800214400085081001140200428000908801031000088a0100150400050a000130)]),
(27166292707642, [(12,0x834010009202002140200502010122200045000091210004140020d000083100800c10040222)]),
(10799907723591, [(7,0x20083020015002005022000d001003200008922000130)]),
(76973384436424, [(15,0x400d0008024800208480011500040488040112002042800210890003404000c210003020100a8084022880004c2000114)]),
(65838376667723, [(8,0x4002440800510200140800244800810a00023200100940100128)]),
(62286560572877, [(3,0x105400100c80400250)]),
(97898684729552, [(9,0x80920004140801045008011088004300010d010003080100942000228)]),
(27188563284819, [(5,0x40092000114208004308000d00080310)]),
(2305218462043, [(3,0x10009200801088004142)]),
(28416681224797, [(3,0x40091000810c0008308)]),
(66015067312350, [(4,0x400248000454008010c0002320)]),
(55766135198946, [(6,0x424808005400400c801002280010508080112)]),
(37731450782949, [(3,0x20004300200c20008142)]),
(83917430365798, [(3,0x892040010c0200142)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4392, 4400],[.inr [.inr [(38,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000000000000000001dc1dc000000000000000000000)], .inr [(39,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc0000000001dc1dc0000000000000000001dc000)], .inr [(37,0x1dc1dc0000001dc0000000000000000000001dc0000000000000000001dc0000000001dc1dc0000000000000000001dc000)], .inr [(38,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc0000000001dc1dc0000000000000000001dc)], .inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000000001dc0000000001dc1dc0000000000000000001dc)], .inl 463, .inr [(39,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc0000000000001dc1dc000000000000)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc0000001dc000000)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc0000000001dc000000)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc0000001dc1dc000000)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc0000000001dc)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc0000000000001dc)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc0000000001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000000001dc000000000)], .inr [(29,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000000001dc)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000000001dc)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000000001dc)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000001dc0000000000000000000000000001dc000000000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0000000000001dc0000000000000000001dc000000)], .inr [(18,0x1dc0000000000001dc0000000000000000001dc000000)], .inr [(18,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inl 463, .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc0000000001dc000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc0001dc000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000000000000000000001dc1dc000000000000000000000)], .inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000000000000000000001dc1dc000000000000000000000)], .inr [(37,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000000000000000001dc000000000000)], .inr [(39,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000000000000000000001dc1dc000000000000)], .inr [(35,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000000000000000001dc000000)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000000000000001dc000000)], .inr [(35,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000000000000000001dc1dc000000)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000000000000000000001dc)], .inr [(32,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000000000000000001dc)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000000000000000000001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc000000000000000000000000000000000)], .inr [(29,0x1dc1dc0000000000001dc0000000000000000000000000001dc000000000000000000000000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc000000000000000000000000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc000000000000000000000000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc000000000000000000000000)], .inr [(22,0x1dc0000000000001dc0000000000000000000001dc000000000000)], .inr [(24,0x1dc0000000000001dc0000000000000000000000000001dc000000000000)], .inr [(20,0x1dc1dc0000000000001dc000000000000000000000000000000)], .inr [(17,0x1dc0000000000001dc0000000000000001dc000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(16,0x1dc0000000000001dc0000000000000000001dc)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc0000000001dc000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000000)], .inr [(37,0x1dc1dc0000001dc0000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000000)], .inr [(38,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(39,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000001dc000000)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000001dc000000)], .inr [(35,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(32,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(17,0x1dc0000000000001dc0000000000000001dc000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(18,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(16,0x1dc0000000000001dc0000000000000000001dc)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc0000000001dc000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(37,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000000)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(35,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(32,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc1dc)], .inl 463, .inl 463, .inr [(32,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(29,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000000000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000000000001dc0000000000000000000000001dc000000000)], .inr [(18,0x1dc0000000000001dc0000000000000000001dc000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(16,0x1dc0000000000001dc0000000000000000001dc)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inl 463, .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(34,0x1dc1dc0001dc0000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(37,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000000)], .inr [(33,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(33,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc1dc)], .inl 463, .inl 463, .inr [(30,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000000001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000000001dc0000000000000000000001dc000000000)], .inr [(18,0x1dc1dc0000000001dc000000000000000000000000000)], .inr [(17,0x1dc0000000001dc0000000000000000001dc000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000)], .inr [(15,0x1dc0000000001dc0000000000000000001dc)], .inr [(15,0x1dc0000000001dc0000000000000000001dc)], .inl 463, .inr [(14,0x1dc000000000000000000000000000000)], .inr [(14,0x1dc1dc0000001dc000000000000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(10,0x1dc0000001dc000000000)], .inr [(10,0x1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000)], .inr [(6,0x1dc000000)], .inr [(6,0x1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x1dc1dc0000001dc0000000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(34,0x1dc1dc0001dc0000000000000000001dc0000000000000001dc0000000000001dc1dc0000000000000001dc000)], .inr [(35,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc1dc000000000000)], .inr [(33,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(32,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(30,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(32,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000000001dc1dc)], .inl 463, .inl 463, .inr [(30,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000000000000000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(20,0x1dc0000000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000000001dc0000000000000000000000001dc000000000000)], .inr [(18,0x1dc1dc0000000001dc000000000000000000000000000)], .inr [(16,0x1dc0000000001dc0000000000000001dc000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000)], .inr [(14,0x1dc0000000001dc0000000000000001dc)], .inr [(16,0x1dc0000000001dc0000000000000000000001dc)], .inl 463, .inr [(13,0x1dc000000000000000000000000000)], .inr [(14,0x1dc1dc0000001dc000000000000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(10,0x1dc0000001dc000000000)], .inr [(10,0x1dc1dc0000001dc000000000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc000)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4418, 4424, 4432, 4620, 4626, 4628],[.inr [.inr [(37,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000000)], .inr [(35,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(32,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000001dc1dc000)], .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc1dc)], .inl 463, .inl 463, .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(29,0x1dc1dc0000000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(28,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000000000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000000000001dc0000000000000000000000001dc000000000)], .inr [(20,0x1dc1dc0000000000001dc000000000000000000000000000000)], .inr [(16,0x1dc0000000000001dc0000000000000001dc000)], .inr [(17,0x1dc0000000000001dc0000000000000000001dc000)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(15,0x1dc000000000000000000000000000000000)], .inr [(15,0x1dc1dc0000000001dc000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc0001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc0000000000001dc0000000000001dc)], .inl 463, .inr [(35,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000000)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(32,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000001dc1dc000)], .inr [(32,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(32,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000000001dc1dc)], .inl 463, .inl 463, .inr [(29,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(22,0x1dc0000000001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000000001dc0000000000000000000001dc000000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000)], .inr [(16,0x1dc0000000001dc0000000000000001dc000000)], .inr [(15,0x1dc0000000001dc0000000000000001dc000)], .inr [(17,0x1dc1dc0000000001dc000000000000000000000000)], .inr [(16,0x1dc0000000001dc0000000000000000000001dc)], .inl 463, .inr [(14,0x1dc000000000000000000000000000000)], .inr [(13,0x1dc1dc0000001dc000000000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(10,0x1dc0000001dc000000000)], .inr [(10,0x1dc1dc0000001dc000000000)], .inr [(6,0x1dc000000)], .inr [(5,0x1dc1dc)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(37,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc1dc000000000000)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(30,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(33,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000001dc1dc000000)], .inr [(32,0x1dc1dc0000000001dc0000000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inr [(31,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000001dc0000000000000001dc)], .inl 463, .inl 463, .inr [(29,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(27,0x1dc1dc0000000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc1dc0000001dc0000000000000000000000001dc0000000000000000001dc000)], .inr [(20,0x1dc0000000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000000001dc0000000000000000000000001dc000000000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000)], .inr [(14,0x1dc0000000001dc0000000000001dc000)], .inr [(17,0x1dc0000000001dc0000000000000000001dc000000)], .inr [(17,0x1dc1dc0000000001dc000000000000000000000000)], .inr [(15,0x1dc0000000001dc0000000000000000001dc)], .inl 463, .inr [(13,0x1dc000000000000000000000000000)], .inr [(13,0x1dc1dc0000001dc000000000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(12,0x1dc1dc0000000001dc000000000)], .inr [(10,0x1dc0000001dc000000000)], .inr [(10,0x1dc1dc0000001dc000000000)], .inr [(4,0x1dc)], .inr [(7,0x1dc0001dc000)], .inr [(6,0x1dc000000)], .inl 463, .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(35,0x1dc1dc0000000000000001dc0000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(35,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000000001dc0000001dc000)], .inr [(35,0x1dc1dc0000000000000001dc0000000000000000000000000000000000001dc0000000000000000001dc000000000)], .inr [(35,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000000001dc000000000)], .inr [(32,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000000001dc)], .inl 463, .inr [(26,0x1dc0000000000000001dc0000000000000000000000000000001dc000000000000)], .inr [(22,0x1dc1dc0000000000000001dc000000000000000000000000000000000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(21,0x1dc0000000000000001dc0000000000000000000000001dc000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inr [(20,0x1dc0000000000000001dc0000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inl 463,
  .inr [.inr [(36,0x1dc1dc0000000000000001dc0000000000000000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(35,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000001dc0000000001dc000)], .inr [(36,0x1dc1dc0000000000000001dc0000000000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inr [(35,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000001dc0000000000001dc)], .inl 463, .inl 463, .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(26,0x1dc0000000000000001dc0000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc1dc0000000000000001dc000000000000000000000000000000000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(21,0x1dc0000000000000001dc0000000000000000000000001dc000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inr [(20,0x1dc0000000000000001dc0000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4674, 4680, 4688],[.inr [.inr [(33,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(34,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000001dc0000000001dc)], .inl 463, .inr [(32,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000000000000001dc0000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000000000000001dc0000000000000000000000000000001dc000000000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(21,0x1dc0000000000000001dc0000000000000000000000001dc000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inr [(20,0x1dc0000000000000001dc0000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000001dc000000000)], .inr [(33,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000001dc)], .inl 463, .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000000001dc0000000000000000000000000001dc000000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0000000000000001dc0000000000000000000001dc)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000001dc0000000001dc)], .inr [(33,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000001dc0000000001dc)], .inl 463, .inl 463, .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000000000000001dc0000000000000000000000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000000000000001dc0000000000000000000000000001dc000000000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000001dc000000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0000000000000001dc0000000000000000000001dc)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(34,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(32,0x1dc1dc0000000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000000000000001dc0000000000000000000000000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000000000000001dc0000000000000000000000000000001dc000000000)], .inr [(22,0x1dc1dc0000000000000001dc000000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000001dc000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000000001dc000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inr [(20,0x1dc0000000000000001dc0000000000000000000000000001dc)], .inl 463, .inr [(18,0x1dc000000000000000000000000000000000000000000)], .inr [(18,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(25,0x1dc0000000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000000001dc0000000000000000000000000001dc000000000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000001dc000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000001dc000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc0000001dc)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inl 463, .inr [(33,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000000000000)], .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(30,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000001dc000)], .inr [(24,0x1dc0000000000000001dc0000000000000000000000001dc0000000001dc)], .inl 463, .inr [(25,0x1dc0000000000000001dc0000000000000000000000000001dc000000000000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0001dc0000000000000001dc0000000000000000001dc000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0000000000000001dc0000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4738, 4744, 4768, 4866, 4868, 4872],[.inl 463,
  .inl 463,
  .inr [.inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(31,0x1dc1dc0000000000001dc0000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(30,0x1dc1dc0000000001dc0000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(30,0x1dc1dc0000000001dc0000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(30,0x1dc1dc0000000001dc0000000000000000000000000000001dc0000000000000000000001dc000)], .inr [(24,0x1dc0000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000001dc0000000000000000000000000001dc000000000000)], .inr [(21,0x1dc1dc0000000000001dc000000000000000000000000000000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(20,0x1dc0000000000001dc0000000000000000000000001dc000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x1dc0000000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(25,0x1dc0000000000000001dc0000000000000000000000000001dc000000000000)], .inr [(22,0x1dc1dc0000000000000001dc000000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000001dc000000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(18,0x1dc0000000000000001dc0000000000000000000001dc)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(26,0x1dc0000000000000001dc0000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(26,0x1dc0000000000000001dc0000000000000000000000000000001dc000000000000)], .inr [(21,0x1dc1dc0000000000000001dc000000000000000000000000000000)], .inr [(19,0x1dc0000000000000001dc0000000000000000001dc000000)], .inr [(20,0x1dc0000000000000001dc0000000000000000000001dc000000)], .inr [(20,0x1dc1dc0000000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0000000000000001dc0000000000000000000001dc)], .inr [(19,0x1dc0000000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000000001dc000000000000000000000000)], .inr [(15,0x1dc1dc0000000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(13,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x1dc0000000000001dc0000000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000001dc0000000000000000000000000001dc000000000000)], .inr [(20,0x1dc1dc0000000000001dc000000000000000000000000000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(17,0x1dc000000000000000000000000000000000000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc0001dc000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5132, 5138, 5140],[.inr [.inr [(24,0x1dc0000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(25,0x1dc0000000000001dc0000000000000000000000000000001dc000000000000)], .inr [(20,0x1dc1dc0000000000001dc000000000000000000000000000000)], .inr [(18,0x1dc0000000000001dc0000000000000000001dc000000)], .inr [(20,0x1dc0000000000001dc0000000000000000000000001dc000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inr [(19,0x1dc0000000000001dc0000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(24,0x1dc0000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000001dc0000000000000000000000000001dc000000000000)], .inr [(21,0x1dc1dc0000000000001dc000000000000000000000000000000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(20,0x1dc0000000000001dc0000000000000000000000001dc000000)], .inr [(19,0x1dc1dc0000000000001dc000000000000000000000000000)], .inr [(17,0x1dc0000000000001dc0000000000000000000001dc)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(17,0x1dc1dc0000000001dc000000000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc0000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x1dc0000000000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(24,0x1dc0000000000001dc0000000000000000000000000001dc000000000000)], .inr [(20,0x1dc1dc0000000000001dc000000000000000000000000000000)], .inr [(18,0x1dc0000000000001dc0000000000000000001dc000000)], .inr [(19,0x1dc0000000000001dc0000000000000000000001dc000000)], .inr [(20,0x1dc1dc0000000000001dc000000000000000000000000000000)], .inr [(18,0x1dc0000000000001dc0000000000000000000000001dc)], .inr [(19,0x1dc0000000000001dc0000000000000000000000000001dc)], .inl 463, .inr [(16,0x1dc000000000000000000000000000000000000)], .inr [(16,0x1dc1dc0000000001dc000000000000000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(14,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc0000000001dc000000000000)], .inr [(12,0x1dc1dc0000000001dc000000000000)], .inr [(6,0x1dc000000)], .inr [(7,0x1dc0001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(17,0x1dc0000000000000001dc000000000000000000000)], .inr [(16,0x1dc0000000000000001dc000)], .inr [(17,0x1dc0000000000000001dc000000000000000000000)], .inr [(16,0x1dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc0000000000001dc000000000000000000000)], .inr [(14,0x1dc0000000000000001dc000000000000)], .inr [(12,0x1dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc000)], .inr [(7,0x1dc000000000)], .inr [(7,0x1dc)], .inl 463, .inr [(6,0x1dc000000000)], .inr [(4,0x1dc)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []],
  .inl 463,
  .inr [.inr [(18,0x1dc0000000000000001dc000000000000000000000000)], .inr [(16,0x1dc0000000000000001dc000)], .inr [(18,0x1dc0000000000000001dc000000000000000000000000)], .inr [(16,0x1dc0000000000000000001dc)], .inl 463, .inr [(15,0x0)], .inr [(15,0x1dc0000000000001dc000000000000000000000)], .inr [(14,0x1dc0000000000000001dc000000000000)], .inr [(12,0x1dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(6,0x0)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x0)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc000000000)], .inr [(3,0x0)], .inr [(4,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5192, 5200],[.inr [.inr [(14,0x1dc0000000000000001dc000000000000000)], .inr [(15,0x1dc0000000000000001dc000000000000000000)], .inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000001dc000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000000001dc)], .inl 463, .inr [(7,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(14,0x1dc0000000000000001dc000000000000000)], .inr [(13,0x1dc0000000000001dc)], .inl 463, .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc000000000)], .inr [(10,0x1dc0000000000001dc000000000)], .inr [(7,0x1dc000)], .inr [(6,0x1dc000000000)], .inr [(6,0x1dc)], .inl 463, .inr [(6,0x1dc000000000)], .inr [(3,0x1dc)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(15,0x1dc0000000000000001dc000000000000000000)], .inr [(13,0x1dc0000000000001dc)], .inl 463, .inr [(13,0x0)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc000000000)], .inr [(10,0x1dc0000000000001dc000000000)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(7,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(15,0x1dc000000000000000000000000000000000000)], .inr [(15,0x1dc1dc0000000000001dc000000000000000000000)], .inr [(14,0x1dc1dc0000000000000001dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(12,0x1dc0000000000001dc000000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(7,0x1dc000000000)], .inr [(8,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(13,0x1dc0000000000001dc000000000000000000)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc000000000)], .inr [(10,0x1dc0000000000001dc000000000)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc)], .inr [(7,0x1dc)], .inl 463, .inr [(5,0x1dc000000000)], .inr [(3,0x1dc)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inl 463, .inr [(13,0x0)], .inr [(13,0x1dc0000000000001dc000000000000000000)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(12,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc000000000)], .inr [(10,0x1dc0000000000001dc000000000)], .inr [(4,0x0)], .inr [(7,0x1dc0000001dc000)], .inr [(6,0x0)], .inl 463, .inr [(5,0x1dc000000000)], .inr [(2,0x0)], .inr [(3,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5250, 5256, 5280, 5378, 5380, 5384],[.inl 463,
  .inr [.inr [(12,0x1dc000000000000000000000000000)], .inr [(12,0x1dc000000000000000000000000000)], .inr [(10,0x0)], .inr [(10,0x1dc000000000000000000000000)], .inr [(10,0x1dc000000000000000000000000)], .inr [(6,0x1dc000000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(5,0x0)], .inr [(6,0x1dc000000000)], .inr [(3,0x1dc)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x1dc1dc0000000000001dc000000000000)], .inr [(12,0x1dc1dc0000000000001dc000000000000)], .inr [(10,0x1dc0000000001dc000000000000)], .inr [(10,0x1dc0000000001dc000000000000)], .inr [(10,0x1dc1dc0000000001dc000000000000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(4,0x1dc000000)], .inr [(5,0x1dc0000001dc)], .inl 463, .inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(3,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000000001dc)], .inl 463, .inr [(6,0x1dc1dc000000000)], .inr [(4,0x1dc)], .inr [(4,0x1dc)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x1dc000000000)], .inr [(5,0x1dc000)], .inr [(6,0x1dc000000000)], .inr [(5,0x1dc)], .inl 463, .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inl 463]])
private def part7 : List Nat × StartCommands :=
  ([5392, 5408, 5440, 6184, 6192, 6216],[.inr [.inr [(4,0x0)], .inr [(7,0x1dc0000001dc000)], .inr [(4,0x0)], .inr [(7,0x1dc0000000001dc)], .inl 463, .inr [(4,0x1dc000000)], .inr [(3,0x0)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(4,0x1dc000000)], .inr [(5,0x1dc0000001dc)], .inl 463, .inr [(6,0x1dc1dc000000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inr [(4,0x1dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc000000000)], .inr [(7,0x1dc0000000001dc)], .inl 463, .inr [(4,0x1dc1dc000000)], .inr [(3,0x1dc)], .inr [(3,0x1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(2,0x0)], .inl 463, .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6224, 6280, 6304, 6408, 6416, 6432],[.inr [.inl 463, .inr [(3,0x1dc000)], .inr [(2,0x0)], .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inl 463, .inr [], .inr [], .inl 463],
  .inr [.inl 463, .inr [], .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [], .inl 463]])
private def part9 : List Nat × StartCommands :=
  ([6464, 7176, 7184, 7200, 7232, 7296],[.inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 36, 144, 2560, 4292] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4292] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4292] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart303

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart310

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(629677282308, [(30,0x1003100020c2020825000508c00402280010850040212100082808014200105040801280004484110114080044208810a0820422001105008040c0800d02a002c02040a808002840a009400402484000908080222400085200020c0080520020142)]),
(105947013917830, [(26,0x803100200c2002025000048c002022800048500082120800828004141000250202012104104501001121000428004108900040c0020c102002c00810a80200284008092004024400808880202140800520100142)]),
(72074971917194, [(28,0x8003400800c40800308040494002023000408a00012120020828002141000450200813000024a02001140004422004105100040c0010c110002a00008a100222480800912020242400088802021410108320001481000510400142)]),
(20019023067920, [(28,0x413400100c40000b0800408c09002281000850400212002050200113020004a01001212000450004110a000422080105200040c0400d004002c04000a8010028410009400022440400908100222001085020020c0008510100142)]),
(5621475748241, [(25,0x8c4004025004408c0800228002084800820a0200540001142020050410013008404a0002114000844400410a000440c0040d010002a00100a1020024404008a0080222040085000820c0400520020144)]),
(3339340355737, [(30,0x1003400010c4000225010008a001021400088280041501000508800141200050204013001004a004012100804440041108400422020105002040c0100c120002c00100940004248100091200024204008a0440222400085010820c0010521100142)]),
(101950713237919, [(29,0x8c4001030820008c0000a280020850800142040050400213000104a00201210400450010112040044280010a0400422080105200040c0800c108002a00100a100042500200911000242001088804021400808308001483000510002142)]),
(55084511269282, [(30,0x403100200c2000225002008c0001228000285008020a0800508008141002050200213000044500011120200428080108802041420010308003400008c108002c00100a800402500040920800244002090800222804008882042140210831000144)]),
(4481803753763, [(26,0x2003080100940800230040085000120a000854002014202004a00021122800444004108a00041480010300803400080c100802c00100a80800248001091008024200108a2000222400085080020c8000522000142)]),
(17736355295784, [(19,0x200d0008030800088c0800228004085002014088004c0020121100045000110a00024140800b001002a0040091040024220008a10002222000830010142)]),
(72021276235817, [(26,0x80034000208a0100214000484801020a0010540800142001050200412100084500011120008444002110841042200810504003040400a820002840200940020248008091002024200208a04002140020830010142)]),
(29206619325612, [(10,0x20230020a50200211110004280008d008003040200b001002840800920002242)]),
(67383277785776, [(20,0x40030800048c0080214001054000114080104a00009210040448008111002044201010a00203040100b000402a00020a10040250010092008024201008a0400144)]),
(50253978257970, [(11,0x4008c00012120800828080142000448400811400104281000b000082280010520010144)]),
(52957964239667, [(14,0x234004008c001020a01004a00401210080448010110a0103408000b0001028408009400082280040888400144)]),
(91970509931061, [(11,0x408c000121401005080801210200444010110800842802010500023408000830400142)]),
(73480886879670, [(10,0x203400800c200802300004848020150000448401011400042a00008a12000148)]),
(47151428180023, [(9,0x2084800094200404c020011120004220020d01000284008092100020c)]),
(53730478908216, [(19,0x100d004003080800940000a3000088488001500010444800110820042800090880104141000c100802c02000a1001025040009100022280800850020148)]),
(107249169717447, [(3,0x80054000110a0002248)]),
(112157756525256, [(4,0x10034000204280008920200144)]),
(101022748658251, [(5,0x2000d00000930000244400810a0800340)]),
(101198365675742, [(3,0x40c200011420010340)]),
(64532834521954, [(3,0x20c201001110004142)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4420, 4424, 4620, 4626, 4628],[.inr [.inr [(33,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc0000001dc0000001dc)], .inl 463, .inr [(35,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc0000001dc1dc000000000)], .inr [(35,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc0000001dc000000000000)], .inr [(32,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000000001dc000000)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc0001dc1dc)], .inr [(30,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000000001dc)], .inr [(32,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0000001dc0001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc0001dc000)], .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc0001dc000)], .inr [(27,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(18,0x1dc0000001dc1dc0000001dc0000000000000001dc0000001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc0000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc000000000000)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000000001dc000000)], .inr [(16,0x1dc0001dc1dc1dc0000001dc0000000000000001dc1dc)], .inr [(14,0x1dc0001dc1dc0000001dc0000000000000001dc)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(13,0x1dc1dc1dc0000001dc000000000000)], .inl 463, .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(35,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(37,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc1dc0000001dc1dc000000000000)], .inr [(33,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc0001dc000000000)], .inr [(32,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0000001dc000000)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc0001dc000)], .inr [(30,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0000001dc)], .inr [(32,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc1dc0001dc0001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc1dc0000000000000000001dc0001dc1dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc0001dc1dc)], .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc1dc0000001dc0000000000000000000001dc1dc000000000000)], .inr [(18,0x1dc0001dc1dc1dc0000001dc0000000000000001dc000000000)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000000001dc000000)], .inr [(16,0x1dc0001dc1dc1dc0000001dc0000000000000001dc000)], .inr [(14,0x1dc0001dc1dc0000001dc0000000000000001dc)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(14,0x1dc1dc1dc0000001dc000000000000000)], .inl 463, .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(33,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0000001dc1dc000000000)], .inr [(31,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000001dc000000000)], .inr [(32,0x1dc0000001dc1dc0000001dc0000000000000001dc0001dc0000000000000001dc0000001dc0000001dc000000000)], .inr [(29,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0001dc1dc)], .inr [(30,0x1dc0000001dc1dc0000001dc0000000000000001dc0001dc0000000000000001dc0000001dc0001dc0001dc)], .inl 463, .inr [(26,0x1dc0000001dc1dc0000001dc0000000000000000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(26,0x1dc0000001dc1dc0001dc0000000000000001dc0001dc0000000000000000001dc0000001dc)], .inr [(26,0x1dc0000001dc1dc0001dc0000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(25,0x1dc0000001dc1dc0000001dc0000000000000001dc0001dc0000000000000000001dc000)], .inr [(18,0x1dc0000001dc0000001dc0000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc0000001dc0000000000000001dc1dc000000000)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000001dc000000000)], .inr [(16,0x1dc0001dc0000001dc0000000000000001dc000000000)], .inr [(14,0x1dc0001dc1dc0000001dc0000000000001dc000)], .inr [(14,0x1dc0001dc1dc0000001dc0000000000001dc1dc)], .inr [(14,0x1dc0001dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(11,0x1dc1dc0000001dc000000000)], .inl 463, .inr [(10,0x1dc1dc0001dc000000000000)], .inr [(10,0x1dc1dc0001dc000000000000)], .inr [(10,0x1dc0000001dc1dc0000001dc000000)], .inr [(10,0x1dc0000001dc1dc0000001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(33,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000000001dc000000000)], .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc1dc0001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000000001dc0001dc)], .inr [(30,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000000001dc1dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc1dc000000000000)], .inr [(22,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(35,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000001dc0000001dc0001dc000)], .inr [(34,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0000001dc0001dc000)], .inr [(33,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000001dc0001dc0001dc)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(32,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0000001dc1dc)], .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4642, 4648, 4674, 4676, 4680, 4688],[.inr [.inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000001dc0001dc1dc)], .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0001dc0001dc000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc1dc0000000000000000001dc0000001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0001dc000)], .inr [(30,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000001dc)], .inl 463, .inr [(23,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc000000000)], .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0001dc1dc)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000001dc0001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc1dc0000000000000000001dc0000001dc)], .inr [(30,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc1dc)], .inr [(15,0x1dc0001dc0001dc0000001dc0000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0001dc000)], .inr [(30,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000001dc)], .inl 463, .inr [(23,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc1dc000000000)], .inr [(22,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000000)], .inr [(19,0x1dc0001dc0001dc0000001dc0000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0001dc1dc)], .inl 463, .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc0000001dc0000000000000000000001dc000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(30,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc1dc0000000000000000001dc0001dc)], .inr [(30,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc1dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc1dc0000000000000000001dc0001dc1dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000001dc0001dc0001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inl 463, .inr [(20,0x1dc0000001dc0001dc0000001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(23,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000000)], .inr [(20,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(18,0x1dc0001dc0001dc0000001dc0000000000000000001dc000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc1dc)], .inr [(15,0x1dc0001dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4800, 4866],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc1dc0000000000000000000001dc000)], .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(15,0x1dc0001dc0001dc0000001dc0000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000000001dc1dc)], .inl 463, .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inr [(20,0x1dc0000001dc0001dc0001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0001dc0000000000000000000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc0001dc0000000000000000000001dc000000000000)], .inr [(19,0x1dc0001dc0001dc0001dc0000000000000000000001dc000000000)], .inr [(16,0x1dc0001dc1dc0001dc0001dc0000000000000001dc000)], .inr [(16,0x1dc0001dc1dc0001dc0001dc0000000000000001dc1dc)], .inr [(14,0x1dc0001dc0001dc0001dc0000000000000001dc)], .inr [(16,0x1dc0001dc0001dc0001dc0000000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000)], .inl 463, .inr [(13,0x1dc1dc0001dc1dc000000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc1dc0001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(4,0x1dc0001dc)], .inr [(6,0x1dc0001dc1dc1dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inl 463, .inr [(20,0x1dc0000001dc0001dc0001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0001dc0000000000000000000001dc1dc000000000000)], .inr [(20,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc000000000000)], .inr [(18,0x1dc0001dc0001dc0001dc0000000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc1dc)], .inr [(15,0x1dc0001dc0001dc0001dc0000000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0001dc0000000000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc1dc0001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([4868, 4872, 4928, 5132, 5138, 5140],[.inr [.inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc1dc000000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000000)], .inr [(19,0x1dc0001dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(15,0x1dc0001dc0001dc0000001dc0000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(20,0x1dc0000001dc1dc0000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc1dc0000001dc0000000000000000000001dc1dc000000000000)], .inr [(20,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc000000000000)], .inr [(18,0x1dc0001dc1dc0000001dc0000000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc1dc)], .inr [(15,0x1dc0001dc1dc0000001dc0000000000000000001dc)], .inr [(17,0x1dc0001dc1dc0000001dc0000000000000000001dc0001dc)], .inl 463, .inr [(14,0x1dc1dc1dc0000001dc000000000000000)], .inl 463, .inr [(13,0x1dc1dc1dc0001dc000000000000000000)], .inr [(13,0x1dc1dc1dc0001dc000000000000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(6,0x1dc0001dc000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(15,0x1dc0001dc0001dc0000001dc000000000000000000)], .inr [(13,0x1dc0001dc0001dc0000001dc000000000000)], .inr [(13,0x1dc0000001dc0000001dc0000000000001dc)], .inl 463, .inr [(12,0x1dc0001dc0001dc000000000000000)], .inr [(11,0x1dc0001dc0001dc000000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(17,0x1dc0001dc0001dc0000001dc0000000000000000001dc000)], .inr [(15,0x1dc0000001dc0000001dc0000000000000001dc000)], .inr [(15,0x1dc0001dc0001dc0000001dc0000000000000001dc)], .inr [(13,0x1dc0000001dc0000001dc0000000000001dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc0001dc000000000000000000)], .inr [(12,0x1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(10,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(6,0x1dc000000000000)], .inr [(4,0x1dc000000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5154, 5160, 5186, 5188, 5192, 5200],[.inr [.inr [(14,0x1dc1dc1dc0001dc0000001dc0000000000001dc)], .inr [(12,0x1dc1dc0001dc0000001dc000000000000)], .inr [(14,0x1dc1dc0001dc0000001dc0000000000001dc000)], .inr [(14,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(12,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0001dc000000000)], .inr [(4,0x1dc1dc000)], .inr [(6,0x1dc1dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(12,0x1dc1dc0001dc0000001dc000000000000)], .inr [(12,0x1dc1dc0001dc0000001dc0000000001dc)], .inr [(12,0x1dc0001dc0000001dc0000000000001dc)], .inl 463, .inr [(12,0x1dc0001dc0000001dc000000000000)], .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(8,0x1dc1dc1dc0000001dc000000)], .inr [(4,0x1dc1dc000)], .inr [(5,0x1dc1dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc)], .inr [(3,0x1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(13,0x1dc1dc0001dc0000001dc000000000000)], .inl 463, .inr [(12,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inl 463, .inr [(12,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(6,0x1dc1dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(7,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(11,0x1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(6,0x1dc1dc000000000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(12,0x1dc0001dc0000001dc000000000000)], .inl 463, .inr [(11,0x1dc0001dc0001dc000000000000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(8,0x1dc0000000000001dc000000)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000000)], .inl 463, .inr [(4,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5280, 5312, 5378],[.inl 463,
  .inr [.inr [(12,0x1dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc0000001dc000000000)], .inr [(6,0x1dc000000000)], .inr [(4,0x1dc000)], .inr [(6,0x1dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inl 463,
  .inr [.inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(8,0x1dc0000001dc000000000)], .inr [(8,0x1dc1dc1dc0001dc000000000)], .inr [(6,0x1dc000000000)], .inr [(2,0x1dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(8,0x1dc0000001dc000000000)], .inr [(4,0x1dc000000)], .inr [(4,0x1dc000)], .inr [(6,0x1dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(6,0x1dc0001dc000000000)], .inr [(4,0x1dc0001dc000)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5440, 6184, 6216, 6224],[.inr [.inr [(6,0x1dc0001dc000000000)], .inr [(4,0x1dc0001dc000)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(6,0x1dc0001dc000000000)], .inr [(4,0x1dc0001dc000)], .inr [(4,0x1dc0000001dc)], .inl 463, .inr [(3,0x1dc000)], .inr [(2,0x1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(4,0x1dc1dc000000)], .inr [(4,0x1dc0001dc000)], .inr [(6,0x1dc0001dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inr [(2,0x1dc)], .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6464, 7176],[.inl 463,
  .inr [.inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inl 463, .inl 463, .inl 463, .inr [], .inr []],
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463])
private def part8 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inl 463,
  .inr [],
  .inr [],
  .inl 463,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4400] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4400] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4400] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart310

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart346

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(65636002013184, [(25,0x400c201803040410a201002840100a0802025000109208002440080908800230000488810021200108280041300800488900121102048220011404904480800c400103080040c100303029000922000150)]),
(75121588491268, [(29,0x8c800043100020c208023040002c084002880004a10208250090092001023004008880042140100848000a0a20004c0020122000448400092080404508000c800083104000c200803040020c08080250090092008015000805201000c8)]),
(73153121388037, [(19,0x4c0804028800809400202480100908400230004085001820a00084c0008122008048200211220003401000c800083104000c200023020100941000248)]),
(39775055686033, [(26,0x23100080c101003021400b000402882000a100422821000920001244200090810023020008880082122000828100130000448880012101004822000c804003101000c200023041010c0880025004085202000c8)]),
(21718142552850, [(24,0x23100020c101003020002b004002880040a100402820010940008248020091000224220208c0900222001084840020a00024c0020122100048450012080204500010d0008032020009208000c8)]),
(9505896319508, [(29,0x40c80000b080002c102003021800a401002880010a100012820002920000a440080908080230000288804020a00804c02009220010484004120802045002011202003400040c802003104000c2004230208009400102480080540100148)]),
(15599859874968, [(25,0x20c800103100200c200802c00004a400042880010a1021028200029100202420040888800a140a0084801020a00404c0100122100048401011204003200100c404003082000c1100030240005400020c8)]),
(55017232531609, [(18,0x403200002c408003040080b00000a900010a084002480400908090222004085008020a0002484080120801045000411220003400400920008148)]),
(74883034336285, [(15,0x2000c200023040100c080082c00040a40000a140100848008122000248402012081004502000c2000830400085208000c8)]),
(19813834185119, [(8,0xb080020a40000a48040088800821408003400100c10004250)]),
(72087724777761, [(11,0x2800c800103080200b000012820800940000a4400c08c020022200084488000c10404250)]),
(28215121941538, [(6,0x1003020020b0002024800804820080c10100150)]),
(112155037926949, [(7,0x40c200082c0002091000223000103408000920100150)]),
(10862555699369, [(5,0x200c200803040800b000021300002150)]),
(65508990411054, [(4,0x83202000c200402120040340)]),
(12512201558603, [(3,0x808c01000c11000150)])]

private def part0 : List Nat × StartCommands :=
  ([4290, 4292, 4296, 4364, 4370, 4372],[.inl 863,
  .inl 863,
  .inr [.inl 11, .inl 11, .inl 11, .inl 11, .inl 11, .inl 863, .inl 863, .inr [(33,0x36c36c02802802802802800000000000036c36c01c01c01c01c01c)], .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 863, .inl 863, .inr [(26,0x36c36c028028028028028000000000000)], .inr [(25,0x388388028028028028028)], .inl 863, .inr [(23,0x388388028028028028028)], .inr [(23,0x388388028028028028028)], .inl 863, .inl 863, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 863, .inl 863, .inr [(15,0x0)], .inr [(15,0x0)], .inl 863, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inl 863, .inl 863, .inr [(4,0x0)], .inr [(4,0x0)], .inl 863, .inl 863, .inr [(5,0x0)], .inr [], .inr [], .inl 863, .inl 863, .inr []],
  .inl 11,
  .inl 11,
  .inl 11])
private def part1 : List Nat × StartCommands :=
  ([4386, 4392, 4418, 4420, 4424, 4432],[.inl 11,
  .inl 11,
  .inl 875,
  .inl 875,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(27,0x378378028028028028028000000000)], .inr [(27,0x378378028028028028028)], .inr [(27,0x378378028028028028028)], .inr [(25,0x378378028028028028028)], .inr [(25,0x378378028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inl 875, .inl 875, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 875, .inl 875, .inl 875, .inl 875, .inl 875],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 879, .inl 879, .inr [(27,0x37c37c028028028028028000000000)], .inr [(27,0x388388028028028028028)], .inr [(27,0x388388028028028028028)], .inr [(25,0x388388028028028028028)], .inr [(25,0x388388028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4648, 4674],[.inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 15,
  .inl 879])
private def part3 : List Nat × StartCommands :=
  ([4676, 4680, 4688, 4866, 4868, 4872],[.inl 879,
  .inr [.inr [(27,0x37c37c028028028028028)], .inr [(27,0x37c37c028028028028028)], .inr [(25,0x37c37c028028028028028)], .inr [(25,0x37c37c028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inl 879, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 879, .inl 879, .inr [(5,0x0)], .inl 879, .inl 879, .inl 879, .inl 879, .inl 879],
  .inr [.inr [(27,0x388388028028028028028)], .inr [(27,0x388388028028028028028)], .inr [(25,0x388388028028028028028)], .inr [(25,0x388388028028028028028)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inl 891, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inl 891, .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4880, 4896, 4928, 5132, 5138, 5140],[.inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inr [(15,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inl 891, .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 891, .inl 891, .inl 891, .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([5154, 5160, 5186, 5188, 5192, 5200],[.inl 27,
  .inl 27,
  .inl 891,
  .inl 891,
  .inr [.inr [(15,0x0)], .inl 891, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inl 891, .inl 891, .inl 891, .inl 891, .inr [(3,0x0)], .inl 891, .inl 891, .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5312, 6184, 6216],[.inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6224, 6280, 6336, 6408, 6416, 6432],[.inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6464, 6664, 6672, 6688, 6720, 6912],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 640, 1280, 4272] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 4272] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 4272] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart346

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart349

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(30451629924352, [(14,0x803040020a400402880100a1000825020009100142281000890001222240084810020c00104c00011240800488)]),
(88008865408257, [(18,0x83101000c200203040010a200202840008940400248009091000423010008a00082240002888020214020084800220c00208282001280080488)]),
(98496678632452, [(12,0x1003100020c200012900020a10008250080091000423001008a001022200028288001300200490)]),
(37955750679434, [(10,0x803202000c400102880010910020230005089000121200508280081300100488)]),
(22681118978449, [(10,0x102900100a2008024804008c0800228000485001021204008280021301000490)]),
(72829904374292, [(9,0x40c400403080800a404002500004920081224000288804020a00804c0)]),
(79397408750744, [(10,0x93200004a4002025000089200102442000850080212000483000220a04004a0)]),
(2488146830366, [(9,0x4a200102480002890800222008085080020a04004c00011280002490)]),
(2256011024799, [(5,0x1000c40008290080089010022200024a0)]),
(52929257210421, [(3,0x408c000220c0100490)]),
(5351967284024, [(3,0x20088800420c0008490)])]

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
  .inl 11,
  .inl 11])
private def part2 : List Nat × StartCommands :=
  ([5256, 5264, 5280, 5312, 6184, 6192],[.inr [.inr [(9,0x1801c000000000000000000)], .inr [(5,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x28000000000000)], .inl 11, .inl 11, .inl 11, .inl 15, .inl 15, .inl 15, .inl 11, .inl 11, .inl 11],
  .inr [.inr [(7,0x0)], .inr [(7,0x28028000000000000000)], .inr [(6,0x28000000000000000)], .inr [(6,0x28028000000000000)], .inr [(8,0x0)], .inr [(6,0x28000000000000)], .inr [(6,0x28000000000000)], .inr [(5,0x28000000)], .inr [(4,0x28028000028)], .inr [(4,0x28028000000)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(9,0x28000000000000000000000000)], .inr [(7,0x28028000000000000)], .inl 875, .inr [(4,0x28000000000)], .inr [(8,0x0)], .inr [(6,0x28000000000000)], .inr [(6,0x2837c000000000)], .inl 875, .inl 875, .inl 875, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(7,0x28000000000000000000)], .inr [(5,0x28000000000000)], .inr [(8,0x28000000000000000000000)], .inr [(6,0x28028000000000000)], .inr [(8,0x0)], .inr [(6,0x28000000000000)], .inr [(6,0x28000000000000)], .inr [(4,0x28000000)], .inr [(4,0x28028000028)], .inr [(5,0x28000000)], .inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inl 27],
  .inr [.inr [(1,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inr [(1,0x0)], .inr [(3,0x0)], .inr [(1,0x28)], .inr [(2,0x28)], .inl 27, .inl 27, .inl 27, .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6288, 6304, 6336],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inr [(3,0x0)], .inr [(1,0x28)], .inr [(2,0x28)], .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x28000)], .inr [(3,0x28000)], .inr [(2,0x28)], .inr [(2,0x28)], .inl 27, .inr [], .inr []],
  .inr [.inr [(3,0x28000)], .inr [(3,0x28000)], .inr [(2,0x28)], .inr [(2,0x28)], .inl 27, .inl 27, .inr []],
  .inr [.inr [(3,0x28000)], .inr [(3,0x28000)], .inr [(2,0x28)], .inr [(2,0x28028)], .inl 27, .inl 27, .inl 27]])
private def part4 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6672, 6688, 6720],[.inr [.inr [(3,0x28)], .inr [(3,0x28)], .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 27, .inr [(3,0x28028)], .inl 27, .inl 27, .inl 27, .inr []],
  .inr [.inl 27, .inl 27, .inl 27, .inl 27, .inl 27, .inr []],
  .inl 27,
  .inl 27,
  .inl 27])
private def part5 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7296],[.inl 27,
  .inl 27,
  .inl 27,
  .inl 27,
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 640, 1280, 4872] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 640, 1280, 4872] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 640, 1280, 4872] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 640, 1280, 4872] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 640, 1280, 4872] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 640, 1280, 4872] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 640, 1280, 4872] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 640, 1280, 4872] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart349

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart361

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(110628193437059, [(30,0x4015000025208001440004508040141200045020211208004440009108080428002109009042280210483002820010941000248020091010024201008a080022408008500201504000520020144800050801012480004880801121000288004092), (12,0x23400200c802003100080a808002902800a20004284002894000124800089080082280900890)]),
(41285835576324, [(30,0x4944028050800414102004900009208040450100112080044208010a000442400810880044140040a804002820200940240248802091200024201208a0010224020088802821202005401001480180508204128800049004012204004480800a2), (10,0x1003100020c200023040002c080012882024a1020825001408a08002240200520)]),
(29370224248325, [(30,0x200148200450840014108004a000812400404820101140008448400111000844203010a088042402010884004140008a80004282c000920020242002089008021402808482001502000520020144080850900212200104508081120800288800092), (11,0x80d00000b200002c40000b080004c082012a00400a4004028800809200602421100890)]),
(28215043533064, [(30,0x5024809029102002281000890400144020850801014110005021001280200490000920800445008011080104220009048082290002092000224400888a020022440008510802120200520004144020050a1001241000488100114040028a100092), (8,0x83100020c204002a02000a401002880080a101002820080940)]),
(107980898503562, [(30,0x4015001005200801440100508002141000450200092800044822001110200424001108801041410210490002a00500a401002500008920040244804090801022800108910402228000848440144100050804012803004880801141000288040092), (12,0x803202000c408003040008c080102880002a10010282000494001024800809100302420042890)]),
(26713281890830, [(30,0x8002500200908001228000289000a14800805080081280008490010114000242840010510104122000a4100028200809400202480210910008242011089080021402008480101502000520004142200049000412280004504001120800288080092), (10,0x803402800c800103100800c204003040008c084012a00080a200102842000a08)]),
(33339822192911, [(30,0x1012280020890020144002050800414081004a080012080404440101108200428040109200042202010500204121000a400082500800908800224004088802021200085210001440008508008128020049100012210004508001120200288002092), (10,0x2043400020c802003080200c102003020020a800412900010a200012441000908)]),
(42030730362384, [(30,0x2014100a05028009280800490800114000844800c110800a42810010904004144000a800042900040a0840025000209104002420020890080222001085080021220205400401480008510400128040049004012201004510021120020288002092), (11,0x4d000023020002a800082900002a08008250000891010024204008a01002240002520)]),
(4751045105817, [(30,0x202840140a080042480400908010228003054080014080044a0140124002044800c111001044210010880804140140a804002900040a080402500010922400244808090804022800208904402220020520100142004049000212204004480080a2), (5,0x400d000483200010c400242a00040a20)]),
(101267947688351, [(30,0x4003100040c205003040008a800082900400a100012820040920000a42002050800814100405020401208200450810112200042804010481002a01000a40820282020091000422280008510002122100520800144000850a0001240008450040092), (1,0x400c80)]),
(76455427683744, [(26,0x43100004c101002900002a08080248010091001022808005200801440008508008128200048210011200024440041108810428008109010041408010488002a00408a0880024420008a08001280008450020112)]),
(658741796003, [(30,0x13200200c200083020008a082002500010920020228080054001014800405040011240004482002111080042400410888004120100a802002900080a08400250080092008024220008a0010224400085040015000084880201144000288020092), (1,0x800d00)]),
(28418234239145, [(30,0x43040200c088002a00008a080022440080908002228200054000814404004820011120008444002110900042404010500104120400a80080290020094000424808009100082280008888080214080084800214220004a00201240020450008112), (3,0x2000d000023100200c20)]),
(94069348598062, [(22,0x403400100c808003020004a1010028200c0910002144004050410014090004a00401240200450002112008042820010880082a00008a08008248040085002014201004a0002122)]),
(65610536980913, [(17,0x2000d000603080200a40000a84040091002022400085400011409000490800120808042440010520002a04000a0800822210004a0002114)]),
(65754380979634, [(21,0x4c800083102000c101002880008920001244002054010014080104a000410a00202900040a0800424800089080082280010888080214080084808015001004a0004114)]),
(109757296116531, [(23,0x2d000803080020c088002900010a100022500008910000a28004054020014081004a002012401084820021140008448002111020042800210500022a00200a400082280040888004128)]),
(32573208376500, [(5,0x2a08004150100049008010a0008212)]),
(28866702934581, [(9,0x4c802003040200a10800250008050280010482002220100540800128)]),
(74973666908215, [(6,0x80304080044480010880082220020850040150)]),
(47951703587001, [(5,0x800c1080029001004440100540008128)]),
(92499789775042, [(3,0x10a400011501000212)]),
(54686004584518, [(3,0x8c100802900020540)]),
(5206324071371, [(5,0x10c2000825008005028001111000150)]),
(33129268564303, [(3,0x105020009110004214)]),
(3421524300245, [(3,0x8a200082440080448)])]

private def part0 : List Nat × StartCommands :=
  ([4242, 4258, 4370, 4372, 4386, 4388],[.inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4392, 4418, 4420, 4424, 4432, 4626],[.inr [.inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(18,0x18c000000000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(18,0x18c18c000000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(22,0x18c000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4644, 4648, 4674, 4676],[.inr [.inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(21,0x18c000000000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c003)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4688, 4738, 4752, 4768, 5138],[.inr [.inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(23,0x18c000000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(20,0x18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c003)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(26,0x18c18c000000000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(22,0x18c000000000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(21,0x18c000000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(27,0x18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(24,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5140, 5154, 5156, 5160, 5186, 5188],[.inr [.inr [(21,0x18c18c18c000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(18,0x18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c000000000)], .inr [(20,0x18c18c000000000000)], .inr [(19,0x18c18c000000000)], .inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c000000000)], .inr [(20,0x18c18c000000000000)], .inr [(17,0x18c000000000)], .inr [(19,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5264, 5280, 5378],[.inr [.inr [(19,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6288, 6304, 6408, 6416],[.inl 383,
  .inl 383,
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6432, 6464, 6664, 6672, 6688, 6720],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6784, 7176, 7184, 7200, 7232, 7296],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4236] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4236] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4236] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4236] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4236] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4236] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4236] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4236] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4236] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4236] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 192, 768, 4236] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4236] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4236] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart361

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart407

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6184, 6216, 6224, 6280, 6288, 6304],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part1 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7176, 7184, 7200],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([7232, 7296],[.inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5378] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5378] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5378] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5378] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5378] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5378] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart407

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart439

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(57602416858116, [(8,0x1010c002042800810880083100800a200102300010520060142)]),
(90727244794377, [(12,0x1308000ca8000090a04044221000c802003100100a1004428240008c00041440400508008130)]),
(100891517070218, [(9,0x10a8010010c02004240040c4040028804008c0400144104050a000130)]),
(55354664485779, [(13,0x10043000410a040042400210880043200800c401042881000a0a00023004005200021440100508040130)]),
(55405528613017, [(11,0x843080010a008042410010880023201000a2001228400205200401440400508010130)]),
(72800123804583, [(3,0x2c200400a20800144)]),
(63364772796585, [(4,0x80308001028400088c1000148)])]

private def part0 : List Nat × StartCommands :=
  ([4364, 4370, 4372, 4386, 4388, 4392],[.inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39])
private def part1 : List Nat × StartCommands :=
  ([4400, 4418, 4420, 4424, 4620, 4626],[.inr [.inr [(36,0x3403400003403418c00018c18c18c03403418c18c03403403403403400000000003403403406a06a00000000001e01e01e01e01e01e)], .inr [(36,0x340340000340341ea00019e19e19e03403418c18c03403403403403400000000003403403406a06a00000000001e01e01e01e01e01e)], .inr [(34,0x3403403403403418c18c18c18c18c03418c03403403403403400000000003403403406a06a00000000001e01e01e01e01e01e)], .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(27,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c03403404204204200000000003403403406a06a)], .inr [(27,0x1b41c20001b41b41ea18c18c18c18c18c18c18c18c03403404204204200000000003403403406a06a)], .inr [(25,0x18c18c18c18c18c18c18c18c18c18c18c18c03403404204204200000000003403403406a06a)], .inl 93, .inl 93, .inl 93, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39, .inl 383, .inl 383, .inl 39, .inl 39, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 39, .inl 39, .inl 39, .inl 39, .inl 39],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(30,0x18c18c00018c18c18c00018c18c18c18c18c18c18c05805805801e01e00000000001e01e01e06a06a000000000)], .inr [(31,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c05805804204200000000000004204204200000006a06a)], .inr [(30,0x1d81c20001c21c21ea18c18c18c18c18c18c18c18c18c18c05805804204200000000000004204204200000006a)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c05805804204200000000000004204204200000006a)], .inl 93, .inl 93, .inr [(26,0x18c18c00018c18c00018c18c18c18c18c18c18c18c058058058042042000000000000042042042)], .inr [(26,0x18c18c00018c18c00018c18c18c18c18c18c18c18c058058058042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x18c18c18c18c18c00018c18c18c18c18c18c18c18c18c18c058058042042)], .inr [(19,0x1d81c218c18c18c00018c18c18c18c18c18c18c18c18c18c058058042)], .inr [(17,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c058058042)], .inr [(19,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c058058058042042)], .inl 53, .inl 53, .inl 75, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(30,0x1d819e00019e19e1ea00019e18c18c18c18c18c18c05805805801e01e00000000001e01e01e06a06a000000000)], .inr [(30,0x1d81c20001c21c21ea19e19e19e18c18c18c18c18c18c18c05805804204200000000000004204204200000006a)], .inr [(31,0x1d81c20001c21c21ea19e19e19e18c18c18c18c18c18c18c05805804204200000000000004204204200000006a06a)], .inr [(28,0x1d81c20001c21c21ea19e19e18c18c18c18c18c18c05805804204200000000000004204204200000006a)], .inl 93, .inl 93, .inr [(26,0x1d81c20001c21c200019e19e18c18c18c18c18c18c058058058042042000000000000042042042)], .inr [(26,0x1d81c20001c21c200019e19e18c18c18c18c18c18c058058058042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1d81c21c21c21ea00019e19e19e18c18c18c18c18c18c18c058058042)], .inr [(20,0x1d81c21c21c21ea00019e19e19e18c18c18c18c18c18c18c058058042042)], .inr [(17,0x1d81c21c21ea00019e19e19e18c18c18c18c18c18c058058042)], .inr [(19,0x1d81c21c21ea00019e19e19e18c18c18c18c18c18c058058058042042)], .inl 53, .inl 53, .inl 75, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 401, .inl 401, .inl 401, .inr [(4,0x1c20001c21c2)], .inl 477, .inl 437, .inl 437, .inr [], .inl 437, .inl 459],
  .inr [.inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inr [(28,0x18c18c00018c18c18c18c18c18c18c18c18c05805805801e01e00000000001e01e01e06a06a000000000)], .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c05805804204200000000000004204204200000006a)], .inr [(28,0x1d81c20001c21c21ea18c18c18c18c18c18c18c18c05805804204200000000000004204204200006a06a)], .inr [(27,0x18c18c18c18c18c18c18c18c18c18c18c18c05805804204200000000000004204204200000006a06a)], .inl 93, .inl 93, .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c18c058058058042042000000000000042042042)], .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c18c058058058042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058058042)], .inr [(17,0x1d81c218c18c18c18c18c18c18c18c18c18c18c18c058058042)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c058058042042)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c058058058042042)], .inl 53, .inl 53, .inl 75, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 17,
  .inl 17])
private def part2 : List Nat × StartCommands :=
  ([4628, 4642, 4644, 4648, 4656, 4738],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inr [.inr [(27,0x1e01e00001e01e18c01e18c18c18c18c18c01e18c01e01e01e01e01e00000000001e01e01e06a06a)], .inr [(27,0x1e01e00001e01e1ea01e18c18c18c18c18c01e18c01e01e01e01e01e00001e00001e01e01e06a06a)], .inr [(25,0x1e01e01e01e01e18c18c18c18c18c01e18c01e01e01e01e01e00000000001e01e01e06a06a)], .inl 93, .inl 93, .inl 93, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17, .inl 383, .inl 17, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 17, .inl 383, .inl 383, .inl 17, .inl 17, .inl 17, .inl 17, .inl 17],
  .inr [.inl 93, .inl 93, .inl 93, .inr [(26,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c058058042042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(20,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c058058042042)], .inr [(19,0x1d81c218c18c18c18c18c18c18c18c18c18c18c18c18c18c058042042)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058042042)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058058042042042)], .inl 53, .inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4740, 4744, 4866, 4868, 4872, 4880],[.inr [.inl 93, .inl 93, .inl 93, .inr [(26,0x1d81c20001c21c218c18c18c18c18c18c18c18c18c058058042042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(19,0x1d81c21c21c21ea18c18c18c18c18c18c18c18c18c18c18c058042042)], .inr [(20,0x1d81c21c21c21ea18c18c18c18c18c18c18c18c18c18c18c058058042042)], .inr [(17,0x1d81c21c21ea18c18c18c18c18c18c18c18c18c18c058042042)], .inr [(19,0x1d81c21c21ea18c18c18c18c18c18c18c18c18c18c058058042042042)], .inl 53, .inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 477, .inl 437, .inl 437, .inr [], .inl 437, .inl 459],
  .inr [.inl 93, .inl 93, .inl 93, .inr [(24,0x18c18c18c18c18c18c18c18c18c18c18c18c058058042042042000000000000042042042)], .inl 53, .inl 53, .inl 53, .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c058042042)], .inr [(17,0x1d81c218c18c18c18c18c18c18c18c18c18c18c18c058042042)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c058058042042)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c058058042042042)], .inl 53, .inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 93,
  .inl 93,
  .inl 93,
  .inr [.inl 53, .inl 53, .inl 53, .inr [(18,0x6a06a06a06a00018c06a18c18c06a18c18c18c18c058058042042)], .inr [(18,0x6a06a06a06a06a18c06a18c18c06a18c18c18c18c058058042042)], .inr [(16,0x6a06a06a00018c06a18c18c06a18c18c18c058058042042)], .inr [(18,0x6a06a06a06a18c06a18c18c06a18c18c18c058058058042042042)], .inl 53, .inl 53, .inl 53, .inl 75, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 93, .inl 383, .inl 383, .inl 93, .inl 383, .inl 93, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93]])
private def part4 : List Nat × StartCommands :=
  ([4896, 5132, 5138, 5140, 5154, 5156],[.inr [.inl 53, .inl 53, .inl 53, .inr [(18,0x18c18c18c18c00018c18c18c18c18c18c18c18c18c058058042042)], .inr [(18,0x1d81c218c18c18c18c18c18c18c18c18c18c18c18c058058042042)], .inr [(16,0x18c18c18c00018c18c18c18c18c18c18c18c058058042042)], .inr [(18,0x18c18c18c18c18c18c18c18c18c18c18c18c058058058042042042)], .inl 53, .inl 53, .inl 53, .inl 75, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 53,
  .inl 53,
  .inl 53,
  .inr [.inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 437, .inl 459]])
private def part5 : List Nat × StartCommands :=
  ([5160, 5168, 5186, 5188, 5192, 5250],[.inr [.inl 53, .inl 53, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 53, .inl 53, .inl 53, .inl 75, .inl 75, .inl 75, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 53,
  .inl 53,
  .inl 53,
  .inl 75])
private def part6 : List Nat × StartCommands :=
  ([5252, 5256, 6184, 6192, 6216, 6280],[.inl 75,
  .inl 75,
  .inl 383,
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
  ([6688, 6784, 6912, 7176, 7184, 7200],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([7232, 7296],[.inl 383,
  .inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 160, 576, 1280, 4304] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4304] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4304] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart439

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart440

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(37125088091140, [(6,0x400130004043000810a20003202000a40800288)]),
(73543158113797, [(6,0x2130020043020010904003200800a10004282)]),
(64326886132233, [(6,0x1308000242810010880203200100a10004282)]),
(35756335734158, [(3,0x404c000090a0200284)])]

private def part0 : List Nat × StartCommands :=
  ([4620, 4626, 4628, 4642, 4644, 4648],[.inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17])
private def part1 : List Nat × StartCommands :=
  ([4656, 4738, 4740, 4744, 4752, 4868],[.inl 17,
  .inr [.inl 75, .inl 75, .inl 75, .inr [(30,0x18c18c00018c18c18c18c18c18c18c18c18c18c18c18c18c00003403403401e01e01e00000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inr [(25,0x1e01e01e01e04201e01e01e03403403418c03403401e01e18c18c01e01e01e01e01e01e01e)], .inr [(23,0x6a06a06a06a06a18c06a06a18c06a06a18c18c18c18c18c18c18c00003403401e01e)], .inr [(21,0x6a06a06a06a18c06a06a18c06a06a18c18c18c18c18c18c06a03403401e01e)], .inr [(21,0x6a06a06a06a18c06a06a18c06a06a18c18c18c18c18c18c00003403401e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inl 93, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93, .inl 93, .inl 383, .inl 93, .inl 93],
  .inr [.inl 75, .inl 75, .inr [(30,0x1b419e00019e19e18c18c18c18c18c18c18c18c18c18c18c00003403403401e01e01e00000000000001e01e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inr [(24,0x340340340341d818c18c18c03403403418c03403418c18c18c18c00003403403401e01e)], .inr [(21,0x1b419e19e1d818c18c18c18c18c18c18c18c18c18c18c18c00003403401e01e)], .inr [(21,0x1b419e19e1d818c18c18c18c18c18c18c18c18c18c18c18c00003403401e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inr [(16,0x1b419e19e1d818c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 459, .inl 401, .inl 401, .inr [], .inl 401, .inl 423],
  .inr [.inl 75, .inl 75, .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c00003403403401e01e01e00000003403401e01e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inr [(20,0x3403403418c18c18c03403403418c03418c18c18c00003403403401e01e)], .inr [(19,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c00003403401e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 75, .inl 75, .inr [(28,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c00003403403401e01e01e00000003403401e01e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inr [(20,0x3403403418c18c18c03403403418c03418c18c18c00003403403401e01e)], .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 75])
private def part2 : List Nat × StartCommands :=
  ([4872, 4880, 4896, 5132, 5138, 5140],[.inl 75,
  .inl 75,
  .inr [.inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inl 39, .inl 17, .inl 17, .inl 17, .inl 39, .inl 39, .inl 39, .inl 39, .inr [(14,0x3403403418c18c18c03403403403418c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 17,
  .inl 17,
  .inl 17])
private def part3 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5168, 5188, 5192],[.inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 17,
  .inl 17])
private def part4 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5264, 5312],[.inl 17,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39])
private def part5 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6288],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 39,
  .inl 39])
private def part6 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6664, 6672],[.inl 383,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 383,
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6688, 6784, 6912, 7176, 7184, 7200],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 39,
  .inl 39,
  .inl 39])
private def part8 : List Nat × StartCommands :=
  ([7232, 7296],[.inl 39,
  .inl 39])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 160, 576, 1280, 4418] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 160, 576, 1280, 4418] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 160, 576, 1280, 4418] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart440

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 2560, 4418], [10, 20, 160, 2560, 7200], [10, 36, 80, 640, 5392], [10, 36, 144, 320, 4620], [10, 36, 144, 320, 6224], [10, 36, 144, 768, 4738], [10, 36, 144, 768, 7232], [10, 36, 144, 2560, 4292], [10, 36, 144, 2560, 4400], [10, 36, 640, 1280, 4272], [10, 36, 640, 1280, 4872], [10, 48, 192, 768, 4236], [10, 48, 192, 768, 5378], [10, 160, 576, 1280, 4304], [10, 160, 576, 1280, 4418]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart71.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart92.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart110.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart156.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart169.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart247.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart292.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart303.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart310.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart346.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart349.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart361.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart407.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart439.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart440.tail
