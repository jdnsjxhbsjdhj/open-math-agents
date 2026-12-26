import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H1_R1

/-! Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart75

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(4075490224134, [(27,0x200c801803100008c104043020080940200248100089010022200088500082120020830002148000251000414104004c0042122010048400411404004481021108040424001108808040c3000c082002c00010a40048244)]),
(81214661270410, [(26,0x803202800c409003042008c08100250008091020024200808c0000a24000484800820c01005200801440018504008130042049000812200104840081208002424002104900040c0008c090202500080912020242)]),
(71066962336523, [(30,0x83400800c2040030400209104002302000890440222100084820020c080054002014804005080009409000490200122010048240011400044480081109080430800109180041280810310003400600c410003044000c080102c00200a40020242)]),
(12293779468812, [(30,0x13400004c80080310000cc10200248000491001024220008c000522410408500201500080520001144004050802114080204c000112400024880011208040450008112000444400210c100042400410880044120040c100022900020910800242)]),
(795198698509, [(30,0x103080002c100023022800920c0024400409080202300002890010214100084820020c002054004014400085080401410802502800124000848880012082004500009110010424200104801040c2000d000183021800b000402502000910100242), (1,0x20c80)]),
(61936030614058, [(28,0x1003400100c400043080800c100802500400920100242210089001022200048500012120080830080148082050800214084004c00081220002484800120810044404011080024240080d010003100100c080202c00040941000244)]),
(74239190387117, [(30,0x803200200c400803040020c08001248100091040024200408c00082240080888800a14000484820095000025080009410040484040114010044200210c0040424200108800841200810308003400100c400203040080c0b0002500020910002242)]),
(86056154568114, [(30,0xb040080c08020250000892000524408009081002300010890010222001085002020c10005400041481000510080142080050410014084004c00201220004484040120802044800811080104240010c400103020080a410022500008910008242), (2,0x13200002c20)]),
(6220071359283, [(26,0xb400400c800803080020c080022480008910001242020088801015000805201001410080490040121004045002011210004440101108004430001104900040c0040d001403042000b000802900800942000242)]),
(82125718067255, [(30,0x43200800c400403080200c101002500020920800244002089020022200a084808020c044051000094200405020101300800450200111008044280010c0040424110104820040c0020d000043102000c101002c08000a400802500400910200242)]),
(59251762553017, [(27,0x20d002003200100c40002302001091010024200c08c02002240100888000a0c0020510004142002050420012400044880101208400444010110940043001010888004120100c401003022100b008002501000910800242)]),
(57299313074237, [(24,0x4003102000c2000430208009402002482000888800214040084800120c0010540008141002050200112408004881001211000450600112020043080010880403101000c080022c00010940040242)]),
(111739281908672, [(20,0x2003400080c4020130800029080802140080830004124000248800112100024820011121000444008110800441210010300023400090c100082902000940010244)]),
(50628055040712, [(22,0x10034000029400022220010850008212080083020014808005102001420040490000921000848200111400044480009110004442002108800841280010300043040008b00008250)]),
(27152021488457, [(13,0x488c001020c0002520008144100048800092100084500201120008430080108a0003400400c10020290)]),
(3998770842187, [(14,0x8003400800c08000a241000888020212000450402014080024c0100121080043020010881004120100c10040250)]),
(36336366079437, [(3,0x200d00004108a000340)]),
(47340552851667, [(6,0x1034000028c008012100804440021088200340)]),
(24502975449557, [(7,0x40c0800820c004049040012080204220010d00200304)]),
(63585199401558, [(13,0x8d00010250000283001013004004880101208010430400108900040c0008d000083040010c08020290)]),
(90195281723611, [(5,0x4050401014090004c00201030004340)]),
(72208303041117, [(3,0x1000c082002501000304)]),
(27014608229086, [(3,0x80c082001300020430)]),
(75660364258406, [(10,0x10302010094000114801004c0080124002044402010890003404000c41000304)]),
(55884466498919, [(3,0x100d000081300002310)]),
(62337558615666, [(3,0x40c080041440008304)])]

private def part0 : List Nat × StartCommands :=
  ([4674, 4676, 4688, 4738, 4740, 4752],[.inr [.inl 31, .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 31, .inl 31, .inr [(33,0x0)], .inr [(33,0x0)], .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inl 31,
  .inr [.inl 800, .inl 800, .inr [(32,0x0)], .inr [(25,0x0)], .inl 800, .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inl 800, .inl 800, .inl 800, .inr [(17,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inl 800, .inr [(12,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inl 800, .inr [(7,0x0)], .inl 800, .inl 800, .inl 800, .inr [(4,0x0)], .inr [], .inl 800, .inr [], .inr [], .inl 800, .inl 800]])
private def part1 : List Nat × StartCommands :=
  ([4800, 4866, 4868, 4880, 4928, 5132],[.inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5138, 5154, 5156, 5168, 5186, 5188],[.inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5252, 5256, 5264],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5440, 6192, 6216, 6224, 6280, 6288],[.inr [.inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 7176],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7184, 7200, 7232, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4648] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4648] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4648] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart75

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart90

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7296],[.inr [],
  .inl 768,
  .inr [],
  .inl 31])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 6464] tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 6464] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 6464] tables [part0] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  obtain rfl := List.mem_singleton.mp hm
  exact check0

end E19InsideThirteenFourCheckedPart90

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(29489565442048, [(20,0x803400800c200803040800c088002900100a2004028400809400042482000910020242040084800420c0800828004150080050424012800044908000c40020302)]),
(92179812902145, [(20,0x83100006c081002c00400a400042880002a100022500010910080212108883000820a0200520400144140050401012400803400200c800103100200c10080302)]),
(49145627823108, [(21,0x20c200123040082c082002c00004a4080828408209402002480800910200242010084840020a0200520000944020050800414102004900800d020003200020c40008302)]),
(23803947178245, [(21,0x40d000103100040c10000b022000a4004028800c0940020248004091004024200208280101502040510800142104050480014080804c002012810003401000c80002302)]),
(75750516538128, [(20,0x13400100c408003080008c08800ac01000a400042840004920002244006084800820c0020828000948020051000513000024a020012401003200040c11000302)]),
(45850926659737, [(22,0x1003400028c101002c00100a4002028800089404002480400908080212004083000220a0010540400142200050480014081004c000112800204900800d010003100040c10010302)]),
(54220207986074, [(15,0x100c408003080004c108003020400b000042880400910000a420080830002150000451001013010004a04000c40808304)]),
(30641371236767, [(19,0x400c401103080200c100802c00020a401002882800a10000a42000484820020c0020520800142040050400213004004a001012408003408000c40200304)]),
(94710774695075, [(12,0x2003400002c400012840010920004244020084801020c000482802014200044900200d00400310)]),
(27363784875046, [(16,0x1003040080c080082c00002a104002500002908010212001083080020a0010540020142001050208012402003400800c80800304)]),
(97313575055912, [(10,0x23100200c200402c00008a40050244010090880020c00805020800d00040304)]),
(106300755265577, [(16,0x8003400008c400803080200c080082900010a1002025000089100402122000540004142001050200213000204900020c40004304)]),
(4455124414766, [(5,0x10a2001024404005401001481000320)]),
(1523820042295, [(3,0x40094000814808004c0)]),
(38605502153416, [(7,0x100c20200284020092001115002003201000c40004304)]),
(15266918011093, [(6,0xb080010a1010024804009080081408008320)]),
(56849856876890, [(3,0x809200801300040310)]),
(57911496260450, [(5,0x20092020014200045020011280010310)]),
(71286074772580, [(3,0x40a200081421000310)]),
(46261281117418, [(3,0x409200081420200304)])]

private def part0 : List Nat × StartCommands :=
  ([4866, 4868, 4880, 4896, 4928, 5132],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5186],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7])
private def part2 : List Nat × StartCommands :=
  ([5188, 5192, 5250, 5252, 5264, 5280],[.inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inr [.inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 871, .inl 871, .inl 871, .inl 871, .inl 871, .inr [(8,0x0)], .inr [(8,0x0)], .inl 871, .inr [(5,0x0)], .inr [(4,0x0)], .inl 871, .inl 871, .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 871, .inl 871, .inl 871, .inl 871]])
private def part3 : List Nat × StartCommands :=
  ([5312, 5378, 5380, 5384, 5392, 5408],[.inr [.inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5440, 6184, 6192, 6216, 6408, 6416],[.inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6432, 6464, 6672, 6688, 6720, 6912],[.inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7232, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 80, 2176, 4744] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 4744] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 4744] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart136

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart141

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([6416, 6464, 6672, 6720, 6912, 7184],[.inr [.inr [], .inl 7],
  .inl 863,
  .inr [.inr [], .inr []],
  .inl 863,
  .inr [.inl 7, .inl 7],
  .inl 7])
private def part1 : List Nat × StartCommands :=
  ([7232, 7424],[.inl 7,
  .inl 7])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 2176, 6184] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 2176, 6184] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 2176, 6184] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 2176, 6184] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart141

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart157

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(44779649013760, [(30,0x402882100a08004248200091002024210008c04002280004888008214042084850020c0100520040142090050420812200204822001142010444004110810042800110500023200080c208003040008b000042a02000a200102841000920008244), (3,0x200d000803040100b00)]),
(71838833108225, [(30,0x13020400b004042880008a0800424400508c04002280002888020214020084802220c0020828280148100051050014110005020801212008482008114002044200210c010042801010500803202000c200803040040b000402a04000a10800248), (2,0x13200020c40)]),
(108317390514952, [(30,0xac00008a400102880400a0804024408408a04002220010850041212000883040014412005084001411000502004128040048801012100044502001120a0044200210c02004140200c800203080040c100042c00800a800802880008910022228), (3,0x20d002003100020c20)]),
(90590317382153, [(30,0x803200004c200803040202c08080ac0000ca804002900008a2000228208009201002440800908080222004084812020c0040510000942005050401014088004c00801221000484100120808045008011088004288000c800103080010b02000248), (1,0x800d00)]),
(49626488103051, [(30,0x2803081000c100803021000b000042a02000a40000a82200092040023020008a0000a12080083040020a0400508800141000250200113008004888001210004450001112012044240010512003048000b000102880048a101002481000910200228), (1,0x20d00)]),
(94638280583694, [(30,0x2003081000c100102c00004a800402900080a20800282000291008024200808a000221200828300081480080510000942010050401013002004a00401209200450004110802043000090a10004140400c110002c04000a810002840200910010228), (3,0xa00d002003200040c40)]),
(70425150502932, [(30,0x103040800c082002900400a20001282012092002024200208a008022200208500011482000510080141000450202013008024880041210010482020112008044200090c20004280040c801002c00200a800022880400a100102488000910084228), (2,0x13400040c40)]),
(62215182014748, [(30,0x83021000b000102a00080a20001282001092000424401008a0180214200084820020a0400520100144020050401014090004c004012210004820421120200444200110880242800110500083200080b000042a00008a220202480080910008228), (2,0x4083200800c10)]),
(3714393547806, [(30,0x4002c01000a400102820060920400244040290820023010028a0200214200084802020c2000828400942080050400814080204c000092808004840101141400448000911200044200410c001042820010508003204080c118002a00040920010244), (4,0xb200022c200103040100c08)]),
(30512308707617, [(24,0x43402000c802003100200b000802900200a20100248000291011024200408c0020214004083004420a0200508002112000843008010a01004144000c820003040008a201002840020920800228)]),
(45977641985573, [(24,0x83400040c200013020010a80000a90000492002024200088c0004222000285000120c008082800114201005024001220020484010112080044400090c00043200200b020002888000921000228)]),
(17859759243818, [(27,0x100c400203040002a80000a88050092024024200408c0010222000485004020a020052000814208004a000812200024848001208040450040112010044408010c00404140400c821003080600c100202c00200a20010228)]),
(72175491303986, [(26,0x4003400004c800803102000a20002248080090804022810008884002141000830400148100051010014084004c0084128010048280011400a044800410a08004140080c800203080200c100102880040a10004248)]),
(21636078132404, [(25,0x800d004003200014c400803040010a8000829020008c0204222001083001020a0800520002141080050200413000084a0008122000844808411104004300040c200103040010b020002a00040a10100228)]),
(29839513125429, [(14,0x203080008c08002290000292000424200408c00012140080828040144040048200211202004440800c20080288)]),
(65653370372920, [(13,0x2000c401003020200a80002230100083020020a020052000214404004a000412100404820800c10002228)]),
(9436584371129, [(9,0x20d000023020004828008144004048204011404004440040a10080228)]),
(99049736286911, [(3,0x1000c400012a00200248)]),
(24242208154560, [(10,0x13080002a40080222020085000092090004444000c800043040040a20800284)]),
(64341346224584, [(11,0x2040c080802a00040a20020230080051000412800404880040c202002880008920040228)]),
(35846705499083, [(4,0x830208004a00400b00200284)]),
(85911493454798, [(3,0x1004a00021110100248)]),
(84806948493647, [(5,0x20c0800429010005200800c20100284)]),
(28622840703581, [(3,0x1000c204000c20800284)])]

private def part0 : List Nat × StartCommands :=
  ([4648, 4676, 4680, 4740, 4744, 4768],[.inr [.inr [(34,0x370000014)], .inr [(34,0x378000014)], .inr [(33,0x378000014000)], .inr [(34,0x378000014)], .inl 7, .inr [(27,0x378)], .inl 875, .inr [(25,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x378000014000)], .inr [(35,0x378000014000)], .inl 867, .inl 867, .inl 7, .inr [(30,0x370)], .inl 867, .inr [(25,0x0)], .inr [(26,0x0)], .inl 867, .inl 867, .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inl 867, .inl 867, .inl 867, .inl 867, .inl 867, .inr [(9,0x370000000000000000000)], .inr [(11,0x0)], .inl 867, .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inl 867, .inl 867, .inl 867, .inr [(5,0x0)], .inl 867, .inr [(5,0x0)], .inl 867, .inr [], .inr [], .inl 867, .inl 867, .inr [], .inl 867],
  .inr [.inr [(35,0x378000014000)], .inr [(33,0x378000014000)], .inr [(34,0x378000014)], .inr [(32,0x378000014)], .inl 7, .inr [(27,0x378)], .inl 875, .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x378000014)], .inr [(34,0x378000014)], .inl 7, .inr [(30,0x378)], .inl 875, .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x378000014)], .inr [(32,0x378000014)], .inl 7, .inr [(27,0x378)], .inl 875, .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x378000014)], .inr [(32,0x378000014)], .inl 7, .inr [(27,0x378)], .inl 875, .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4800, 4868, 4872, 4896, 5132, 5140],[.inr [.inr [(34,0x378000014)], .inr [(32,0x378000014)], .inr [(32,0x378000014)], .inl 7, .inr [(27,0x378)], .inl 875, .inr [(23,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [(30,0x378)], .inl 875, .inr [(25,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(26,0x378000000000000000)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [(27,0x378)], .inl 875, .inr [(24,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inr [(27,0x378)], .inl 875, .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inl 7,
  .inr [.inl 875, .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([5154, 5160, 5168, 5186, 5188, 5192],[.inl 875,
  .inr [.inr [(20,0x0)], .inl 875, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inl 875, .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inl 875, .inr [(9,0x0)], .inr [(11,0x0)], .inl 875, .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inl 875, .inl 875, .inl 875, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inl 875, .inl 875, .inl 875, .inl 875, .inl 875],
  .inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5200, 5250, 5252, 5256, 5280, 5312],[.inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 6184],[.inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6336],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6664, 6688, 6720],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4626] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4626] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4626] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4626] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4626] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4626] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4626] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 320, 4626] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 320, 4626] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4626] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4626] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart157

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart163

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27187462969344, [(22,0x803400200c100402c01000a404402881000a108402820010920800244008090840023030008a000122210208501082121400830040148010050820812200203100080c20020302)]),
(2547740410371, [(21,0x1000c802003100200c20c002c02000a40a002880010a10001248000890810422201008504002120004830000948200051000114200204a04000c800803100800c21000302)]),
(108317390514952, [(20,0x83400800c400083080002b000022900400a2000128201009100102280004888004214000484800220c1000510080142100050200412804004880200c40020308)]),
(55406508902921, [(23,0x200c800013080200c10080b020202b004012900008a20002282008092020024400048c0080222004084810020c0080828010144000250801014081004c000112802004880800c40010308)]),
(5646020371851, [(21,0x20d000013100200c200803020080b008002900800a200042840010a0880024820008a0010214080083000120a0080520100142000250202012808004881000c40010302)]),
(103445017172494, [(21,0xa00d002003200040c404003040008c080902c00080a2080028202009080302280008848000a0c008082800a148008050800414080404c008012800503200100c40004302)]),
(44688498469265, [(20,0x203200008c400203040400c088002840008a08400248200090810023020008a0008212000483000820a001051000094084004c000112208003201000c20400302)]),
(61629661465108, [(24,0x13400040c400103040800c082002900400a200042840004a0804024800809084002300002888000a0c0100828001148002050800114080804c0008128000248800c0c800403100080c20040302)]),
(28602743206041, [(13,0x400d000083200080b000202900080a20040282040091010024200208a001021400085100401300008308)]),
(65696680796449, [(18,0x43402000c802003100800c080802c00200a40100a4400408c000122200808502002120010828080142001050200112810003200100c20002302)]),
(1825381328421, [(18,0x103080004c080402c00004a1000124800088c0004222000285002020a0002520001142010050200813010004880800c800043101000c20800302)]),
(707497001262, [(10,0x8003020400a0801024402008c0100214100082804214400084a00011221000320)]),
(24501357745712, [(11,0x1000c200403020400a400012841000a08004244000490801123000408a00902140800320)]),
(54583305259570, [(6,0x13200200c4000324410005201001300020320)]),
(29839471182389, [(6,0x23020300a1002022801005104001300200308)]),
(98005965379639, [(3,0x4091002020a0020520)]),
(18501110206649, [(3,0x800c200202300020510)]),
(47356465227325, [(7,0x40c20080282000890800823010004c08001220100320)]),
(24414008943552, [(3,0x4c200102820080302)]),
(77124771318601, [(3,0x10c080802440002520)]),
(50735006529614, [(3,0x89100009300800302)])]

private def part0 : List Nat × StartCommands :=
  ([4866, 4872, 4880, 4896, 5132, 5138],[.inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(20,0x370)], .inr [(20,0x370)], .inr [(21,0x370)], .inl 867, .inl 867, .inl 867, .inl 867, .inr [(9,0x0)], .inr [(10,0x0)], .inl 867, .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inl 867, .inl 867, .inl 867, .inr [(5,0x0)], .inr [(5,0x0)], .inl 867, .inl 867, .inr [], .inr [], .inl 867, .inl 867, .inr [], .inl 867],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(19,0x378000)], .inr [(18,0x378000)], .inr [(19,0x378000)], .inr [(17,0x0)], .inl 875, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x378000)], .inr [(18,0x378000)], .inr [(19,0x378000)], .inr [(17,0x0)], .inl 875, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inl 7, .inr [(18,0x378000)], .inr [(19,0x378000)], .inr [(19,0x378000)], .inr [(17,0x0)], .inl 875, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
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
  ([5192, 5200, 5250, 5256, 5280, 5312],[.inl 7,
  .inl 7,
  .inl 7,
  .inr [.inl 875, .inl 875, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 875, .inl 875, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 875, .inl 875, .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 6184],[.inr [.inr [(9,0x0)], .inr [(10,0x0)], .inl 875, .inr [(10,0x378000000)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inl 875, .inl 875, .inl 875, .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inl 875, .inl 875, .inl 875, .inl 875, .inl 875],
  .inl 875,
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6336],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6664, 6672, 6688],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])
private def part7 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 320, 4740] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 320, 4740] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 320, 4740] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 320, 4740] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 320, 4740] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 320, 4740] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 320, 4740] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 320, 4740] tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 320, 4740] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 320, 4740] tables [part0, part1, part2, part3, part4, part5, part6, part7] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart163

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart198

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(38320018397184, [(19,0x200d000803040100a800402880008a10020250001092080024420408a000122200088509002120400830004150004052020014110005020401280900488)]),
(88880743933185, [(18,0xb200020c400013080004c080042880080a10802250009091000423010008a0000a22020084800220c0020828080148100051010014100204c0)]),
(71266965489027, [(16,0x23400800c400803080080a802002880010a10002250000492000422201008500102120004830040150000252010014110004a0)]),
(101234720119812, [(20,0x23400400c400083080002c080102a02020a10208250080092020024400108c004022800408880402120400830080148020251000414100105020801280080488)]),
(36850032814856, [(13,0x100d002003100100c10100288004092004024400088c000220c010051001014110005021001280200488)]),
(29567967300105, [(19,0x800d000013080002c080032a00008a20100284100094020024802009100802220400850400212040083002020a004051001014100405022001301000488)]),
(8935967927691, [(21,0x20d000013100200c200803020010a808002882000a1001025020008c08002282000888800214200084820020c2000828200150100051000094080044c00101280800488)]),
(46260485659150, [(15,0x2000c800103101000c100012a00080a20000a841000920000a4400808a0002212008082800214800404c00801282000488)]),
(80971710900625, [(15,0x80d000023100080c100402880008a1040024800049101102300020828080150020050400094084004c00101280004488)]),
(84998222265496, [(16,0x403200002c100042880002a10020250000892001024400048c0800214020084800120c000882808014820005100009410002502)]),
(5502428976677, [(6,0x103080004c0800824800209108001501000488)]),
(48563740826662, [(9,0x800c802203021000a20020230040085000420a040052008014400084a0)]),
(23655265634347, [(8,0x4003200010a100082480040910800214002083002020a0800540)]),
(29220846187692, [(3,0x40c1040025008004c0)]),
(2981145336632, [(4,0x10030210008a00062140008510)]),
(89969368633529, [(4,0x23200040a208002120100540)]),
(99733467046108, [(3,0x8c1001022200204c0)]),
(3545775328098, [(3,0x200085004014800204c0)]),
(64015214765288, [(3,0x2008a000121400804c0)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5252],[.inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879,
  .inl 879])
private def part2 : List Nat × StartCommands :=
  ([5256, 5280, 5312, 5378, 5380, 5392],[.inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inl 879, .inr [(13,0x0)], .inl 879, .inr [(9,0x0)], .inr [(8,0x0)], .inl 879, .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inl 879, .inl 879, .inr [(4,0x0)], .inl 879, .inl 879, .inl 879, .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(6,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6416, 6432, 6464],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 4872] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 4872] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 576, 4872] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 576, 4872] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 576, 4872] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 576, 4872] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 576, 4872] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 4872] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 4872] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart198

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart229

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(31001394126848, [(30,0x800214040084810020c00108280501480100508040128090048804012100204822001140010448800111011044204010c0100428401104810040c0010a800102885000a10010282900092000824410008c0804222010084804020c0010508100128), (10,0x803040140a800082900100a200402842100a0800825000809088102280004888)]),
(12455978304899, [(30,0x82280090888040214010054000094800105024001280400484004120a000450000910808043002210a0080422802104800840c0800b000082a00020a2000228410009410002480400909000230100088820021201008310001488000508400122), (10,0x23400800c400803042000a40a002880010a1010028200209400022480418908)]),
(85508966503428, [(30,0x4214010084840020c1002828080948028050842012210044840009208004444200110800243008810a002042202010328002c00040a800802840200940200248002091001023000208a048022200a084804020c009052002014208004a2080122), (12,0x1003100020c200023040002c080012a00004a408082840820940000a4200108c00402280400888)]),
(36850074233608, [(30,0x124208408a040022200108500402120008830200150120050840014080104a010012206404842001140040444080110800843000410a001042200210302002a00010a10040282000891000824202008c0022228c00084900020c0400520404122), (7,0x800c400083081000a808022900400a201002820040920)]),
(9227002188297, [(30,0x22880040a082002480200908080222004084810020c008082801015001405022001300100484500120808044820010c0104428101108800240c1000b000402a00010a2000428205009400402440100909800230010084808020c0c00508018122), (5,0x800d000013080002c080032a01000a40)]),
(72693446157194, [(30,0x2023002408a0010222000484801020c001082804014800204c000092810004880081210020482200114000841240010310402a00100a2000a2840100a08002248010091201024205008c0010228410088a040212101083041014200404a00c0122), (10,0x803202000c408003042008c080102a00040a20010a840040a080102480008908)]),
(57314476942731, [(30,0xa822000920800228004085020020c08005401001420002502030128080048801012110004500011120120442020108810041200810330002c00040a20002284040092200024200088c10002280100888004212040083080014241004a2400122), (6,0x83400004c400803080200c080042a02000a40)]),
(105644043049486, [(30,0x800282010094008024200808a0042212004283002020a002852002014220004c00801280010482010114004844440810c000242840010480102a00200a210002844000a0802025080009200802440020908040230220084800420c2000520400128), (8,0x2803400800c800103101000c100023020004a800102880040a10)]),
(81436011538833, [(30,0x8002280020888001214020854000094080404a00081210820482001112000844440010c0010428008104a00040c0040b010002a04800a200402844000a08010250080091000424202008c0080222080084800820c040852200014200404a0008122), (10,0x23100080c100083020040a400402880100a10002282100092040024204408c0)]),
(48619836875928, [(30,0x210282080090801022820028500802122400520100142000450220013004004a01001220040448010110840443000410a000440c0010b000402a01000a200802844000a08800250200091040023090008a0020222040083000214204004a0800122), (6,0x13200200c200403020004a400042880010a10)]),
(810677983647, [(30,0x1002840008a081002500100908000a2800048880082140400540004148200050810014080084c00041280400488002112000844400410c044041280010308002a00040a208002840080a0840025002009114002421000848800148200050a000122), (5,0x400d000103080400c100802a00020a40)]),
(6188059831712, [(20,0x43100004c101002a00010a10000a8200c094008024800408a0000a0a00405400021422000502410128040048880012080104440010b00002282004094000820c)]),
(36559623704865, [(30,0x1024200408c00202140110828000950020050800414088004842001208100450082112000843008010a010041208010301002c02000a801002880010a1010028200109404002484000908800222004084900020c040052030014201004a0200122), (10,0x43400800c808003042000c080802900200a200042840004a080202500500920)]),
(36030481833123, [(30,0xa14020084801020c0004828200150004052002014208004c0020122000448200211200084440021108100430004108880041202010300802c00100a808002880080a080802500800920080244020090a00023080008a01002228000522000142), (8,0x2003400804c800803080008a082002500090920a0023000808a0)]),
(96933673829925, [(21,0x20d000103080400c100042a00004a10002a30001088802020a2000540001142010050200092810004880101120200442000908840028220008a08002120040520400128)]),
(109219551716390, [(16,0x2003401000c801003040040a40000a84004094004021204005200041408020444008110808040c0080a804002481000910140230)]),
(88790439172265, [(12,0x803400200c20004288009094001020a0010540004140800248800211400104221001048200228)]),
(2843308438700, [(10,0xb2000808c000120a000850201011400084440200b010002120080520080122)]),
(98014276059438, [(8,0x403200004a10020242020045020010880022840040830040128)]),
(30869493500975, [(14,0x23401000c10000a882000a1004023002004c080010a0400422008104800428402009200082280008888800148)]),
(11015158614578, [(10,0x13202000c10800250010050200813002004a00010920008228001088a000148)]),
(91991163896627, [(6,0x803080010a1004021200405400011048004128)]),
(35381451951284, [(4,0x40032001008c000420c0008502)]),
(55240620703925, [(13,0x20c200402880200a1080025000408c00082120008830010140840048200111400204220800b00040128)]),
(44672671062071, [(7,0x10c80080304040084820015000804428001088008212)]),
(5156546272056, [(3,0x10a200022302000442)]),
(3939026231481, [(5,0x800c8001029001008300101088080228)]),
(71522532202820, [(4,0x425004004c00011088040128)]),
(106294312772054, [(3,0x8c80000a880800422)])]

private def part0 : List Nat × StartCommands :=
  ([4386, 4392, 4418, 4424, 4620, 4626],[.inr [.inr [(40,0x0), (1,0x0)], .inr [(40,0x0)], .inr [(40,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0), (1,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x0)], .inr [(40,0x0)], .inr [(39,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(39,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4642, 4648, 4656, 4674, 4676, 4680],[.inr [.inr [(36,0x0)], .inr [(34,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(25,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4688, 4738, 4740, 4744, 4768, 4800],[.inr [.inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(30,0x0)], .inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(26,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x0)], .inr [(26,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([5132, 5138, 5154, 5160, 5168, 5186],[.inr [.inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(19,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5384, 5408, 5440],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6224, 6280, 6304],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6336, 6408, 6432, 6464, 6664, 6672],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part9 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4372] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4372] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4372] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4372] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4372] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4372] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4372] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 768, 4372] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 768, 4372] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 36, 144, 768, 4372] tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4372] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4372] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart229

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart315

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(90015154627073, [(23,0x800c2000225000408c01002280480850080212018883008014804005040081300200484008114000244420010c010042800490880404140200d000803201500a804002508000908040222)]),
(46203918722563, [(23,0x800c400803080002920040214100084800120c012054010014108004c00081280400484a001140800448200111200043000210a00043400800b008082a0101094010024220008c0600222)]),
(44620821222404, [(29,0x400c40008308082094040024800108c004022800908500402120400830000a0a020052000414103004a000112104004500401120004444200110820043000810a00204220800d020003200800b001102a00a0094100024200408c0080222)]),
(61968612691078, [(7,0x200c40020228002084800820c00104220800b00020230)]),
(13869574073226, [(14,0x20031000808c00102280010828040148000850400813000024a010010500403204000a8001024204008c1000222)]),
(65011058337163, [(19,0x4c4008030801008a0010214080083020015000805200101280040484001112002044202010888004142000d020002c0080094200024200088c0040222)]),
(82008735298573, [(20,0x1310080092002023000208a0400212080083000420a002054004014800024a0004121000444800410508003400800b000022a0200094010024200808c0080222)]),
(13834824751630, [(11,0x40c40004250000283002020a00404c0080128000242840010500203400100c80020250)]),
(72795581201168, [(8,0x124820008a0400212000252000113000104428001088004230)]),
(89218719197585, [(8,0x4025000408c08002280200540100130100043000410a0002230)]),
(62332866339225, [(3,0x208c00041500004422)]),
(17842410627487, [(11,0x2000920800230040085000220c00084c0100110801042810010880024142000a80400230)]),
(27775101699235, [(11,0x200c2004025000109200802120004828002112000844204010500803400008c800802c0)]),
(89417472367654, [(5,0x100094000210a00404140200b00100230)]),
(6228720063283, [(12,0x8030804008c0000a280040828010150010048400110c10004140200c808002c00800942000242)]),
(109558401008181, [(3,0x485040020a0080414)]),
(48453827928125, [(8,0x800214040084800120c001054008010a20004220008c800202a0)]),
(1153788025796, [(3,0x10009200401500004422)]),
(15572531970760, [(5,0x1085000115000204280021088100414)]),
(52934035552462, [(3,0x4005400401280010320)])]

private def part0 : List Nat × StartCommands :=
  ([4626, 4642, 4656, 4674, 4688, 4738],[.inl 463,
  .inr [.inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc0001dc0000001dc0001dc0000000000000000001dc)], .inr [(35,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000000000000000001dc1dc0001dc0001dc0001dc0000000000000000000001dc009)], .inl 463, .inr [(34,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000000000000001dc1dc0001dc0000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000000000000000001dc1dc0000001dc1dc000000000)], .inr [(24,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0000001dc000000000)], .inr [(25,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0001dc0001dc000000000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc0000001dc000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc1dc0001dc1dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0000001dc)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(21,0x1dc0000001dc1dc0000001dc1dc0000001dc0000000000000000001dc1dc1dc)], .inl 463, .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc)], .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0000001dc1dc0000001dc000000000000)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc000000000000)], .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc000000000000)], .inr [(8,0x1dc1dc0001dc0001dc000000)], .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc0001dc0000001dc0001dc0000000000000000001dc)], .inl 463, .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc0001dc0001dc0000000000000000000001dc009)], .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000000000001dc1dc0001dc0000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000000000000001dc1dc0000001dc1dc000000000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000001dc1dc0000001dc000000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0000001dc000000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000001dc1dc0000001dc000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000000000001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc000000000)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc000000000)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc000000000)], .inr [(8,0x1dc1dc0001dc0001dc000000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(35,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000000000000000001dc1dc0001dc0001dc0001dc0000000000000000000001dc009)], .inl 463, .inr [(34,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000000000000001dc1dc0001dc0000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000000000000000001dc1dc0000001dc1dc000000000)], .inr [(26,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc0000001dc000000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0000001dc000000)], .inr [(24,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0001dc0001dc000000)], .inr [(23,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc1dc0001dc1dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0000001dc)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(21,0x1dc0000001dc1dc0000001dc1dc0000001dc0000000000000000001dc1dc1dc)], .inl 463, .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc)], .inr [(19,0x1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc)], .inl 463, .inr [(16,0x1dc0000001dc1dc0000001dc1dc0000001dc000000000000)], .inl 463, .inl 463, .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc000000000000)], .inr [(14,0x1dc0001dc1dc0001dc1dc0000001dc000000000000)], .inr [(8,0x1dc1dc0001dc0001dc000000)], .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(34,0x1dc1dc0000001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc0001dc0001dc0000000000000000000001dc009)], .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc1dc0000001dc0000000000001dc1dc0001dc0000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(27,0x1dc1dc0000001dc0000001dc1dc0000001dc0000000000000001dc1dc0000001dc1dc000000000000)], .inr [(24,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000001dc1dc0000001dc000000000)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0000001dc000000)], .inr [(24,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0001dc0001dc000000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000001dc1dc0000001dc000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0000001dc0000000000001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0000001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000000000001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0001dc0000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0000001dc000000000)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc000000000)], .inr [(13,0x1dc0001dc1dc0001dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([4768, 4800, 4866, 4880, 4896, 4928],[.inr [.inl 463, .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc1dc0001dc0000000000000001dc1dc0001dc0001dc0001dc0000000000000000000000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0001dc0000000000000000001dc1dc0001dc1dc000000000000)], .inr [(25,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0000001dc000000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc0000001dc000000000)], .inr [(24,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc0001dc0001dc000000000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc000)], .inr [(21,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc1dc1dc1dc)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc0001dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc1dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0001dc0000000000000000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc1dc0000000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0001dc000000000000)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc000000000000)], .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc000000000000)], .inr [(8,0x1dc1dc0001dc0001dc000000)], .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0001dc0001dc1dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inl 463, .inr [(33,0x1dc1dc0000001dc1dc0001dc1dc0001dc0000000000000001dc1dc0001dc0001dc0001dc0000000000000000000000001dc)], .inl 463, .inr [(26,0x1dc1dc0000001dc0000001dc1dc0001dc0000000000000000001dc1dc0001dc1dc000000000000)], .inr [(24,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0001dc000000000000)], .inr [(22,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc0001dc000000000)], .inr [(23,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc1dc0001dc000000000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc0000001dc000)], .inr [(22,0x1dc1dc0001dc1dc0000001dc1dc0001dc0000000000000001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0000001dc1dc0001dc0000000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc1dc0001dc0000000000000000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0000001dc1dc1dc0000000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0000001dc1dc0001dc000000000000)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc000000000000)], .inr [(13,0x1dc0001dc1dc0001dc1dc0001dc000000000000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc1dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inr [(26,0x1dc1dc0000001dc0001dc1dc0000001dc0000000000000001dc1dc0000001dc1dc000000000000)], .inr [(25,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000000000000001dc1dc0000001dc000000000000)], .inr [(23,0x1dc1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0000001dc000000000)], .inr [(24,0x1dc1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc0001dc000000000)], .inr [(21,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000000000001dc1dc0000001dc000)], .inr [(21,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000000000001dc1dc1dc0001dc1dc)], .inr [(19,0x1dc1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0000001dc)], .inr [(20,0x1dc1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000001dc1dc1dc)], .inl 463, .inr [(18,0x1dc0001dc1dc0001dc1dc0001dc0000000000000001dc1dc0001dc)], .inr [(17,0x1dc0001dc1dc0001dc1dc0001dc0000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc1dc0000001dc000000000000)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(8,0x1dc1dc0001dc0001dc000000)], .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(6,0x1dc1dc0001dc1dc000)], .inr [(7,0x1dc1dc0001dc1dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(6,0x1dc0001dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(26,0x1dc1dc0000001dc0001dc1dc0000001dc0000000000000001dc1dc0000001dc1dc000000000000)], .inr [(24,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000000000001dc1dc0000001dc000000000000)], .inr [(22,0x1dc1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0000001dc000000000)], .inr [(23,0x1dc1dc0001dc0001dc1dc0000001dc0000000001dc0001dc0001dc0001dc000000000)], .inr [(22,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000000000000001dc1dc0000001dc000)], .inr [(22,0x1dc1dc0001dc1dc0001dc1dc0000001dc0000000000000001dc1dc1dc0001dc1dc)], .inr [(20,0x1dc1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0000001dc)], .inr [(21,0x1dc1dc0001dc0001dc1dc0000001dc0000000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(19,0x1dc0000001dc1dc0001dc1dc0000001dc0000000000000001dc1dc1dc)], .inl 463, .inr [(17,0x1dc0001dc1dc0001dc1dc0001dc0000000000001dc1dc0001dc)], .inr [(18,0x1dc0001dc1dc0001dc1dc0001dc0000000000000001dc1dc0001dc)], .inl 463, .inr [(15,0x1dc0000001dc1dc0001dc1dc0000001dc000000000000)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc1dc1dc1dc0000001dc000000000000)], .inr [(7,0x1dc1dc0001dc1dc000000)], .inr [(8,0x1dc1dc0001dc1dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc1dc1dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inl 463]])
private def part2 : List Nat × StartCommands :=
  ([5138, 5140, 5154, 5160, 5168, 5186],[.inl 463,
  .inr [.inr [(20,0x1dc1dc0001dc0000001dc1dc0000001dc0000000001dc0001dc0001dc000)], .inr [(18,0x1dc1dc0000000001dc1dc0000001dc0000000000001dc0001dc000)], .inr [(19,0x1dc1dc0001dc0000001dc1dc0000001dc0000000000000001dc0001dc)], .inr [(17,0x1dc1dc0000000001dc1dc0000001dc0000000000001dc0001dc)], .inl 463, .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000000000000001dc1dc)], .inr [(16,0x1dc0001dc0000001dc1dc0001dc0000000000000001dc1dc)], .inl 463, .inl 463, .inr [(13,0x1dc0001dc0001dc1dc0000001dc000000000000)], .inr [(13,0x1dc0001dc0001dc1dc0000001dc000000000000)], .inr [(7,0x1dc1dc0000001dc000000)], .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(6,0x1dc1dc0000001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inl 463],
  .inr [.inr [(18,0x1dc1dc1dc1dc0000001dc1dc0000001dc0000000000001dc1dc1dc)], .inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0000000001dc000000)], .inr [(17,0x1dc1dc1dc0000001dc1dc0000001dc0000000001dc0001dc000)], .inr [(18,0x1dc0001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc)], .inl 463, .inr [(16,0x1dc1dc1dc0000001dc1dc0001dc0000000001dc1dc1dc000)], .inr [(15,0x1dc0001dc1dc0000001dc1dc0000001dc000000000000)], .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(9,0x1dc1dc0001dc0001dc0001dc000)], .inr [(6,0x1dc1dc1dc0001dc000)], .inr [(7,0x1dc1dc1dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0000000001dc000000)], .inr [(16,0x1dc1dc1dc0000001dc1dc0000001dc0000000001dc1dc1dc)], .inr [(15,0x1dc1dc0000001dc1dc0000001dc0000000001dc0001dc)], .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0000000000001dc1dc)], .inr [(14,0x1dc1dc0000001dc1dc0001dc0000000001dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc000000000)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc000000000)], .inr [(8,0x1dc1dc0000001dc0001dc000)], .inr [(6,0x1dc1dc1dc0001dc000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(5,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(17,0x1dc1dc1dc0000001dc1dc0000001dc0000000001dc0001dc000)], .inr [(17,0x1dc1dc1dc0000001dc1dc0000001dc0000000001dc1dc1dc1dc)], .inr [(15,0x1dc1dc0000001dc1dc0000001dc0000000001dc0001dc)], .inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0000000000001dc1dc)], .inl 463, .inr [(14,0x1dc1dc0000001dc1dc0001dc0000001dc1dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc000000000)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc000000000)], .inl 463, .inr [(5,0x1dc1dc0001dc000)], .inr [(7,0x1dc1dc1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc0001dc0001dc1dc)], .inr [(5,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc0001dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(18,0x1dc0001dc1dc0000001dc1dc0000001dc0000000000000001dc1dc)], .inl 463, .inr [(16,0x1dc1dc1dc0000001dc1dc0001dc0000000000001dc1dc000)], .inr [(15,0x1dc0001dc1dc0000001dc1dc0000001dc000000000000)], .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0001dc1dc0000001dc000000000000)], .inr [(7,0x1dc1dc1dc0001dc000000)], .inr [(8,0x1dc1dc1dc0001dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463]])
private def part3 : List Nat × StartCommands :=
  ([5188, 5192, 5200, 5250, 5252, 5256],[.inr [.inl 463, .inl 463, .inr [(16,0x1dc1dc1dc0000001dc1dc0001dc0000000000001dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc1dc0001dc1dc0000001dc000000000000)], .inr [(7,0x1dc1dc1dc0001dc000000)], .inr [(8,0x1dc1dc1dc0001dc0001dc000)], .inr [(7,0x1dc1dc0001dc0001dc000)], .inr [(8,0x1dc1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0000000000001dc1dc)], .inr [(14,0x1dc1dc0000001dc1dc0001dc0000000001dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc000000000)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc000000000)], .inr [(7,0x1dc1dc1dc0001dc000000)], .inr [(6,0x1dc1dc0001dc0001dc)], .inr [(7,0x1dc1dc0000001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(16,0x1dc0001dc0000001dc1dc0000001dc0000000000001dc1dc)], .inl 463, .inr [(14,0x1dc1dc0000001dc1dc0001dc0000000001dc0001dc)], .inl 463, .inr [(13,0x1dc0001dc0000001dc1dc0000001dc000000000)], .inl 463, .inr [(11,0x1dc1dc0001dc1dc0000001dc000000000)], .inr [(5,0x1dc1dc0001dc000)], .inr [(8,0x1dc1dc1dc0001dc0001dc000)], .inr [(6,0x1dc1dc0000001dc000)], .inl 463, .inr [(5,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc0001dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inr [(13,0x1dc1dc0001dc1dc0000001dc000000000000)], .inr [(13,0x1dc1dc0001dc1dc0000001dc000000000000)], .inr [(7,0x1dc0001dc0001dc000000)], .inr [(8,0x1dc0001dc0001dc0001dc000)], .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inr [(7,0x1dc0001dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inl 463])
private def part4 : List Nat × StartCommands :=
  ([5280, 5312, 5378, 5380, 5384, 5392],[.inr [.inl 463, .inr [(13,0x1dc1dc0000001dc1dc0001dc000000000000)], .inl 463, .inl 463, .inr [(11,0x1dc1dc0001dc1dc0001dc000000000000)], .inl 463, .inr [(8,0x1dc0001dc0001dc0001dc000)], .inr [(4,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc0001dc1dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inr [(13,0x1dc1dc0000001dc1dc0001dc000000000000)], .inl 463, .inl 463, .inr [(11,0x1dc1dc0001dc1dc0001dc000000000000)], .inr [(5,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inr [.inr [(7,0x1dc0001dc0001dc000000)], .inr [(8,0x1dc0001dc0001dc0001dc000)], .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inr [(6,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(4,0x1dc0001dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inl 463,
  .inl 463])
private def part5 : List Nat × StartCommands :=
  ([5408, 5440, 6184, 6192, 6216, 6224],[.inr [.inl 463, .inr [(8,0x1dc0001dc0001dc0001dc000)], .inr [(4,0x1dc1dc1dc000)], .inr [(5,0x1dc1dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc1dc)], .inr [(4,0x1dc1dc1dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inr [(5,0x1dc1dc1dc0001dc)], .inr [(6,0x1dc1dc1dc0001dc000)], .inr [(6,0x1dc0001dc0001dc000)], .inr [(7,0x1dc0001dc0001dc0001dc)], .inl 463, .inr [(4,0x1dc1dc1dc1dc)], .inr [(6,0x1dc1dc0001dc1dc)], .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463],
  .inr [.inr [(2,0x1dc1dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inr [(3,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463],
  .inr [.inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inl 463]])
private def part6 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6408, 6416, 6432],[.inl 463,
  .inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inl 463, .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [.inl 463, .inl 463, .inr [], .inl 463]])
private def part7 : List Nat × StartCommands :=
  ([6464, 7176, 7184, 7200, 7232, 7296],[.inr [.inl 463, .inl 463, .inr [], .inl 463],
  .inl 463,
  .inl 463,
  .inr [],
  .inr [],
  .inl 463])
private def part8 : List Nat × StartCommands :=
  ([7424],[.inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4620] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4620] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4620] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart315

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart337

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []

private def part0 : List Nat × StartCommands :=
  ([5378, 5380, 5384, 5392, 5408, 6184],[.inl 463,
  .inr [.inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463],
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part1 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6408],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part2 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 7176, 7184, 7200],[.inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463,
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([7424],[.inl 463])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 5312] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 5312] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 5312] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 5312] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 5312] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 5312] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart337

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart363

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(57183514564608, [(30,0x41500100510040142080050424812200204822001140010444444110810842440010890044120010a8001028290009210082445000890804222010084806020c800054100014804105090001282400490400122100044802010c20002a20000a2), (11,0x200c100502a00020a401002880500a1084028200a0940004248200091002024234008a0)]),
(75443821348227, [(30,0x9482000510001142010050420011400084480009108080428002109009042280210488002a00020a201002820010941000248020091010024201008a004020c008054100014800805120001420040492000122020044801010c84002a04000a2), (11,0x8d002003100080a808002902800a20004284002894000124800089080082280100540)]),
(32487595070468, [(30,0x9440280508008128028048800092084404502001108020428009109002042202010320002820200940040248002091200024201208a048022200a084a00020c0200540120148008051006014200104a0400124010048810011210002a00800a2), (8,0x1003100020c200023040002c080012880004a1020825001408a0)]),
(105914098012681, [(30,0x802420040540010144005050415014090004a010012080804480401110100428200109040042200090300402a00500940040244010090880022440008890402120200830010150001051030014240004a0010122002044820010c04202a00480a2), (8,0x2003400004c20000b02000ca804002900008a200122820400910)]),
(107430606867338, [(30,0x80144000850400114080024a040012200044822001110200424001108840841240010310002a00480940002248018091220024201008a100422441008880402121000830020150108051040014280004a0080122080044888010c00402a04000a2), (11,0x200c808003102008c080182880042a10010282000494000824800809100401500100520)]),
(4754532079769, [(30,0x81441000508800141200050200112814004880241110210442100108820041202810300102a01100a20010282010094000424890009120002422020890440222008084800820c00205201001420140490010122040044882010c01002a00080a2), (12,0x1003400120c800043100010a800202900040a20020282101092010024404009084002280010540)]),
(96869842551199, [(30,0xa2802405108001420040502000928200048805012082084500021120002442050104a00040c0400a808002882080a0800425002009110002420800890004222800084802020c21005204001442000509000128080049000812200204480080a8), (10,0x4003100040c204003020008a800082900008a200022840004a080102480100908)]),
(41271500189088, [(30,0x30250020092002024401009080102280040540080144000850804014110404a08001208400448000911001044200410a050040c0100a801022820040940200244001889001421200208300401440100508400124100048880011220002a00020a2), (6,0x43100004c101002a00400a400042840002a08)]),
(53678804403363, [(30,0x22024800109100042420042520020142080050408012800024820021140008444200109081041280010300402a00008a084002500800920080242a0008a2000222004083040015040005200201440008490002122080044900010c10002a10000a2), (8,0x2003400004c802803080200a80000a900008a200822840800a08)]),
(12347236885542, [(30,0xa4204005200801440010508004141011050200212800804885001208200450008111002044280010a010041201010300202a00840a20010282100092080024480009081002248000849800150800051100014210004a000412208002a00020a2), (11,0x800d002003200800c402003080c00c100203020008a800102900002a104002821000940)]),
(2029955455145, [(30,0x2002840008a080202500008910006228002051000412800104820011120008444002110901042400410884004120400a8200828802009400042480800910008228000888820021200208300041480008508800128008049000811201004300080a2), (6,0x8003400010c800043080200c100803022000a80)]),
(81236005257770, [(26,0x1003400010c802003040002a80040a881000a088002440400908002228020052000214120085020081220040450040111080044200090900402280400891000222002084800420c020051000412408004300100a8)]),
(15265288651054, [(29,0x100d000403202000c200403042000c080012900400a0801024400809080101410400502080114000c44802010a080042208010484002880008a08400250002092004024208008922002220800520800144000849000212208004300400a8)]),
(2532598162866, [(25,0x2d000013200020c408003040100a20042248000491020024201008a04001500100502040120a0004500081108010428100109000828800089080082280010888200212002083008015000084a0400112)]),
(32574684761268, [(21,0x1000c800803040002a08004248008091000424200408a02001480808502400122020048200211200024420081030004282020094020022800408880082120020520040112)]),
(110158038997047, [(12,0x43200200c100102440020520008112080044408011080084280008a20018222002054010010c)]),
(19391274146616, [(22,0x403401000c201003020004a20100282004094080024410008a00801480408502020122100044408010a0200424000908808025000088a00082220008830100150001049002010c)]),
(3971238465721, [(8,0x83400800c1001029008004241000a080802284000508010122)]),
(75422596090827, [(18,0x43080820c08008284002094000822800025400041480080504200140802048800091208004120400a20004248200091080024200088a0002224)]),
(36508233904461, [(15,0x80c200043040002c080102900004a20004150008052080011200044240008a0802022840008900022120040522000124)]),
(15535606110543, [(3,0x2005020041090080148)]),
(76773718010461, [(3,0x1000c080042480020150)]),
(65610744268899, [(6,0x4003200004a20040112020044404010a2000148)]),
(44377961432166, [(3,0x8005020009092000282)]),
(18333566381415, [(3,0x89200801120010424)]),
(57777580063976, [(4,0x829000045021001220008228)])]

private def part0 : List Nat × StartCommands :=
  ([4258, 4264, 4364, 4370, 4386, 4388],[.inr [.inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000000), (2,0x0)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(39,0x18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000000000)], .inr [(29,0x18c000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c000000000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(23,0x18c18c000000000000000000000)], .inr [(24,0x18c18c000000000000000000000000)], .inr [(20,0x18c18c000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(19,0x18c000000000000000)], .inr [(21,0x18c18c000000000000000)], .inr [(16,0x18c18c)], .inr [(16,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inr [(14,0x18c18c)], .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000000), (1,0x0)], .inr [(39,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000000)], .inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c18c000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(20,0x18c18c18c18c000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4392, 4418, 4420, 4424, 4432, 4620],[.inr [.inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c000000000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c000000000000)], .inr [(18,0x18c18c18c000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(22,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(37,0x18c18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c18c000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c000000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c000000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c000000000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c000000000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c000000000000000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4626, 4642, 4644, 4648, 4674, 4676],[.inr [.inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(36,0x18c18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c00418c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x18c18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c000000000000000000000000000000000000000000000000000000)], .inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(33,0x18c18c18c000000000000000000000000000000000000000000000000000)], .inr [(31,0x18c18c000000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(21,0x18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(32,0x18c18c18c18c000000000000000000000000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000)], .inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(23,0x18c18c18c18c000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4680, 4688, 4738, 4744, 4768, 5132],[.inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(21,0x18c18c000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c000000000000000000000000000000000000000000000000)], .inr [(30,0x18c18c18c000000000000000000000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(21,0x18c18c000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(27,0x18c18c18c18c000000000000000000000000000)], .inr [(28,0x18c18c18c18c000000000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(26,0x18c18c18c18c000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(21,0x718c18c18c000000000000000)], .inr [(18,0x18c18c18c18c)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(26,0x18c18c18c000000000000000000000000000000)], .inr [(25,0x18c18c18c000000000000000000000000000)], .inr [(23,0x18c18c18c000000000000000000000)], .inr [(24,0x18c18c18c000000000000000000000000)], .inr [(22,0x18c18c000000000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(22,0x18c18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(20,0x18c18c000000000000000000)], .inr [(21,0x18c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(24,0x18c18c18c18c000000000000000000000000)], .inr [(25,0x18c18c18c18c000000000000000000000000000)], .inr [(22,0x18c18c18c000000000000000000000000)], .inr [(21,0x18c18c18c18c000000000000000)], .inr [(22,0x18c18c18c18c000000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(20,0x18c18c18c000000000000000000)], .inr [(21,0x718c18c18c000000000000000)], .inr [(19,0x18c18c18c000000000000000)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5138, 5154, 5156, 5160, 5186, 5188],[.inr [.inr [(22,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(22,0x18c18c18c18c000000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(20,0x18c18c18c000000000000)], .inr [(21,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c000000)], .inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x18c18c18c18c000000000)], .inr [(19,0x18c18c18c000000000)], .inr [(19,0x18c18c18c18c000000000)], .inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5192, 5200, 5250, 5256, 5280, 5378],[.inr [.inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x18c18c18c000000000)], .inr [(17,0x18c18c000000000)], .inr [(17,0x18c18c18c000000000)], .inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c)], .inr [(16,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inr [(14,0x18c18c18c)], .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c)], .inr [(16,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6408, 6416],[.inl 383,
  .inl 383,
  .inl 383,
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
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 4244] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 4244] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 4244] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 4244] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 4244] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 4244] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 192, 768, 4244] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 192, 768, 4244] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 192, 768, 4244] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 192, 768, 4244] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 192, 768, 4244] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 4244] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 4244] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart363

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart394

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(111721573122563, [(11,0x8d000803200200c40008150000252000114200204a040012080084480009108010422)]),
(14897556509700, [(11,0x40c801003100020c2008014800805080101408080488000920880044200810a0020422)]),
(99715346604165, [(8,0x8203400002c808001408040482001112000844201010a0080422)]),
(28816061303690, [(6,0x800310010054000114080024a00081220004422)]),
(75400861233421, [(4,0x10032000205408001208008428)]),
(97082025744910, [(3,0x200d000041208002428)]),
(41350882034579, [(3,0x800c200201500040482)]),
(72878172424724, [(7,0x6d0000114080204a000092200804480201108400422)]),
(110202834755868, [(6,0x8308000854001014082004884001208008448)])]

private def part0 : List Nat × StartCommands :=
  ([5154, 5160, 5186, 5192, 5250, 5256],[.inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(15,0x18c18c18c18c18c18c18c18c18c18c18c18c18c000)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5280, 5378, 5384, 5408, 5440, 6184],[.inr [.inr [(16,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inr [(14,0x18c18c18c18c18c18c18c18c18c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inl 383])
private def part2 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6288, 6304, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part3 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part4 : List Nat × StartCommands :=
  ([6720, 6784, 7176, 7200, 7232, 7296],[.inl 383,
  .inl 383,
  .inl 383,
  .inr [],
  .inr [],
  .inr []])
private def part5 : List Nat × StartCommands :=
  ([7424],[.inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5140] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5140] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5140] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5140] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 192, 768, 5140] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 192, 768, 5140] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5140] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5140] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart394

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart408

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
private theorem check0 : checkPackedFirst [10, 48, 192, 768, 5380] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 192, 768, 5380] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 192, 768, 5380] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 192, 768, 5380] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 192, 768, 5380] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 192, 768, 5380] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart408

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart418

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(74329015818240, [(30,0x20250001092080024400804c0228122042048420011404804480041110010442002109008042202010500203080080c10020302920092020824408008a08842224200852000150080051000414208004a080012401004880800c820002a01000a4), (5,0x400c201003040080b001002880100a10)]),
(20674647785987, [(30,0x4024408004c00081281100484200114000244204010a20004140080d000803100800c210003044400c08004250020091000424201008a0200222080085002015000805220001448000508300128800049040012280003201000c480802a00400a4), (8,0x4003200800c400803080100c10c002c02000a40a002880010a10)]),
(13007813395332, [(30,0x201220200484010114080044200810a020042408890880104140800d000083104000c200803040020c080802500500920200244080090804022800088900802224000850080150008052002014208004900c012240004500080c400202a02000a4), (12,0x823200410c400883080008c100802901000a200082840820940480248080091001023002024a0)]),
(55542874114569, [(30,0x8003040200b004002900008a20020248080091000112802004880401210080448002111020044204010a00044220840c200043040100940040244010090900022201008500101500400509000128800049001012200084508000c800203100400a4), (2,0x8803200004c20)]),
(83310999380247, [(30,0x203040020b0008024810008c040013000044a00041220080484080114040044402210a20043108000c210003040200c08010250000892000424402008a140022400108880022140100540008148020050804012401004880800c401002a01000a4), (3,0x800c801003101000c20)]),
(59417023938713, [(26,0x83200002c402003040080b00000a900010a1010024401004c05001220002484004114041044410010880023204000c40020302040092040024400809080082240040850008148002050804012410003100480a8)]),
(2511416796574, [(30,0x2024408008c0020122000448410011200024440021108010428004109201042220010510003400020c800083100008c200803020040940010248000891001024220008a010022420008881001508000510202128800049004012208002a01000a4), (5,0x8c800403100002c200103040800940)]),
(47082506064287, [(30,0x82900008a20100284002094000213000104a01001220080484080114280042820010908004220800d020003101000c10020302001094008024402009080042228000850800148200051080014240004a2000124002048800211404003100020a8), (2,0x83100400c10)]),
(71720368890145, [(28,0x2003200200b00004284080094004024800404c020012204004840401140002444008110801042810010905004144000c800023020010940008248100090880022800805401001480400510100142000849008011400203200020a8)]),
(93602372523171, [(18,0x803080004a1000213002004a010011400084440200d000043101000c202002480010910040242400085000414400104a002011400403200080a4)]),
(1926878052521, [(30,0x8003040800b008002900010a1002025000884c08001140004448002111000844280010a100042482010881004140080d00100302020094200024880009080082280008890400214080851080014220004a020012220204500040c840003100080a4), (2,0x23100200c20)]),
(39642584560812, [(25,0x800c800013080010c100102900100a1040025010004a0001114000844440010a00024240200c804003100040c2020024800089110002422000850020148004050800211440003200080c410002a00100a4)]),
(8984410081709, [(15,0x100c4000124810104a0020110808042420010888004142000d000103200040c2100025040009108002140800510200114)]),
(31488556544302, [(21,0x4b0002212800404840801140008448040110808042208010500403404000c800083100040c204002500800890800214200051004012880004520000c802003100400a8)]),
(17810099372851, [(16,0x8003202000a4001013001004a002011220004220400c801003100010c200082280020890400144080050800412808003200020a4)]),
(212828633653, [(3,0x204a02000c80040150)]),
(37397568032953, [(11,0x8c800402c00040a4000091208004240400c81000224010054008014440003204000c4)]),
(22113983771327, [(5,0x4004c000110888003200080850002150)]),
(32301124438987, [(3,0x2094000093008000a4)]),
(4132996919629, [(3,0x804a00801122000302)])]

private def part0 : List Nat × StartCommands :=
  ([4260, 4264, 4292, 4296, 4364, 4372],[.inr [.inr [(40,0x1a800000000000019c00000000019818c18c00000000000000000002800000000000000000000000000000000000001c000000000000000000018), (3,0x0)], .inl 11, .inr [(40,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000000000), (2,0x0)], .inr [(40,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000000), (1,0x0)], .inr [(39,0x1a800000000000019c00000000018c18c18c00000000000000000000000002800000000000000000000000000000001c000000000)], .inr [(38,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(38,0x1a800000000000019c00000019800018c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000000018c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(36,0x1a800000000000019c00019800018c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inl 15, .inr [(35,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028000000000000000000000000)], .inr [(34,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028000000000000000000000)], .inr [(32,0x1a800000000000000000019800018c18c18c000000000000000000000000028000000000000000000000)], .inr [(31,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028000000000000)], .inr [(31,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000028000000000000)], .inr [(29,0x1a800000000000000000019800018c18c18c000000000000000000000000028000000000000)], .inr [(29,0x1a800000019c00000000019800018c18c18c000000000000000000000000028000000000000)], .inr [(28,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000000028)], .inr [(28,0x1a800000000019c00000000019800018c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000000000000000000018c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000019c00000019800018c18c18c18c000000000000000000000000000028)], .inl 27, .inr [(24,0x1a800000000000019c00000000019800018c18c18c18c000000000000000000)], .inr [(23,0x1a800000000000019c00000000019800018c18c18c18c000000000000000)], .inr [(20,0x19c00000000019800018c18c18c000000000000)], .inr [(19,0x1a800000000000019c00000000019800018c18c18c18c000)], .inr [(19,0x1a800000000000019c00000000019800018c18c18c18c000)], .inr [(16,0x19c00000000019800018c18c18c)], .inr [(17,0x1a800000000000019c00000000019800018c18c18c000)], .inr [(16,0x19c00000000019800018c18c18c)], .inr [(16,0x1a800000000000019c00000000019800718c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inr [(10,0x1a800000000019c000000198)], .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(40,0x1a800000000000019c00000000019818c18c00000000000000000002800000000000000000000000000000000000001c000000000000000000018), (3,0x0)], .inl 11, .inr [(39,0x1a800000000000019c00000018c00018c18c00000000000000000000000002800000000000000000000000000000001c000000000)], .inr [(39,0x18c00000000000018c00000018c00018c18c00000000000000000000000002800000000000000000000000000000001c000000000)], .inr [(39,0x1a800000000000019c00000018c00018c18c00000000000000000000000002800000000000000000000000000000001c000000000)], .inr [(36,0x18c00000000000018c00000018c00018c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000018c00018c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(34,0x18c00000000000018c00000000018c00000000000000000000000002800000000000000000000000000000001c)], .inr [(34,0x18c00000000000018c00018c00018c00000000000000000000000002800000000000000000000000000000001c)], .inl 15, .inr [(32,0x1a800000000018c00000000018c00018c18c000000000000000000000000028000000000000000000000)], .inr [(32,0x18c00000000018c00000000018c00018c18c000000000000000000000000028000000000000000000000)], .inr [(32,0x1a800000000018c00000000018c00018c18c000000000000000000000000028000000000000000000000)], .inr [(29,0x18c00000000018c00000000018c00018c18c000000000000000000000000028000000000000)], .inr [(29,0x1a800000000018c00000000018c00018c18c000000000000000000000000028000000000000)], .inr [(27,0x18c00000000000000000018c00018c000000000000000000000000028000000000000)], .inr [(27,0x18c00000018c00000000018c00018c000000000000000000000000028000000000000)], .inr [(26,0x18c00000000018c00000000018c00018c18c000000000000000000000000000028)], .inr [(26,0x1a800000000018c00000000018c00018c18c000000000000000000000000000028)], .inr [(24,0x18c00000000000000000000018c18c000000000000000000000000000028)], .inr [(24,0x18c00000018c00000018c00018c18c000000000000000000000000000028)], .inr [(24,0x18c00000018c00000018c00018c18c000000000000000000000000000028)], .inr [(24,0x18c00000018c00000018c00018c18c000000000000000000000000000028)], .inl 27, .inr [(20,0x18c00000000000018c00000000018c00018c18c000000000000)], .inr [(21,0x18c00000000000018c00000000018c00018c18c000000000000000)], .inr [(20,0x18c00000000000018c00000000018c00018c18c000000000000)], .inr [(17,0x18c00000000000018c00000000018c00018c18c000)], .inr [(16,0x18c00000000000018c00000000018c00018c18c)], .inr [(15,0x18c00000018c00000000018c00018c000)], .inr [(15,0x18c00000000000018c00000000018c00018c000)], .inr [(16,0x18c00000000000018c00000000018c00018c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 11, .inr [(40,0x1a800000000000019c00000019818c18c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000000000), (2,0x0)], .inr [(40,0x1a800000000000019c00000019818c18c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000)], .inr [(40,0x1a800000000000019c00000019818c18c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000000), (1,0x0)], .inr [(38,0x1a800000000000019c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000)], .inr [(38,0x1a800000000000019c00000019818c18c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(36,0x1a800000000000019c00019818c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inl 15, .inr [(35,0x1a800000000019c00000000019818c18c18c18c18c000000000000000000000000028000000000000000000000000)], .inr [(33,0x1a800000000019c00000000019818c18c18c18c18c000000000000000000000000028000000000000000000)], .inr [(34,0x1a800000000019c00000000019818c18c18c18c18c000000000000000000000000028000000000000000000000)], .inr [(31,0x1a800000000000000000019818c18c18c18c000000000000000000000000028000000000000000000)], .inr [(31,0x1a800000000019c00000000019818c18c18c18c18c000000000000000000000000028000000000000)], .inr [(29,0x1a800000000000000000019818c18c18c18c000000000000000000000000028000000000000)], .inr [(29,0x1a800000019c00000000019818c18c18c18c000000000000000000000000028000000000000)], .inr [(28,0x1a800000000019c00000000019818c18c18c18c18c000000000000000000000000000028)], .inr [(28,0x1a800000000019c00000000019818c18c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000000000000000018c18c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000019c00000019818c18c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000019c00000019818c18c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000019c00000019818c18c18c18c18c000000000000000000000000000028)], .inl 27, .inr [(24,0x1a800000000000019c00000000019818c18c18c18c18c000000000000000000)], .inr [(21,0x1a800000000000019c00000000019818c18c18c18c18c000000000)], .inr [(22,0x1a800000000000019c00000000019818c18c18c18c18c000000000000)], .inr [(18,0x19c00000000019818c18c18c18c000000)], .inr [(20,0x1a800000000000019c00000000019818c18c18c18c18c000000)], .inr [(17,0x19c00000000019818c18c18c18c000)], .inr [(18,0x1a800000000000019c00000000019818c18c18c18c000000)], .inr [(16,0x19c00000000019800718c18c18c)], .inr [(16,0x1a800000000000019c00000000019800718c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 395, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 11, .inr [(39,0x1a800000000000019c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000000)], .inr [(38,0x18c00000000000018c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000)], .inr [(38,0x1a800000000000019c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c000000)], .inr [(37,0x18c00000000000018c00000018c18c00000000000000000000000002800000000000000000000000000000001c000000000)], .inr [(36,0x18c00000000000018c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000018c18c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inr [(34,0x18c00000000000018c00018c18c18c00000000000000000000000002800000000000000000000000000000001c)], .inl 15, .inr [(32,0x1a800000000018c00000000018c18c18c18c000000000000000000000000028000000000000000000000)], .inr [(31,0x18c00018c00018c18c00000018c18c18c18c000000000000000000000000028000000000000000000)], .inr [(31,0x1a800000000018c00018c18c18c18c18c18c000000000000000000000000028000000000000000000)], .inr [(30,0x18c00000000000000000018c18c18c000000000000000000000000028000000000000000000000)], .inr [(29,0x18c00000000018c00000000018c18c18c18c000000000000000000000000028000000000000)], .inr [(29,0x1a800000000018c18c00000018c18c18c18c000000000000000000000000028000000000000)], .inr [(27,0x18c00000018c00000000018c18c18c000000000000000000000000028000000000000)], .inr [(26,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000028)], .inr [(26,0x1a800000000018c18c00000018c18c18c18c000000000000000000000000000028)], .inr [(24,0x18c00000000018c00000018c18c18c000000000000000000000000000028)], .inr [(24,0x18c00000018c18c18c18c18c18c18c000000000000000000000000000028)], .inr [(24,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000000000000028)], .inr [(24,0x18c00000018c18c00018c18c18c18c000000000000000000000000000028)], .inl 27, .inr [(20,0x18c00000000000018c00000000018c18c18c18c000000000000)], .inr [(19,0x18c00000000000018c00000000018c18c18c18c000000000)], .inr [(18,0x18c00000000000018c00000000018c18c18c18c000000)], .inr [(18,0x18c00000000018c18c18c000000000000)], .inr [(18,0x18c00000000000018c00000000018c18c18c18c000000)], .inr [(17,0x18c00000000000018c00000000018c18c18c18c000)], .inr [(16,0x18c00000000000018c00000000018c18c18c000000)], .inr [(16,0x18c00000000000018c00000000018c00718c18c)], .inr [(14,0x18c00000000000018c18c00000018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 11,
  .inr [.inr [(39,0x1a800000000000019c00018c00018c18c18c18c18c00000000000000000000000000000002800000000000000000000000001c000)], .inr [(37,0x1a800000000000019c00018c18c18c18c18c00000000000000000000000000000002800000000000000000000000001c000)], .inr [(38,0x1a800000000000019c00018c00018c18c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000018c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inl 15, .inr [(34,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000)], .inr [(35,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(32,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000000000000)], .inr [(31,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000)], .inr [(32,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000)], .inr [(29,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(30,0x1a800000019c00000018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000018c18c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000019c00018c18c18c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000019c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(24,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000)], .inr [(21,0x19c00000018c00018c18c18c18c000000000000000)], .inr [(21,0x1a800000000000019c00000018c00018c18c18c18c18c000000000)], .inr [(20,0x1a800000000000019c00000018c18c18c18c18c18c18c000000)], .inr [(18,0x19c00000018c18c18c18c18c18c000000)], .inr [(19,0x1a800000000000019c00000018c18c18c18c18c18c000000000)], .inr [(18,0x1a800000000000019c00000018c00018c18c18c18c18c)], .inr [(16,0x19c00000018c00018c18c18c18c)], .inr [(16,0x1a800000000000019c00000018c00018c18c18c18c)], .inr [(16,0x1a800000000000019c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a800000019c)], .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4386, 4388, 4392, 4418, 4420, 4424],[.inr [.inr [(38,0x1a800000000000019c00018c00018c18c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(36,0x18c00000000000018c00000018c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(36,0x18c00000000000018c18c00018c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inl 15, .inr [(34,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000)], .inr [(35,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(33,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(32,0x18c00000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000)], .inr [(31,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x18c00000018c00000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(30,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000018c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000018c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(24,0x18c00000000000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000000000018c00000018c00018c18c18c18c18c000000000000000)], .inr [(21,0x18c00000018c00018c18c18c18c000000000000000)], .inr [(21,0x18c00000000000018c00000018c00018c18c18c18c18c000000000)], .inr [(20,0x18c00000000000018c00000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00000018c00018c18c18c18c000000)], .inr [(19,0x18c00000000000018c00000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000000018c00000018c00018c18c18c18c18c)], .inr [(16,0x18c00000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(38,0x1a800000000000019c00018c00018c18c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000018c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(36,0x1a800000000000019c18c00018c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inl 15, .inr [(36,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000000000)], .inr [(35,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(33,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(31,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000)], .inr [(32,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000)], .inr [(29,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x1a800000019c00000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(30,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000019c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000019c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(25,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000000000)], .inr [(24,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000000)], .inr [(21,0x19c00000018c00018c18c18c18c000000000000000)], .inr [(21,0x1a800000000000019c00000018c00018c18c18c18c18c000000000)], .inr [(20,0x1a800000000000019c00000018c00018c18c18c18c18c000000)], .inr [(18,0x19c00000018c00018c18c18c18c000000)], .inr [(19,0x1a800000000000019c00000018c00018c18c18c18c000000000)], .inr [(18,0x1a800000000000019c00000018c00018c18c18c18c18c)], .inr [(16,0x19c00000018c00018c18c18c18c)], .inr [(16,0x1a800000000000019c00000018c00018c18c18c18c)], .inr [(16,0x1a800000000000019c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(7,0x1a800000019c)], .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x18c00000000000018c00018c18c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(36,0x1a800000000000019c00000018c18c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inr [(34,0x18c00000000000018c00018c18c18c00000000000000000000000000000002800000000000000000000000001c)], .inl 15, .inr [(32,0x1a800000000018c00000018c18c18c18c18c000000000000000000000000000000028000000000000000)], .inr [(33,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(33,0x1a800000000018c00000000018c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(29,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x1a800000000018c00000000018c18c18c18c000000000000000000000000000000028000000)], .inr [(28,0x18c00000000000000000018c18c18c000000000000000000000000000000028000000000)], .inr [(27,0x18c00000018c00000000018c18c18c000000000000000000000000000000028000000)], .inr [(28,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000018c00000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000018c00000018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000018c00000018c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(22,0x18c00000000000018c00000000018c18c18c18c000000000000000000)], .inr [(22,0x18c00000000000018c00000000018c18c18c18c000000000000000000)], .inr [(21,0x18c00000000000018c00000000018c18c18c18c000000000000000)], .inr [(19,0x18c00000000000018c00000000018c18c18c18c000000000)], .inr [(18,0x18c00000000000018c00000000018c18c18c18c000000)], .inr [(16,0x18c00000000018c18c18c000000)], .inr [(17,0x18c00000000000018c00000018c18c18c18c000000000)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c)], .inr [(14,0x18c00000000018c18c18c)], .inr [(14,0x18c00000000000018c00000018c18c18c18c)], .inr [(14,0x18c00000000000018c00000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 15, .inr [(34,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000)], .inr [(35,0x18c00000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(33,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000)], .inr [(31,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000028000000000000)], .inr [(32,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x18c00000018c00000018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000018c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000018c00018c18c18c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(24,0x18c00000000000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(24,0x18c00000000000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(22,0x18c00000000000018c00000018c00018c18c18c18c18c000000000000)], .inr [(20,0x18c00000018c00018c18c18c18c000000000000)], .inr [(20,0x18c00000000000018c00000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00000018c18c18c18c18c18c000000)], .inr [(19,0x18c00000000000018c00000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000000018c00000018c00018c18c18c18c18c)], .inr [(16,0x18c00000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 15, .inr [(36,0x1a800000000019c00000018c18c18c18c18c18c18c000000000000000000000000000000028000000000000000000000)], .inr [(33,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000028000000000000)], .inr [(35,0x1a800000000019c18c00018c00018c18c18c18c18c000000000000000000000000000000028000000000000000000)], .inr [(31,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000000000)], .inr [(32,0x1a800000000019c18c00018c00018c18c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000019c00000018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000019c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000019c18c18c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000019c00018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(25,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000000000)], .inr [(23,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000)], .inr [(23,0x1a800000000000019c00000018c00018c18c18c18c18c000000000000000)], .inr [(20,0x19c18c00018c00018c18c18c18c000000000000)], .inr [(21,0x1a800000000000019c00000018c00018c18c18c18c18c000000000)], .inr [(18,0x19c00000018c00018c18c18c18c000000)], .inr [(19,0x1a800000000000019c00000018c18c18c18c18c18c000000000)], .inr [(18,0x1a800000000000019c00000018c00018c18c18c18c18c)], .inr [(16,0x19c00000018c00018c18c18c18c)], .inr [(16,0x1a800000000000019c00000018c18c18c18c18c18c)], .inr [(16,0x1a800000000000019c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 399, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inr [(32,0x1a800000000018c00000000018c18c18c18c000000000000000000000000000000028000000000000000)], .inr [(31,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000000028000000000000)], .inr [(31,0x1a800000000018c00000000018c18c18c18c000000000000000000000000000000028000000000000)], .inr [(31,0x18c00000000000000000018c18c18c000000000000000000000000000000028000000000000000000)], .inr [(30,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000018c00000000018c18c18c18c000000000000000000000000000000028000000000)], .inr [(28,0x18c00000018c00000000018c18c18c000000000000000000000000000000028000000000)], .inr [(28,0x18c00000000018c00000000018c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000018c00000000018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000018c00000018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(22,0x18c00000000000018c00000000018c18c18c18c000000000000000000)], .inr [(21,0x18c00000000000018c00000000018c18c18c18c000000000000000)], .inr [(20,0x18c00000000000018c00000000018c18c18c18c000000000000)], .inr [(19,0x18c00000000018c18c18c000000000000000)], .inr [(19,0x18c00000000000018c00000000018c18c18c18c000000000)], .inr [(18,0x18c00000018c00018c00000000018c18c18c18c000000)], .inr [(17,0x18c00000000000018c00000000018c18c18c000000000)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c)], .inr [(14,0x18c00000000018c18c18c)], .inr [(14,0x18c00000000000018c00000000018c18c18c)], .inr [(14,0x18c00000000000018c00000018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part2 : List Nat × StartCommands :=
  ([4432, 4620, 4628, 4642, 4644, 4648],[.inr [.inl 15, .inr [(34,0x1a800000000018c00018c00018c18c18c18c000000000000000000000000000000028000000000000000000000)], .inr [(31,0x18c00000000018c00018c00018c18c18c18c000000000000000000000000000000028000000000000)], .inr [(31,0x1a800000000018c00018c00018c18c18c18c000000000000000000000000000000028000000000000)], .inr [(29,0x18c00000000000018c00018c18c18c000000000000000000000000000000028000000000000)], .inr [(30,0x18c00000000018c00018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000018c00018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(28,0x18c00000000000018c00018c18c18c000000000000000000000000000000028000000000)], .inr [(28,0x18c00000000018c00018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000018c00018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000000000000018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000018c18c00018c18c00018c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(23,0x18c00000000000018c00018c00018c18c18c18c000000000000000000000)], .inr [(21,0x18c00000000000018c00018c00018c18c18c18c000000000000000)], .inr [(20,0x18c00000000000018c00018c00018c18c18c18c000000000000)], .inr [(18,0x18c00018c00018c18c18c000000000000)], .inr [(19,0x18c00000000000018c00018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000000018c00018c00018c18c18c18c000000)], .inr [(16,0x18c00018c00018c18c18c000000)], .inr [(16,0x18c00000000000018c00018c00018c18c18c18c)], .inr [(14,0x18c00018c00018c18c18c)], .inr [(14,0x18c00000000000018c00018c00018c18c18c)], .inr [(14,0x18c00000000000018c00018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 15,
  .inr [.inr [(32,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000028000000000)], .inr [(30,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000000)], .inr [(31,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(30,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000018c18c18c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(24,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c00018c18c18c18c000000000000000)], .inr [(21,0x1a800000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(20,0x1a800000000018c00000000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00000000018c18c18c18c18c18c000000)], .inr [(19,0x1a800000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x1a800000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x1a8)], .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x18c00018c00000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(30,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(24,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c00018c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(20,0x18c00018c00018c00000000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00018c00000000018c00018c18c18c18c000000)], .inr [(19,0x18c00000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(31,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x1a800018c00000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(30,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(25,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000000000)], .inr [(24,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(21,0x18c00000000018c00018c18c18c18c000000000000000)], .inr [(21,0x1a800000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(20,0x1a800000000018c00000000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00018c00018c00018c18c18c18c000000)], .inr [(19,0x1a800000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x1a800000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(4,0x1a8)], .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(29,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(29,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000028000000)], .inr [(27,0x18c00000000000018c00018c18c18c000000000000000000000000000000028000000)], .inr [(28,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000000018c00018c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(22,0x18c00000000000000000018c00018c18c18c18c000000000000000000)], .inr [(22,0x18c00000000000000000018c00018c18c18c18c000000000000000000)], .inr [(21,0x18c00000000000000000018c00018c18c18c18c000000000000000)], .inr [(19,0x18c00000000000000000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000000000000018c00018c18c18c18c000000)], .inr [(16,0x18c00018c18c18c000000)], .inr [(17,0x18c00000000000000000018c00018c18c18c000000000)], .inr [(16,0x18c00000000000000000018c00018c18c18c18c)], .inr [(14,0x18c00018c18c18c)], .inr [(14,0x18c00000000000000000018c00018c18c18c)], .inr [(14,0x18c00000000000000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part3 : List Nat × StartCommands :=
  ([4674, 4676, 4680, 4688, 4866, 4868],[.inr [.inr [(30,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x18c00018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(24,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(24,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(22,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000)], .inr [(20,0x18c00000000018c00018c18c18c18c000000000000)], .inr [(20,0x18c00000000018c00000000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00000000018c00018c18c18c18c000000)], .inr [(19,0x18c00000000018c00000000018c18c18c18c18c18c000000000)], .inr [(18,0x18c00000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(30,0x1a800000018c00000000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000000018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000018c00018c18c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(25,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000000000)], .inr [(23,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(23,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(20,0x18c00000000018c00018c18c18c18c000000000000)], .inr [(21,0x1a800000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(18,0x18c00000000018c00018c18c18c18c000000)], .inr [(19,0x1a800000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x1a800000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [(5,0x1a8)], .inl 411, .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(28,0x18c00000000000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800000000000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000000018c00018c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(22,0x18c00000000000000000018c00018c18c18c18c000000000000000000)], .inr [(21,0x18c00000000000000000018c00018c18c18c18c000000000000000)], .inr [(20,0x18c00000000000000000018c00018c18c18c18c000000000000)], .inr [(19,0x18c00018c18c18c000000000000000)], .inr [(19,0x18c00000000000000000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000000000000018c00018c18c18c18c000000)], .inr [(17,0x18c00000000000000000018c00018c18c18c000000000)], .inr [(16,0x18c00000000000000000018c00018c18c18c18c)], .inr [(14,0x18c00018c18c18c)], .inr [(14,0x18c00000000000000000018c00018c18c18c)], .inr [(14,0x18c00000000000000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(28,0x18c00018c00000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(28,0x1a800018c00000000018c00018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c00000000000000018c18c18c18c000000000000000000000000000000000028)], .inr [(26,0x18c18c00000018c00018c18c18c18c000000000000000000000000000000000028)], .inl 27, .inr [(23,0x18c00000018c00000000018c00018c18c18c18c000000000000000000000)], .inr [(21,0x18c00000018c00000000018c00018c18c18c18c000000000000000)], .inr [(20,0x18c00000018c00000000018c00018c18c18c18c000000000000)], .inr [(18,0x18c00000000018c00018c18c18c000000000000)], .inr [(19,0x18c00000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000018c00000000018c00018c18c18c18c000000)], .inr [(16,0x18c00000000018c00018c18c18c000000)], .inr [(16,0x18c00000018c00000000018c00018c18c18c18c)], .inr [(14,0x18c00000000018c00018c18c18c)], .inr [(14,0x18c00000018c00000000018c00018c18c18c)], .inr [(14,0x18c00000018c00000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inr [(25,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000000000)], .inr [(24,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x18c00000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c00018c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(20,0x18c00000000018c00000000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00000000018c00018c18c18c18c000000)], .inr [(19,0x18c00000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x18c00000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inr [(25,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000000000)], .inr [(24,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000000)], .inr [(23,0x1a800000000018c00000000018c00018c18c18c18c18c000000000000000)], .inr [(21,0x18c00000000018c00018c18c18c18c000000000000000)], .inr [(21,0x1a800000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(20,0x1a800000000018c00000000018c00018c18c18c18c18c000000)], .inr [(18,0x18c00000000018c18c18c18c18c18c000000)], .inr [(19,0x1a800000000018c00000000018c00018c18c18c18c000000000)], .inr [(18,0x1a800000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c00018c18c18c18c)], .inr [(16,0x1a800000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 411, .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4872, 4880, 4896, 4928, 5132, 5140],[.inr [.inl 27, .inr [(23,0x18c00000000000000000000018c18c18c18c18c000000000000000000000)], .inr [(22,0x18c00000000000000000000018c18c18c18c18c000000000000000000)], .inr [(21,0x18c00000000000000000000018c18c18c18c18c000000000000000)], .inr [(19,0x18c18c18c18c000000000000000)], .inr [(19,0x18c00000000000000000000018c18c18c18c18c000000000)], .inr [(18,0x18c00000000000000000000018c18c18c18c18c000000)], .inr [(16,0x18c18c18c18c000000)], .inr [(17,0x18c00000000000000000000018c18c18c18c000000000)], .inr [(16,0x18c00000000000000000000018c18c18c18c18c)], .inr [(14,0x18c18c18c18c)], .inr [(14,0x18c00000000000000000000018c18c18c18c)], .inr [(14,0x18c00000000018c00000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inr [(23,0x18c00000018c00000018c00018c18c00418c18c000000000000000000000)], .inr [(22,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(21,0x18c00000018c00000018c00018c18c18c18c18c000000000000000)], .inr [(19,0x18c00000018c00018c18c18c18c000000000000000)], .inr [(19,0x18c00000018c00000018c00018c18c18c18c18c000000000)], .inr [(18,0x18c00018c18c00000018c00018c18c18c18c18c000000)], .inr [(16,0x18c18c00018c18c00018c18c18c18c000000)], .inr [(17,0x18c00000018c00000018c00018c18c18c18c000000000)], .inr [(16,0x18c00000018c00000018c00018c18c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inr [(23,0x18c18c00018c00000018c00018c18c18c18c18c000000000000000000000)], .inr [(22,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(21,0x18c00000018c00000018c00018c18c18c18c18c000000000000000)], .inr [(19,0x18c00000018c00018c18c18c18c000000000000000)], .inr [(19,0x18c18c00018c00000018c00018c18c18c18c18c000000000)], .inr [(18,0x18c00000018c00000018c00018c18c18c18c18c000000)], .inr [(16,0x18c18c00000018c00018c18c18c18c000000)], .inr [(17,0x18c18c00000018c00000018c18c18c18c18c18c000000000)], .inr [(16,0x18c18c00018c00000018c00018c18c18c18c18c)], .inr [(14,0x18c00018c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c18c18c18c)], .inr [(14,0x18c00018c00000018c00000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 27, .inr [(23,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000000)], .inr [(22,0x18c00000018c00000018c00018c18c18c18c18c000000000000000000)], .inr [(21,0x18c00000018c00000018c00018c18c18c18c18c000000000000000)], .inr [(19,0x18c00000018c00018c18c18c18c000000000000000)], .inr [(19,0x18c00000018c00000018c00018c18c18c18c18c000000000)], .inr [(18,0x18c18c00018c18c00018c00018c18c18c18c18c000000)], .inr [(16,0x18c00018c18c00018c00018c18c18c18c000000)], .inr [(17,0x18c00000018c00000018c18c18c18c18c18c000000000)], .inr [(16,0x18c00000018c00000018c00018c18c18c18c18c)], .inr [(14,0x18c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c00000018c00018c18c18c18c)], .inr [(14,0x18c00000018c18c00018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 27,
  .inr [.inr [(21,0x18c00000000000018c00000000018c00018c18c18c18c18c000000000)], .inr [(18,0x18c00000000018c00018c18c18c18c000000)], .inr [(20,0x18c00000000000018c00000000018c00018c18c18c18c18c000000)], .inr [(17,0x18c00000000018c00018c18c18c18c000)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5186, 5188, 5192],[.inr [.inr [(19,0x18c00000000000018c00000000018c00018c18c18c18c18c000)], .inr [(17,0x18c00000000018c00018c18c18c18c000)], .inr [(18,0x18c00000000000018c00000000018c18c18c18c18c18c000000)], .inr [(18,0x18c00000000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00018c00018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(19,0x18c00000000000018c00000000018c00018c18c18c18c18c000)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(17,0x18c00000000000018c00000000018c18c18c18c18c18c000)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c18c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr [], .inr []],
  .inr [.inr [(17,0x18c00000000018c00018c18c18c18c000)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(15,0x18c00000000018c00018c18c18c000)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(14,0x18c00000000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(18,0x18c00000000000018c00000000018c00018c18c18c18c18c)], .inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inr []],
  .inr [.inr [(16,0x18c00000000018c00018c18c18c18c)], .inr [(14,0x18c18c18c00000018c18c18c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383]])
private def part6 : List Nat × StartCommands :=
  ([5200, 5252, 5256, 5280, 5312, 6184],[.inr [.inr [(16,0x18c00000000000018c00000000018c00018c18c18c18c)], .inr [(14,0x18c00000000018c00018c18c18c)], .inr [(14,0x18c00000000000018c00000000018c00018c18c18c)], .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inr [.inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383, .inl 383],
  .inl 383])
private def part7 : List Nat × StartCommands :=
  ([6216, 6224, 6280, 6304, 6336, 6408],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part8 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 6664, 6672, 6688],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part9 : List Nat × StartCommands :=
  ([6720, 6912, 7176, 7184, 7200, 7232],[.inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383])
private def part10 : List Nat × StartCommands :=
  ([7296],[.inl 383])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 48, 640, 1280, 4242] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 48, 640, 1280, 4242] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 48, 640, 1280, 4242] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart418

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H1_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 2560, 4648], [10, 20, 160, 2560, 6464], [10, 36, 80, 2176, 4744], [10, 36, 80, 2176, 6184], [10, 36, 144, 320, 4626], [10, 36, 144, 320, 4740], [10, 36, 144, 576, 4872], [10, 36, 144, 768, 4372], [10, 36, 144, 2560, 4620], [10, 36, 144, 2560, 5312], [10, 48, 192, 768, 4244], [10, 48, 192, 768, 5140], [10, 48, 192, 768, 5380], [10, 48, 640, 1280, 4242]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart75.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart90.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart136.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart141.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart157.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart163.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart198.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart229.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart315.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart337.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart363.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart394.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart408.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart418.tail
