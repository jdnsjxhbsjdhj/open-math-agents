import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1

private def range1 : List (List Nat) := [[10, 20, 160, 2560, 4172]]
private def range2 : List (List Nat) := [[10, 20, 160, 2560, 5186], [10, 36, 80, 640, 5378], [10, 36, 144, 576, 6192], [10, 36, 144, 768, 4740], [10, 36, 144, 768, 5138], [10, 36, 144, 768, 7184], [10, 36, 144, 2560, 4392]]

private def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
private def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 2560, 4172], [10, 20, 160, 2560, 5186], [10, 36, 80, 640, 5378], [10, 36, 144, 576, 6192], [10, 36, 144, 768, 4740], [10, 36, 144, 768, 5138], [10, 36, 144, 768, 7184], [10, 36, 144, 2560, 4392]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1

namespace RangeProof1

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart68

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(41458885568518, [(30,0x8002300400888002214002083030020a0008520200944001050410013010084880401210010450102110804042400410884003200800c20c003020808b0002023000188a000422400808882a0212020050810013000204890001120008340200052), (7,0x300c801803100008c1000430200809402002480100910)]),
(1972514661002, [(30,0x40222080083004014802005100461410100502008130100048800c1210020482200114020042400210480403400100c800403080008c0880028280809089002306000891000222840084841014280004c001012802004890400d00040308010052), (9,0x100d000803202800c409003042008c0810025008809080202300002890)]),
(53577855378827, [(30,0x2001220020484400114012044202010c200042402010888004124000d004803100800c100803020240a400102880048a10280282180094200024200088c0200228008089004022202008489001502000508040128002049040012200404480200c2), (13,0x20d002a03080200c0806024404008c0820224080083080020a080054002014804005080009409000490)]),
(12292705726988, [(30,0x201500080520001144004050802114080204c00011240402488001120804045000410c100042400110482043200080c208103040008a402002880400a10010250200090800423040008a0004222000884880014208004920001220010448200052), (11,0x4d000013200200c400033040800920001244004090880423000148904102140808828)]),
(88219268678418, [(30,0x1002221000828040150010250400093000204900201221000484400120802045020010c00124220010d000803204000c408002900080a10200282010090801023001008a0400224100088840015010005080041308000490002122600044a100052), (9,0x104d000023100800c200083040004c0800824800089088082302008890)]),
(10021194440731, [(30,0x80120c0400828003144200250800114080804c0800122000a45004090c080042801010902003080800c102003020008b000022900100a220002840010a0804025004008c00202240180888004212008050a00013040084a00081240020308040052), (8,0x83200100c40800302104092010023002008902002220180850)]),
(83325226914340, [(30,0x94200025042001240100488020121080248208010c200042480010880104120008c408003041800c0a0002880020a10080282024094000424200808c00842284000890200222200084810014200404c001012808004920001120100340080052), (12,0x2003200006c201003040004c08002250001292008024220008c002021400828280081500220510)]),
(54511905675305, [(30,0x41500010520800142200050400414080044c020012400144840021108004430040109001042200810480043402000c400043040400c080802908000a22000284008090810023028008a0200222004050840013020004a00101220020448800052), (11,0x2000d00201320020cc400803080200c0800224400048c0008222040085000120c0040828)]),
(47019190891692, [(30,0x80150000251008014202005040821408808490800122010048240010c100042800090920803200440c208003040200b000042884010a0920024210008c00082244000848020150006050800213020004a008012220004480080d00200308004052), (10,0x43400802c800023020020940020248180091004024200808c00802140004828)]),
(58996663095475, [(30,0x948000250850014101004840021208044450010110800443010010a020042430010480103400500c100042c00008a20010284080094000224210088a00082240040888400212080050a00013000104a008012241004488000d00008308400052), (13,0xad001003200200c20008302008092080024400409081002300080890880a220800830000a0a0040540)]),
(39466682221749, [(30,0x220c01005208001440100508001141040048808012100044500101108020430008108a0804120008d008003200080c422003080080c082002c00200a400802880040a10080282200090840023000408a0200222004084804015020004880040d0), (11,0x4c802003100020c200203040008c08800250001292000424200408c00882240004850)]),
(74891901765693, [(30,0x8148002051000814108004881001210004482400114020043020010a20004220100c401003080400c104003022000b000202900100a200202843000a0800424240008c00802288100890010212004050840013040004480080d0210030a000052), (12,0x103201000c408003080c0094020024800089081002300008890140222002085010020c0010540)]),
(14995143565376, [(30,0x403400080c4000130800109408002240200888080214010083002020a01005080081410100502004924200048200811080044120008d004003100020c200203040020a401002840400a0800225080008a000822440004c000212801003410000c2)]),
(1347059583940, [(30,0x803081000c100012500040910100222004083002020a0100540080144010050801014104004c00041220040424801108a0004120100d000103080080c104003020080a4200428404009408002282000888002212020054004012810004480040c2), (1,0x20d00)]),
(1660274910150, [(30,0x10148000450808014120005021401240400484800120802044204010a02004244800d002003200400c402003080200c080082c00820a4100028401009082002280080890020222400084820014208004a200812408004880021120800340400052), (12,0x123100008c200023042200940010248000291008024220008c0080224004088820020c0080828)]),
(109561232003659, [(30,0x1021404008300009500080520020144000450400214080024c010012404004840009108010428002109080042204010480023200010c200103040020c080802900200a100402820100940200242000888900015004004a010012404004881000c2), (7,0x8c800803100010c202003021002910000a241010888)]),
(68483843213781, [(21,0x20c1000224200208300061500010520400120800443000090a00044120020c802003040100c088002c02000a2001025000408c0100222000854200012402003400800c2)]),
(73480804051542, [(17,0x10c104002502000910200242080085001014080404c000811400404420018d000043040008a21000250000854004012410004880100c2)]),
(77178578809177, [(9,0x20d00200320001092000814404004420010d0000815004004900200d0)]),
(37418723524827, [(4,0x8010880022c040004a1000124)]),
(10635651852893, [(10,0x2002500800490100121002043000110890003200200b000082500080540010124)]),
(97383083971294, [(17,0x100d004003200400c10000a42000285004014408004c0008114080044280010a00103400008c800083020100b0000215040004c0800112)]),
(44035707470176, [(9,0x400888002130008042800110490003100020b000082882000540008128)]),
(90763676203874, [(14,0xb040100940008130200049000090c001042808010880204120008c800103100400a0a000250008084a000122)]),
(15746173984867, [(6,0x20340001044200090a08003100008b00004230)]),
(11904672475623, [(6,0x4034000104280040d0001029000808c0008124)]),
(35517735488493, [(3,0x80d0000810881002c0)]),
(108342787351664, [(9,0x2000d0004030410004280080d000023100008b0001028202004904000c2)]),
(764907460210, [(3,0x1009400021480080250)]),
(48970442492919, [(9,0x200d0020030420009200009440040482100108800829004003400800c2)])]

private def part0 : List Nat × StartCommands :=
  ([4178, 4242, 4290, 4304, 4370, 4386],[.inr [.inr [(38,0x0)], .inl 768, .inr [(36,0x0)], .inl 768, .inr [(37,0x0)], .inl 768, .inr [(36,0x0)], .inl 768, .inr [(34,0x0)], .inl 768, .inr [(33,0x0)], .inl 768, .inr [(33,0x0)], .inr [(29,0x0)], .inl 768, .inr [(28,0x0)], .inl 768, .inr [(28,0x0)], .inr [(28,0x0)], .inr [(22,0x0)], .inl 768, .inr [(20,0x0)], .inl 768, .inr [(19,0x0)], .inl 768, .inr [(17,0x0)], .inl 768, .inr [(17,0x0)], .inr [(14,0x0)], .inl 768, .inr [(12,0x0)], .inl 768, .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inl 768, .inr [(7,0x0)], .inl 768, .inr [(7,0x0)], .inr [(4,0x0)], .inl 768, .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inl 768, .inr [], .inr [], .inr [], .inr []],
  .inl 31,
  .inr [.inr [(40,0x0)], .inr [(39,0x0)], .inr [(39,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(38,0x0)], .inr [(36,0x0)], .inr [(37,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 800, .inl 800, .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inr [(31,0x0)], .inl 800, .inl 800, .inl 800, .inr [(28,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inl 800, .inl 800, .inl 800, .inl 800, .inr [(15,0x0)], .inl 800, .inl 800, .inl 800, .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inl 800, .inl 800, .inr [(6,0x0)], .inl 800, .inl 800, .inr [(4,0x0)], .inr [], .inl 800, .inr [], .inr [], .inl 800, .inl 800],
  .inr [.inr [(36,0x0)], .inr [(37,0x0)], .inr [(38,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4388, 4392, 4400, 4418, 4432, 4626],[.inr [.inr [(38,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(20,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(32,0x0)], .inr [(32,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(37,0x0)], .inr [(37,0x0)], .inr [(36,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(32,0x0)], .inr [(29,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(28,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(29,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(27,0x0)], .inr [(27,0x0)], .inr [(26,0x0)], .inr [(26,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4642, 4644, 4648, 4656, 4674, 4688],[.inr [.inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(24,0x0)], .inr [(25,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(36,0x0)], .inr [(35,0x0)], .inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(35,0x0)], .inr [(34,0x0)], .inr [(34,0x0)], .inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(34,0x0)], .inr [(34,0x0)], .inr [(33,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4752, 4800, 4866],[.inr [.inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(32,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(31,0x0)], .inr [(23,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(31,0x0)], .inr [(31,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(30,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(24,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([4868, 4872, 4880, 4896, 4928, 5138],[.inr [.inr [(23,0x0)], .inr [(23,0x0)], .inr [(25,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(23,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(23,0x0)], .inr [(24,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(20,0x0)], .inr [(21,0x0)], .inr [(19,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(14,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5154, 5156, 5160, 5168, 5186, 5200],[.inr [.inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(14,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(16,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(15,0x0)], .inr [(15,0x0)], .inr [(13,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part6 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5264, 5312, 5378],[.inr [.inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(14,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(12,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(12,0x0)], .inr [(12,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []]])
private def part7 : List Nat × StartCommands :=
  ([5380, 5384, 5392, 5408, 5440, 6184],[.inr [.inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(8,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part8 : List Nat × StartCommands :=
  ([6192, 6224, 6280, 6288, 6336, 6408],[.inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part9 : List Nat × StartCommands :=
  ([6416, 6432, 6464, 7176, 7184, 7200],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part10 : List Nat × StartCommands :=
  ([7232, 7296, 7424],[.inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part8 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check9 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part9 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check10 : checkPackedFirst [10, 20, 160, 2560, 4172] tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 4172] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 4172] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart68

set_option maxHeartbeats 4000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 2560, 4172]] at hx
  have he := List.mem_singleton.mp hx
  subst xs
  simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart68.tail

end RangeProof1

namespace RangeProof2

/- Check the listed normalized inside-star prefixes. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart83

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(40191797202177, [(14,0xb200100c08002250200092080424400108c00082240002888020214020084800220c00208280801480002508)]),
(17990378892166, [(11,0x200c8000430200809402002480400888400214002084800820c08008280009440002504)]),
(71825771856403, [(14,0x203400002c80000b080100c10100302004094080024200808c0004214040084800420c02008280081440080508)]),
(58879978856602, [(12,0x83400008c808003080400920000a4200028c0002224020088820021200108300011440020508)]),
(1340262694043, [(12,0x83040010c080402500040920000a420a00890004222008085000120c02008280011440004504)]),
(112016317686174, [(16,0x13200022c200303040100c08100250004092012024404029080022300002890080214000484808020a00105200009420080504)]),
(63865242649902, [(12,0x1003400010c2000324402008c00102240100888100214000884804020c01008280011420040504)]),
(40407765437874, [(3,0x80090802020c0010520)]),
(50200594879283, [(4,0x130402028880201480002508)]),
(48249890243381, [(3,0x40094000220c0100520)]),
(41370537731008, [(3,0x800d000802220080850)]),
(36854579106758, [(4,0x230802009400102220004508)])]

private def part0 : List Nat × StartCommands :=
  ([5252, 5256, 5264, 5380, 5384, 5392],[.inl 31,
  .inl 31,
  .inl 31,
  .inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inl 800, .inl 800, .inr [(6,0x0)], .inl 800, .inl 800, .inl 800, .inr [(4,0x0)], .inr [], .inl 800, .inr [], .inl 800],
  .inr [.inr [(7,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(5,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5408, 6184, 6192, 6216, 6224, 6280],[.inr [.inr [(7,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6288, 6336, 6408, 6416, 6432, 6464],[.inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([7176, 7184, 7200, 7296, 7424],[.inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 20, 160, 2560, 5186] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 20, 160, 2560, 5186] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 20, 160, 2560, 5186] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 20, 160, 2560, 5186] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 20, 160, 2560, 5186] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 20, 160, 2560, 5186] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart83

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart108

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(110344959962502, [(14,0x403200004c400023040010c080082880020a10020250080092004024400028c002022800108880042120802828)]),
(97494015789832, [(15,0x8c802003100020c200403040500b001022900400a2004028400029102002280010890400222000484800220c0040828)]),
(62312772798985, [(14,0x8003200004c201003040002c080802c01000a4000228808009201002440040908004230001089010020c0080828)]),
(54584919800336, [(14,0x8003200100c408003080008c08000ac01400a40400250000492010024220008a080022400408884002122400830)]),
(6204786002321, [(8,0x803080080c10040288004094040024220008a00012240020828)])]

private def part0 : List Nat × StartCommands :=
  ([6184, 6192, 6216, 6280, 6288, 6304],[.inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15],
  .inr [.inr [(2,0x0)], .inr [(4,0x0)], .inr [(4,0x1c000)], .inr [(3,0x0)], .inr [(3,0x1c)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inl 15, .inl 15, .inr [(3,0x0)], .inl 15, .inl 15, .inl 15],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x1c)], .inr [(4,0x1c)], .inl 15, .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x1c)], .inr [(4,0x1c)], .inr [(4,0x1c01c)], .inl 15, .inl 15, .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6336, 6408, 6416, 6432, 6464, 6664],[.inr [.inr [(4,0x1c)], .inr [(4,0x1c)], .inr [(4,0x1c)], .inl 15, .inl 15, .inl 15, .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inr [], .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr [], .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr [], .inr []],
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 15])
private def part2 : List Nat × StartCommands :=
  ([6672, 6688, 6720, 6912, 7176, 7184],[.inl 15,
  .inl 15,
  .inl 15,
  .inr [.inl 15, .inl 15, .inl 15, .inl 15, .inr []],
  .inl 15,
  .inl 15])
private def part3 : List Nat × StartCommands :=
  ([7200, 7232, 7296],[.inl 15,
  .inl 15,
  .inl 15])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 80, 640, 5378] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 80, 640, 5378] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 80, 640, 5378] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 80, 640, 5378] tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 80, 640, 5378] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 80, 640, 5378] tables [part0, part1, part2, part3] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

end E19InsideThirteenFourCheckedPart108

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart205

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(27874791956480, [(3,0x200d000102a00400848)]),
(9694314333571, [(3,0x800c400202a00008908)]),
(83608445408260, [(7,0x8c80000b021000b0040028200209400042300100848)]),
(50044215056776, [(3,0x800c40000ac00080888)]),
(88100802796939, [(3,0x20d0000128200088c0)]),
(49174155104671, [(3,0x1000c080022a00080940)])]

private def part0 : List Nat × StartCommands :=
  ([6216, 6280, 6336, 6408, 6464, 6664],[.inr [.inr [(1,0x0)], .inr [(1,0x0)], .inl 879, .inr []],
  .inr [.inr [], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [(1,0x0)], .inr [(1,0x0)], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([6784, 6912, 7176, 7232, 7296, 7424],[.inr [.inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 576, 6192] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 576, 6192] tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 576, 6192] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 576, 6192] tables [part0, part1] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact check0
  · exact check1

end E19InsideThirteenFourCheckedPart205

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart248

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(81063532926976, [(27,0x200d000803040020a400402881000a10840282002094080024400809088142280004888008214042084810020c0040520040142090050400413008204880081208800450004111001044204010a0004414001104810040c)]),
(5315846832643, [(26,0x4003200800c400803082000a40a002881010a1000324810009100022420410888040214100084800120c0120540000948200051000114201005040081280010482800114000244280010c2000414800104800440c)]),
(56921605460996, [(30,0x1003100020c200023040004a404002882020a10208250100092000423001008a010822200108500402120400830000a0a0200520004144008050800414100204a040012208004821001140100448001111080044208810a00204220101050100412)]),
(107218818411272, [(26,0x83400800c400083080008a401002880004a0801024809009100102280004888004214010084800220c1000510080142104050440014080104a01001220040444080110800843000410a0010422080105000840c)]),
(53207485123081, [(24,0x13080200c10000b021000a400022880200a100022820080920100244004084810020c00808280301500040510004141004050204013000044a01001208080448040111020044204010a0004422)]),
(2324701981578, [(25,0x2200c808003102000c108023020004a400102880800a10002282004092002024400808c001022800088880012120010828040148020051000614100204c000812200204822001140400414002104900040c)]),
(6187186251147, [(26,0x83400004c400803080200c088002900800a200042840014a0880024820008a0004222004085020020c0800540020148200050400094080404a0200122100045000111200204420201088800414200104802040c)]),
(96847950027278, [(26,0x2803400800c800103101000c100023020040a200102842000a0880025002009080202280108848010a0c008082800a148008050880013002004a00009220010482010114004844400810c0002428400104800240c)]),
(63828684720660, [(27,0x6d000103100040c102003021800a401002880010a1000128200809084002300002888000a0c0100828001148020250400114080804c000812800224880041208020450020112008044200090c00204281001088200414)]),
(57278495145112, [(23,0x104c800803080004a400042880840a08000a4400408a0008222000285008021200048301001480400510004142200050400114088004c00101120040444010110840443000410a000440c)]),
(10171342020897, [(26,0x8043402800c802003020200a400502880010a102002500400920100a44044090801023008008880202140010828000950020050800414088004882001208100450082112000843008010a0100414040104820040c)]),
(831379539107, [(16,0x2003400004c800803080800a08020248001091000424220008c001020c00025200201420800504020122000844404010c200040c)]),
(35361022674469, [(19,0x400c800103080004c080012840004920008244000a8c002020a2000540001142004050404014080024a0400122004044808011102004420009088010414)]),
(29494089690150, [(17,0x2000c801003040080c084002500002908010230010084800420a020051080014100105020021282000450040110820043080010a040040c)]),
(110059116708265, [(22,0x803200200c201002900008a0802025000089100082280400850001212000483001020a001054000814400105080021300002488001112000844200110c0020414100104800240c)]),
(6205079159086, [(27,0x2000c081002820100940004248004091002024203008c00442280400888040214010083040020a00105400021440400508010141002050200413010084a00801140008448004111008043002010a0800422080105000440c)]),
(19966837265072, [(11,0x1000c208043040004908001230005054001014820005100011408400488110112001040c)]),
(56782328547890, [(5,0x2000c1004022808008880081500400502)]),
(29352823980851, [(5,0x200c20040250000890820014080404c0)]),
(29839513027125, [(6,0x203200008c0880025000048500011410080482)]),
(101304500787255, [(11,0x10c80001282200094001024200088a008020c08005400201208800450800108820040c)]),
(93141098814264, [(3,0x80094000420c0002502)]),
(17951429890233, [(3,0x40a200802420800422)]),
(27651944303437, [(3,0x8c10004108800440c)]),
(82077802080334, [(7,0x40c800402900004a2020021408008480021440018422)])]

private def part0 : List Nat × StartCommands :=
  ([5132, 5138, 5140, 5154, 5160, 5168],[.inr [.inr [(23,0x0)], .inr [(23,0x0)], .inr [(22,0x0)], .inr [(22,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(21,0x0)], .inr [(23,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(24,0x0)], .inr [(22,0x0)], .inr [(23,0x0)], .inr [(21,0x0)], .inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(19,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(10,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(19,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(20,0x0)], .inr [(21,0x0)], .inr [(18,0x0)], .inr [(20,0x0)], .inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5186, 5188, 5192, 5200, 5250, 5256],[.inr [.inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(22,0x0)], .inr [(20,0x0)], .inr [(20,0x0)], .inr [(19,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(5,0x0)], .inr [], .inr [], .inr [], .inr [], .inr []],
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
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 4740] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 4740] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 4740] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 4740] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 4740] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 4740] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 768, 4740] tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 4740] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 4740] tables [part0, part1, part2, part3, part4, part5, part6] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart248

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart253

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(13443567818752, [(21,0x1000c800102a00020a400402882100a08008250001092080024400809088102280004888008214042084810020c0010540050148110050824014108204880041110100428)]),
(22909794485635, [(22,0x43200800c400803080080a808002900800a2080428400209400032480008908008228048088804021400048308401500002520001142001050440012820004881001210080428)]),
(88391302515209, [(18,0x13080002c080032a01000a400022880008a082002480600910080222004084802020c0020540100148001050410012800204884401210100428)]),
(19911653534602, [(19,0x200c800013102000c080102a00040a20000a84004092002024400808c0010228020088800420a0400540040148001050400813000024a00081220800444)]),
(88659150889099, [(25,0x20d004003201000c400803080200c080042a03000a404002840002a08400250200092040024410008c0800228004085040020a1000540100142300050400113001004a0c0012100044484401111000428)]),
(96847950027278, [(22,0x2803400800c800103100008c080012a000c0a200102842000a0880025002009080202280108848010a0c0080828004150002852002014220004c008012800104840121110002428)]),
(81420862372372, [(20,0x11b400040c402003020200a802002900400a200042840004a0802024200028884002140002830001148000250402013000204a000092200104840201120020428)]),
(3990179828891, [(21,0x100c400012881200a10080282004092000224400029080402300080850042212000483008020a0004540400148200050800114100804c084012210004840041110500428)]),
(94146397980064, [(17,0x4c201002a00410a1001025002009200202440100908010228000888800420a000850804014110004a010012201004848001120010444)]),
(37505211720482, [(20,0x803400100c80000a900010a200802840008940400244000890808023000048a0009222000285020020c0010520080142001050408213000084880021210004448)]),
(88807039966371, [(18,0x43401000c800803080020c0820025008008c08002220002850080212004083000120a0100540010148008050800413000804880021120008444)]),
(28322667536681, [(3,0x200c2000121200084c0)]),
(64415959594156, [(10,0x43400002c800023022000a40080284080091040024200408c000120a10004a0)]),
(76573799317806, [(5,0x4a1008023000108300021280008448)]),
(46501144170672, [(4,0x40030800408480011420020444)]),
(12826326696755, [(11,0x200c208002900010a100022440008908100230010084801020a00805202001300100488)]),
(108016507748917, [(3,0x80d0000128800408c0)])]

private def part0 : List Nat × StartCommands :=
  ([5160, 5188, 5192, 5252, 5256, 5280],[.inr [.inr [(17,0x0)], .inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(18,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(18,0x0)], .inr [(16,0x0)], .inr [(17,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(17,0x0)], .inr [(17,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(5,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []]])
private def part1 : List Nat × StartCommands :=
  ([5312, 5380, 5384, 5408, 5440, 6184],[.inr [.inr [(17,0x0)], .inr [(15,0x0)], .inr [(15,0x0)], .inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(5,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(8,0x0)], .inr [(7,0x0)], .inr [(7,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(9,0x0)], .inr [(11,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(7,0x0)], .inr [(9,0x0)], .inr [(8,0x0)], .inr [(10,0x0)], .inr [(6,0x0)], .inr [(6,0x0)], .inr [(8,0x0)], .inr [(6,0x0)], .inr [(7,0x0)], .inr [(6,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part2 : List Nat × StartCommands :=
  ([6192, 6216, 6224, 6280, 6304, 6336],[.inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(4,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(4,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []]])
private def part3 : List Nat × StartCommands :=
  ([6408, 6416, 6432, 6464, 6664, 6672],[.inr [.inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [(3,0x0)], .inr [], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [(2,0x0)], .inr [(3,0x0)], .inr [(2,0x0)], .inr [(2,0x0)], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr [], .inr []]])
private def part4 : List Nat × StartCommands :=
  ([6688, 6720, 6784, 7176, 7200, 7232],[.inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [.inr [], .inr [], .inr [], .inr []],
  .inr [],
  .inr [],
  .inr []])
private def part5 : List Nat × StartCommands :=
  ([7296, 7424],[.inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check0 : checkPackedFirst [10, 36, 144, 768, 5138] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 768, 5138] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 768, 5138] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 768, 5138] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 768, 5138] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 768, 5138] tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 5138] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 5138] tables [part0, part1, part2, part3, part4, part5] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end E19InsideThirteenFourCheckedPart253

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart290

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := []





set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 768, 7184] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 768, 7184] tables [] (by decide +kernel) (by decide +kernel) ?_
  intro part hm
  exact (List.not_mem_nil hm).elim

end E19InsideThirteenFourCheckedPart290

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5

namespace E19InsideThirteenFourCheckedPart309

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.Palette := [(71215180585988, [(29,0x400c40002308002094000423001008a0020214010084890020c0002510004141001050210011400044442001108020422010105000440c0020c40080304a000b000102a00200a100802504000908490222400085204020c0200541020142)]),
(70762641828998, [(27,0x200c4002025000048c002022800048500082120020830200144001050400094080804841041140400448004108900040c1000c400083040800b000042a00800a1002024801009100a423000808880202148000511000142)]),
(9494313676171, [(30,0xa03080040940040228008084800220c080054000094080044c08001211000450001111012044240010c0080422800105202040c4000d004003100800c120002c00048a12200250860092200024200088c008021404008309001501000510800142), (1,0x20d00)]),
(101795754973710, [(28,0x803400040c4000425000c08a00422120002830002150000850401013002004a0010114000844400810c100041410010300203400100c400403040040a8100228400809420002480200910002242002088800420c0020510002142)]),
(63980429269776, [(28,0x13400100c40000b0800408c0800228200085010420c040050400814080044c0a001280c004848001142000422080105040040c1000d004002c00040a8010028404009404002480008910500242200088820020c2000540002144)]),
(1391033715875, [(30,0x2003100a00c2004025028008c002022800028500802120040830200150002050420013008044a02001210008448002111000844200410880803404000c400203040200b000402a008009200042440200908004222004085001020c8000540800144), (1,0x1800d00)]),
(80621376711718, [(26,0x200340004094003023020008a0001212001050400414080084a00101212000450800112010044208010c08003040200b000602a00040a104002448000908100230010088802021420008310001504000511000142)]),
(35328541340200, [(15,0x200d0008030800088c0800228004085020014408004c002012101002a0100092010024410009090002222000830010142)]),
(89615612909609, [(27,0x2000d000023100200c2012025000208a01002140004830004150200050400414080084c00051210004448002110802443000410881204140010c101002a08000a10080250008092002024400809082002303000850010142)]),
(90787055121580, [(20,0x825000808c000094401085024001280040450002111200040c0400c401003040200b001002840800920002244400090840023002008881002140400830010142)]),
(65561283938733, [(25,0x200c4008030800408c0800a140004848000950000851000094120004a00101210004448040110801043000810300403100080c1100025000109210002440008908080230002088a00020c0820510080142)]),
(49088290324782, [(10,0x8023010004a0002112001044402010c02004140010c400402c0001088801020c)]),
(14612625232560, [(22,0x4003080200940001230020085000420c001054080014400404c0010128000248401010c001040c1000c100402c00020a10040250020090804023000408880042148000830400144)]),
(8977499128627, [(18,0x8030804008c0100228004054002014400025040201280100484020112004044202010c100841400210300103400200a800082300800850400144)]),
(99867018593718, [(4,0x431000404508000d00004230)]),
(47151428180023, [(20,0x20031000088a0008212020083010014400404c00041280800450008112080044402010881083404000a10080250008092010024400208880082144000830008142)]),
(62214754154047, [(10,0x400310000285000414404004c0002112001044420010502002a010008c0002150)]),
(99181600777152, [(8,0x203100208850001112100044401010c000234000208c0400150)]),
(107392781113543, [(3,0x405020801120800340)]),
(33005804325576, [(4,0x131002004300020b00040230)]),
(13235691065566, [(3,0x28500081440010340)])]

private def part0 : List Nat × StartCommands :=
  ([4418, 4420, 4432, 4620, 4626, 4628],[.inr [.inr [(35,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc0000000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000000001dc1dc000000)], .inr [(35,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000000000001dc000000000000)], .inr [(33,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000001dc0001dc000000)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000000001dc1dc)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000000000001dc)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000001dc0001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc1dc0000000000000000001dc000000)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc000000000)], .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc000000000)], .inr [(27,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000000001dc000)], .inr [(26,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000000001dc000)], .inr [(20,0x1dc0000001dc1dc0000001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc1dc0000001dc0000000000000001dc1dc000000)], .inr [(20,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc000000000000)], .inr [(17,0x1dc0001dc1dc0000001dc0000000000001dc0001dc000000)], .inr [(16,0x1dc0001dc1dc1dc0000001dc0000000000000001dc1dc)], .inr [(15,0x1dc0001dc1dc0000001dc0000000000000000001dc)], .inr [(15,0x1dc0001dc1dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(13,0x1dc1dc1dc0000001dc000000000000)], .inl 463, .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(37,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc0001dc0000001dc0000000000001dc)], .inl 463, .inr [(35,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0001dc0000001dc1dc000000000)], .inr [(33,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0001dc0001dc000000)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000000001dc000)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000001dc0000001dc)], .inr [(31,0x1dc0000001dc1dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0001dc0001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc1dc0000000000000000001dc0000001dc)], .inl 463, .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(26,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc1dc0000001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc0000000000000000001dc1dc000000000)], .inr [(18,0x1dc0001dc1dc1dc0000001dc0000000000000001dc000000000)], .inr [(17,0x1dc0001dc1dc0000001dc0000000000001dc0001dc000000)], .inr [(16,0x1dc0001dc1dc1dc0000001dc0000000000000001dc000)], .inr [(15,0x1dc0001dc1dc0000001dc0000000000000000001dc)], .inr [(15,0x1dc0001dc1dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(14,0x1dc1dc1dc0000001dc000000000000000)], .inl 463, .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc1dc1dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(33,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000000001dc1dc0000001dc0000000001dc)], .inl 463, .inr [(33,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0000001dc1dc000000000)], .inr [(31,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000001dc000000000)], .inr [(33,0x1dc0000001dc1dc0000001dc0000000000000001dc0001dc0000000000000001dc0000001dc0001dc0001dc000000000)], .inr [(29,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000001dc0000000000000000001dc0001dc0000000000000001dc0001dc0001dc1dc)], .inr [(29,0x1dc0000001dc1dc0000001dc0000000000000001dc0001dc0000000000000001dc0000001dc0000001dc)], .inl 463, .inr [(26,0x1dc0000001dc1dc0000001dc0000000000000000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(26,0x1dc0000001dc1dc0001dc0000000000000001dc0001dc0000000000000000001dc0000001dc)], .inr [(26,0x1dc0000001dc1dc0001dc0000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(25,0x1dc0000001dc1dc0000001dc0000000000000001dc0001dc0000000000000000001dc000)], .inr [(18,0x1dc0000001dc0000001dc0000000000000001dc0000000001dc)], .inl 463, .inr [(18,0x1dc0000001dc0000001dc0000000000000001dc1dc000000000)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000001dc000000000)], .inr [(17,0x1dc0001dc0000001dc0000000000001dc0001dc000000000)], .inr [(14,0x1dc0001dc1dc0000001dc0000000000001dc000)], .inr [(14,0x1dc0001dc1dc0000001dc0000000000001dc1dc)], .inr [(13,0x1dc0001dc0000001dc0000000000000001dc)], .inl 463, .inr [(11,0x1dc1dc0000001dc000000000)], .inl 463, .inr [(10,0x1dc1dc0001dc000000000000)], .inr [(10,0x1dc1dc0001dc000000000000)], .inr [(10,0x1dc0000001dc1dc0000001dc000000)], .inr [(10,0x1dc0000001dc1dc0000001dc000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(5,0x1dc0001dc000)], .inl 463, .inr [(4,0x1dc1dc)], .inr [(4,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(34,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000000001dc000000000000)], .inr [(34,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc0001dc0001dc000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000000001dc000000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc1dc0001dc)], .inl 463, .inr [(32,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000000001dc0000001dc)], .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000000001dc0001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0000000001dc0000000000000000000000001dc0001dc0000000000000000000001dc)], .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc0001dc0000000000000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000)], .inr [(22,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000000)], .inr [(21,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc000000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(17,0x1dc0001dc0001dc0000000030000000000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(34,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000001dc0000000001dc000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000001dc0000001dc)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0001dc0001dc)], .inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inr [(30,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000000)], .inr [(21,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc000000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part1 : List Nat × StartCommands :=
  ([4642, 4656, 4674, 4676, 4680, 4688],[.inr [.inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc0001dc0000000000000001dc0000001dc)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc000000000000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0000001dc000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc1dc0000000000000000001dc000000000)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc000000000)], .inr [(30,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(23,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000)], .inr [(21,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc000000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0000001dc000)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000001dc0001dc1dc1dc)], .inr [(32,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000001dc0000001dc0001dc)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc1dc0000000000000000001dc0000001dc)], .inl 463, .inr [(30,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000000001dc1dc0000000000000000001dc000000)], .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc000000000)], .inr [(30,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc0000000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(23,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000)], .inr [(22,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0000000001dc0000000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000000001dc0001dc000000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000000000001dc)], .inr [(17,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(31,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc1dc0000000000000000001dc0000001dc)], .inr [(31,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000001dc0000000001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(23,0x1dc0000001dc0001dc0000000030000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0001dc0000001dc0000000000000000001dc1dc000000)], .inr [(20,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(19,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(7,0x1dc0001dc0000001dc)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(30,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000000001dc1dc0000000000000000001dc0001dc)], .inl 463, .inr [(30,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000001dc0000001dc)], .inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0000001dc0000000000000000000001dc0001dc0000000000000000001dc000)], .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc0000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0001dc0000001dc0000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(12,0x1dc0000001dc1dc0001dc0000001dc000000)], .inr [(10,0x1dc0000001dc0000000001dc000000)], .inr [(10,0x1dc0001dc1dc1dc0000001dc000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part2 : List Nat × StartCommands :=
  ([4738, 4740, 4744, 4768, 4800, 4866],[.inl 463,
  .inr [.inl 463, .inr [(29,0x1dc0000001dc1dc0000000001dc0000000000000000000000001dc1dc0000000000000000000001dc000)], .inr [(29,0x1dc0000001dc1dc1dc0000001dc0000000000000000000000001dc1dc0000000000000000000001dc000)], .inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000000001dc000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000000001dc1dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000001dc1dc)], .inl 463, .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000000)], .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc1dc0001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inr [(22,0x1dc0000001dc0001dc0001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0001dc0001dc0000000000000000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc0001dc0000000000000000000001dc000000000000)], .inr [(20,0x1dc0001dc0001dc0001dc0000000000000000001dc0001dc000000000)], .inr [(16,0x1dc0001dc1dc0001dc0001dc0000000000000001dc000)], .inr [(16,0x1dc0001dc1dc0001dc0001dc0000000000000001dc1dc)], .inr [(15,0x1dc0001dc0001dc0001dc0000000000000000001dc)], .inr [(15,0x1dc0001dc0001dc0001dc0000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000)], .inl 463, .inr [(13,0x1dc1dc0001dc1dc000000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc1dc0001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(5,0x1dc0001dc1dc)], .inr [(5,0x1dc0001dc1dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(29,0x1dc0000001dc1dc0001dc0001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inr [(28,0x1dc0000001dc1dc0000001dc0000000000000000000001dc0001dc0000000000000000000001dc000)], .inr [(22,0x1dc0000001dc0001dc0001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc0001dc0001dc0000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc000000000000)], .inr [(19,0x1dc0001dc0001dc0001dc0000000000000001dc0001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc0001dc0001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0001dc0000000000000000000001dc)], .inr [(16,0x1dc0001dc0001dc0001dc0000000000000001dc0001dc)], .inl 463, .inr [(15,0x1dc1dc0001dc0001dc000000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc1dc000000000000000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(12,0x1dc0000001dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc1dc0001dc000000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463])
private def part3 : List Nat × StartCommands :=
  ([4868, 4880, 4928, 5132, 5138, 5140],[.inr [.inr [(24,0x1dc0000001dc0001dc0000001dc0000000000000000000000001dc0000000000001dc)], .inl 463, .inr [(22,0x1dc0000001dc0001dc0000001dc0000000000000000000001dc1dc000000000)], .inr [(21,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc000000000000)], .inr [(20,0x1dc0001dc0001dc0000001dc0000000000000001dc0001dc000000000)], .inr [(17,0x1dc0001dc1dc0001dc0000001dc0000000000000001dc000)], .inr [(18,0x1dc0001dc1dc0001dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000000000001dc)], .inr [(16,0x1dc0001dc0001dc0000001dc0000000000001dc0001dc)], .inl 463, .inr [(16,0x1dc1dc0001dc0000001dc000000000000000000)], .inl 463, .inr [(14,0x1dc1dc0001dc0001dc000000000000000000)], .inr [(13,0x1dc1dc0001dc0001dc000000000000000)], .inr [(13,0x1dc0000001dc1dc0001dc0000001dc000000000)], .inr [(11,0x1dc0000001dc0000000001dc000000000)], .inr [(11,0x1dc0001dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(22,0x1dc0000001dc0000000001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(21,0x1dc0000001dc0000000001dc0000000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc0000000001dc0000000000000000001dc000000000000)], .inr [(20,0x1dc0001dc0000000001dc0000000000000000001dc0001dc000000000)], .inr [(16,0x1dc0001dc1dc0000000001dc0000000000000001dc000)], .inr [(16,0x1dc0001dc1dc0000000001dc0000000000000001dc1dc)], .inr [(15,0x1dc0001dc0000000001dc0000000000000000001dc)], .inr [(16,0x1dc0001dc0000000001dc0000000000000001dc0001dc)], .inl 463, .inr [(14,0x1dc1dc0000000001dc000000000000000)], .inl 463, .inr [(13,0x1dc1dc0000001dc000000000000000000)], .inr [(12,0x1dc1dc0000001dc000000000000000)], .inr [(12,0x1dc0000001dc1dc0000000001dc000000000)], .inr [(12,0x1dc0000001dc1dc0000000001dc000000000)], .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc000)], .inr [(4,0x1dc1dc)], .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inr [(22,0x1dc0000001dc1dc0000001dc0000000000000000000001dc0000000000001dc)], .inl 463, .inr [(20,0x1dc0000001dc1dc0000001dc0000000000000000001dc1dc000000000)], .inr [(20,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc000000000000)], .inr [(19,0x1dc0001dc1dc0000001dc0000000000000001dc0001dc000000000)], .inr [(17,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc000)], .inr [(17,0x1dc0001dc1dc1dc0000001dc0000000000000000001dc1dc)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000000000000001dc)], .inr [(16,0x1dc0001dc1dc0000001dc0000000000000001dc0001dc)], .inl 463, .inr [(14,0x1dc1dc1dc0000001dc000000000000000)], .inl 463, .inr [(13,0x1dc1dc1dc0001dc000000000000000000)], .inr [(13,0x1dc1dc1dc0001dc000000000000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(12,0x1dc0000001dc1dc1dc0000001dc000000000)], .inr [(10,0x1dc0000001dc0000001dc000000000)], .inr [(7,0x1dc0001dc0001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc1dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(16,0x1dc0001dc0001dc0000001dc000000000000000000000)], .inr [(15,0x1dc0000001dc0000001dc0000000000000001dc000)], .inr [(14,0x1dc0001dc0001dc0000001dc000000000000000)], .inr [(13,0x1dc0000001dc0000001dc0000000000001dc)], .inl 463, .inr [(13,0x1dc0001dc0001dc000000000000000000)], .inr [(12,0x1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(10,0x1dc0000000000000001dc000000000)], .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(7,0x1dc0000000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(5,0x1dc0000001dc)], .inl 463, .inr [(5,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []],
  .inl 463,
  .inr [.inr [(16,0x1dc0001dc0001dc0000001dc0000000000000001dc000)], .inr [(14,0x1dc0001dc0001dc0000001dc0000000000001dc)], .inr [(13,0x1dc0000001dc0000001dc0000000000001dc)], .inl 463, .inl 463, .inr [(12,0x1dc0001dc0001dc000000000000000)], .inr [(11,0x1dc0001dc0001dc000000000000)], .inr [(12,0x1dc0000001dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(5,0x1dc0001dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463, .inr []]])
private def part4 : List Nat × StartCommands :=
  ([5154, 5168, 5186, 5188, 5192, 5200],[.inr [.inr [(14,0x1dc1dc1dc0001dc0000001dc0000000000001dc)], .inr [(13,0x1dc1dc0001dc0000001dc000000000000000)], .inr [(13,0x1dc1dc0001dc0000001dc0000000001dc000)], .inr [(14,0x1dc1dc0001dc0000001dc000000000000000)], .inl 463, .inr [(12,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc1dc0000001dc000000000)], .inr [(8,0x1dc0001dc0000001dc000)], .inr [(5,0x1dc1dc1dc000)], .inr [(5,0x1dc1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(13,0x1dc1dc0001dc0000001dc0000000001dc000)], .inr [(13,0x1dc1dc0001dc0000001dc0000000001dc1dc)], .inr [(12,0x1dc0001dc0000001dc0000000000001dc)], .inl 463, .inr [(12,0x1dc0001dc0000001dc000000000000)], .inl 463, .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(8,0x1dc1dc1dc0000001dc000000)], .inr [(4,0x1dc1dc000)], .inr [(5,0x1dc1dc0001dc)], .inl 463, .inr [(5,0x1dc0001dc)], .inr [(3,0x1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(13,0x1dc1dc0001dc0000001dc000000000000)], .inl 463, .inr [(12,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(7,0x1dc1dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inl 463, .inr [(12,0x1dc1dc0001dc0001dc000000000000000)], .inr [(12,0x1dc0001dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0001dc0000000001dc000000000)], .inr [(7,0x1dc1dc0000001dc000)], .inr [(6,0x1dc0001dc1dc000)], .inr [(6,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(12,0x1dc0001dc0000001dc000000000000)], .inr [(11,0x1dc0001dc0001dc000000000000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(8,0x1dc0000000000001dc000000)], .inr [(5,0x1dc0000001dc)], .inr [(5,0x1dc0000001dc)], .inl 463, .inr [(4,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(11,0x1dc0001dc0000001dc000000000)], .inl 463, .inr [(10,0x1dc0001dc0001dc000000000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(10,0x1dc0001dc0001dc0000001dc000000)], .inr [(7,0x1dc1dc0000001dc000)], .inr [(5,0x1dc0001dc000)], .inl 463, .inr [(4,0x1dc0001dc)], .inr [(4,0x1dc1dc)], .inl 463, .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inl 463, .inr []]])
private def part5 : List Nat × StartCommands :=
  ([5250, 5252, 5256, 5280, 5312, 5378],[.inl 463,
  .inr [.inr [(12,0x1dc1dc0001dc0000001dc000000000)], .inr [(10,0x1dc0000000001dc000000000)], .inr [(10,0x1dc1dc1dc0000001dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(5,0x1dc1dc000)], .inr [(5,0x1dc0001dc)], .inl 463, .inr [(6,0x1dc1dc0001dc)], .inr [(5,0x1dc1dc1dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inr []],
  .inl 463,
  .inr [.inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(8,0x1dc0000001dc000000000)], .inr [(8,0x1dc1dc1dc0001dc000000000)], .inr [(7,0x1dc0000001dc000)], .inr [(3,0x1dc1dc)], .inr [(3,0x1dc1dc)], .inl 463, .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(2,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(10,0x1dc1dc0001dc0001dc000000000)], .inr [(8,0x1dc0000001dc000000000)], .inr [(5,0x1dc0001dc000)], .inr [(5,0x1dc1dc000)], .inr [(5,0x1dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inl 463, .inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inr []],
  .inr [.inr [(7,0x1dc0001dc0000001dc000)], .inr [(5,0x1dc0001dc1dc000)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463]])
private def part6 : List Nat × StartCommands :=
  ([5380, 5392, 5440, 6192, 6216, 6224],[.inr [.inr [(7,0x1dc0001dc0000001dc000)], .inr [(5,0x1dc0001dc1dc000)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(5,0x1dc1dc0001dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inr [(4,0x1dc0001dc1dc)], .inl 463, .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(7,0x1dc0001dc0000001dc000)], .inr [(3,0x1dc000000)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(3,0x1dc000)], .inr [(2,0x1dc)], .inr [(3,0x1dc0001dc)], .inl 463, .inr [], .inr [], .inl 463],
  .inr [.inr [(5,0x1dc1dc0001dc000)], .inr [(5,0x1dc0001dc1dc000)], .inr [(5,0x1dc0001dc0001dc)], .inl 463, .inr [(3,0x1dc1dc1dc)], .inr [(4,0x1dc1dc1dc)], .inl 463, .inl 463, .inl 463, .inr [], .inl 463],
  .inr [.inr [(2,0x1dc)], .inl 463, .inr [(2,0x1dc)], .inr [(2,0x1dc1dc)], .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inr [(3,0x1dc1dc)], .inl 463, .inl 463, .inr [], .inl 463, .inr []],
  .inr [.inl 463, .inr [(2,0x1dc)], .inl 463, .inr [], .inl 463, .inr []]])
private def part7 : List Nat × StartCommands :=
  ([6280, 6304, 6336, 6416, 6464, 7176],[.inl 463,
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
private theorem check0 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part0 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check1 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part1 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check2 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part2 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check3 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part3 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check4 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part4 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check5 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part5 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check6 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part6 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check7 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part7 = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem check8 : checkPackedFirst [10, 36, 144, 2560, 4392] tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec 0 3 [10, 36, 144, 2560, 4392] := by
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec]
  refine verified_parts [10, 36, 144, 2560, 4392] tables [part0, part1, part2, part3, part4, part5, part6, part7, part8] (by decide +kernel) (by decide +kernel) ?_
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

end E19InsideThirteenFourCheckedPart309

set_option maxHeartbeats 4000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hx
  change xs ∈ [[10, 20, 160, 2560, 5186], [10, 36, 80, 640, 5378], [10, 36, 144, 576, 6192], [10, 36, 144, 768, 4740], [10, 36, 144, 768, 5138], [10, 36, 144, 768, 7184], [10, 36, 144, 2560, 4392]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart83.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart108.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart205.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart248.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart253.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart290.tail
  · simpa only [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.need_spec] using E19InsideThirteenFourCheckedPart309.tail

end RangeProof2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1_H2_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2
